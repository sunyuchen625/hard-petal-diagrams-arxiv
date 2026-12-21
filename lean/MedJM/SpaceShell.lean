import SpaceStars

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

variable {C : Atlas A G} {u v : V → G}

theorem union (a : Triv C S u) (b : Triv C T u) (s : IsOpen S) (t : IsOpen T) :
    Triv C (S∪T) u := by
  intro i x m k
  rcases m with l|l
  · have g := a i x l k
    rw [s.nhdsWithin_eq l] at g
    exact g.filter_mono nhdsWithin_le_nhds
  have g := b i x l k
  rw [t.nhdsWithin_eq l] at g
  exact g.filter_mono nhdsWithin_le_nhds

theorem glue (a : Triv C S u) (b : Triv C T v) (s : IsOpen S) (t : IsOpen T)
    (j : IsConnected (S ∩ T)) (m : S ⊆ A) :
    ∃ w, Triv C (S∪T) w := by
  classical
  obtain ⟨p,x⟩ := j.nonempty
  let g := u p*(v p)⁻¹
  let w := fun q => if q∈S then u q else g*v q
  refine ⟨w,union (a.change ?_) ((Triv.shift b g).change ?_) s t⟩
  · intro q h;exact (ite_eq_left h).symm
  intro q h
  by_cases e : q∈S
  · have z : g=u q*(v q)⁻¹ := (Triv.overlap a b m).equal j.isPreconnected x ⟨e,h⟩
    change g*v q=w q
    simp [w,e,z]
  exact (ite_eq_right e).symm

theorem around (C : Atlas (remove A p) G) (h : 0<r) (v : ball p r ⊆ A) :
    ∃ u, Triv C (remove (ball p r) p) u := by
  obtain ⟨u,a⟩ := star_frame C h v (.inl (rfl : (1:ℝ)=1))
  obtain ⟨w,b⟩ := star_frame C h v (.inr (rfl : (-1:ℝ)= -1))
  rw [←joined]
  exact glue a b (star_open ..) (star_open ..) (by rw [both];exact puncture _ _ _ h)
    ((within ..).trans (inter_subset_inter v Subset.rfl))

theorem remove_open (h : IsOpen A) (p : V) : IsOpen (remove A p) :=
  h.inter isClosed_singleton.isOpen_compl

def fill (h : 0<r) (C : Atlas (remove A p) G) (v : ball p r ⊆ A)
    (k : Triv C (remove (ball p r) p) u) : Atlas A G where
  Ix := Option C.Ix
  patch := fun i => Option.elim i (ball p r) C.patch
  frame := fun i => Option.elim i u C.frame
  inside i := by
    cases i with
    | none => exact v
    | some i => exact (C.inside i).trans inter_subset_left
  isOpen i := by cases i with
    | none => exact isOpen_ball
    | some i => exact C.isOpen i
  cover x m := by
    by_cases e : x=p
    · subst x;exact ⟨none,mem_ball_self h⟩
    obtain ⟨i,b⟩ := C.cover _ ⟨m,e⟩
    exact ⟨some i,b⟩
  constant i j x a b := by
    cases i <;> cases j
    · exact Eventually.of_forall fun _ => by simp
    · rename_i j
      have q : x∈remove (ball p r) p := ⟨a,(C.inside j b).2⟩
      have g := k j x q b
      rw [(remove_open isOpen_ball p).nhdsWithin_eq q] at g
      exact g
    · rename_i i
      have q : x∈remove (ball p r) p := ⟨b,(C.inside i a).2⟩
      have g := k i x q a
      rw [(remove_open isOpen_ball p).nhdsWithin_eq q] at g
      exact Angular.Good.flip (u:=u) (v:=C.frame i) (p:=x) g
    exact C.constant _ _ _ a b

theorem fill_iff (o : IsOpen A) (h : 0<r) (C : Atlas (remove A p) G)
    (v : ball p r ⊆ A) (k : Triv C (remove (ball p r) p) u) {Y : Type} (m : Action G Y) :
    Has (fill h C v k) m ↔ Has C m := by
  constructor
  · rintro ⟨f,s⟩
    exact ⟨f,fun i => s (some i)⟩
  rintro ⟨f,s⟩
  refine extend (f:=f) (thick p o) ?_
  intro i x a
  cases i with
  | none =>
    have a' : ball p r ∩ remove A p ⊆ remove (ball p r) p := fun _ t => ⟨t.1,t.2.2⟩
    have t := transport_section (r:=m) f s k (inter_subset_inter v Subset.rfl)
    exact (t x (a' a)).filter_mono (nhdsWithin_mono _ a')
  | some i => exact (s i x a.1).filter_mono (nhdsWithin_mono _ inter_subset_left)

theorem punctured (o : IsOpen A) (D : Test G) (p : V) :
    accepts D (remove A p) ↔ accepts D A := by
  refine ⟨?_,restrict o D p⟩
  by_cases a : p∈A
  · rintro ⟨C,t⟩
    obtain ⟨r,h,v⟩ := isOpen_iff.mp o p a
    obtain ⟨u,k⟩ := around C h v
    refine ⟨fill h C v k,?_⟩
    have e : (fun Y (m : Action G Y) => Has (fill h C v k) m)=(fun _ m => Has C m) :=
      funext fun _ => funext fun m => propext (fill_iff o h C v k m)
    rw [e];exact t
  rw [show remove A p=A from inter_eq_self_of_subset_left
    (fun x b (e : x=p) => a (e ▸ b))]
  exact id

end
end HardPetal.Space
