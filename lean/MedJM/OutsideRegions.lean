import OutsideFar

namespace HardPetal.Petal.Fill.Outside
open AmbientTriangle Vertical Warp Set Board Roof Cut Petal.Fill.Star Topology Filter
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b z r t s u : ℝ} {P Q T : Petal.Plane} {O F G : Plane}

variable {E L S : Set Plane} {H I J : Plane} {c e : Plane → ℝ}

theorem Counts.append (p : Counts F H I E c) (q : Counts F I J L e) :
    Counts F H J (E∪L) (fun P => c P+e P) := by
  constructor
  · intro P h
    filter_upwards [p.1 P (fun t => h (.inl t)),q.1 P (fun t => h (.inr t))] with Q a b
    linarith
  obtain ⟨r,a⟩ := p.2
  obtain ⟨s,b⟩ := q.2
  refine ⟨max r s,fun P h => ?_⟩
  dsimp only
  rw [a P (max_lt_iff.mp h).1,b P (max_lt_iff.mp h).2]
  ring

theorem total (f : F≠0) (s : Plain A B K) :
    ∃ c, Counts F (view A) (view B) (view '' K) c := by
  induction s with
  | edge => rw [projected];exact ⟨_,initial f _ _⟩
  | append _ _ _ l h =>
    obtain ⟨c,p⟩ := l
    obtain ⟨e,q⟩ := h
    rw [image_union]
    exact ⟨_,p.append q⟩

/-- Belonging to an unbounded connected component of the complement. -/
def exterior (E : Set Plane) (P : Plane) :=
  ∃ S : Set Plane, P∈S ∧ IsPreconnected S ∧ Disjoint S E ∧
    ∀ r : ℝ, ∃ Q∈S, r<‖Q‖

theorem Counts.zero (p : Counts F O O E c) (a : exterior E P) : c P=0 := by
  obtain ⟨S,k,w,h,d⟩ := a
  obtain ⟨r,b⟩ := p.2
  obtain ⟨Q,g,l⟩ := d r
  have m (u : Plane) (t : u∈S) : ∀ᶠ v in 𝓝[S] u, c u=c v := by
    filter_upwards [(p.1 u (disjoint_left.mp h t)).filter_mono nhdsWithin_le_nhds] with v e
    linarith
  have j := w.induction₂ (fun u v => c u=c v) m
    (fun _ _ _ _ _ _ i j => i.trans j) (fun _ _ _ _ i => i.symm) k g
  rw [j,b Q l,sub_self]

def loop (O H I : Plane) (E : Set Plane) := segment ℝ O H ∪ E ∪ segment ℝ I O

theorem around (p : Counts F H I E c) (f : F≠0) (h : exterior (loop O H I E) P) :
    edge F O H P + c P + edge F I O P=0 :=
  (((initial f O H).append p).append (initial f I O)).zero h

end
end HardPetal.Petal.Fill.Outside
