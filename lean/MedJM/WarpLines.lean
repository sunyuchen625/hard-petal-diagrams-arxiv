import WarpWires

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

variable {A B : Set V} {d : Axis} {P : Rule} {r a b c : ℝ}

@[simp] theorem stay (r x : ℝ) : blend r x x=x := by unfold blend; ring

theorem dif (h : a<b) (t : r<c) : blend r a b < blend c a b := by
  unfold blend; nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr t)]

theorem lo (h : a≤b) (t : 0≤r) : a ≤ blend r a b := by
  unfold blend; nlinarith

theorem hi (h : a≤b) (t : r≤1) : blend r a b ≤ b := by
  unfold blend; nlinarith

theorem lo' (h : a<b) (t : 0<r) : a < blend r a b := by
  unfold blend; nlinarith

theorem hi' (h : a<b) (t : r<1) : blend r a b < b := by
  unfold blend; nlinarith

theorem interp {x y z u v w : ℝ} {p : V} :
    p∈arc (x,y,z) (u,v,w) ↔
    ∃ r : ℝ, 0≤r ∧ r≤1 ∧ (blend r x u,blend r y v,blend r z w)=p := by
  rw [arc,segment_eq_image]
  simp only [mem_image,mem_Icc,and_assoc]
  rfl

abbrev rail (x z a b : ℝ) := arc (x,a,z) (x,b,z)

theorem rail_set (x z : ℝ) (h : a≤b) (p : V) :
    p∈rail x z a b ↔ p.1=x ∧ p.2.2=z ∧ a≤p.2.1 ∧ p.2.1≤b := by
  obtain ⟨u,v,w⟩ := p
  have e : v∈segment ℝ a b ↔ a≤v ∧ v≤b := by rw [segment_eq_Icc h]; rfl
  rw [segment_eq_image] at e
  rw [rail,interp]
  simp only [stay,Prod.mk.injEq,←e,mem_image,mem_Icc]
  constructor
  · rintro ⟨r,l,k,rfl,t,rfl⟩
    exact ⟨rfl,rfl,r,⟨l,k⟩,t⟩
  · rintro ⟨rfl,rfl,r,⟨l,k⟩,t⟩
    exact ⟨r,l,k,rfl,t,rfl⟩

theorem divide (x z : ℝ) (h : a≤b) (g : b≤c) :
    rail x z a c = rail x z a b ∪ rail x z b c := by
  ext p
  rw [mem_union,rail_set _ _ (h.trans g),rail_set _ _ h,rail_set _ _ g]
  grind

theorem turn (x z a b : ℝ) : rail x z a b = rail x z b a := segment_symm .. 

inductive Poly : Set V → Prop
  | empty : Poly ∅
  | line (u v : V) : Poly (arc u v)
  | join {U V} : Poly U → Poly V → Poly (U∪V)

theorem Poly.finite {ι : Type*} {F : ι → Set V} {s : Set ι} (hf : s.Finite)
    (h : ∀ i∈s, Poly (F i)) : Poly (⋃ i∈s, F i) := by
  induction s,hf using Set.Finite.induction_on with
  | empty => simpa using Poly.empty
  | @insert i s hi _ ih =>
    rw [biUnion_insert]
    exact (h _ (mem_insert ..)).join (ih (fun j hj => h _ (mem_insert_of_mem _ hj)))

theorem Poly.fixed (u : Poly A) (g : ∀ x y z, d.turn.map (x,y,z) ∈ A → P x y z z) :
    Wires d P A A := by
  induction u with
  | empty => exact Wires.empty
  | join _ _ i j =>
    exact (i (fun x y z h => g x y z (.inl h))).join
      (j (fun x y z h => g x y z (.inr h)))
  | line p q =>
    obtain ⟨⟨x,y,z⟩,rfl⟩ := d.turn.map.surjective p
    obtain ⟨⟨u,v,w⟩,rfl⟩ := d.turn.map.surjective q
    apply Wires.single
    intro r a b
    apply g
    rw [arc,segment_eq_image]
    exact ⟨r,⟨a,b⟩,by cases d <;> rfl⟩

end
end HardPetal.Warp
