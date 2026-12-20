import ShieldBlock

/-! A changed old edge, a new internal edge, and the two interfaces.
In the last case only one run can be lost by concatenation. -/
namespace HardPetal.Shield
open HardPetal.Chords HardPetal.Block HardPetal.Omega
variable {a b c x y z d : Nat} {p q u v t l r : Word}

theorem internal_edge (h : valid (l++a::b::r))
    (hq : IsPetalWord (z::q)) :
    let p := l++a::b::r
    3 ≤ oddRuns (side (a+z) (b+z))
      (raised z r ++ q.map (shift z p.length) ++ raised z l) := by
  let p := l++a::b::r
  have hp : IsPetalWord p := word h
  have lo := hp.mem_lt (x:=a) (by simp [p])
  have hi := hp.mem_lt (x:=b) (by simp [p])
  have same : ∀ y∈q.map (shift z p.length), side (a+z) (b+z) y=false := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have := interval hp.2.1 (show x≠z from fun e => (List.nodup_cons.mp hq.nodup).1 (e ▸ hx))
    simp only [side,decide_eq_false_iff_not];omega
  have even : (q.map (shift z p.length)).length%2=0 := by
    have := hq.1; simp at *; omega
  refine le_trans ?_ (uniform_even same even (raised z r) (raised z l))
  unfold raised
  rw [← List.map_append,run_map _ _ (n:=side a b) (by
    intro i _; unfold side; apply decide_eq_decide.mpr; omega)]
  exact inside h (swapCut l (a::b::r))

theorem exterior_edge (hp : IsPetalWord p) (hq : IsPetalWord (z::(l++a::b::r))) :
    let f := shift z p.length
    oddRuns (side (f a) (f b)) (r.map f ++ raised z p ++ l.map f) =
      oddRuns (side a b) (r++z::l) := by
  let f := shift z p.length
  have fr := (List.nodup_cons.mp hq.nodup).1
  have ai := interval hp.2.1 (show a≠z from fun e => fr (by simp [e]))
  have bi := interval hp.2.1 (show b≠z from fun e => fr (by simp [e]))
  have same : ∀ y ∈ raised z p, side (f a) (f b) y = side (f a) (f b) (f z) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have := hp.mem_lt hx
    have bound : z ≤ f z ∧ f z < z+p.length := by simp [f,shift];omega
    change f a < z ∨ z+p.length ≤ f a at ai
    change f b < z ∨ z+p.length ≤ f b at bi
    unfold side; apply decide_eq_decide.mpr; omega
  change oddRuns (side (f a) (f b)) (r.map f ++ raised z p ++ l.map f) = _
  rw [uniform_odd same (by simpa only [raised,List.length_map] using hp.1) (z:=f z) rfl,
    ← List.map_cons,← List.map_append]
  exact run_map f (r++z::l) (fun _ _ => shift_side hp.2.1 _ _ _ _)

theorem interface_edge (h : border a t) (ht : ∀ i∈t, i<d)
    (outside : b<z ∨ z+d≤b) :
    4 ≤ oddRuns (side (a+z) b) (raised z t) := by
  simp only [border,decide_eq_true_eq] at h
  rcases outside with o|o
  · rw [raised,run_map _ _ (n:=fun i => decide (i < a)) (by
      intro i hi; unfold side;apply decide_eq_decide.mpr;omega)]
    exact h.1
  · rw [raised,run_map _ _ (n:=fun i => decide (a < i)) (by
      intro i hi;have := ht i hi;unfold side;apply decide_eq_decide.mpr;omega)]
    exact h.2

theorem mapped_line {f : Nat → Nat} (h : line (p.map f) a b) :
    ∃ l x y r, p=l++x::y::r ∧ f x=a ∧ f y=b := by
  obtain ⟨s,t,e⟩ := h
  obtain ⟨l,w,rfl,_,hw⟩ := List.map_eq_append_iff.mp e
  obtain ⟨x,w',rfl,rfl,hw'⟩ := List.map_eq_cons_iff.mp hw
  obtain ⟨y,r,rfl,rfl,_⟩ := List.map_eq_cons_iff.mp hw'
  exact ⟨l,x,y,r,rfl,rfl,rfl⟩

theorem mapped_first {f : Nat → Nat} (h : first (p.map f) a) :
    ∃ x r, p=x::r ∧ f x=a := by
  obtain ⟨s,e⟩ := h
  obtain ⟨x,r,rfl,rfl,_⟩ := List.map_eq_cons_iff.mp e
  exact ⟨x,r,rfl,rfl⟩

theorem mapped_last {f : Nat → Nat} (h : last (p.map f) a) :
    ∃ l x, p=l++[x] ∧ f x=a := by
  obtain ⟨s,e⟩ := h
  obtain ⟨l,w,rfl,_,hw⟩ := List.map_eq_append_iff.mp e
  obtain ⟨x,rfl,rfl⟩ := List.map_eq_singleton_iff.mp hw
  exact ⟨l,x,rfl,rfl⟩

theorem align (h : IsPetalWord p) (e : CyclicEq p (a::b::t))
    (g : CyclicEq p (a::b::u)) : t=u :=
  (List.cons.inj (same_cut h e g)).2

end HardPetal.Shield
