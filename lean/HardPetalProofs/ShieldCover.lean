import ShieldEdges

/-! Iteration keeps a cover of all remaining bad edges. The uncovered
edges of the original word require no hypothesis on the ambient knot. -/
namespace HardPetal.Shield
open HardPetal.Chords HardPetal.Block HardPetal.Omega
variable {a b c x y z d : Nat} {p q u v t l r : Word}

theorem cover_step (h : valid p) (hq : IsPetalWord (z::q)) (old : covers (z::q) (z::v)) :
    covers (raised z p ++ q.map (shift z p.length)) (v.map (shift z p.length)) := by
  have hp := word h
  have all := whole hp hq
  have pos : 0<(raised z p).length := by simp [raised];exact hp.2.1
  intro a b t e bad
  by_cases ne : 0<q.length
  case neg =>
    have elem : q=[] := List.length_eq_zero_iff.mp (by omega)
    subst q
    have s := hq.mem_lt (x:=z) (by simp)
    simp only [List.length_cons,List.length_nil] at s
    have hz : z=0 := by omega
    subst z
    simp [raised] at e
    have := inside h e;omega
  rcases edge.split pos (show 0<(q.map (shift z p.length)).length by simpa)
      (show edge _ a b from ⟨t,e⟩) with i | o | ⟨i,o⟩ | ⟨o,i⟩
  · obtain ⟨l,x,y,r,rfl,rfl,rfl⟩ := mapped_line i
    let f := shift z (l++x::y::r).length
    have g : CyclicEq (raised z (l++x::y::r) ++ q.map f)
        ((x+z)::(y+z)::(raised z r ++ q.map f ++ raised z l)) := by
      simpa only [raised,List.map_append,List.map_cons,List.append_assoc,List.cons_append] using
        swapCut (raised z l) ((x+z)::(y+z)::(raised z r ++ q.map f))
    rw [align all e g] at bad
    exact (absurd bad (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1<3) (internal_edge h hq))))
  · obtain ⟨l,x,y,r,rfl,rfl,rfl⟩ := mapped_line o
    let f := shift z p.length
    have g : CyclicEq (raised z p ++ (l++x::y::r).map f)
        (f x::f y::(r.map f ++ raised z p ++ l.map f)) := by
      simpa only [List.map_append,List.map_cons,List.append_assoc,List.cons_append] using
        swapCut (raised z p ++ l.map f) (f x::f y::r.map f)
    rw [align all e g,exterior_edge hp hq] at bad
    have fr := (List.nodup_cons.mp hq.nodup).1
    have hx : x≠z := fun e => fr (by simp [e])
    have hy : y≠z := fun e => fr (by simp [e])
    rcases old _ _ _ (swapCut (z::l) (x::y::r)) bad with c|c
    · exact .inl (List.mem_map_of_mem ((List.mem_cons.mp c).resolve_left hx))
    · exact .inr (List.mem_map_of_mem ((List.mem_cons.mp c).resolve_left hy))
  · obtain ⟨l,x,rfl,rfl⟩ := mapped_last i
    obtain ⟨y,r,rfl,rfl⟩ := mapped_first o
    let f := shift z (l++[x]).length
    have g : CyclicEq (raised z (l++[x]) ++ (y::r).map f)
        ((x+z)::f y::(r.map f ++ raised z l)) := by
      simpa only [raised,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
        List.cons_append,List.nil_append] using swapCut (raised z l) ((x+z)::f y::r.map f)
    rw [align all e g] at bad
    have out := interval hp.2.1 (show y≠z from
      fun e => (List.nodup_cons.mp hq.nodup).1 (by simp [e]))
    have s := interface_edge (right_border h) (fun i hi => hp.mem_lt (by simp [hi])) out
    have k := keep_right (side (x+z) (f y)) (r.map f) (raised z l)
    change 4 ≤ oddRuns (side (x+z) (f y)) (raised z l) at s
    have impossible : 4 ≤ 1+1 := s.trans (k.trans (Nat.add_le_add_right bad.le 1))
    omega
  · obtain ⟨l,x,rfl,rfl⟩ := mapped_last o
    obtain ⟨y,r,rfl,rfl⟩ := mapped_first i
    let f := shift z (y::r).length
    have g : CyclicEq (raised z (y::r) ++ (l++[x]).map f)
        (f x::(y+z)::(raised z r ++ l.map f)) := by
      simpa only [raised,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
        List.cons_append,List.nil_append] using swapCut (raised z (y::r) ++ l.map f) [f x]
    rw [align all e g] at bad
    have out := interval hp.2.1 (show x≠z from
      fun e => (List.nodup_cons.mp hq.nodup).1 (by simp [e]))
    have s := interface_edge (left_border h) (fun i hi => hp.mem_lt (by simp [hi])) out
    have k := keep_left (side (f x) (y+z)) (raised z r) (l.map f)
    change 4 ≤ oddRuns (side (y+z) (f x)) (raised z r) at s
    rw [show side (y+z) (f x)=side (f x) (y+z) by funext w;simp [side,min_comm,max_comm]] at s
    have impossible : 4 ≤ 1+1 := s.trans (k.trans (Nat.add_le_add_right bad.le 1))
    omega

end HardPetal.Shield
