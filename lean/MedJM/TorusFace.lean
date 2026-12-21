import TorusArcs

namespace HardPetal.Torus
open AmbientTriangle Warp Set
noncomputable section

/-- The two lifted strands over the indicated subinterval. -/
def run (q : ℕ) (b : Bool) (l r : ℝ) : Set V :=
  {p | ∃ y, l≤y ∧ y≤r ∧ p∈two q (y,1) (oriented b (phase q y))}

variable {q i : ℕ} {b : Bool} {l m u : ℝ}

theorem split_run (a : l≤m) (c : m≤u) :
    run q b l u=run q b l m ∪ run q b m u := by
  ext p
  simp only [run,mem_ofPred_eq,mem_union]
  constructor
  · rintro ⟨y,w,h,t⟩
    rcases le_total y m with e|e
    · exact .inl ⟨y,w,e,t⟩
    · exact .inr ⟨y,e,h,t⟩
  · rintro (⟨y,w,h,t⟩|⟨y,w,h,t⟩)
    · exact ⟨y,w,h.trans c,t⟩
    · exact ⟨y,a.trans w,h,t⟩

theorem gap_run (h : i≤q) (b : Bool) :
    run q b (Loom.before i) (Loom.untilRow q i)=gap (Loom.before i) (Loom.untilRow q i) := by
  ext p
  have w := (Loom.gap_len h).le
  rw [Warp.gap,mem_union,rail_set _ _ w,rail_set _ _ w]
  constructor
  · rintro ⟨y,l,u,r⟩
    rw [flat h ⟨l,u⟩,parked,mem_insert_iff,mem_singleton_iff] at r
    rcases r with rfl|rfl
    · exact .inl ⟨rfl,rfl,l,u⟩
    · exact .inr ⟨rfl,rfl,l,u⟩
  · rintro (⟨k,z,l,u⟩|⟨k,z,l,u⟩) <;> refine ⟨p.2.1,l,u,?_⟩ <;>
      rw [flat h ⟨l,u⟩,parked,mem_insert_iff,mem_singleton_iff]
    · exact .inl (Prod.ext k (Prod.ext rfl z))
    · exact .inr (Prod.ext k (Prod.ext rfl z))

theorem tile_run (h : i<q) (b : Bool) :
    run q b (tick i-1) (tick i+1)=tile (tick i) b := by
  ext p
  rw [tile_iff]
  constructor
  · rintro ⟨y,l,u,r⟩
    exact ⟨y,l,u,by rwa [←on_tile h ⟨l,u⟩]⟩
  · rintro ⟨y,l,u,r⟩
    exact ⟨y,l,u,by rwa [on_tile h ⟨l,u⟩]⟩

theorem face_aux (b : Bool) (h : i≤q) :
    run q b (Loom.before i) (tick q)=
    route (tick q) (Loom.before i) (centers i (List.replicate (q-i) b)) := by
  induction h using Nat.decreasingInduction with
  | self =>
    rw [Nat.sub_self,List.replicate_zero,centers,route]
    have e := gap_run (le_refl q) b
    rwa [Loom.untilRow,Loom.high,ite_eq_right (by omega)] at e
  | of_succ i h ih =>
    have e := Nat.lt_of_succ_le h
    have f := (Loom.enter e).1
    have g : tick i+1≤tick q := by linarith [tick_lt e]
    have p := gap_run e.le b
    rw [Loom.untilRow,Loom.high,ite_eq_left e] at p
    rw [Loom.before_next] at ih
    rw [split_run (m:=tick i+1) (by linarith) g,split_run f (by linarith),p,
      tile_run e,ih,show q-i=q-(i+1)+1 by omega,List.replicate_succ,centers,route]

theorem face (q : ℕ) (b : Bool) :
    run q b (-4) (tick q) = route (tick q) (-4) (centers 0 (List.replicate q b)) :=
  face_aux b (Nat.zero_le q)

end
end HardPetal.Torus
