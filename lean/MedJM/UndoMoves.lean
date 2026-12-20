import TrueExcess

namespace HardPetal.MedJM
open Sign (Edge Paired edge regular joins)
open Chords (swapCut)
variable {p q : Word} {m w : ℕ}

theorem undo_exchange (h : IsPetalWord p) (e : XMoveAtZero p q) : XMoveAtZero q p := by
  have l := h.xMoveAtZero e
  obtain ⟨_,n,m,w,g,f,u,v,c,rfl⟩ := e
  cases p with
  | nil => simp at f
  | cons x p =>
    have a : Edge p m (w+1) := edge.mp u
    have b : Edge p (m+1) w := edge.mp v
    have z := (regular g (List.nodup_cons.mp h.nodup).2 a b c).swapped g
    obtain ⟨k,j⟩ := Tint.reversed g a b
    refine ⟨l.1,by rwa [List.length_map],m,w,g,by rwa [List.length_map],edge.mpr k,
      edge.mpr j,?_,?_⟩
    · rintro ⟨i,r⟩ t
      have d := z i r t
      change validOtherPair m w i r=true
      simp only [validOtherPair,Bool.or_eq_true,joins,beq_iff_eq]
      rcases d with d|d|d
      · exact .inl (.inl d)
      · exact .inl (.inr d)
      · right
        apply decide_eq_decide.mpr
        simp only [Bool.and_eq_true,decide_eq_true_eq]
        unfold Sign.Inside Sign.Outside at d
        omega
    · have y : swapMW m w ∘ swapMW m w=id := funext (swapMW_invol m w g)
      rw [List.map_map,y,List.map_id]

theorem undo_drop (h : IsPetalWord p) (t : TMinusAtHead p q) : TPlusStep q p := by
  obtain ⟨a,b,r,rfl,u,rfl⟩ := t
  have n := h.nodup
  simp only [List.nodup_cons,List.mem_cons,not_or] at n
  have x := h.mem_lt (show a∈a::b::r by simp)
  have y := h.mem_lt (show b∈a::b::r by simp)
  simp only [List.length_cons] at x y
  refine ⟨0,min a b,decide (b<a),Nat.zero_le _,by rw [List.length_map]; omega,?_⟩
  have z : ∀ i∈r, (gShift (min a b) ∘ fun v => if v < min a b then v else v-2) i=id i := by
    intro i m
    have ha : i≠a := by rintro rfl; exact n.1.2 m
    have hb : i≠b := by rintro rfl; exact n.2.1 m
    simp only [Function.comp_apply,id_eq,gShift]
    split_ifs <;> omega
  simp only [tPlusAt,List.map_map,List.map_congr_left z,List.map_id,List.take_zero,
    List.nil_append,List.drop_zero,decide_eq_true_eq]
  split <;> simp <;> omega

theorem undo_insert (t : TPlusStep p q) : PetalDescent.DeleteCyclic q p := by
  obtain ⟨j,m,rev,_,_,rfl⟩ := t
  let x := p.take j
  let y := p.drop j
  let d := if rev then [m+1,m] else [m,m+1]
  have e : p=x++y := (List.take_append_drop j p).symm
  have k : tPlusAt p j m rev = x.map (gShift m)++(d++y.map (gShift m)) := by simp [tPlusAt,x,y,d]
  rw [k]
  refine ⟨_,y++x,swapCut _ _,?_,e.symm ▸ swapCut y x⟩
  rw [List.append_assoc,←List.map_append]
  have a : (fun v => if v < m then v else v-2) ∘ gShift m=id := by
    funext i; simp only [Function.comp_apply,gShift,id_eq]; split_ifs <;> omega
  cases rev
  · exact ⟨m,m+1,_,rfl,.inl rfl,by simp [List.map_map,a]⟩
  · exact ⟨m+1,m,_,rfl,.inr rfl,by simp [List.map_map,a]⟩

end HardPetal.MedJM
