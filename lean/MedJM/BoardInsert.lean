import BoardPaddingProof
import UndoMoves

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

variable {p q : Word} {a b : ℕ}

theorem end_insert (h : IsPetalWord p) (v : IsPetalWord (atEnd p a b))
    (e : a+1=b ∨ b+1=a) : Iso (diagram p) (diagram (atEnd p a b)) := by
  have n := h.2.1
  obtain ⟨k,l⟩ : ∃ k, p.length=k+1 := ⟨p.length-1,by omega⟩
  have d := adds h v e l
  have f : Iso (lattice (atEnd p a b))
      (board (k+3) (lastCols p.length) (heights (atEnd p a b))) := by
    have t := phases (show 2≤(atEnd p a b).length by rw [end_length];omega)
      (row_col v.1) (row_height v) (2*jump (atEnd p a b).length)
    rw [←phase_spin] at t
    rw [lattice,show k+3=p.length+2 by omega,lastCols]
    rw [end_length] at t ⊢
    exact t
  rw [normal (show 2≤(atEnd p a b).length by rw [end_length];omega)]
  refine Iso.symm (f.trans ?_)
  by_cases s : k=0
  · subst k
    rw [diagram,ite_eq_left l]
    exact d.single (by rw [l];norm_num [lastCols,spin,cols,phase,jump])
      (by rw [l];norm_num [lastCols,spin,cols,phase,jump])
  have b := pad h (min a b)
  unfold lattice at b
  rw [l] at b
  have a := d.replace (by omega)
  rw [l] at a
  rw [normal (by omega),lattice,l]
  exact a.trans b.symm

theorem cut_valid (h : IsPetalWord p) (e : CyclicEq p q) : IsPetalWord q := by
  obtain ⟨i,rfl⟩ := e
  exact h.rotPos _

theorem deletion (h : IsPetalWord p) (d : TMinusAtHead p q) :
    Iso (diagram p) (diagram q) := by
  have hq := (StepM.tMinus d).preserves_isPetalWord h
  obtain ⟨a,b,s,rfl,e,k⟩ := d
  have n := h.nodup
  simp only [List.nodup_cons,List.mem_cons,not_or] at n
  have z : ∀ i∈s, (gShift (min a b) ∘ fun v => if v<min a b then v else v-2) i=id i := by
    intro i m
    have ha : i≠a := by rintro rfl;exact n.1.2 m
    have hb : i≠b := by rintro rfl;exact n.2.1 m
    simp only [Function.comp_apply,id_eq,gShift]
    split_ifs <;> omega
  have c : CyclicEq (a::b::s) (atEnd q a b) := by
    rw [k,atEnd,List.map_map,List.map_congr_left z,List.map_id]
    exact Chords.swapCut [a,b] s
  exact (recut h c).trans (end_insert hq (cut_valid h c) e).symm

theorem insertion (h : IsPetalWord p) (d : TPlusStep p q) :
    Iso (diagram p) (diagram q) := by
  have hq := (StepM.tPlus d).preserves_isPetalWord h
  obtain ⟨u,v,c,g,k⟩ := MedJM.undo_insert d
  have hu := cut_valid hq c
  exact ((recut hq c).trans ((deletion hu g).trans (recut
    ((StepM.tMinus g).preserves_isPetalWord hu) k))).symm

end
end HardPetal.Board
