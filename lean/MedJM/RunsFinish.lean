import RunsIterate
import SpaceCosts

namespace HardPetal.MedJM.Runs
open PetalDescent
variable {h a b n H r : ℕ} {U V : Word}

theorem from_w (j : ℕ) :
    ∃ q, Script (4*j+9) (W j) q (4*((4*j+2)/5)) ∧
      q.length+2*((4*j+2)/5)=4*j+5 := by
  have s : State 3 (2*j+1) (2*j+1) [2,0] [1] := by
    constructor
    all_goals try simp
    omega
  have r := rotPos_append_swap ([0]++oddPart j++[1]) (evenPart j++[2]) (Or.inl (by simp))
  have c : CyclicEq (W j) (word 3 (2*j+1) (2*j+1) [2,0] [1]) := by
    refine ⟨([0]++oddPart j++[1]).length,?_⟩
    simpa [W,word,oddPart,evenPart,List.append_assoc] using r
  obtain ⟨q,t,l⟩ := iterate (r:=(4*j+2)/5) (H:=4*j+9) s (by omega) (by omega)
  rw [←Nat.zero_add (4*((4*j+2)/5))]
  exact ⟨q,(Script.cut (by simp [W]; omega) c).join t,by omega⟩

theorem start (k : ℕ) (h : 1≤k) :
    Script (4*k+5) (linearWord (2*k+1)) (W (k-1)) 4 := by
  obtain ⟨u,v,w,x,y,i,c,e,d,g,rfl,lu,lv,lw,lx,ly⟩ := fourMoves k h
  have h₀ : (linearWord (2*k+1)).length ≤ 4*k+5 := by rw [linearWord_length]; omega
  exact ((((Script.ins h₀ lu.le i).join (.cut lu.le c)).join (.ex lv.le e)).join
    (script_delete lw.le d)).join (script_delete (by omega) g)

/-- S1, continuation of the four-move descent. The last assertion
identifies the global minimum only for the three values in the text. -/
theorem continuation (k : ℕ) (h : 1≤k) :
    ∃ q, Script (4*k+5) (linearWord (2*k+1)) (W (k-1)) 4 ∧
      Script (4*k+5) (W (k-1)) q (4*((4*k-2)/5)) ∧
      q.length = 4*k+1-2*((4*k-2)/5) ∧ q.length=2*k+3+2*((k+1)/5) ∧
      (k≤3 → Space.Least q) := by
  obtain ⟨q,t,l⟩ := from_w (k-1)
  rw [show 4*(k-1)+9=4*k+5 by omega,show 4*(k-1)+2=4*k-2 by omega] at t
  have s := start k h
  refine ⟨q,s,t,by omega,by omega,fun u => ?_⟩
  have g := (s.join t).plain.bounded
  have v := linearWord_isPetalWord (2*k+1)
  have z := Space.path v g
  have a : Space.Lower (linearWord (2*k+1)) (2*k+3) := by
    obtain ⟨a,_,b,_,c⟩ := Space.doubling
    rcases show k=1 ∨ k=2 ∨ k=3 by omega with rfl|rfl|rfl
    · exact a.2.1
    · exact b.2.1
    · exact c.2.1
  have f : q.length=2*k+3 := by omega
  exact ⟨g.preserves_isPetalWord v,by rw [f]; exact a.pass z.symm⟩

end HardPetal.MedJM.Runs
