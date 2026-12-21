import RunsExchange

namespace HardPetal.MedJM.Runs
open PetalDescent
variable {h a b n H r : ℕ} {U V : Word}

theorem next (s : State h (a+3) (b+2) U V) :
    State (h+3) b a (V++[h+2,h]) (U++[h+1]) ∧
    a+(V++[h+2,h]).length=(a+3+b+2+h)-(b+2+U.length)-1 := by
  obtain ⟨u,v,f,g,i,j⟩ := s
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro x e
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with t|t|t
    · have := v x t;omega
    all_goals omega
  · intro x e
    simp only [List.mem_append,List.mem_singleton] at e
    rcases e with t|t
    · have := u x t;omega
    omega
  all_goals try simp
  all_goals omega

theorem moves (s : State h (a+3) (b+2) U V) (t : h+a+b+7≤H) :
    Script H (word h (a+3) (b+2) U V)
      (word (h+3) b a (V++[h+2,h]) (U++[h+1])) 4 := by
  have e := s.size
  have i : TPlusStep (word h (a+3) (b+2) U V) (insert h a b U V) :=
    ⟨2,h,true,by rw [length];omega,by rw [length];omega,initial s⟩
  have u : (insert h a b U V).length≤H := by simp [insert];omega
  have v : (switched h a b U V).length≤H := by simp [switched];omega
  have f : (middle h a b U V).length≤H := by simp [middle]; omega
  have c := ((Script.ins (B:=H) (by rw [length];omega) u i).join
    (.ex u (exchange s))).join ((script_delete v (first s)).join (.del f (second s)))
  refine c.join (.cut (by simp;omega) ?_)
  have g := rotPos_append_swap ([h+2,h]++block (h+3) b++U++[h+1])
    (block (h+4) a++V) (Or.inl (by simp))
  refine ⟨([h+2,h]++block (h+3) b++U++[h+1]).length,?_⟩
  simpa [word,List.append_assoc] using g

theorem iterate (s : State h a b U V) (t : a+b+h+2≤H) (d : r*5≤a+b) :
    ∃ q, Script H (word h a b U V) q (4*r) ∧ q.length+2*r=a+b+h := by
  induction r generalizing h a b U V with
  | zero =>
    have e := s.size
    simp only [Nat.mul_zero, Nat.add_zero]
    refine ⟨_,.cut (by rw [length];omega) (cyclicEq_refl _),?_⟩
    rw [length,e]
  | succ r ih =>
    have := s.balanced
    obtain ⟨a,rfl⟩ : ∃ x, a=x+3 := ⟨a-3,by omega⟩
    obtain ⟨b,rfl⟩ : ∃ x, b=x+2 := ⟨b-2,by omega⟩
    obtain ⟨q,x,y⟩ := ih (next s).1 (by omega) (by omega)
    rw [show 4*(r+1)=4+4*r by omega]
    exact ⟨q,(moves s (by omega)).join x,by omega⟩

end HardPetal.MedJM.Runs
