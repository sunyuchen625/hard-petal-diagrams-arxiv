import RunsShape

namespace HardPetal.MedJM.Runs
open PetalDescent
variable {h a b n H r : ℕ} {U V : Word}

theorem steppairs (s : State h (a+3) (b+2) U V) :
    pairsAtZero (insert h a b U V) =
      (h+5,h+1) :: (pairsAdj ([h]++block (h+7) b++U) ++
      (h+2,h+4) :: pairsAdj ([h+6]++block (h+8) a++V)) := by
  have e : ([h]++block (h+7) b++U).length%2=0 := by
    have := s.distance; simp; omega
  rw [←show pairsAdj (([h]++block (h+7) b++U) ++
    ((h+2)::(h+4)::([h+6]++block (h+8) a++V))) =
      pairsAdj ([h]++block (h+7) b++U) ++
      (h+2,h+4) :: pairsAdj ([h+6]++block (h+8) a++V) from
        pairsAdj_append_even _ _ e]
  simp [insert,pairsAtZero,pairsAdj,List.append_assoc]

private theorem outside {u v : ℕ} (x : u≠h+3) (y : v≠h+3) :
    validOtherPair (h+1) (h+4) u v = true := by
  have f (z : ℕ) (t : z≠h+3) :
      decide ((decide (h+1+2≤z) && decide (z≤h+4-1)) = true) = false := by
    simp;omega
  simp only [validOtherPair,f u x,f v y]
  simp

private theorem valid {p : Word} {u v : ℕ} (e : (u,v) ∈ pairsAdj p) (x : h+3∉p) :
    validOtherPair (h+1) (h+4) u v = true := by
  obtain ⟨a,b⟩ := mem_pairsAdj_mem' _ _ _ e
  exact outside (fun t => x (t ▸ a)) (fun t => x (t ▸ b))

theorem exchange (s : State h (a+3) (b+2) U V) :
    XMoveAtZero (insert h a b U V) (switched h a b U V) := by
  have l : (insert h a b U V).length=h+a+b+7 := by have := s.size; simp [insert]; omega
  refine ⟨by have := s.odd; omega,by omega,h+1,h+4,by omega,by omega,?_,?_,?_,labels s⟩
  · exact ⟨(h+5,h+1),by rw [steppairs s]; simp,by simp [samePair]⟩
  · exact ⟨(h+2,h+4),by rw [steppairs s]; simp,by simp [samePair]⟩
  rintro ⟨u,v⟩ uv
  rw [steppairs s] at uv
  simp only [List.mem_cons,List.mem_append,Prod.mk.injEq] at uv
  rcases uv with ⟨rfl,rfl⟩|k|⟨rfl,rfl⟩|k
  · simp [validOtherPair,samePair]
  · apply valid k;intro e
    simp only [List.mem_append,List.mem_singleton] at e
    rcases e with (t|t)|t
    · omega
    · have := inBlock t;omega
    · have := s.low _ t;omega
  · simp [validOtherPair,samePair]
  · apply valid k;intro e
    simp only [List.mem_append,List.mem_singleton] at e
    rcases e with (t|t)|t
    · omega
    · have := inBlock t;omega
    · have := s.low' _ t;omega

end HardPetal.MedJM.Runs
