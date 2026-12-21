import BoardCorner

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

open Sign (Joins Good Inside Outside)
variable {p q : Word} {m w i j a b c d k t n : ℕ}

def mix (m w a b c d : ℕ) :=
  Joins a b m (w+1) ∧ Joins c d (m+1) w ∨
  Joins c d m (w+1) ∧ Joins a b (m+1) w

theorem mix_swaps (h : mix m w a b c d) (l : m+2≤w) (t : mates m w b c) :
    (b+1=c ∨ c+1=b) ∧ (a+1=d ∨ d+1=a) ∧ swapMW m w a=d ∧ swapMW m w b=c ∧
      swapMW m w c=b ∧ swapMW m w d=a := by
  have A := (swapMW_eval_lt m w m l).1 rfl
  have B := (swapMW_eval_lt m w (m+1) l).2.1 rfl
  have C := (swapMW_eval_lt m w w l).2.2.1 rfl
  have D := (swapMW_eval_lt m w (w+1) l).2.2.2.1 rfl
  unfold mates Joins at t
  unfold mix Joins at h
  rcases h with ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|
    ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> omega

theorem cut_map {f : ℕ→ℕ} (e : CyclicEq p q) : CyclicEq (p.map f) (q.map f) := by
  obtain ⟨i,rfl⟩ := e
  refine ⟨i,?_⟩
  unfold rotPos
  rw [List.length_map]
  split <;> simp

theorem contact (hp : IsPetalWord p) (hq : IsPetalWord (p.map (swapMW m w))) (l : m+2≤w)
    (c : touch p m w i j) (d : Spot p j) (h : mix m w p[i]! p[i+1]! p[j]! p[j+1]!) :
    Iso (diagram p) (diagram (p.map (swapMW m w))) := by
  obtain ⟨rfl,t⟩ := c
  obtain ⟨s,e⟩ := split4 (i:=i) (p:=p) d.1
  have hz := cut_valid hp e
  have f := cut_map (f:=swapMW m w) e
  have same : s.map (swapMW m w)=s := by
    have nd := hz.nodup
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    suffices g : ∀ y∈s, swapMW m w y=id y by rw [List.map_congr_left g,List.map_id]
    intro y hy
    have a : y≠p[i]! := fun r => nd.1.2.2.2 (r ▸ hy)
    have b : y≠p[i+1]! := fun r => nd.2.1.2.2 (r ▸ hy)
    have c : y≠p[i+2]! := fun r => nd.2.2.1.2 (r ▸ hy)
    have d : y≠p[i+2+1]! := fun r => nd.2.2.2.1 (r ▸ hy)
    unfold mix Joins at h
    exact (swapMW_eval_lt m w _ l).2.2.2.2 (by grind) (by grind) (by grind) (by grind)
  obtain ⟨v,w,A,B,C,D⟩ := mix_swaps h l t
  simp only [List.map_cons,same,A,B,C,D] at f
  exact (recut hp e).trans ((corner hz (cut_valid hq f) v w).trans (recut hq f).symm)

end
end HardPetal.Board
