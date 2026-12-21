import FlowSwap

namespace PetalProbability.Flow
open Finset Chance Local Marks Series Lengths HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

theorem short (h : 20≤m) (x : H m) : Split (x▹1) (x▹4) :=
  ⟨neq h x (by decide) (by decide) (by decide),by rw [step];apply neq h <;> decide,
    by rw [step];apply neq h <;> decide⟩

theorem long (h : 20≤m) (x : H m) : Split x (x▹5) := by
  have k {n : ℕ} (l : n≤40) (v : n≠0) : x≠x▹n := by
    simpa only [at0] using (neq h x l (show 0≤40 by decide) v).symm
  exact ⟨k (by decide) (by decide),by rw [step];exact k (by decide) (by decide),
    by rw [←at1];apply neq h <;> decide⟩

theorem sm_inv (h : 20≤m) (x : H m) : (sm x).symm=sm x := inv (short h _)
theorem lg_inv (h : 20≤m) (x : H m) : (lg x).symm=lg x := inv (long h _)
theorem act_sm (h : 20≤m) (x : H m) (p : P m) :
    (sm x).trans ((sm x).trans p)=p := by
  apply Equiv.ext;intro i
  exact congrArg p ((congrArg (fun q : P m => q (sm x i)) (sm_inv h x).symm).trans
    ((sm x).symm_apply_apply i))
theorem act_lg (h : 20≤m) (x : H m) (p : P m) :
    (lg x).trans ((lg x).trans p)=p := by
  apply Equiv.ext;intro i
  exact congrArg p ((congrArg (fun q : P m => q (lg x i)) (lg_inv h x).symm).trans
    ((lg x).symm_apply_apply i))

def Jump (p q : P m) :=
  ∃ x, (mark x p ∧ q=(sm x).trans p) ∨ (triple x p ∧ q=(lg x).trans p)

theorem normalize (g : Split u v) (k : ExchangeAt p.symm b u 0 (v-u).val)
    (e : clear p) (l : ¬large p) : Jump p ((trans u v).trans p) := by
  obtain ⟨y,o,a,r,t,f,w⟩ := placed k
  rw [at0,g.end_index.1] at w
  have b₁ : trans u v=trans y (y▹(a+2)) := by
    rcases w with ⟨rfl,d⟩|⟨rfl,d⟩
    · rw [d]
    rw [d,comm g]
  rw [b₁]
  rcases Lengths.either (p:=p) ⟨b,y,o,a,r,t,f,e⟩ l with ⟨d,c⟩|⟨d,c⟩
  · refine ⟨y-1,.inl ⟨c,?_⟩⟩
    change a=1 at d
    rw [d,sm,shift_index y 0,at0,shift_index y 3]
  change a=3 at d
  exact ⟨y,.inr ⟨c,by rw [d];rfl⟩⟩

theorem classify {l : Word} (g : Block.circleX (word p) l)
    (e : clear p) (w : ¬large p) : ∃ q, Jump p q ∧ l=word q := by
  obtain ⟨u,v,t,z,rfl⟩ := framed g
  obtain ⟨_,k⟩ := find z t
  exact ⟨_,normalize t k e w,rfl⟩

end
end PetalProbability.Flow
