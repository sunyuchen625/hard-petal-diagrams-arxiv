import SignBlocks

namespace HardPetal.Sign
noncomputable section

def part (m w : ℕ) (f : Vec) : Vec :=
  fun i => if m+2 ≤ i ∧ i ≤ w then f i else 0

def Ends (L : Dual) (p : Word) := ∀ x y : Word, p=x++y → y.length%2=0 → L (mask y)=0

variable {p : Word} {x y a b m w : ℕ} {L : Dual}

theorem Ends.step (e : Ends L (x::y::p)) : Ends L p :=
  fun a b r => e (x::y::a) b (by rw [r]; rfl)

theorem Ends.total (e : Ends L p) (k : p.length%2=0) : L (mask p)=0 := e [] _ rfl k

theorem atPair (h : Joins x y a b) (p : Word) :
    mask (x::y::p)=test a * test b * mask p := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [mask_cons,←mul_assoc]
  rw [mul_comm (test y)]

theorem matchInside (h : Inside m w x) (k : Inside m w y) (p : Word) :
    part m w (mask (x::y::p))-part m w (mask p)=mask (x::y::p)-mask p := by
  funext i
  simp only [Pi.sub_apply,part]
  split
  · rfl
  · unfold Inside at h k
    simp only [mask_cons,Pi.mul_apply,test]
    split_ifs <;> first | omega | simp

theorem matchOutside (x : ℕ) (h : ¬Inside m w x) (f : Vec) :
    part m w (test x*f)=test x w • part m w f := by
  funext i
  unfold Inside at h
  simp only [part,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  split
  · unfold test; split_ifs <;> first | omega | rfl
  · simp

theorem kill (x w : ℕ) (v : F) : test x w*v=0 ↔ v=0 := by unfold test; split <;> simp

theorem propagate (g : Good m w x y) (u : L (mask (x::y::p))=0) (v : L (mask p)=0) :
    L (part m w (mask (x::y::p)))=0 ↔ L (part m w (mask p))=0 := by
  by_cases h : Inside m w x ∧ Inside m w y
  · have k := congrArg L (matchInside h.1 h.2 p)
    rw [map_sub,map_sub,u,v,sub_zero] at k
    rw [sub_eq_zero.mp k]
  · have k : ¬Inside m w x ∧ ¬Inside m w y := by
      unfold Good Joins Outside Inside at *
      omega
    rw [mask_cons,mask_cons,matchOutside x k.1,matchOutside y k.2,
      map_smul,map_smul,smul_eq_mul,smul_eq_mul,kill,kill]

theorem innerPair (g : m+2≤w) (k : Joins x y (m+1) w) (p : Word) :
    mask p-mask (x::y::p)=part m w (mask p)+part m w (mask p) := by
  rw [atPair k]
  funext i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,test,part]
  split_ifs <;> first | omega | simp

theorem outerPair (g : m+2≤w) (k : Joins x y m (w+1)) (p : Word) :
    mask p-mask (x::y::p) =
      (2:F) • (part m w (mask p)+mask p (m+1) • delta (m+1)+mask p (w+1) • delta (w+1)) := by
  rw [atPair k]
  funext i
  by_cases a : i=m+1
  · subst i
    simp [test,part,delta,show ¬w+1<m+1 by omega,show m≠w by omega,two_mul]
  by_cases b : i=w+1
  · subst i
    simp [test,part,delta,show m<w+1 by omega,show w≠m by omega,two_mul]
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,Pi.mul_apply,smul_eq_mul,test,part,
    delta,ite_eq_right a,ite_eq_right b,mul_zero,add_zero]
  split_ifs <;> first | omega | simp [two_mul]

end
end HardPetal.Sign
