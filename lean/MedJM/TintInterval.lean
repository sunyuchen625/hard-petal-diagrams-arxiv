import TintInsert

namespace HardPetal.Tint
open Sign (Good Joins Inside Outside)
noncomputable section

def part (m w : ℕ) (f : Vec) : Vec :=
  fun i => if m+2 ≤ i ∧ i ≤ w then f i else 0

def Ends (d : Dye) (L : Dual) (p : Word) := ∀ x y : Word, p=x++y → y.length%2=0 → L (mask d y)=0

variable {p : Word} {x y a b m w : ℕ} {L : Dual} {d : Dye}

theorem Ends.step (e : Ends d L (x::y::p)) : Ends d L p :=
  fun a b r => e (x::y::a) b (by rw [r]; rfl)

theorem Ends.total (e : Ends d L p) (k : p.length%2=0) : L (mask d p)=0 := e [] _ rfl k

theorem atPair (d : Dye) (h : Joins x y a b) (p : Word) :
    ∃ c : Dye, mask d (x::y::p)=test c a * test c.turn b * mask d p := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨d,by simp [mul_assoc]⟩
  · exact ⟨d.turn,by simp only [cons,Dye.next]; ac_rfl⟩

theorem matchInside (d : Dye) (h : Inside m w x) (k : Inside m w y) (p : Word) :
    part m w (mask d (x::y::p))-part m w (mask d p)=mask d (x::y::p)-mask d p := by
  funext i
  simp only [Pi.sub_apply,part]
  split
  · rfl
  · unfold Inside at h k
    simp only [cons,Dye.next,Pi.mul_apply,test]
    split_ifs <;> first | omega | simp [←mul_assoc]

theorem matchOutside (d : Dye) (x : ℕ) (h : ¬Inside m w x) (f : Vec) :
    part m w (test d x*f)=test d x w • part m w f := by
  funext i
  unfold Inside at h
  simp only [part,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  split
  · unfold test; split_ifs <;> first | omega | rfl
  · simp

theorem kill (d : Dye) (x w : ℕ) (v : F) : test d x w*v=0 ↔ v=0 := by unfold test; split <;> simp

theorem propagate (g : Good m w x y) (u : L (mask d (x::y::p))=0) (v : L (mask d p)=0) :
    L (part m w (mask d (x::y::p)))=0 ↔ L (part m w (mask d p))=0 := by
  by_cases h : Inside m w x ∧ Inside m w y
  · have k := congrArg L (matchInside d h.1 h.2 p)
    rw [map_sub,map_sub,u,v,sub_zero] at k
    rw [sub_eq_zero.mp k]
  · have k : ¬Inside m w x ∧ ¬Inside m w y := by
      unfold Good Joins Outside Inside at *
      omega
    rw [cons,cons,Dye.next,matchOutside _ x k.1,matchOutside _ y k.2,
      map_smul,map_smul,smul_eq_mul,smul_eq_mul,kill,kill]

theorem innerPair (d : Dye) (g : m+2≤w) (k : Joins x y (m+1) w) (p : Word) :
    ∃ c : Dye, mask d p-mask d (x::y::p)=(1-c.u) • part m w (mask d p) := by
  obtain ⟨c,u⟩ := atPair d k p
  refine ⟨c,?_⟩
  rw [u]
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,test,part]
  split_ifs <;> first | omega | simp [sub_mul]

theorem outerPair (d : Dye) (g : m+2≤w) (k : Joins x y m (w+1)) (p : Word) :
    ∃ c : Dye, mask d p-mask d (x::y::p) =
      (1-c.u) • (part m w (mask d p)+mask d p (m+1) • delta (m+1)+mask d p (w+1) • delta (w+1)) := by
  obtain ⟨c,u⟩ := atPair d k p
  refine ⟨c,?_⟩
  rw [u]
  funext i
  by_cases a : i=m+1
  · subst i
    simp [test,part,delta,show ¬w+1<m+1 by omega,show m≠w by omega,sub_mul]
  by_cases b : i=w+1
  · subst i
    simp [test,part,delta,show m<w+1 by omega,show w≠m by omega,sub_mul]
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,Pi.mul_apply,smul_eq_mul,test,part,
    delta,ite_eq_right a,ite_eq_right b,mul_zero,add_zero]
  split_ifs <;> first | omega | simp [sub_mul]

end
end HardPetal.Tint
