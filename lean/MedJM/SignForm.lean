import Obstructions
import RigidCounts

/-! A word invariant for checking the small-size direction of
Theorem 1.3 directly. Gap h is the gap *before* height h.
Use one coefficient ring for the three small prime divisors.
We never divide by an arbitrary nonzero element of this ring. -/
namespace HardPetal.Sign
noncomputable section

abbrev F := ZMod 105
abbrev Vec := ℕ → F
abbrev Dual := Vec →ₗ[F] F

def delta (i : ℕ) : Vec := fun j => if j=i then 1 else 0
def test (x : ℕ) : Vec := fun i => if x < i then -1 else 1
def mask : Word → Vec
  | [] => 1
  | x::s => test x * mask s

def Uses (L : Dual) (n : ℕ) :=
  ∀ a b : Vec, (∀ i, i<n → a i=b i) → L a=L b

def Clear (L : Dual) (p : Word) :=
  ∀ a b : Word, p=a++b →
    (a.length%2=0 → L (mask a)=0) ∧ (b.length%2=0 → L (mask b)=0)

def Marked (p : Word) := ∃ L : Dual, Uses L p.length ∧ L≠0 ∧ Clear L p

theorem two : (53:F)*2=1 := by decide +kernel

theorem doubled {x : F} (h : x+x=0) : x=0 := by
  calc
    x=53*(x+x) := by rw [←two_mul,←mul_assoc,two,one_mul]
    _=0 := by rw [h,mul_zero]

@[simp] theorem mask_nil : mask []=1 := rfl
@[simp] theorem mask_cons (x : ℕ) (p : Word) : mask (x::p)=test x*mask p := rfl
@[simp] theorem mask_append (a b : Word) : mask (a++b)=mask a*mask b := by
  induction a with
  | nil => simp
  | cons x p ih => simp [ih,mul_assoc]

theorem square (s : Word) : mask s * mask s = 1 := by
  induction s with
  | nil => simp
  | cons x s ih =>
    have t : test x * test x = 1 := by
      funext i
      simp only [Pi.mul_apply,Pi.one_apply,test]
      split <;> simp
    rw [mask_cons,mul_mul_mul_comm,t,ih,mul_one]

@[simp] theorem mask_reverse (s : Word) : mask s.reverse=mask s := by
  induction s <;> simp_all [mul_comm]

theorem atZero (s : Word) : mask s 0=1 := by
  induction s <;> simp_all [test]

theorem negates (p : Word) (i : ℕ) (h : ∀ x∈p, x < i) :
    mask p i=(-1:F)^p.length := by
  induction p with
  | nil => simp
  | cons x p ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    simp [test,a,ih b,pow_succ']

theorem high {p : Word} {n : ℕ} (b : ∀ x∈p, x<n) (e : p.length%2=0) :
    mask p n=1 := by
  rw [negates _ _ b,show p.length = 2*(p.length/2) by omega,pow_mul]
  simp

variable {p : Word} {L : Dual}

theorem Clear.one (h : Clear L p) : L 1=0 := (h [] p rfl).1 rfl

theorem Clear.rev (h : Clear L p) : Clear L p.reverse := by
  rintro a b e
  have k := h b.reverse a.reverse (by rw [← List.reverse_append,←e,List.reverse_reverse])
  simpa using k.symm

theorem trivial : ¬Marked [0] := by
  rintro ⟨L,s,d,b⟩
  apply d
  ext x
  change L x=0
  calc
    L x=L (x 0 • (1:Vec)) := s _ _ (by
      intro i hi
      have : i=0 := by simpa using hi
      subst i; simp)
    _=0 := by rw [map_smul,b.one,smul_zero]

end
end HardPetal.Sign
#print axioms HardPetal.Sign.trivial
