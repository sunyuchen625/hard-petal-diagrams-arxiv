import UnknotThreshold
import Mathlib.Algebra.Field.ZMod

/-! A strengthened check for the minimum lengths in §3 and S1.
The two alternating weights are mutual inverses, so that a
complete pair contributes weight one. We work entirely with the
given moves. No polynomial formula or classification is assumed. -/
namespace HardPetal.Tint
noncomputable section
abbrev F := ZMod 421
instance prime : Fact (Nat.Prime 421) := ⟨by decide +kernel⟩
abbrev Vec := ℕ → F
abbrev Dual := Vec →ₗ[F] F

structure Dye where
  u : F
  v : F
  swap : u*v=1
  neq : u≠1

def Dye.turn (d : Dye) : Dye where
  u := d.v
  v := d.u
  swap := (mul_comm ..).trans d.swap
  neq e := d.neq (by simpa [e] using d.swap)

variable {d : Dye} {L : Dual} {p : Word}

@[simp] theorem Dye.next (d : Dye) : d.turn.turn=d := rfl
@[simp] theorem Dye.unit (d : Dye) : d.u*d.turn.u=1 := d.swap
@[simp] theorem Dye.unit' (d : Dye) : d.turn.u*d.u=1 := d.turn.swap
@[simp] theorem Dye.nz (d : Dye) : d.u≠0 := fun h => by simpa [h] using d.swap

def delta (i : ℕ) : Vec := fun j => if j=i then 1 else 0
def test (d : Dye) (x : ℕ) : Vec := fun i => if x < i then d.u else 1
def mask : Dye → Word → Vec
  | _,[] => 1
  | d,x::s => test d x * mask d.turn s

def Uses (L : Dual) (n : ℕ) :=
  ∀ a b : Vec, (∀ i, i<n → a i=b i) → L a=L b

def Clear (d : Dye) (L : Dual) (p : Word) :=
  ∀ a b : Word, p=a++b →
    (a.length%2=0 → L (mask d a)=0) ∧ (b.length%2=0 → L (mask d.turn b)=0)

def Marked (d : Dye) (p : Word) := ∃ L : Dual, Uses L p.length ∧ L≠0 ∧ Clear d L p
def Detect (d : Dye) (p : Word) := Marked d p ∨ Marked d.turn p

@[simp] theorem nil (d : Dye) : mask d []=1 := rfl
@[simp] theorem cons (d : Dye) (x : ℕ) (s : Word) : mask d (x::s)=test d x * mask d.turn s := rfl

theorem evenAppend (d : Dye) (p q : Word) (k : p.length%2=0) :
    mask d (p++q)=mask d p*mask d q := by
  match p with
  | [] => simp
  | [_] => simp at k
  | x::y::p =>
    have i := evenAppend d p q (by simp at k; omega)
    simp only [List.cons_append,cons,Dye.next,i,mul_assoc]

theorem oddAppend (d : Dye) (p q : Word) (k : p.length%2=1) :
    mask d (p++q)=mask d p*mask d.turn q := by
  match p with
  | [] => simp at k
  | x::p => simp [evenAppend d.turn p q (by simp at k; omega),mul_assoc]

@[simp] theorem invMask (d : Dye) (s : Word) : mask d s * mask d.turn s=1 := by
  induction s generalizing d with
  | nil => simp
  | cons x p ih =>
    have e : test d x * test d.turn x=1 := by
      funext i; simp only [Pi.mul_apply,Pi.one_apply,test]; split <;> simp
    rw [cons,cons,mul_mul_mul_comm,e,ih,one_mul]

theorem atZero (d : Dye) (s : Word) : mask d s 0=1 := by
  induction s generalizing d <;> simp_all [test]

theorem across (d : Dye) {p : Word} {n : ℕ} (b : Sign.Below n p) (e : p.length%2=0) :
    mask d p n=1 := by
  match p with
  | [] => rfl
  | [_] => simp at e
  | x::y::p =>
    obtain ⟨a,h⟩ := List.forall_mem_cons.mp b
    obtain ⟨j,r⟩ := List.forall_mem_cons.mp h
    simp only [cons,Pi.mul_apply,test,ite_eq_left a,ite_eq_left j,Dye.next,
      across d r (by simp at e; omega),mul_one,Dye.unit]

theorem Clear.one (h : Clear d L p) : L 1=0 := (h [] p rfl).1 rfl

end
end HardPetal.Tint
