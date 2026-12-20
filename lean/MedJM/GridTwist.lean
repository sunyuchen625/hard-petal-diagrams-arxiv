import GridBraid

/-! The half-twist computation uses precisely the two Artin relations.
No braid equivalence or half-twist formula is assumed. -/
namespace HardPetal.Grid
variable {G : Type*} [Group G] {s n i j : Nat} {g : Nat → G}

structure Artin (s : Nat) (g : Nat → G) : Prop where
  far : ∀ i j, 1≤i → i+1<j → j<s → Commute (g i) (g j)
  near : ∀ i, 1≤i → i+1<s →
    g i * g (i+1) * g i = g (i+1) * g i * g (i+1)

def ascend (g : Nat → G) : Nat → G
  | 0 => 1
  | n+1 => ascend g n * g (n+1)

def descend (g : Nat → G) : Nat → G
  | 0 => 1
  | n+1 => g (n+1) * descend g n

def twist (g : Nat → G) : Nat → G
  | 0 => 1
  | n+1 => ascend g (n+1) * twist g n

namespace Artin
variable (a : Artin s g)

theorem away (a : Artin s g) (gap : n+1<j) (js : j<s) :
    Commute (ascend g n) (g j) ∧ Commute (descend g n) (g j) ∧ Commute (twist g n) (g j) := by
  induction n with
  | zero => exact ⟨Commute.one_left _,Commute.one_left _,Commute.one_left _⟩
  | succ n ih =>
    obtain ⟨l,r,h⟩ := ih (by omega)
    have e := a.far (n+1) j (by omega) gap js
    exact ⟨l.mul_left e,e.mul_left r,(l.mul_left e).mul_left h⟩

theorem slide (a : Artin s g) (p : 1≤i) (k : i<n) (small : n<s) :
    ascend g n * g i = g (i+1) * ascend g n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [ascend]
    by_cases e : i=n
    · subst i
      cases n with
      | zero => omega
      | succ n =>
        have c := (a.away (n:=n) (j:=n+1+1) (by omega) small).1
        rw [ascend,mul_assoc (ascend _ _) _ _,mul_assoc (ascend _ _) _ _,
          a.near _ p small,mul_assoc (g (n+1+1)) (g (n+1)) _,←mul_assoc (ascend _ _) (g (n+1+1)) _,
          c.eq,mul_assoc (g (n+1+1)) (ascend _ _) _]
    · have t := a.far i (n+1) p (by omega) small
      rw [mul_assoc,←t.eq,←mul_assoc,ih (by omega) (by omega),mul_assoc]

theorem last (a : Artin s g) (p : 1≤n) (small : n+1<s) :
    descend g (n+1) * g (n+1) = g n * descend g (n+1) := by
  cases n with
  | zero => omega
  | succ n =>
    have c := (a.away (n:=n) (j:=n+1+1) (by omega) small).2.1
    rw [descend,descend,←mul_assoc,mul_assoc _ (descend _ _) _,c.eq,←mul_assoc,
      ←a.near _ p small]
    simp only [mul_assoc]

theorem alt (a : Artin s g) (small : n+1<s) :
    twist g (n+1)=twist g n * descend g (n+1) := by
  induction n with
  | zero => simp [twist,ascend,descend]
  | succ n ih =>
    have e := (a.away (n:=n) (j:=n+1+1) (by omega) small).2.2
    rw [twist,ascend,descend]
    conv_lhs => rw [ih (by omega)]
    rw [twist,mul_assoc,mul_assoc,←mul_assoc (g (n+1+1)) (twist g n) _,←e.eq,
      mul_assoc (twist g n)]

theorem conjugate (a : Artin s g) (p : 1≤i) (k : i≤n) (small : n<s) :
    twist g n * g i = g (n+1-i) * twist g n := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases e : i=n+1
    · subst i
      by_cases z : n=0
      · subst n; simp [twist,ascend]
      rw [a.alt small,mul_assoc,a.last (by omega) small,←mul_assoc,
        ih (i:=n) (by omega) le_rfl (by omega),mul_assoc,show n+1-n=n+1+1-(n+1) by omega]
    · rw [twist,mul_assoc,ih p (by omega) (by omega),←mul_assoc,a.slide (by omega) (by omega) small,
        mul_assoc,show n+1-i+1=n+1+1-i by omega]

end Artin
end HardPetal.Grid
