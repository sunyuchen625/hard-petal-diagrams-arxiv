import ShieldCode

/-! Kernel evaluation of the original fixed-cut paths for §4, including every
endpoint inequality and the closing edge of every block. -/
namespace HardPetal.Shield

def W9 : Word := [4,8,3,7,0,2,5,1,6]
def W11 : Word := [3,9,4,8,10,7,0,2,5,1,6]
def W13 : Word := [6,9,2,11,5,7,3,10,12,1,8,0,4]
def W15 : Word := [5,8,4,9,6,12,14,2,13,3,1,11,0,7,10]

def path9 : List Op :=
  [.I 6 4 false, .I 10 5 false, .X 8 6 9, .X 3 1 4,
   .D 0, .D 3, .D 6, .D 0, .D 0, .D 1]
def path11 : List Op :=
  [.I 8 4 false, .I 12 5 false, .X 3 1 4, .D 0, .X 6 3 8,
   .D 4, .D 5, .D 2, .X 3 0 5, .D 4, .D 1, .D 1]
def path13 : List Op :=
  [.I 3 5 false, .I 9 6 false, .X 10 5 7, .X 12 7 14, .D 15, .X 4 1 6,
   .D 7, .D 5, .D 2, .D 5, .D 4, .D 3, .D 0]
def path15 : List Op :=
  [.I 6 14 false, .I 13 16 true, .X 5 15 17, .X 0 1 17, .D 2, .X 13 11 14,
   .D 10, .D 13, .D 11, .D 9, .D 0, .D 2, .D 1, .D 0]

theorem nine : certified W9 path9 := by decide +kernel
theorem eleven : certified W11 path11 := by decide +kernel
theorem thirteen : certified W13 path13 := by decide +kernel
theorem fifteen : certified W15 path15 := by decide +kernel

theorem choose {r : Nat} (hr : r<8) (even : r%2=0) :
    ∃ p ops, certified p ops ∧ p.length=9+r := by
  have : r=0 ∨ r=2 ∨ r=4 ∨ r=6 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact ⟨_,_,nine,rfl⟩
  · exact ⟨_,_,eleven,rfl⟩
  · exact ⟨_,_,thirteen,rfl⟩
  · exact ⟨_,_,fifteen,rfl⟩

end HardPetal.Shield
#print axioms HardPetal.Shield.choose
