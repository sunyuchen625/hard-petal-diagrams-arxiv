import RoundingVisits
import PrintedPairs

namespace HardPetal.MedJM.Display
open ReturnGrid

structure ExceptionRow where
  size : ℕ
  indices : ℕ × ℕ
  ends : ℕ × ℕ
  run : ℕ × ℕ
  forced : ℕ
  values : ℕ × ℕ

inductive Action | raiseBar | moveRight | shift | floor | top
inductive Plane | x | y | z

structure Frame where
  disk : Edge
  tips : Edge

structure Parameters where
  a : ℤ
  b : ℤ
  u : ℤ
  shift : ℤ
  top : ℤ
  o : ℤ
  X : ℤ
  h : ℤ
  p : ℤ
  Y : ℤ
  g : ℤ

def place (v : ℤ) (p : ℤ × ℤ) : Plane → Pt
  | .x => ⟨v,p.1,p.2⟩
  | .y => ⟨p.1,v,p.2⟩
  | .z => ⟨p.1,p.2,v⟩

def box (a : Plane) (v : ℤ) (b c p q : ℤ × ℤ) : Frame :=
  ⟨⟨place v (b.1,c.1) a,place v (b.2,c.2) a⟩,⟨place v p a,place v q a⟩⟩

end HardPetal.MedJM.Display
