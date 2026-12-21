import DrawingBlocks

namespace HardPetal.Drawing
open AmbientTriangle Vertical Warp Set

def part (x z a : ℤ) (n : ℕ) : Edge := ((x,a,z),(x,a+n,z))

def pieces (x z a : ℤ) : ℕ → Lines
  | 0 => []
  | n+1 => part x z a 1 :: pieces x z (a+1) n

theorem unchanged (x z a : ℤ) (n : ℕ) :
    shape (pieces x z a (n+1))=line (part x z a (n+1)) := by
  have step (a : ℤ) (n : ℕ) : line (part x z a n)=
      rail (x/2) (z/2) (a/2) ((a+n:ℤ)/2) := rfl
  induction n generalizing a with
  | zero => exact tail _
  | succ n ih =>
    rw [pieces,cons,ih,step,step,step]
    push_cast
    have e : (a:ℝ)+1+(n+1)=a+(n+1+1) := by ring
    rw [e]
    exact (divide _ _ (by linarith) (by linarith [show 0≤(n:ℝ) by positivity])).symm

def subdivide (e : Edge) : Lines :=
  match e with
  | ((x,a,z),(y,b,w)) =>
    if x=y ∧ z=w then
      if a<b then pieces x z a (b-a).toNat
      else if b<a then pieces x z b (a-b).toNat else [e]
    else [e]

theorem subdivision (e : Edge) : shape (subdivide e)=line e := by
  have h (x a b z : ℤ) (k : a<b) :
      shape (pieces x z a (b-a).toNat)=line ((x,a,z),(x,b,z)) := by
    obtain ⟨n,u⟩ : ∃ n, (b-a).toNat=n+1 := ⟨(b-a).toNat-1,by omega⟩
    rw [u,unchanged,part,show a+↑(n+1)=b by omega]
  rcases e with ⟨⟨x,a,z⟩,⟨y,b,w⟩⟩
  simp only [subdivide]
  split
  · next t =>
    obtain ⟨rfl,rfl⟩ := t
    split
    · next t => exact h x a b z t
    split
    · next t => rw [h x b a z t];exact segment_symm ..
    exact tail _
  exact tail _

def sameDrawing (l r : Lines) := equivalent (l.flatMap subdivide) (r.flatMap subdivide)

theorem as_drawn {l r : Lines} (e : sameDrawing l r=true) : shape l=shape r := by
  have h (l : Lines) : shape (l.flatMap subdivide)=shape l := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons,append,subdivision,ih,cons]
  exact (h _).symm.trans ((traced e).trans (h _))

end HardPetal.Drawing
