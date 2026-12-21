import StrandGrid
import PetalMirror

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

open Board

def reflection (D : ℕ) (p : V) : V := (↑(D-1)-p.1,p.2.1,p.2.2)

theorem reflects (D : ℕ) : lineMap (reflection D) := by
  apply linear;intros;simp [blend,reflection];ring

theorem reverse_union {n : ℕ} {F G : ℝ → Set V}
    (f : V → V) (p : ∀ j<n, f '' F j=G ((n-1-j : ℕ):ℝ)) :
    f '' (⋃ j∈Iio n, F j)=⋃ j∈Iio n, G j := by
  rw [image_iUnion₂]
  ext x
  simp only [mem_iUnion,mem_Iio]
  constructor
  · rintro ⟨j,h,r⟩
    rw [p j h] at r
    exact ⟨n-1-j,by omega,r⟩
  rintro ⟨j,h,r⟩
  exact ⟨n-1-j,by omega,by rw [p _ (by omega),show n-1-(n-1-j)=j by omega];exact r⟩

theorem reflect_band (D : ℕ) (a b : ℝ) :
    reflection D '' band D a b=band D a b := by
  apply reverse_union (n:=D) (F:=fun j => rail j 1 a b) (G:=fun j => rail j 1 a b)
  intro j h
  simp only [rail,reflects _ _ _,reflection,Nat.cast_sub (show j≤D-1 by omega)]

theorem reflect_clasp (D : ℕ) (a b : ℝ) :
    reflection D '' clasp D a b=clasp D a b := by
  apply reverse_union (n:=D) (F:=fun j => Gate.bridge j a b) (G:=fun j => Gate.bridge j a b)
  intro j h
  simp only [Gate.bridge,rail,image_union,reflects _ _ _,reflection,Nat.cast_sub (show j≤D-1 by omega)]

theorem reflect_block (D : ℕ) (t : ℝ) (b : Bool) :
    reflection D '' block D t b=block D t (!b) := by
  have swap (s : Bool) : ((D-1:ℕ):ℝ)-endLane D s=endLane D (!s) := by
    cases s <;> simp [endLane]
  rw [block,block,image_union]
  congr 1
  · simp only [bar,image_union,reflects _ _ _,reflection,swap]
  apply reverse_union (n:=D-1) (F:=side t b) (G:=side t (!b))
  intro j h
  simp only [side,reflects _ _ _,reflection,Nat.cast_sub (show j≤D-1-1 by omega),
    Nat.cast_sub (show 1≤D-1 by omega),Nat.cast_one]
  cases b <;> simp <;> congr 2 <;> ring

theorem reflect_path (D : ℕ) (a b : ℝ) (i : ℕ) (w : List Bool) :
    reflection D '' path D b a (centers i w)=path D b a (centers i (w.map (!·))) := by
  induction w generalizing a i with
  | nil => exact reflect_band ..
  | cons t w ih =>
    simp only [List.map_cons,centers,path,image_union,reflect_band,reflect_block,ih]

def positive (D t : ℕ) := closure D (List.replicate t true)

theorem reflect (D t : ℕ) :
    reflection D '' positive D t=closure D (List.replicate t false) := by
  rw [positive,closure,closure,image_union,reflect_clasp,reflect_path,List.map_replicate,
    List.length_replicate,List.length_replicate]
  rfl

end
end HardPetal.Strand
