import StrandTrim
import WarpClosure

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

/-- The inward face of the rectangular return lies at z=1. A
strand passing outside it reaches z=0. Read y from left to right
and x upwards, so a downward overpass gives the positive letter. -/
def band (D : ℕ) (a b : ℝ) := ⋃ j∈Iio D, rail j 1 a b

def endLane (D : ℕ) (b : Bool) : ℝ := if b then ↑(D-1) else 0

def side (t : ℝ) (b : Bool) (x : ℝ) :=
  arc (x+(if b then 0 else 1),t-1,1) (x+(if b then 1 else 0),t+1,1)

def block (D : ℕ) (t : ℝ) (b : Bool) :=
  bar (endLane D b) (endLane D (!b)) t 1 ∪ ⋃ j∈Iio (D-1), side t b j

def path (D : ℕ) (r : ℝ) : ℝ → Schedule → Set V
  | a, [] => band D a r
  | a, (t,s)::l => band D a (t-1) ∪ block D t s ∪ path D r (t+1) l

variable (D : ℕ)
variable {a b c d : ℝ} {l k : Schedule}

theorem stretch_band (p : a<b) (q : c<d) : Stretch a b c d (band D a b) (band D c d) := by
  let P : Graph := fun x y => ∃ r : ℝ, 0≤r ∧ r≤1 ∧ x=blend r a b ∧ y=blend r c d
  have h (x z : ℝ) : Wires .Y (graph P) (rail x z a b) (rail x z c d) :=
    Wires.Y (fun r i j => ⟨r,i,j,rfl,rfl⟩)
  refine ⟨P,⟨⟨0,le_rfl,zero_le_one,by simp [blend]⟩,⟨1,zero_le_one,le_rfl,
    by simp [blend]⟩,?_,?_⟩,Wires.finite (Set.finite_Iio D) (fun j _ => h j 1),h⟩
  · rintro _ _ ⟨r,i,j,rfl,rfl⟩
    exact ⟨lo p.le i,hi p.le j⟩
  · rintro _ _ _ _ ⟨_,_,_,rfl,rfl⟩ ⟨_,_,_,rfl,rfl⟩
    exact Gate.top_order p q

theorem stretch_block (a b : ℝ) (s : Bool) :
    Stretch (a-1) (a+1) (b-1) (b+1) (block D a s) (block D b s) := by
  let P : Graph := fun x y => a-1≤x ∧ x≤a+1 ∧ y=x-a+b
  have a₁ : Rising P (a-1) (a+1) (b-1) (b+1) := by
    constructor
    · unfold P; grind
    · unfold P; grind
    · exact fun _ _ h => ⟨h.1,h.2.1⟩
    · unfold P; grind
  have ord {u v : ℝ} (l : -1≤u) (k : u≤v) (h : v≤1) (x y z w : ℝ) :
      Wires .Y (graph P) (arc (x,a+u,z) (y,a+v,w)) (arc (x,b+u,z) (y,b+v,w)) := by
    apply Wires.Y
    intro r f g
    have t : a+u≤a+v := by linarith
    exact ⟨by linarith [lo t f],by linarith [hi t g],by unfold blend;ring⟩
  refine ⟨_,a₁,?_,?_⟩
  · unfold block side bar
    simp only [sub_eq_add_neg]
    apply Wires.join
    · repeat' apply Wires.join
      all_goals apply ord <;> norm_num
    apply Wires.finite (Set.finite_Iio (D-1))
    intro j _
    apply ord <;> norm_num
  · intro x z
    simp only [rail,sub_eq_add_neg]
    apply ord <;> norm_num

theorem stretch_path (h : Spaced b a l) (g : Spaced d c k)
    (w : l.map Prod.snd=k.map Prod.snd) :
    Stretch a b c d (path D b a l) (path D d c k) := by
  induction l generalizing a c k with
  | nil =>
    cases k
    · exact stretch_band D h g
    · simp at w
  | cons v l ih =>
    obtain ⟨t,s⟩ := v
    cases k with
    | nil => simp at w
    | cons u k =>
      obtain ⟨p,r⟩ := u
      simp only [List.map_cons,List.cons.injEq] at w
      obtain ⟨rfl,e⟩ := w
      rw [Spaced] at h g
      rw [path,path]
      exact ((stretch_band D h.1 g.1).join (stretch_block D t p s)).join (ih h.2 g.2 e)

theorem lead (a' : ℝ) (h : Spaced b a l) (f : a'≤a) :
    Spaced b a' l ∧ band D a' a ∪ path D b a l=path D b a' l := by
  have aux (t : ℝ) (u : a<t) : band D a' a ∪ band D a t=band D a' t := by
    unfold band
    simp_rw [divide _ _ f u.le]
    ext x
    simp only [mem_union,mem_iUnion]
    grind
  cases l with
  | nil =>
    rw [Spaced] at h
    exact ⟨f.trans_lt h,aux _ h⟩
  | cons v l =>
    obtain ⟨t,s⟩ := v
    rw [Spaced] at h
    rw [Spaced,path,path,←union_assoc,←union_assoc,aux _ h.1]
    exact ⟨⟨f.trans_lt h.1,h.2⟩,rfl⟩

end
end HardPetal.Strand
