import DrawingMotion
import StrandSteps

namespace HardPetal.Drawing
open AmbientTriangle Vertical Warp Set

def railE (x a b : ℤ) : Edge := ((2*x,a,2),(2*x,b,2))

def endE (x L R : ℤ) : Lines :=
  [((2*x,L,2),(2*x,L,4)), ((2*x,L,4),(2*x,R,4)), ((2*x,R,4),(2*x,R,2))]

def bendE (x a b L R : ℤ) : Lines :=
  [railE x a L] ++ endE x L R ++ [railE x R b]

def course (a b i d z : ℤ) : Lines :=
  [((2*a,8*i-2*d,2),(2*a,8*i-d,z)), ((2*a,8*i-d,z),(2*b,8*i+d,z)),
   ((2*b,8*i+d,z),(2*b,8*i+2*d,2))]

def runE (a b i d : ℤ) := course a b i d 0

@[simp] theorem line_rail (x a b : ℤ) : line (railE x a b)=rail x 1 (a/2) (b/2) := by
  norm_num [line,here,railE,rail]

theorem end_eq (x L R : ℤ) : shape (endE x L R)=Gate.bridge x (L/2) (R/2) := by
  unfold endE
  rw [cons,cons,tail]
  simp only [Gate.bridge,union_assoc,rail,line,here]
  push_cast
  ring_nf

theorem bend_eq (x a b L R : ℤ) :
    shape (bendE x a b L R)=Strand.bend x (a/2) (b/2) (L/2) (R/2) := by
  simp only [bendE,append,tail,end_eq,line_rail,Strand.bend]

theorem run_eq (a b i d : ℤ) :
    shape (runE a b i d)=bar a b (4*(i:ℝ)) d := by
  unfold runE course
  rw [cons,cons,tail]
  simp only [line,here,bar,union_assoc]
  push_cast
  ring_nf

def contains (l : Lines) (e : Edge) := l.contains e || l.contains (e.2,e.1)
def covers (l r : Lines) := l.all (contains r)
def equivalent (l r : Lines) := covers l r && covers r l

theorem covers_sound {l r : Lines} (s : covers l r=true) : shape l ⊆ shape r := by
  intro v h
  obtain ⟨e,w,m⟩ := shape_mem.mp h
  have t := List.all_eq_true.mp s _ w
  simp only [contains,Bool.or_eq_true,List.contains_iff_mem] at t
  rcases t with k|k
  · exact shape_mem.mpr ⟨_,k,m⟩
  exact shape_mem.mpr ⟨_,k,by rw [line,arc,segment_symm];exact m⟩

theorem traced {l r : Lines} (s : equivalent l r=true) : shape l=shape r := by
  simp only [equivalent,Bool.and_eq_true] at s
  exact Subset.antisymm (covers_sound s.1) (covers_sound s.2)

theorem poly (l : Lines) : Poly (shape l) :=
  Poly.finite (s:=(l.toFinset: Set Edge)) l.toFinset.finite_toSet fun _ _ => .line ..

end HardPetal.Drawing
