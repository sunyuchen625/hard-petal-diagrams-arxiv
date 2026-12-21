import FrequencyGap

namespace PetalProbability.Frequency
open HardPetal Chords Block Omega Lanes FigureEight
variable {m u i j k a b d r : ℕ} {p q w v : Word} {t : Table}


def touch (u a b : ℕ) (x : Dig) := eqN u x (digit u a) ||| eqN u x (digit u b)
def inSide (u a b : ℕ) (x : Dig) :=
  less (digit u (min a b)) x &&& less x (digit u (max a b))

def equal (u x y : ℕ) := u ^^^ (x ^^^ y)

def constant (u a b : ℕ) (e : Dig × Dig) :=
  equal u (touch u a b e.1) (touch u a b e.2) &&&
  equal u (inSide u a b e.1) (inSide u a b e.2)

def mono (u a b : ℕ) (P : Matrix) := allMask u (constant u a b) (Lanes.paired P)

def measure (w : Word) (a b : ℕ) :=
  ∀ e∈pairsAtZero w, mark a b e.1=mark a b e.2

theorem equal_iff (h : on u i) (x y : ℕ) : on (equal u x y) i ↔ (on x i ↔ on y i) := by
  rw [equal,on_xor,on_xor]
  tauto

theorem constant_ok (h : on u i) (a b : ℕ) (e : Dig × Dig) :
    on (constant u a b e) i ↔ mark a b (readPair i e).1=mark a b (readPair i e).2 := by
  simp only [constant,on_and,equal_iff h,touch,inSide,on_or,on_eqN h,on_less,num_digit h,
    same_mark,readPair]

theorem mono_ok (h : on u i) (a b : ℕ) (P : Matrix) :
    on (mono u a b P) i ↔ measure (row i P) a b := by
  simp only [mono,on_all h,constant_ok h,measure,←row_pairs,List.forall_mem_map]

theorem turn_mark (a b : ℕ) : mark a b=mark b a := by
  funext x
  simp only [mark,side,min_comm a b,max_comm a b,Prod.mk.injEq,decide_eq_decide]
  exact ⟨or_comm,trivial⟩

theorem has_pair (h : IsPetalWord w) (l : a<b) (v : b<w.length) (e : measure w a b) :
    isolated w := by
  rcases force h (l.trans v) v l.ne e with x|x
  · exact ⟨a,b,x,fun t r => congrArg Prod.snd (e t r)⟩
  refine ⟨b,a,x,fun t r => ?_⟩
  have := e t r
  rw [turn_mark] at this
  exact congrArg Prod.snd this

theorem nonloop (h : IsPetalWord w) (e : (a,b)∈pairsAtZero w) : a≠b := by
  rintro rfl
  cases w with
  | nil => contradiction
  | cons x l => exact no_loop (List.nodup_cons.mp h.nodup).2 e

theorem has_mark (h : IsPetalWord w) (e : isolated w) :
    ∃ a b, a<b ∧ b<w.length ∧ measure w a b := by
  obtain ⟨x,y,l,k⟩ := e
  have d := pair_bounds h _ l
  have m : measure w x y := by
    intro v g
    refine Prod.ext ?_ (k v g)
    by_cases t : (x,y)=v
    · subst v; simp [mark]
    obtain ⟨i,j,u,r⟩ := disjoint_word h _ l _ g t
    simp [mark,i.symm,j.symm,u.symm,r.symm]
  rcases (nonloop h l).lt_or_gt with p|p
  · exact ⟨_,_,p,d.2,m⟩
  exact ⟨_,_,p,d.1,by rwa [measure,turn_mark]⟩

end PetalProbability.Frequency
