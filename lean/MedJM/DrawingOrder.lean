import DrawingInequality
import BoardPieces

namespace HardPetal.Drawing
open AmbientTriangle Vertical Warp Set

/-- Coordinates are doubled to include the half-unit offsets in the
slanted crossings. x and y are fixed. z moves to w. -/
structure Point where
  x : ℤ
  y : ℤ
  z : ℤ
  w : ℤ

structure Wire where
  a : Point
  b : Point

noncomputable def Point.mark (p : Point) : Mark :=
  ⟨p.x/2,p.y/2,p.z/2,p.w/2⟩

noncomputable def Wire.strip (s : Wire) : Strip := ⟨s.a.mark,s.b.mark⟩

variable {a b : Wire} {u v : ℝ}

def diff (a b : Wire) (f : Point → ℤ) (rev strict : Bool) : Test :=
  let q : ℤ := if rev then -1 else 1
  ⟨q*(f a.b-f a.a), q*(f b.a-f b.b), q*(f a.a-f b.a), strict⟩

noncomputable def val (a : Wire) (u : ℝ) (f : Point → ℤ) : ℝ :=
  blend u (f a.a/2) (f a.b/2)

theorem pos (f : Point → ℤ) (r s : Bool)
    (l : 0 ≤ if r then val b v f-val a u f else val a u f-val b v f)
    (h : s → 0 < if r then val b v f-val a u f else val a u f-val b v f) :
    (diff a b f r s).holds u v := by
  cases r <;> simp [diff,Test.holds,val,blend] at * <;>
    (constructor; · linarith
     intro m;linarith [h m])

def system (a b : Wire) (strict : Bool) : List Test :=
  [⟨1,0,0,false⟩,⟨-1,0,1,false⟩,⟨0,1,0,false⟩,⟨0,-1,1,false⟩,
   diff a b Point.x false false,diff a b Point.x true false,
   diff a b Point.y false false,diff a b Point.y true false,
   diff a b Point.z true strict,diff a b Point.w false (!strict)]

theorem witness (l : 0≤u) (r : u≤1) (m : 0≤v) (n : v≤1)
    (x : val a u Point.x=val b v Point.x) (y : val a u Point.y=val b v Point.y)
    (s : Bool) (z : val a u Point.z≤val b v Point.z)
    (w : val b v Point.w≤val a u Point.w)
    (p : s → val a u Point.z<val b v Point.z)
    (q : (!s) → val b v Point.w<val a u Point.w) :
    ∀ t∈system a b s,t.holds u v := by
  simp only [system,List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · simp [Test.holds,l]
  · simp [Test.holds];linarith
  · simp [Test.holds,m]
  · simp [Test.holds];linarith
  · apply pos <;> simp [x]
  · apply pos <;> simp [x]
  · apply pos <;> simp [y]
  · apply pos <;> simp [y]
  · exact pos _ _ _ (sub_nonneg.mpr z) (fun h => sub_pos.mpr (p h))
  · exact pos _ _ _ (sub_nonneg.mpr w) (fun h => sub_pos.mpr (q h))

def away (a b : Wire) (f : Point → ℤ) : Bool :=
  decide (max (f a.a) (f a.b) < min (f b.a) (f b.b))

theorem same (l : 0≤u) (r : u≤1) (m : 0≤v) (n : v≤1)
    {f : Point → ℤ} (x : val a u f=val b v f) : away a b f=false := by
  simp only [away,decide_eq_false_iff_not]
  intro p
  have h : ((max (f a.a) (f a.b) : ℤ):ℝ)/2<((min (f b.a) (f b.b) : ℤ):ℝ)/2 := by
    exact div_lt_div_of_pos_right (by exact_mod_cast p) (by norm_num)
  have q := Board.between l r ((f a.a:ℝ)/2) ((f a.b:ℝ)/2)
  have k := Board.between m n ((f b.a:ℝ)/2) ((f b.b:ℝ)/2)
  unfold Board.span at q k
  unfold val at x
  rw [Int.cast_max, Int.cast_min] at h
  have i : max ((f a.a:ℝ)/2) (↑(f a.b)/2) ≤ max (↑(f a.a):ℝ) (↑(f a.b))/2 := by
    apply max_le <;> gcongr
    · exact le_max_left ..
    · exact le_max_right ..
  have j : min (↑(f b.a):ℝ) (↑(f b.b))/2 ≤ min ((f b.a:ℝ)/2) (↑(f b.b)/2) := by
    apply le_min <;> gcongr
    · exact min_le_left ..
    · exact min_le_right ..
  exact ne_of_lt ((q.2.trans i).trans_lt (h.trans_le (j.trans k.1))) x

def safe (a b : Wire) : Bool :=
  away a b Point.x || away b a Point.x || away a b Point.y || away b a Point.y ||
    (Test.impossible (system a b false) && Test.impossible (system a b true))

theorem compatible (d : safe a b=true) : Compatible a.strip b.strip := by
  rintro _ _ ⟨u,l,r,rfl⟩ ⟨v,m,n,rfl⟩ x y
  change val a u Point.x=val b v Point.x at x
  change val a u Point.y=val b v Point.y at y
  simp only [safe,same l r m n x,same m n l r x.symm,same l r m n y,same m n l r y.symm,
    Bool.false_or,Bool.and_eq_true] at d
  constructor
  · intro z
    by_contra! w
    exact Test.infeasible d.1 (witness l r m n x y false z w.le (by simp) (fun _ => w))
  intro z
  by_contra! w
  exact Test.infeasible d.2 (witness l r m n x y true z.le w (fun _ => z) (by simp))

end HardPetal.Drawing
