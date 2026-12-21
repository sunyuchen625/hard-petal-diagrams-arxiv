import WarpWires

namespace HardPetal.Drawing
open AmbientTriangle Vertical Warp Set

/-- Integer linear inequalities in two segment parameters. The last bit
distinguishes strict from weak comparisons, including at endpoints. -/
structure Test where
  x : ℤ
  y : ℤ
  c : ℤ
  strict : Bool

namespace Test
variable {l : List Test} {a b : Test} {u v : ℝ}

def holds (a : Test) (u v : ℝ) :=
  0 ≤ (a.x:ℝ)*u+a.y*v+a.c ∧ (a.strict → 0 < (a.x:ℝ)*u+a.y*v+a.c)

def pair (a b : Test) : Test :=
  ⟨a.x*b.y-b.x*a.y,0,a.x*b.c-b.x*a.c,a.strict || b.strict⟩

def shift (a : Test) : Test := ⟨a.y,0,a.c,a.strict⟩

def drop (l : List Test) :=
  let neg := l.filter (fun t => t.x<0)
  l.flatMap fun t =>
    if t.x=0 then [t.shift]
    else if 0<t.x then neg.map t.pair else []

theorem combine (x : 0<a.x) (y : b.x<0) (p : a.holds u v) (q : b.holds u v) :
    (a.pair b).holds v 0 := by
  have f : 0<(a.x:ℝ) := by exact_mod_cast x
  have g : (b.x:ℝ)<0 := by exact_mod_cast y
  have k := mul_nonneg f.le q.1
  have m := mul_nonpos_of_nonpos_of_nonneg g.le p.1
  simp only [pair,holds,Int.cast_sub,Int.cast_mul,Int.cast_zero,mul_zero,
    add_zero,Bool.or_eq_true]
  refine ⟨by linarith,?_⟩
  rintro (h|h)
  · linarith [mul_neg_of_neg_of_pos g (p.2 h)]
  linarith [mul_pos f (q.2 h)]

theorem preserve (h : ∀ t∈l, t.holds u v) :
    ∀ t∈drop l,t.holds v 0 := by
  intro t e
  obtain ⟨a,p,r⟩ := List.mem_flatMap.mp e
  split at r
  · next k =>
    obtain rfl := List.mem_singleton.mp r
    simpa [shift,holds,k] using h a p
  split at r
  · next k =>
    obtain ⟨b,m,rfl⟩ := List.mem_map.mp r
    obtain ⟨n,g⟩ := List.mem_filter.mp m
    exact combine k (of_decide_eq_true g) (h a p) (h b n)
  contradiction

def impossible (l : List Test) :=
  ((drop (drop l)).any fun t => decide (t.c<0) || (t.strict && decide (t.c=0)))

theorem infeasible (g : impossible l=true) (h : ∀ t∈l,t.holds u v) : False := by
  obtain ⟨t,r,k⟩ := List.any_eq_true.mp g
  have w := preserve (preserve h) t r
  simp only [holds,mul_zero,zero_add] at w
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at k
  rcases k with x|⟨x,e⟩
  · exact (not_lt.mpr w.1) (by exact_mod_cast x)
  have d := w.2 x
  simp [e] at d

end Test

end HardPetal.Drawing
