import CapAngles
import TrailTargetPair

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

open MedJM Space Trail
variable {K S : Set V} {p q w : Word} {N : ℕ}

theorem actual_peak (a : Draws p K) (r : ReducibleToMinimum p) :
    IsLeast {i : ℕ | ∃ q T, Draws q T ∧ Spherical K T ∧
      q.length=petalNumber K a.presented ∧ ∃ t : Path p q, t.peak=i}
      (p.length+excess p r) := by
  rw [(peak_length r).2]
  obtain ⟨⟨q,g,t,h⟩,u⟩ := Trail.minimum r
  have m := (invariant a (model g.1) t).2
  refine ⟨⟨_,_,model g.1,m,(minimal_length _ g.1 m).mp g,t,h⟩,?_⟩
  rintro i ⟨q,T,b,s,y,x,d⟩
  have k := s.trans b.spherical a.presented.1 b.presented.1 (compact q)
  exact u ⟨q,(minimal_length _ b.1 k).mpr y,x,d⟩

/-- The input is the prescribed drawn diagram. Its minimality is
tested over the lengths of all drawings of the same knot. For
any drawing of the constructed word the peak bound is attained. -/
theorem prescribed (a : Draws p K) (s : IsLeast (lengths K) p.length)
    (l : p.length+8≤N) (o : N%2=1) :
    ∃ w, TwoAt p w N ∧
      (∀ T, Draws w T → Spherical K T) ∧
      ∃ r : ReducibleToMinimum w, excess w r=2 ∧ leastPeak w r=N+2 := by
  have v := (minimal_length a.presented a.1 a.spherical).mpr
    (s.unique (actual_minimum a.presented))
  have f : Block.Safe p := (minimal_iff.mp v.local).minimum.safe
  obtain ⟨w,b⟩ := first_two a.1 f l o
  obtain ⟨r,j,e⟩ := b.value v
  exact ⟨w,b,fun _ d => (a.same d).mpr (Spherical.symm b.knot),r,e,j⟩

theorem arbitrary (a : Draws p K) (l : 5*p.length+4≤N) (o : N%2=1) :
    ∃ w, FourAt p w N ∧
      (∀ T, Draws w T → Spherical K T) ∧
      (IsLeast (lengths K) p.length → ∃ r : ReducibleToMinimum w,
        excess w r=4 ∧ leastPeak w r=N+4) := by
  obtain ⟨w,b⟩ := first_four a.1 l o
  refine ⟨w,b,fun _ d => (a.same d).mpr (Spherical.symm b.knot),fun s => ?_⟩
  have v := (minimal_length a.presented a.1 a.spherical).mpr
    (s.unique (actual_minimum a.presented))
  obtain ⟨r,j,e⟩ := b.value v
  exact ⟨r,e,j⟩

end
end HardPetal.Petal.Fill
