import BoardCircle
import TwoCosts

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

open MedJM
variable {p q w : Word} {N H e : ℕ}

/-- The minimum is taken over *all* petal grids ambient PL isotopic
to this one, with no reachability condition. -/
def Least (p : Word) : Prop :=
  IsPetalWord p ∧ ∀ q, IsPetalWord q → Iso (diagram p) (diagram q) → p.length ≤ q.length

theorem Least.minimum (u : Least p) : Minimum p :=
  ⟨u.1,fun q h s => u.2 q h (sound s)⟩

theorem least_one : Least [0] :=
  ⟨(isPetalWordB_true_iff _).mp (by decide),fun _ h _ => h.2.1⟩

theorem exists_least (A : Set V) (h : ∃ p, IsPetalWord p ∧ Iso A (diagram p)) :
    ∃ p, Least p ∧ Iso A (diagram p) := by
  classical
  obtain ⟨q,g,t⟩ := h
  have a : ∃ n, ∃ p : Word, IsPetalWord p ∧ Iso A (diagram p) ∧ p.length=n :=
    ⟨_,q,g,t,rfl⟩
  obtain ⟨p,v,s,l⟩ := Nat.find_spec a
  refine ⟨p,⟨v,?_⟩,s⟩
  intro r k b
  rw [l]
  exact Nat.find_min' a ⟨r,k,s.trans b,rfl⟩

/-- The minimum size is global. The least peak uses the full move system,
including paths to any minimum, not just to the selected endpoint. -/
def Excess (w : Word) (n e : ℕ) :=
  IsPetalWord w ∧ (∀ q, IsPetalWord q → Iso (diagram w) (diagram q) → n ≤ q.length) ∧
  (∃ q, Least q ∧ Iso (diagram w) (diagram q) ∧ q.length=n) ∧
  ∀ B, (∃ q, Least q ∧ ReachableBounded B w q) ↔ w.length+e ≤ B

theorem to_excess (h : Exact w N e) (a : Least p) (l : p.length=N)
    (t : Iso (diagram w) (diagram p)) : Excess w N e := by
  refine ⟨h.1,fun q u s => l ▸ a.2 _ u (t.symm.trans s),⟨p,a,t,l⟩,fun B => ?_⟩
  constructor
  · rintro ⟨q,b,r⟩
    exact (h.peak B).mp ⟨q,b.minimum,r⟩
  · intro b
    obtain ⟨q,k,r⟩ := (h.2.2 B).mpr b
    refine ⟨q,⟨r.preserves_isPetalWord h.1,?_⟩,r⟩
    intro z u f
    rw [k,←l]
    exact a.2 _ u (t.symm.trans ((path h.1 r).trans f))

structure Witness (w p : Word) (N e : ℕ) : Prop where
  bound : Threshold w p N (N+e)
  embedded : Knot (diagram w)
  ambient : Iso (diagram w) (diagram p)
  spherical : ∃ L : ℝ, 0<L ∧ ∀ R≥L, CompactSphere.SphereIso R (diagram w) (diagram p)
  excess : Least p → Excess w p.length e

theorem witness (x : Threshold w p N (N+e)) : Witness w p N e :=
  ⟨x,word_knot x.valid,sound x.type,sphere x.type, fun u =>
    to_excess (x.exact u.minimum) u rfl (sound x.type)⟩

end
end HardPetal.Board
