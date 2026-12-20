import BlockInflate

/-! The second clause of Lemma 4.2. A rigid inner word rules out the
local exchanges which are allowed by the weaker property Safe. -/
namespace HardPetal.Fixed
open HardPetal.Block HardPetal.Chords HardPetal.Omega
variable {p q : Word} {z : Nat}

theorem safe_of_rigid (hp : IsPetalWord p) (rigid : Rigid p) : Safe p := by
  intro y path
  obtain ⟨r,s,b,_,rfl⟩ := rigid.component hp path
  rw [orbitWord_length]

theorem rigid_setup (s : Setup p q) (rigid : Rigid p) : Rigid (p++q) := by
  intro u hu v
  have r := (recut_iff_orbit s.whole).mpr hu
  constructor
  · have n := s.n
    exact s.no_common.undeletable s.whole (by simp; omega) r
  · intro e
    have hp := r.petal s.whole
    obtain ⟨t,_,g⟩ := recut_transport hp (fromX hp e) (inverse s.whole r)
    obtain ⟨w,x,_⟩ := s.locality g
    exact impossible s.inner rigid x

theorem rigid_replacement (hp : IsPetalWord p) (inner : Rigid p) (hn : 1<p.length)
    (hq : IsPetalWord q) (outer : Rigid q) (hm : 5≤q.length) (hz : z<q.length) :
    IsPetalWord (inflate z p q) ∧ Rigid (inflate z p q) := by
  obtain ⟨t,c,r⟩ := normalized hp hq hz
  have odd := hp.1
  have s := setup hp (by omega) (safe_of_rigid hp inner) (c.petal hq)
    (c.length.symm ▸ hm) (recut_rigid hq outer c)
  have h := r s.whole
  exact ⟨h.petal s.whole,recut_rigid s.whole (rigid_setup s inner) h⟩

end HardPetal.Fixed
#print axioms HardPetal.Fixed.rigid_replacement
