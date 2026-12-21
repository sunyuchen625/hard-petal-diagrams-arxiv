import SpaceRepresented
import TripleTheorem

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

open MedJM Petal
variable {w u v x y : Word} {N n e b : ℕ}

/-- A minimum in this definition is taken among all spherically isotopic
petal diagrams, not just the targets of a particular reduction. -/
def reaches (w : Word) (B : ℕ) := ∃ q, Least q ∧ ReachableBounded B w q

theorem at_minimum (k : Least u) (m : related w u)
    (x : IsPetalWord v) (t : related w v) :
    Least v ↔ v.length=u.length := by
  constructor
  · intro h
    exact le_antisymm (h.2 _ k.1 (t.symm.trans m)) (k.2 _ x (m.symm.trans t))
  intro g
  exact ⟨x,by rw [g]; exact k.2.pass (t.symm.trans m)⟩

theorem at_size (a : IsPetalWord w) (k : Least u) (m : related w u) :
    reaches w b ↔ ∃ q : Word, q.length=u.length ∧ ReachableBounded b w q := by
  constructor
  · rintro ⟨q,l,r⟩
    exact ⟨q,(at_minimum k m l.1 (path a r)).mp l,r⟩
  rintro ⟨q,l,r⟩
  exact ⟨q,(at_minimum k m (r.preserves_isPetalWord a) (path a r)).mpr l,r⟩

theorem from_size (a : IsPetalWord w) (k : Least u) (m : related w u)
    (l : u.length=n) (d : HasExcess n w e) : Peak w n e := by
  subst n
  exact ⟨a,k.2.pass m,⟨u,k,m,rfl⟩,fun b => (at_size a k m).trans (d b)⟩

theorem after_insertions {r : ℕ} (k : Insertions w r u) (a : Peak w n e) :
    Peak u n (e-2*r) ∧ u.length+(e-2*r)=max u.length (w.length+e) := by
  have x := k.length_eq
  obtain ⟨h,_,⟨v,l,m,j⟩,d⟩ := a
  subst n
  have c := (k.paths le_rfl).1
  exact ⟨from_size (c.preserves_isPetalWord h) l ((path h c).symm.trans m) rfl
    (k.excess (fun _ => (at_size h l m).symm.trans (d _))),by omega⟩

/-- S1, last paragraph on prescribed endpoints. This form covers
nonminimal targets and does not require an existence hypothesis for H. -/
theorem through_word (g : Threshold w u N n) (s : u.length<N) (B : ℕ) :
    reaches w B ↔ n≤B ∧ reaches u B := by
  constructor
  · rintro ⟨q,k,v⟩
    have l := k.2 _ ((associated g.type).mp g.valid)
      ((path g.valid v).symm.trans (sound g.type))
    have h := (g.first B).mp ⟨q,lt_of_le_of_lt l s,v⟩
    exact ⟨h,q,k,(backwards g.valid ((g.target B).mpr h)).trans v⟩
  rintro ⟨a,q,t,v⟩
  exact ⟨q,t,((g.target B).mpr a).trans v⟩

theorem through_peak (g : Threshold w u N n) (s : u.length<N) (a : Peak u b e) :
    ∀ B, reaches w B ↔ max n (u.length+e)≤B := by
  intro B
  rw [through_word g s,max_le_iff]
  exact and_congr_right (fun _ => a.2.2.2 _)

end
end HardPetal.Space
