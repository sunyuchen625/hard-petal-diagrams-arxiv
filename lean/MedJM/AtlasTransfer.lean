import AtlasCover
import SphereExtension

namespace HardPetal.Atlas
open AmbientTriangle Fill Annulus Surface ReturnGrid
noncomputable section

variable {S : Type*} [TopologicalSpace S]
variable {c : Placement S} {p q : Panel S} {h g : S ≃ₜ S} {d : Data}

structure PanelPL (c : Placement S) (p : Panel S) : Prop where
  inner : Fits c sq p.inner
  ring : Fits c sq p.ring
  outer : Fits c sq p.outer

theorem splitPL (a : PanelPL c p) (b : PanelPL c q) (r : Split p q d h g) :
    Regular c g := by
  have i : Local c g p.inner := direct inj a.inner b.inner r.inner
  have o : Local c g p.outer := direct inj a.outer a.outer r.exterior
  have m : Local c g p.ring := byFormula a.ring b.ring (openedPL d) r.band
  exact (i.add (m.add o)).finish (p.onto (Homeomorph.refl _))

def tri (p : Delta) := Disk.atXY p.val

theorem tri_inj : Function.Injective tri :=
  fun _ _ h => Subtype.ext (congrArg Disk.xy h)

def Triangulated {m : ℕ} (c : Placement S) {t : PetalProjection.Dart m → PetalProjection.Dart m}
    (a : Surface.Atlas t S) :=
  ∀ i, Fits c tri (fun u => a.draw ⟨i,u⟩)

theorem realizePL [T2Space S] (k : ℕ) (hk : 1≤k) (b : Branch)
    (u : Surface.Atlas (polyTurn k b) S) (v : Surface.Atlas (braidTurn k b) S)
    (a : Triangulated c u) (t : Triangulated c v) :
    ∃ e : S ≃ₜ S, Regular c e ∧ (∀ i x, e (u.draw ⟨i,x⟩) = v.draw ⟨i,x⟩) ∧
      ∀ j, e '' strand u.draw j = strand v.draw j := by
  obtain ⟨e,w,_,s⟩ := realize k hk b u v
  exact ⟨e,(Local.family (p:=u.draw) (h:=e)
    (fun i => direct tri_inj (a i) (t i) (w i))).finish u.onto,w,s⟩

theorem capPL {I : Type*} [Finite I] {C D : Set S}
    (a : Sphere.Caps C I) (b : Sphere.Caps D I)
    (w : ∀ i, Fits c sq (a.atPt i)) (t : ∀ i, Fits c sq (b.atPt i))
    (l : Local c h (fun x : C => x.val))
    {r : I → RimMap} (z : ∀ i p, h (a.atPt i p) = b.atPt i (disk (r i) p)) :
    Regular c h := by
  have m : Local c h (fun s : Σ _ : I, Q => a.atPt s.1 s.2) :=
    Local.family fun i => byFormula (w i) (t i) (conePL (r i)) (z i)
  exact (l.add m).finish a.surj

end
end HardPetal.Atlas
#print axioms HardPetal.Atlas.realizePL
#print axioms HardPetal.Atlas.splitPL
