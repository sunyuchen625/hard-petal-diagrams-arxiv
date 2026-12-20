import AtlasGraph

namespace HardPetal.Atlas
open AmbientTriangle AmbientTriangle.Disk Fill
noncomputable section

def sq (p : Q) := atXY p.val
theorem inj : Function.Injective sq := by
  intro x y h
  exact Subtype.ext (congrArg xy h)

def clock : LinearForm := ⟨0,1,0,0,0⟩
def last : LinearForm := ⟨0,0,0,0,1⟩
def one : LinearForm := ⟨1,0,0,0,0⟩
def ident : Formula := ⟨clock,axis false,axis true,last⟩
def boxRule : Rule :=
  ⟨[clock,clock.scale (-1),last,last.scale (-1)] ++ facets one,ident⟩

theorem box_iff (p q : W) :
    boxRule.holds p q ↔ (p.1 = 0 ∧ p.2.2.2 = 0 ∧ box 1 (xy p)) ∧ p=q := by
  simp only [boxRule,Rule.holds,List.forall_mem_append,List.forall_mem_cons,
    List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,facets_box,
    LinearForm.scaleVal]
  simp [Formula.val,ident,clock,last,axis,one,LinearForm.val]
  grind

theorem domain : Poly (join sq sq) := by
  refine ⟨[boxRule],fun p q => ?_⟩
  simp only [List.mem_singleton,exists_eq_left,box_iff]
  constructor
  · rintro ⟨x,rfl,rfl⟩
    exact ⟨⟨rfl,rfl,x.property⟩,rfl⟩
  · rintro ⟨⟨a,b,c⟩,rfl⟩
    have e : sq ⟨xy p,c⟩ = p := Prod.ext a.symm
      (Prod.ext rfl (Prod.ext rfl b.symm))
    exact ⟨_,e,e⟩

theorem restricted {U : Type*} {f g : U → W} {e : W → W}
    (d : Poly (join f f)) (a : polyMap e) (h : ∀ x, e (f x)=g x) :
    Poly (join f g) := by
  apply (d.seq (graph a)).change
  intro x y
  constructor
  · rintro ⟨_,⟨p,rfl,rfl⟩,rfl⟩
    exact ⟨p,rfl,(h p).symm⟩
  · rintro ⟨p,rfl,rfl⟩
    exact ⟨_,⟨p,rfl,rfl⟩,h p⟩

theorem lifted {e : Q ≃ₜ Q} {a b : W → W} (s : polyMap a) (t : polyMap b)
    (x : ∀ p, a (sq p)=sq (e p)) (y : ∀ p, b (sq p)=sq (e.symm p)) :
    Bi sq (sq ∘ e) := by
  constructor
  · exact restricted domain s x
  · have k : Poly (join sq (sq ∘ e.symm)) := restricted domain t y
    apply k.change
    intro u v
    constructor
    · rintro ⟨p,rfl,rfl⟩
      exact ⟨e.symm p,congrArg sq (e.apply_symm_apply p),rfl⟩
    · rintro ⟨p,rfl,rfl⟩
      exact ⟨e p,rfl,congrArg sq (e.symm_apply_apply p)⟩

def horizontal (d : Annulus.Data) (u : W) : W :=
  (0,Annulus.slide d (1-u.2.2.1) u.2.1,u.2.2.1,0)

theorem horizontalPL (d : Annulus.Data) : polyMap (horizontal d) :=
  ⟨(PL.c 0).polyhedral,Annulus.affine d,PL.y.polyhedral,(PL.c 0).polyhedral⟩

theorem openedPL (d : Annulus.Data) : Bi sq (sq ∘ Annulus.opened d) :=
  lifted (horizontalPL d) (horizontalPL d.inv) (fun _ => rfl) (fun _ => rfl)

def radial (f : Point → Point) (u : W) : W := atXY (fill f (xy u))

theorem radialPL {f : Point → Point} (a : ∀ k, onRim f k) : polyMap (radial f) :=
  ⟨(PL.c 0).polyhedral,extension (a false),extension (a true),(PL.c 0).polyhedral⟩

theorem conePL (r : RimMap) : Bi sq (sq ∘ disk r) :=
  lifted (radialPL r.finite) (radialPL r.back) (fun _ => rfl) (fun _ => rfl)

end
end HardPetal.Atlas
