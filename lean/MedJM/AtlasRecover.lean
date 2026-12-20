import AtlasSquare

namespace HardPetal.Atlas
open AmbientTriangle AmbientTriangle.Disk Fill
noncomputable section

/-- Turn a graph certificate back into the two ordinary lists
of affine formulas required by the disk isotopy. -/
def proj (k : Bool) (c : Rule) : Piece :=
  ⟨c.dom,if k then c.act.y else c.act.x⟩

theorem coord_proj (k : Bool) (c : Rule) (u : W) :
    coord k (xy (c.act.val u))=(proj k c).affine.val u := by
  cases k <;> rfl

theorem recover {e : Q → Q} (h : Poly (join sq (sq ∘ e)))
    {f : Point → Point} (b : ∀ p : Q, f p.val=(e p).val) (k : Bool) :
    onSquare f k := by
  obtain ⟨l,hl⟩ := h
  refine ⟨l.map (proj k),?_⟩
  intro p m
  let x : Q := ⟨p,m⟩
  constructor
  · obtain ⟨c,hc,hp⟩ := (hl (sq x) (sq (e x))).mp ⟨x,rfl,rfl⟩
    exact ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,hp.1⟩
  · intro a ha u
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,t,r⟩ := (hl (sq x) (c.act.val (sq x))).mpr ⟨c,hc,u,rfl⟩
    obtain rfl := inj t
    rw [←coord_proj]
    change coord k (f p) = coord k (xy (c.act.val (sq x)))
    rw [←r]
    exact congrArg (coord k) (b x)

variable {S U : Type*} [TopologicalSpace S]

structure Placement (S : Type*) [TopologicalSpace S] where
  pos : S → V
  cont : Continuous pos
  one : Function.Injective pos

def tag (c : Placement S) (x : S) : W := (0,c.pos x)

theorem tag_inj (c : Placement S) : Function.Injective (tag c) :=
  fun _ _ h => c.one (congrArg Prod.snd h)

def Regular (c : Placement S) (h : S ≃ₜ S) := Bi (tag c) (tag c ∘ h)

variable {c : Placement S} {f g : S ≃ₜ S}

theorem Regular.symm (a : Regular c f) : Regular c f.symm :=
  (a.flip.reparam f.symm.surjective).eq (fun x => congrArg (tag c) (f.apply_symm_apply x))
    (fun _ => rfl)

theorem Regular.thenDo (a : Regular c f) (b : Regular c g) :
    Regular c (f.trans g) :=
  a.trans (b.reparam f.surjective) ((tag_inj c).comp f.injective)

theorem Regular.onRange (a : Regular c f) {p : U → S} {v : U → W}
    (b : Bi v (tag c ∘ p)) :
    Bi v (tag c ∘ f ∘ p) := by
  have right : Poly (join v (tag c ∘ f ∘ p)) := by
    apply (b.fwd.seq a.fwd).change
    intro x y
    constructor
    · rintro ⟨_,⟨u,rfl,rfl⟩,z,t,rfl⟩
      obtain rfl := tag_inj c t
      exact ⟨u,rfl,rfl⟩
    · rintro ⟨u,rfl,rfl⟩
      exact ⟨_,⟨u,rfl,rfl⟩,p u,rfl,rfl⟩
  refine ⟨right,(a.bwd.seq b.bwd).change ?_⟩
  intro x y
  constructor
  · rintro ⟨_,⟨z,rfl,rfl⟩,u,t,rfl⟩
    obtain rfl := tag_inj c t
    exact ⟨u,rfl,rfl⟩
  · rintro ⟨u,rfl,rfl⟩
    exact ⟨_,⟨p u,rfl,rfl⟩,u,rfl,rfl⟩

end
end HardPetal.Atlas
