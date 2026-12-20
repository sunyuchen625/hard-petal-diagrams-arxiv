import AtlasPlanes

namespace HardPetal.Atlas
open AmbientTriangle
noncomputable section

def pack (a b c d : Piece) : Rule :=
  ⟨a.halfspaces++(b.halfspaces++(c.halfspaces++d.halfspaces)),
    a.affine,b.affine,c.affine,d.affine⟩

theorem packing (a b c d : Piece) (p q : W) :
    (pack a b c d).holds p q ↔
      (a.contains p ∧ b.contains p ∧ c.contains p ∧ d.contains p) ∧
      (a.affine.val p,b.affine.val p,c.affine.val p,d.affine.val p)=q := by
  simp only [pack,Rule.holds,Piece.contains,Formula.val,List.forall_mem_append]

theorem graph {f : W → W} (h : Disk.polyMap f) : Poly (fun p q => f p=q) := by
  obtain ⟨⟨A,ca,va⟩,⟨B,cb,vb⟩,⟨C,cc,vc⟩,D,cd,vd⟩ := h
  refine ⟨A.flatMap fun a => B.flatMap fun b => C.flatMap fun c =>
    D.map (pack a b c), fun p q => ?_⟩
  constructor
  · rintro rfl
    obtain ⟨a,ma,ha⟩ := ca p
    obtain ⟨b,mb,hb⟩ := cb p
    obtain ⟨c,mc,hc⟩ := cc p
    obtain ⟨d,md,hd⟩ := cd p
    refine ⟨_,List.mem_flatMap.mpr ⟨a,ma,List.mem_flatMap.mpr ⟨b,mb,
      List.mem_flatMap.mpr ⟨c,mc,List.mem_map.mpr ⟨d,md,rfl⟩⟩⟩⟩,
      (packing _ _ _ _ _ _).mpr ⟨⟨ha,hb,hc,hd⟩,?_⟩⟩
    rw [←va a ma p ha,←vb b mb p hb,←vc c mc p hc,←vd d md p hd]
  · rintro ⟨r,m,v⟩
    simp only [List.mem_flatMap,List.mem_map] at m
    obtain ⟨a,ma,b,mb,c,mc,d,md,rfl⟩ := m
    obtain ⟨⟨ha,hb,hc,hd⟩,eq⟩ := (packing _ _ _ _ _ _).mp v
    rw [←va a ma p ha,←vb b mb p hb,←vc c mc p hc,←vd d md p hd] at eq
    exact eq

def join {U : Type*} (f g : U → W) (x y : W) : Prop := ∃ u, f u=x ∧ g u=y

/-- A finite polyhedral relation in both directions. The charts
need not be one-to-one, e.g. on the two sides of the annulus cut. -/
structure Bi {U : Type*} (f g : U → W) : Prop where
  fwd : Poly (join f g)
  bwd : Poly (join g f)

variable {U V : Type*} {f g h : U → W} {m n : V → W}

theorem Bi.flip (a : Bi f g) : Bi g f := ⟨a.bwd,a.fwd⟩

theorem Poly.link (a : Poly (join f g)) (b : Poly (join g h)) (i : Function.Injective g) :
    Poly (join f h) := by
  apply (a.seq b).change
  intro x y
  constructor
  · rintro ⟨z,⟨u,e,rfl⟩,v,w,t⟩
    obtain rfl := i w
    exact ⟨_,e,t⟩
  · rintro ⟨u,rfl,rfl⟩
    exact ⟨_,⟨u,rfl,rfl⟩,u,rfl,rfl⟩

theorem Bi.trans (a : Bi f g) (b : Bi g h) (i : Function.Injective g) : Bi f h :=
  ⟨a.fwd.link b.fwd i,b.bwd.link a.bwd i⟩

theorem Bi.reparam (a : Bi m n) {v : U → V} (hv : Function.Surjective v) :
    Bi (m ∘ v) (n ∘ v) := by
  have e (r s : V → W) (x y : W) : join r s x y ↔ join (r ∘ v) (s ∘ v) x y := by
    constructor
    · rintro ⟨t,rfl,rfl⟩
      obtain ⟨u,rfl⟩ := hv t
      exact ⟨u,rfl,rfl⟩
    · rintro ⟨t,u,w⟩
      exact ⟨v t,u,w⟩
  exact ⟨a.fwd.change (e m n),a.bwd.change (e n m)⟩

theorem Bi.eq (a : Bi f g) {f' g' : U → W} (h : ∀ x, f x=f' x)
    (j : ∀ x, g x=g' x) : Bi f' g' := by rwa [←funext h,←funext j]

end
end HardPetal.Atlas
