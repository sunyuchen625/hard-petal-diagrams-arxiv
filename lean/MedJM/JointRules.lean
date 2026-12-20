import JointAffine

namespace HardPetal.Joint
open AmbientTriangle
noncomputable section

structure Piece where
  dom : Region
  formula : Vector
  region : Cell dom
  linear : Map formula

abbrev Rel := ℝ → ℝ → W → W → Prop
def Piece.holds (p : Piece) (t z : ℝ) (u v : W) := p.dom t z u ∧ p.formula t z u = v

def Piece.comp (p q : Piece) : Piece where
  dom t z u := p.dom t z u ∧ q.dom t z (p.formula t z u)
  formula t z u := q.formula t z (p.formula t z u)
  region := p.region.inter (q.region.pre p.linear)
  linear := p.linear.comp q.linear

def Pieces (r : Rel) := ∃ l : List Piece, ∀ t z u v, r t z u v ↔ ∃ p∈l, p.holds t z u v

variable {r s : Rel}

theorem Pieces.change (a : Pieces r) (b : ∀ t z u v, r t z u v ↔ s t z u v) : Pieces s := by
  have k : r=s := by funext t z u v; exact propext (b _ _ _ _)
  rwa [←k]

theorem Pieces.comp (a : Pieces r) (b : Pieces s) :
    Pieces (fun t z x y => ∃ u, r t z x u ∧ s t z u y) := by
  obtain ⟨l,c⟩ := a
  obtain ⟨m,d⟩ := b
  refine ⟨l.flatMap (fun p => m.map p.comp),fun t z x y => ?_⟩
  simp only [c,d,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨u,⟨p,mp,hp,rfl⟩,q,mq,hq,rfl⟩
    exact ⟨_,⟨p,mp,q,mq,rfl⟩,⟨hp,hq⟩,rfl⟩
  · rintro ⟨_,⟨p,mp,q,mq,rfl⟩,⟨hp,hq⟩,h⟩
    exact ⟨_,⟨p,mp,hp,rfl⟩,q,mq,hq,h⟩

theorem Pieces.or (a : Pieces r) (b : Pieces s) :
    Pieces (fun t z x y => r t z x y ∨ s t z x y) := by
  obtain ⟨l,c⟩ := a
  obtain ⟨m,d⟩ := b
  exact ⟨l++m,fun t z x y => by simp [c,d,or_and_right,exists_or]⟩

theorem affine {f : Vector} (h : Map f) : Pieces (fun t z x y => f t z x=y) :=
  ⟨[⟨_,_,.all,h⟩],fun _ _ _ _ => by simp [Piece.holds]⟩

theorem restricted {d : Region} (m : Cell d) :
    Pieces (fun t z x y => d t z x ∧ x=y) :=
  ⟨[⟨_,_,m,identity⟩],fun _ _ _ _ => by simp [Piece.holds]⟩

theorem Pieces.cut {d : Region} (a : Pieces r) (m : Cell d) :
    Pieces (fun t z x y => d t z x ∧ r t z x y) :=
  ((restricted m).comp a).change fun _ _ _ _ => by
    constructor
    · rintro ⟨_,⟨e,rfl⟩,h⟩; exact ⟨e,h⟩
    · rintro ⟨e,h⟩; exact ⟨_,⟨e,rfl⟩,h⟩

def up (r : Atlas.Rule) : Piece where
  dom _ _ x := ∀ a∈r.dom, 0≤a.val x
  formula _ _ := r.act.val
  region := Cell.poly r.dom
  linear := ⟨.form _,.form _,.form _,.form _⟩

theorem lift {g : Atlas.Relation4} (a : Atlas.Poly g) : Pieces (fun _ _ => g) := by
  obtain ⟨l,f⟩ := a
  refine ⟨l.map up,fun t z x y => ?_⟩
  change g x y ↔ _
  rw [f]
  constructor
  · rintro ⟨p,m,h⟩
    exact ⟨_,List.mem_map.mpr ⟨p,m,rfl⟩,h⟩
  · rintro ⟨q,m,h⟩
    obtain ⟨p,u,rfl⟩ := List.mem_map.mp m
    exact ⟨p,u,h⟩

end
end HardPetal.Joint
