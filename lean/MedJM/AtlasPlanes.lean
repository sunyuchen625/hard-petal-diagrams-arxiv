import AnnulusFactor
import RibbonRealization

/-! A finite multivalued chart calculus. A branch is an affine map
on an intersection of closed affine half-spaces. A point of a cut can
have several preimages. We keep the relation until the charts are
glued, instead of choosing a discontinuous inverse. -/
namespace HardPetal.Atlas
open AmbientTriangle
noncomputable section

structure Formula where
  t : LinearForm
  x : LinearForm
  y : LinearForm
  z : LinearForm

def Formula.val (c : Formula) (p : W) : W := (c.t.val p,c.x.val p,c.y.val p,c.z.val p)

def Formula.pull (c : Formula) (a : LinearForm) : LinearForm :=
  ((((⟨a.c,0,0,0,0⟩ : LinearForm).add (c.t.scale a.t)).add
    (c.x.scale a.x)).add (c.y.scale a.y)).add (c.z.scale a.z)

theorem Formula.pulled (c : Formula) (a : LinearForm) (p : W) :
    (c.pull a).val p = a.val (c.val p) := by
  simp only [pull,LinearForm.addVal,LinearForm.scaleVal,val]
  simp [LinearForm.val]

def Formula.follow (c d : Formula) : Formula :=
  ⟨c.pull d.t,c.pull d.x,c.pull d.y,c.pull d.z⟩

theorem Formula.followed (c d : Formula) (p : W) :
    (c.follow d).val p = d.val (c.val p) := by
  simp only [val,follow,pulled]

structure Rule where
  dom : List LinearForm
  act : Formula

def Rule.holds (c : Rule) (p q : W) :=
  (∀ a∈c.dom, 0≤a.val p) ∧ c.act.val p=q

def Rule.thenDo (c d : Rule) : Rule :=
  ⟨c.dom ++ d.dom.map c.act.pull,c.act.follow d.act⟩

theorem Rule.next (c d : Rule) (p q : W) :
    (c.thenDo d).holds p q ↔ ∃ r, c.holds p r ∧ d.holds r q := by
  simp only [holds,thenDo,List.forall_mem_append,List.forall_mem_map,Formula.pulled,
    Formula.followed]
  exact ⟨fun ⟨⟨u,v⟩,e⟩ => ⟨_,⟨u,rfl⟩,v,e⟩,
    by rintro ⟨_,⟨u,rfl⟩,v,e⟩; exact ⟨⟨u,v⟩,e⟩⟩

abbrev Relation4 := W → W → Prop
def Poly (r : Relation4) := ∃ l : List Rule, ∀ x y, r x y ↔ ∃ c∈l, c.holds x y
def chain (r s : Relation4) (x y : W) := ∃ z, r x z ∧ s z y

variable {r s : Relation4}
theorem Poly.change (h : Poly r) (e : ∀ x y, r x y ↔ s x y) : Poly s := by
  rwa [←show r=s from funext fun x => funext fun y => propext (e x y)]

theorem Poly.seq (hr : Poly r) (hs : Poly s) : Poly (chain r s) := by
  obtain ⟨l,a⟩ := hr
  obtain ⟨m,b⟩ := hs
  refine ⟨l.flatMap (fun c => m.map c.thenDo),fun x y => ?_⟩
  simp only [chain,a,b,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨z,⟨c,u,v⟩,d,i,j⟩
    exact ⟨_,⟨c,u,d,i,rfl⟩,(Rule.next _ _ _ _).mpr ⟨z,v,j⟩⟩
  · rintro ⟨_,⟨c,u,d,i,rfl⟩,h⟩
    obtain ⟨z,v,j⟩ := (Rule.next _ _ _ _).mp h
    exact ⟨z,⟨_,u,v⟩,_,i,j⟩

theorem Poly.union (hr : Poly r) (hs : Poly s) :
    Poly (fun x y => r x y ∨ s x y) := by
  obtain ⟨l,a⟩ := hr
  obtain ⟨m,b⟩ := hs
  exact ⟨l++m,fun x y => by simp [a,b,or_and_right,exists_or]⟩

theorem many {I : Type*} [Finite I] {r : I → Relation4} (a : ∀ i, Poly (r i)) :
    Poly (fun x y => ∃ i, r i x y) := by
  classical
  let _ := Fintype.ofFinite I
  choose l h using a
  refine ⟨Finset.univ.toList.flatMap l,fun x y => ?_⟩
  simp only [h,List.mem_flatMap,Finset.mem_toList,Finset.mem_univ,true_and]
  exact ⟨by rintro ⟨i,c,v,w⟩; exact ⟨_,⟨i,v⟩,w⟩,
    by rintro ⟨c,⟨i,v⟩,w⟩; exact ⟨i,_,v,w⟩⟩

end
end HardPetal.Atlas
