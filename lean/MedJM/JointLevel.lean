import SphereBridge
import LiftCrossing

/-! Piecewise affine maps that can also change the level. The time
coordinate stays fixed. Closed pieces are intersected by pullback,
so the result is still jointly PL after composition. -/
namespace HardPetal.Joint
open AmbientTriangle Motion Atlas
noncomputable section

structure Law where
  ht : Scalar
  pos : Vector
  aff : Aff ht
  linear : Map pos

def Law.sub (a : Law) {α : Type} (b : ℝ → ℝ → W → α) (t z : ℝ) (x : W) :=
  b t (a.ht t z x) (a.pos t z x)

theorem Law.affine (a : Law) {b : Scalar} (v : Aff b) : Aff (a.sub b) := by
  induction v with
  | t => exact .t
  | z => exact a.aff
  | form l => exact a.linear.pull (.form l)
  | sum _ _ h k => exact h.sum k
  | mul r _ h => exact .mul r h

theorem Law.pre (a : Law) {d : Region} (h : Cell d) : Cell (a.sub d) := by
  induction h with
  | all => exact .all
  | half h => exact .half (a.affine h)
  | inter _ _ b c => exact .inter b c

def Law.thenDo (a b : Law) : Law where
  ht := a.sub b.ht
  pos := a.sub b.pos
  aff := a.affine b.aff
  linear := ⟨a.affine b.linear.1,a.affine b.linear.2.1,
    a.affine b.linear.2.2.1,a.affine b.linear.2.2.2⟩

structure ChartPiece where
  dom : Region
  reg : Cell dom
  rule : Law

def ChartPiece.comp (p q : ChartPiece) : ChartPiece :=
  ⟨fun t z x => p.dom t z x ∧ p.rule.sub q.dom t z x,
    p.reg.inter (p.rule.pre q.reg),p.rule.thenDo q.rule⟩

variable {S : Type*} [TopologicalSpace S] {c : Placement S}

def ht (x : Universe c) := x.2.val.1
def pos (x : Universe c) : W := (0,x.2.val.2)
def ChartPiece.applies (p : ChartPiece) (x : Universe c) :=
  p.dom x.1.val (ht x) (pos x)

def image (l : Law) (x y : Universe c) :=
  y.1=x.1 ∧ l.ht x.1.val (ht x) (pos x)=ht y ∧ l.pos x.1.val (ht x) (pos x)=pos y

def FinitePL (e : Universe c → Universe c) :=
  ∃ l : List ChartPiece, (∀ x : Universe c, ∃ p∈l, p.applies x) ∧
    ∀ p∈l, ∀ x, p.applies x → image p.rule x (e x)

variable {e g : Universe c → Universe c}

theorem FinitePL.comp (a : FinitePL e) (b : FinitePL g) : FinitePL (g ∘ e) := by
  obtain ⟨L,ac,av⟩ := a
  obtain ⟨M,bc,bv⟩ := b
  refine ⟨L.flatMap (fun p => M.map p.comp),?_,?_⟩
  · intro x
    obtain ⟨p,hp,o⟩ := ac x
    obtain ⟨q,hq,t⟩ := bc (e x)
    obtain ⟨time,height,w⟩ := av p hp x o
    refine ⟨_,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩,o,?_⟩
    change q.dom x.1.val (p.rule.ht _ _ _) (p.rule.pos _ _ _)
    rwa [height,w,←time]
  · intro r mr x k
    obtain ⟨p,hp,m⟩ := List.mem_flatMap.mp mr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
    obtain ⟨time,height,w⟩ := av p hp x k.1
    have d : q.applies (e x) := by
      have v : q.dom x.1.val (p.rule.ht x.1.val (ht x) (pos x)) (p.rule.pos x.1.val (ht x) (pos x)) := k.2
      rwa [height,w,←time] at v
    obtain ⟨t,h,u⟩ := bv q hq (e x) d
    refine ⟨t.trans time,?_,?_⟩
    · change q.rule.ht _ (p.rule.ht _ _ _) (p.rule.pos _ _ _)=_
      rw [height,w,←time]
      exact h
    · change q.rule.pos _ (p.rule.ht _ _ _) (p.rule.pos _ _ _)=_
      rw [height,w,←time]
      exact u

def frozen (p : Piece) : ChartPiece := ⟨p.dom,p.region,fun _ z _ => z,p.formula,.z,p.linear⟩

theorem sameHeight (a : AmbientPL e) : FinitePL e := by
  obtain ⟨r,⟨l,m⟩,k⟩ := a
  refine ⟨l.map frozen,?_,?_⟩
  · intro x
    obtain ⟨p,h,b,_⟩ := (m _ _ _ _).mp (((k x).2.2 _).mpr rfl)
    exact ⟨_,List.mem_map.mpr ⟨p,h,rfl⟩,b⟩
  · intro q h x b
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact ⟨(k x).1,(k x).2.1.symm,(((k x).2.2 _).mp
      ((m _ _ _ _).mpr ⟨_,hp,b,rfl⟩)).symm⟩

end
end HardPetal.Joint
