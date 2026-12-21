import BoardCollapse

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

variable {A : Set V} {u v a b m n c r x i y z : ℝ}

structure Base (A : Set V) (u v a b m n c r x : ℝ) : Prop extends Window A u v a b m n where
  sep : a≠b
  edge : ¬span u v r
  start : ∀ i, (i,b,0)∈A → i=r
  outer : x<u
  clearX : ∀ i k, (x,i,k)∉A
  arm1 : x<c
  arm2 : x<r

def legs (c r a b u v : ℝ) := flat c u a ∪ flat r v b

theorem Base.legs_window (w : Base A u v a b m n c r x) :
    Window (A∪legs c r a b u v) u v a b m n := by
  refine ⟨.join w.poly (.join (.line ..) (.line ..)),w.lt,w.pair,w.edgeA,w.edgeB,?_,?_,?_⟩
  · rintro i j k (t|t|t)
    · exact w.plane _ _ _ t
    · exact (flat_at t).2.1.ge
    · exact (flat_at t).2.1.ge
  · rintro i j k (t|t|t)
    · exact w.stripe _ _ _ t
    · exact fun _ => (flat_at t).2.1
    · exact fun _ => (flat_at t).2.1
  · rintro i j (t|t|t)
    · exact w.void _ _ t
    · rw [(flat_at t).1];exact w.edgeA
    · rw [(flat_at t).1];exact w.edgeB

theorem Base.replace (w : Base A u v a b m n c r x) :
    Iso ((A∪legs c r a b u v)∪joint u v a b m n x) (A∪arch c r a b u) := by
  have h := w.outer.trans w.lt
  refine (w.legs_window.bypass w.outer.ne h.ne ?_).trans
    (collapse w.poly w.sep w.edge w.stripe w.start c)
  rintro i k (t|t|t)
  · exact w.clearX _ _ t
  · exact (not_le.mpr (lt_min w.arm1 w.outer)) (flat_at t).2.2.1
  exact (not_le.mpr (lt_min w.arm2 h)) (flat_at t).2.2.1

theorem sole (l : u<v) (h : x<u) (e : m≠n) (g : ¬span m n a) :
    Iso (flat u v a∪joint u v a a m n x) (plate u v 0) := by
  have w : Window (flat u v a) u v a a m n := by
    refine ⟨.line ..,l,e,g,g,fun _ _ _ t => (flat_at t).2.1.ge,
      fun _ _ _ t _ => (flat_at t).2.1,?_⟩
    intro i j t
    rw [(flat_at t).1];exact g
  have d := h.trans l
  have k := w.bypass h.ne d.ne (fun _ _ t =>
    (not_le.mpr (lt_min h d)) (flat_at t).2.2.1)
  have p : Poly (plate u v a) := .join (.join (.join (.line ..) (.line ..)) (.line ..)) (.line ..)
  have t := translateY 0 (-a) p
  have r : shifty 0 (-a) '' plate u v a=plate u v 0 := by
    simp only [plate,pin,flat,image_union,shifty_linear 0 (-a) _ _]
    simp [shifty]
  rw [r] at t
  unfold plate at t
  unfold bent at k
  rw [←union_assoc,←union_assoc] at k
  exact k.trans t

end
end HardPetal.Board
