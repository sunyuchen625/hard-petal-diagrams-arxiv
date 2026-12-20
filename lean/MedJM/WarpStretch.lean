import WarpTrim

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

/-! Changing the angular spacing of the crossings. The witnesses
also act on complete straight segments, for closing the braid. -/
abbrev Graph := ℝ → ℝ → Prop
def graph (P : Graph) : Rule := fun _ _ => P

structure Rising (P : Graph) (a b c d : ℝ) : Prop where
  start : P a c
  finish : P b d
  bounds : ∀ x y, P x y → a≤x ∧ x≤b
  step : ∀ x y u v, P x y → P u v → (x≤u → y≤v) ∧ (x<u → y<v)

def Stretch (a b c d : ℝ) (A B : Set V) :=
  ∃ P : Graph, Rising P a b c d ∧ Wires .Y (graph P) A B ∧
  ∀ x z, Wires .Y (graph P) (rail x z a b) (rail x z c d)

variable {a b c d e f x y u v : ℝ} {P Q : Graph} {A B C D : Set V}

theorem Rising.end_le (h : Rising P a b c d) {x y : ℝ} (p : P x y) :
    y≤d ∧ (x<b → y<d) ∧ (x=b → y=d) := by
  obtain ⟨l,s⟩ := h.step _ _ _ _ p h.finish
  have k := l (h.bounds _ _ p).2
  exact ⟨k,s,fun q => k.antisymm ((h.step _ _ _ _ h.finish p).1 q.ge)⟩

theorem Rising.start_le (h : Rising P a b c d) {x y : ℝ} (p : P x y) :
    c≤y ∧ (a<x → c<y) ∧ (a=x → c=y) := by
  obtain ⟨l,s⟩ := h.step _ _ _ _ h.start p
  have k := l (h.bounds _ _ p).1
  exact ⟨k,s,fun q => k.antisymm ((h.step _ _ _ _ p h.start).1 q.ge)⟩

theorem Rising.join (l : Rising P a b c d) (r : Rising Q b e d f) :
    Rising (fun x y => P x y ∨ Q x y) a e c f := by
  have start := l.bounds _ _ l.finish
  have finish := r.bounds _ _ r.start
  refine ⟨.inl l.start,.inr r.finish,?_,?_⟩
  · rintro x y (t|t)
    · exact ⟨(l.bounds _ _ t).1,(l.bounds _ _ t).2.trans finish.2⟩
    · exact ⟨start.1.trans (r.bounds _ _ t).1,(r.bounds _ _ t).2⟩
  rintro x y u v (t|t) (w|w)
  · exact l.step _ _ _ _ t w
  · have := l.end_le t;have := r.start_le w
    have := l.bounds _ _ t;have := r.bounds _ _ w
    grind
  · have := r.start_le t;have := l.end_le w
    have := r.bounds _ _ t;have := l.bounds _ _ w
    grind
  · exact r.step _ _ _ _ t w

theorem Stretch.join (l : Stretch a b c d A B) (r : Stretch b e d f C D) :
    Stretch a e c f (A∪C) (B∪D) := by
  obtain ⟨p,h,s,t⟩ := l
  obtain ⟨q,g,m,n⟩ := r
  refine ⟨_,h.join g,(s.mono (fun _ _ _ _ v => .inl v)).join
    (m.mono (fun _ _ _ _ v => .inr v)),?_⟩
  intro x z
  rw [divide _ _ (h.bounds _ _ h.finish).1 (g.bounds _ _ g.start).2,
    divide _ _ (h.start_le h.finish).1 (g.end_le g.start).1]
  exact ((t x z).mono (fun _ _ _ _ v => .inl v)).join
    ((n x z).mono (fun _ _ _ _ v => .inr v))

def close (a b : ℝ) := Gate.bridge 0 a b ∪ Gate.bridge 2 a b

theorem Stretch.close (l : Stretch a b c d A B) :
    Iso (A∪Warp.close a b) (B∪Warp.close c d) := by
  obtain ⟨p,h,s,t⟩ := l
  have bridge (x : ℝ) : Wires .Y (graph p) (Gate.bridge x a b) (Gate.bridge x c d) := by
    apply Wires.join
    · apply Wires.join
      · apply Wires.Y
        intro r _ _
        simp only [stay]
        exact h.start
      · exact t x 2
    · apply Wires.Y
      intro r _ _
      simp only [stay]
      exact h.finish
  exact (s.join ((bridge 0).join (bridge 2))).iso fun _ _ => h.step

end
end HardPetal.Warp
