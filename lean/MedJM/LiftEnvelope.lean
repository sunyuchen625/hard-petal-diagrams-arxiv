import LiftFibre

namespace HardPetal.Vertical
noncomputable section

/-- Points of a subdivided projection with both height assignments. -/
def Trace (l : List Strip) (p : Mark) := ∃ e∈l, On e p
def Ordered (l : List Strip) := ∀ p q, Trace l p → Trace l q → Order p q

theorem trace_cons {l : List Strip} {e : Strip} {p : Mark} :
    Trace (e::l) p ↔ On e p ∨ Trace l p := by
  simp [Trace]

/-- A minimum of separators majorizes one edge and minorizes the
entire graph. The minimum equals the required height along this edge. -/
theorem single {e : Strip} (self : Compatible e e) {l : List Strip}
    (h : ∀ f∈l, Compatible e f) :
    ∃ g : Fibre, (∀ p, On e p → p.h≤g.value p) ∧ (∀ q, Trace l q → g.value q≤q.h) := by
  induction l with
  | nil =>
    obtain ⟨u,v,_⟩ := separates self
    exact ⟨Fibre.ofPlane u,fun p hp => by rw [Fibre.ofPlane_val]; exact v p hp,by simp [Trace]⟩
  | cons f l ih =>
    obtain ⟨u,lo,hi⟩ := separates (h f List.mem_cons_self)
    obtain ⟨g,left,right⟩ := ih fun x m => h x (List.mem_cons_of_mem _ m)
    refine ⟨(Fibre.ofPlane u).lower g,?_,?_⟩
    · intro p hp
      change p.h ≤ min ((Fibre.ofPlane u).value p) (g.value p)
      rw [Fibre.ofPlane_val]
      exact le_min (lo p hp) (left p hp)
    · intro p hp
      change min ((Fibre.ofPlane u).value p) (g.value p) ≤ p.h
      rw [Fibre.ofPlane_val]
      rcases trace_cons.mp hp with m|m
      · exact min_le_of_left_le (hi p m)
      · exact min_le_of_right_le (right p m)

/-- Taking a maximum over the edges gives agreement everywhere,
including all interior points of collinear projections. -/
theorem envelope {l : List Strip} (h : Ordered l) :
    ∃ g : Fibre, ∀ p, Trace l p → g.value p=p.h := by
  have minor (e : Strip) (m : e∈l) :
      ∃ g : Fibre, (∀ p, On e p → p.h≤g.value p) ∧ (∀ p, Trace l p → g.value p≤p.h) := by
    have pair (f : Strip) (n : f∈l) : Compatible e f :=
      fun p q u v => h p q ⟨e,m,u⟩ ⟨f,n,v⟩
    exact single (pair e m) pair
  cases l with
  | nil => exact ⟨Fibre.ident,by simp [Trace]⟩
  | cons x l =>
    obtain ⟨start,left,right⟩ := minor x List.mem_cons_self
    have aux (k : List Strip) (i : k ⊆ x::l) :
        ∃ g : Fibre, (∀ p, Trace (x::k) p → p.h≤g.value p) ∧
          (∀ p, Trace (x::l) p → g.value p≤p.h) := by
      induction k with
      | nil =>
        refine ⟨start,fun p hp => left p ?_,right⟩
        simpa [Trace] using hp
      | cons y k ih =>
        obtain ⟨u,le,ri⟩ := minor y (i List.mem_cons_self)
        obtain ⟨v,lo,hi⟩ := ih fun _ m => i (List.mem_cons_of_mem _ m)
        refine ⟨u.upper v,?_,?_⟩
        · intro p hp
          change p.h ≤ max (u.value p) (v.value p)
          rcases trace_cons.mp hp with m|m
          · exact le_max_of_le_right (lo p (trace_cons.mpr (.inl m)))
          rcases trace_cons.mp m with m|m
          · exact le_max_of_le_left (le p m)
          · exact le_max_of_le_right (lo p (trace_cons.mpr (.inr m)))
        · exact fun p hp => max_le (ri p hp) (hi p hp)
    obtain ⟨g,lo,hi⟩ := aux l (fun _ m => List.mem_cons_of_mem _ m)
    exact ⟨g,fun p hp => le_antisymm (hi p hp) (lo p hp)⟩

end
end HardPetal.Vertical
