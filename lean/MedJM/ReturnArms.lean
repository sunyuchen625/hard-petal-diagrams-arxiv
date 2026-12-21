import ManuscriptRows

namespace ReturnGrid.Arms
open AmbientTriangle Set
noncomputable section

/-- The positive branch has already straightened the top fold.
In the other branch the horizontal part of the grid up to column
l.o is unchanged. Both lists start at the raised end of the connector. -/
def firstTop (b : Branch) (l : Layout) :=
  edges [⟨if b=.plus then l.last else l.o,l.top,l.h⟩,⟨l.X,l.top,l.h⟩]

def firstBottom (l : Layout) :=
  edges [⟨l.X,3,l.h⟩,⟨l.o,3,l.h⟩,⟨l.o,4,l.h⟩]

def secondTop (l : Layout) :=
  edges [⟨l.p,l.u,l.g⟩,⟨l.p,l.u+1,l.g⟩,⟨l.Y,l.u+1,l.g⟩]

def secondBottom (l : Layout) :=
  edges [⟨l.Y,0,0⟩,⟨l.p,0,0⟩,⟨0,0,0⟩]

def Level (D : Set Space) (E : List Edge) (z : ℤ) :=
  (manuscriptChart.map '' poly E).Nonempty ∧
  ∀ P ∈ manuscriptChart.map '' poly E, P∈manuscriptChart.map '' D ∧ P.2.2=(z:ℝ)

theorem level_of {b : Branch} {l : Layout} {E : List Edge} {z : ℤ}
    (a : E≠[]) (m : ∀ e ∈ E, e.a.z=z ∧ e.b.z=z ∧
      (e∈one b l (finalStage b).one ∨ e∈two b l (finalStage b).two)) :
    Level (diagram b l (finalStage b)) E z := by
  constructor
  · obtain ⟨e,t⟩ := List.exists_mem_of_ne_nil _ a
    exact ⟨_,mem_image_of_mem _ (show point e.a∈poly E from
      ⟨e,t,left_mem_segment ..⟩)⟩
  rintro _ ⟨P,⟨e,h,v⟩,rfl⟩
  obtain ⟨i,j,k⟩ := m e h
  constructor
  · apply mem_image_of_mem
    rcases k with d|d
    · exact .inl (.inr ⟨_,d,v⟩)
    exact .inr ⟨_,d,v⟩
  rw [line,segment_eq_image] at v
  obtain ⟨u,_,rfl⟩ := v
  rw [manuscriptChart_apply]
  simp [point,i,j]
  ring

theorem levels (b : Branch) (l : Layout) :
    let D := diagram b l (finalStage b)
    Level D (firstTop b l) l.h ∧ Level D (firstBottom l) l.h ∧
      Level D (secondTop l) l.g ∧ Level D (secondBottom l) 0 := by
  cases b <;> refine ⟨level_of (by simp [firstTop,edges]) ?_,
    level_of (by simp [firstBottom,edges]) ?_,level_of (by simp [secondTop,edges]) ?_,
    level_of (by simp [secondBottom,edges]) ?_⟩
  all_goals
    intro e t
    simp [firstTop,firstBottom,secondTop,secondBottom,edges] at t
    rcases t with rfl|rfl <;> simp [one,two,finalStage,edges]

/-- The exceptional arm meets the footprint of the second spine
through the actual vertical connector and contains the entire old H₀. -/
theorem footing (b : Branch) (l : Layout) :
    let c : Edge := ⟨⟨l.Y,0,l.g⟩,⟨l.Y,0,0⟩⟩
    let f : Edge := ⟨⟨l.Y,0,0⟩,⟨l.p,0,0⟩⟩
    let h : Edge := ⟨⟨l.p,0,0⟩,⟨0,0,0⟩⟩
    c.a=(outerSpine l false).b ∧ c.b=f.a ∧ f.b=h.a ∧
    secondBottom l=[f,h] ∧
    (two b l (finalStage b).two).drop 6=[c,f,h] := by
  cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end
end ReturnGrid.Arms
