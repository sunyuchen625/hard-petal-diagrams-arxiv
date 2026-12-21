import StrandCross

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}


def labels (D : ℕ) := (List.range (D-1)).reverse

def generator (D j : ℕ) : ℕ :=
  let u := moment D j
  ((Finset.range (D-1)).filter (fun i => track i u < track j u)).card+1

theorem generator_eq (h : j<D-1) : generator D j=1+j := by
  have t : (Finset.range (D-1)).filter
      (fun i => track i (moment D j) < track j (moment D j))=Finset.range j := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,lanes_below]
    omega
  unfold generator
  simp only [t,Finset.card_range,Nat.add_comm]

theorem delta (D : ℕ) :
    (∀ j, j∈labels D ↔ j<D-1) ∧
    (labels D).Pairwise (fun i j => moment D i<moment D j) ∧
    (labels D).map (fun j => (generator D j,true))=Grid.delta D true := by
  refine ⟨fun j => by simp [labels],?_,?_⟩
  · rw [labels,List.pairwise_reverse]
    exact List.Pairwise.imp (fun h => earlier_crossing D h) List.pairwise_lt_range
  simp only [labels,Grid.delta,↓reduceIte,List.range'_eq_map_range,←List.map_reverse,
    List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro j h
  rw [generator_eq (List.mem_range.mp (List.mem_reverse.mp h))]

theorem same_time (D j : ℕ) (t : ℝ) (h : j∈labels D) :
    ∃ x y, y=t+moment D j ∧
      (x,y,0)∈overpass D t ∧ (x,y,1)∈side t true j ∧
      (x,y,0)∈block D t true ∧ (x,y,1)∈block D t true := by
  have a := ((delta D).1 _).mp h
  have p := (crossing (t:=t) a).mpr
    (show t+moment D j=t+moment D j ∧ track j (moment D j)=track j (moment D j) ∧
      (0:ℝ)=0 ∧ (1:ℝ)=1 from ⟨rfl,rfl,rfl,rfl⟩)
  exact ⟨_,_,rfl,p.1,p.2,.inl p.1,.inr (mem_iUnion₂.mpr ⟨j,a,p.2⟩)⟩

end
end HardPetal.Strand
