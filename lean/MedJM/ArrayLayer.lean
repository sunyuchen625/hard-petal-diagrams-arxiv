import ArrayInput
import HardPetal.FigureEightLayers

namespace HardPetal.MedJM.Display
open ReturnGrid


open FigureEight.Layers

theorem early {s : Layer} (v : s∈[s₀,s₁,s₂]) :
    [7,9,11,13].map (countAt s)=0::censusRow s := by
  rw [List.map_cons]
  suffices countAt s 7=0 by rw [this];rfl
  rw [countAt,List.countP_eq_zero]
  intro p t
  have c := (census_members v (Std.HashSet.mem_toList.mp t)).2
  simp at c
  simp only [beq_iff_eq]
  omega

theorem table :
    [s₀,s₁,s₂,s₃,s₄].map (fun s => [7,9,11,13].map (countAt s))=layerRows := by
  have e : [s₀,s₁,s₂].map (fun s => [7,9,11,13].map (countAt s))=
      ([s₀,s₁,s₂].map censusRow).map (0::·) := by
    rw [List.map_map]
    exact List.map_congr_left fun _ h => early h
  rw [census_counts] at e
  change ([s₀,s₁,s₂]++[s₃,s₄]).map _=_
  rw [List.map_append,e]
  change _ ++ [[7,9,11,13].map (countAt s₃),[7,9,11,13].map (countAt s₄)]=_
  rw [third_checked.2.2.2.2.1,fourth_checked.2.2.2.2.1]
  rfl

theorem totals :
    layerRows.flatten.sum=s₀.size+s₁.size+s₂.size+s₃.size+s₄.size ∧
      layerRows.flatten.sum=934491 := by rw [record_count];decide +kernel

end HardPetal.MedJM.Display
