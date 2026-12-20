import HardPetal.Lanes.Level0

namespace HardPetal.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def h1_9 : Data :=
  ⟨laneHints% "1_9_out0.bin", laneHints% "1_9_out1.bin",
   laneHints% "1_9_out2.bin", laneHints% "1_9_out3.bin",
   laneHints% "1_9_in0.bin", laneHints% "1_9_in1.bin",
   laneHints% "1_9_in2.bin", laneHints% "1_9_in3.bin",
   laneHints% "1_9_in4.bin"⟩

theorem p1_9 : Page t1_9 9 (blank 7) t1_11 (blank 7) false := by
  refine page h1_9 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    decide +kernel

private noncomputable def h1_11 : Data :=
  ⟨laneHints% "1_11_out0.bin", laneHints% "1_11_out1.bin",
   laneHints% "1_11_out2.bin", laneHints% "1_11_out3.bin",
   laneHints% "1_11_in0.bin", laneHints% "1_11_in1.bin",
   laneHints% "1_11_in2.bin", laneHints% "1_11_in3.bin",
   laneHints% "1_11_in4.bin"⟩

theorem p1_11 : Page t1_11 11 t1_9 (blank 13) t0_9 false := by
  refine page h1_11 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    decide +kernel

theorem g1_11 : Grows t0_9 t1_11 :=
  insertion_spec (path := laneRoute% "1_11_insert.bin") (by decide +kernel)

end HardPetal.Lanes
