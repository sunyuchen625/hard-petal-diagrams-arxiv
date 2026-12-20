import HardPetal.Lanes.Level2

namespace HardPetal.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def h3_7 : Data :=
  ⟨laneHints% "3_7_out0.bin", laneHints% "3_7_out1.bin",
   laneHints% "3_7_out2.bin", laneHints% "3_7_out3.bin",
   laneHints% "3_7_in0.bin", laneHints% "3_7_in1.bin",
   laneHints% "3_7_in2.bin", laneHints% "3_7_in3.bin",
   laneHints% "3_7_in4.bin"⟩

theorem p3_7 : Page t3_7 7 (blank 5) t3_9 (blank 5) false := by
  refine page h3_7 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    decide +kernel

private noncomputable def h3_9 : Data :=
  ⟨laneHints% "3_9_out0.bin", laneHints% "3_9_out1.bin",
   laneHints% "3_9_out2.bin", laneHints% "3_9_out3.bin",
   laneHints% "3_9_in0.bin", laneHints% "3_9_in1.bin",
   laneHints% "3_9_in2.bin", laneHints% "3_9_in3.bin",
   laneHints% "3_9_in4.bin"⟩

theorem p3_9 : Page t3_9 9 t3_7 t3_11 (blank 7) false := by
  refine page h3_9 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    decide +kernel

private noncomputable def h3_11 : Data :=
  ⟨laneHints% "3_11_out0.bin", laneHints% "3_11_out1.bin",
   laneHints% "3_11_out2.bin", laneHints% "3_11_out3.bin",
   laneHints% "3_11_in0.bin", laneHints% "3_11_in1.bin",
   laneHints% "3_11_in2.bin", laneHints% "3_11_in3.bin",
   laneHints% "3_11_in4.bin"⟩

theorem p3_11 : Page t3_11 11 t3_9 t3_13 t2_9 false := by
  refine page h3_11 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    decide +kernel

theorem g3_11 : Grows t2_9 t3_11 :=
  insertion_spec (path := laneRoute% "3_11_insert.bin") (by decide +kernel)

private noncomputable def h3_13 : Data :=
  ⟨laneHints% "3_13_out0.bin", laneHints% "3_13_out1.bin",
   laneHints% "3_13_out2.bin", laneHints% "3_13_out3.bin",
   laneHints% "3_13_in0.bin", laneHints% "3_13_in1.bin",
   laneHints% "3_13_in2.bin", laneHints% "3_13_in3.bin",
   laneHints% "3_13_in4.bin"⟩

theorem p3_13 : Page t3_13 13 t3_11 (blank 15) t2_11 false := by
  refine page h3_13 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?oe₀ ?ox₀ ?_ ?_ ?_ ?_ ?_
  case oe₀ => refine shard ?_ ?_ <;> decide +kernel
  case ox₀ =>
    refine shard ?_ (shard ?_ (shard ?_ (shard ?_ (?_)))) <;> decide +kernel
  all_goals decide +kernel

theorem g3_13 : Grows t2_11 t3_13 :=
  insertion_spec (path := laneRoute% "3_13_insert.bin") (by decide +kernel)

end HardPetal.Lanes
