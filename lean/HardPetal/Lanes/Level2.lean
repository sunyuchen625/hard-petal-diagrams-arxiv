import HardPetal.Lanes.Level1

namespace HardPetal.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def h2_9 : Data :=
  ⟨laneHints% "2_9_out0.bin", laneHints% "2_9_out1.bin",
   laneHints% "2_9_out2.bin", laneHints% "2_9_out3.bin",
   laneHints% "2_9_in0.bin", laneHints% "2_9_in1.bin",
   laneHints% "2_9_in2.bin", laneHints% "2_9_in3.bin",
   laneHints% "2_9_in4.bin"⟩

theorem p2_9 : Page t2_9 9 (blank 7) t2_11 (blank 7) false := by
  refine page h2_9 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    decide +kernel

private noncomputable def h2_11 : Data :=
  ⟨laneHints% "2_11_out0.bin", laneHints% "2_11_out1.bin",
   laneHints% "2_11_out2.bin", laneHints% "2_11_out3.bin",
   laneHints% "2_11_in0.bin", laneHints% "2_11_in1.bin",
   laneHints% "2_11_in2.bin", laneHints% "2_11_in3.bin",
   laneHints% "2_11_in4.bin"⟩

theorem p2_11 : Page t2_11 11 t2_9 t2_13 t1_9 false := by
  refine page h2_11 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    decide +kernel

theorem g2_11 : Grows t1_9 t2_11 :=
  insertion_spec (path := laneRoute% "2_11_insert.bin") (by decide +kernel)

private noncomputable def h2_13 : Data :=
  ⟨laneHints% "2_13_out0.bin", laneHints% "2_13_out1.bin",
   laneHints% "2_13_out2.bin", laneHints% "2_13_out3.bin",
   laneHints% "2_13_in0.bin", laneHints% "2_13_in1.bin",
   laneHints% "2_13_in2.bin", laneHints% "2_13_in3.bin",
   laneHints% "2_13_in4.bin"⟩

theorem p2_13 : Page t2_13 13 t2_11 (blank 15) t1_11 false := by
  refine page h2_13 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?oe₀ ?ox₀ ?_ ?_ ?_ ?_ ?_
  case oe₀ => refine shard ?_ ?_ <;> decide +kernel
  case ox₀ =>
    refine shard ?_ (shard ?_ (shard ?_ (shard ?_ (?_)))) <;> decide +kernel
  all_goals decide +kernel

theorem g2_13 : Grows t1_11 t2_13 :=
  insertion_spec (path := laneRoute% "2_13_insert.bin") (by decide +kernel)

end HardPetal.Lanes
