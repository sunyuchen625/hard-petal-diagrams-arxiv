import HardPetal.Lanes.Level3

namespace HardPetal.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def h4_7 : Data :=
  ⟨laneHints% "4_7_out0.bin", laneHints% "4_7_out1.bin",
   laneHints% "4_7_out2.bin", laneHints% "4_7_out3.bin",
   laneHints% "4_7_in0.bin", laneHints% "4_7_in1.bin",
   laneHints% "4_7_in2.bin", laneHints% "4_7_in3.bin",
   laneHints% "4_7_in4.bin"⟩

theorem p4_7 : Page t4_7 7 (blank 5) t4_9 (blank 5) false := by
  refine page h4_7 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    decide +kernel

private noncomputable def h4_9 : Data :=
  ⟨laneHints% "4_9_out0.bin", laneHints% "4_9_out1.bin",
   laneHints% "4_9_out2.bin", laneHints% "4_9_out3.bin",
   laneHints% "4_9_in0.bin", laneHints% "4_9_in1.bin",
   laneHints% "4_9_in2.bin", laneHints% "4_9_in3.bin",
   laneHints% "4_9_in4.bin"⟩

theorem p4_9 : Page t4_9 9 t4_7 t4_11 t3_7 false := by
  refine page h4_9 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    decide +kernel

theorem g4_9 : Grows t3_7 t4_9 :=
  insertion_spec (path := laneRoute% "4_9_insert.bin") (by decide +kernel)

private noncomputable def h4_11 : Data :=
  ⟨laneHints% "4_11_out0.bin", laneHints% "4_11_out1.bin",
   laneHints% "4_11_out2.bin", laneHints% "4_11_out3.bin",
   laneHints% "4_11_in0.bin", laneHints% "4_11_in1.bin",
   laneHints% "4_11_in2.bin", laneHints% "4_11_in3.bin",
   laneHints% "4_11_in4.bin"⟩

theorem p4_11 : Page t4_11 11 t4_9 t4_13 t3_9 false := by
  refine page h4_11 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?oe₀ ?ox₀ ?_ ?_ ?_ ?_ ?_
  case oe₀ => refine shard ?_ ?_ <;> decide +kernel
  case ox₀ =>
    refine shard ?_ (shard ?_ (shard ?_ (?_))) <;> decide +kernel
  all_goals decide +kernel

theorem g4_11 : Grows t3_9 t4_11 :=
  insertion_spec (path := laneRoute% "4_11_insert.bin") (by decide +kernel)

private noncomputable def h4_13 : Data :=
  ⟨laneHints% "4_13_out0.bin", laneHints% "4_13_out1.bin",
   laneHints% "4_13_out2.bin", laneHints% "4_13_out3.bin",
   laneHints% "4_13_in0.bin", laneHints% "4_13_in1.bin",
   laneHints% "4_13_in2.bin", laneHints% "4_13_in3.bin",
   laneHints% "4_13_in4.bin"⟩

theorem p4_13 : Page t4_13 13 t4_11 (blank 15) t3_11 false := by
  refine page h4_13 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?oe₀ ?ox₀ ?_ ?_ ?_ ?_ ?_
  case oe₀ => refine shard ?_ ?_ <;> decide +kernel
  case ox₀ =>
    refine shard ?_ (shard ?_ (shard ?_ (shard ?_ (shard ?_ (?_))))) <;> decide +kernel
  all_goals decide +kernel

theorem g4_13 : Grows t3_11 t4_13 :=
  insertion_spec (path := laneRoute% "4_13_insert.bin") (by decide +kernel)

end HardPetal.Lanes
