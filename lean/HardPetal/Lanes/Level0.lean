import HardPetal.Lanes.Tables

namespace HardPetal.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private noncomputable def h0_9 : Data :=
  ⟨laneHints% "0_9_out0.bin", laneHints% "0_9_out1.bin",
   laneHints% "0_9_out2.bin", laneHints% "0_9_out3.bin",
   laneHints% "0_9_in0.bin", laneHints% "0_9_in1.bin",
   laneHints% "0_9_in2.bin", laneHints% "0_9_in3.bin",
   laneHints% "0_9_in4.bin"⟩

theorem p0_9 : Page t0_9 9 (blank 7) (blank 11) (blank 7) true := by
  refine page h0_9 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    decide +kernel

end HardPetal.Lanes
