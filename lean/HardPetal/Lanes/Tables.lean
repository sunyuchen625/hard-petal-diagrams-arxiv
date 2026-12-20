import HardPetal.Lanes.Leaf

namespace HardPetal.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def t0_9 : Table := laneTable% "0_9_table.bin"

noncomputable def t1_9 : Table := laneTable% "1_9_table.bin"
noncomputable def t1_11 : Table := laneTable% "1_11_table.bin"

noncomputable def t2_9 : Table := laneTable% "2_9_table.bin"
noncomputable def t2_11 : Table := laneTable% "2_11_table.bin"
noncomputable def t2_13 : Table := laneTable% "2_13_table.bin"

noncomputable def t3_7 : Table := laneTable% "3_7_table.bin"
noncomputable def t3_9 : Table := laneTable% "3_9_table.bin"
noncomputable def t3_11 : Table := laneTable% "3_11_table.bin"
noncomputable def t3_13 : Table := laneTable% "3_13_table.bin"

noncomputable def t4_7 : Table := laneTable% "4_7_table.bin"
noncomputable def t4_9 : Table := laneTable% "4_9_table.bin"
noncomputable def t4_11 : Table := laneTable% "4_11_table.bin"
noncomputable def t4_13 : Table := laneTable% "4_13_table.bin"

end HardPetal.Lanes
