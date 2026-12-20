import HardPetal.Lanes.Level4
import HardPetal.Lanes.Worklist

namespace HardPetal.Lanes
open FigureEight
set_option maxHeartbeats 1000000

/-! Bind the numeric tables to the four length classes in S1. -/

noncomputable def b0 : Book := ⟨blank 7, t0_9, blank 11, blank 13⟩

theorem c0 : Certified b0 emptyBook true :=
  ⟨empty_page 6 _ _ _ _, p0_9, empty_page 10 _ _ _ _, empty_page 12 _ _ _ _⟩

noncomputable def b1 : Book := ⟨blank 7, t1_9, t1_11, blank 13⟩

theorem c1 : Certified b1 b0 false :=
  ⟨empty_page 6 _ _ _ _, p1_9, p1_11, empty_page 12 _ _ _ _⟩

theorem l1 : Linked b0 b1 :=
  ⟨(by simp [Grows,b0]), g1_11, (by simp [Grows,b0])⟩

noncomputable def b2 : Book := ⟨blank 7, t2_9, t2_11, t2_13⟩

theorem c2 : Certified b2 b1 false :=
  ⟨empty_page 6 _ _ _ _, p2_9, p2_11, p2_13⟩

theorem l2 : Linked b1 b2 :=
  ⟨(by simp [Grows,b1]), g2_11, g2_13⟩

noncomputable def b3 : Book := ⟨t3_7, t3_9, t3_11, t3_13⟩

theorem c3 : Certified b3 b2 false :=
  ⟨p3_7, p3_9, p3_11, p3_13⟩

theorem l3 : Linked b2 b3 :=
  ⟨(by simp [Grows,b2]), g3_11, g3_13⟩

noncomputable def b4 : Book := ⟨t4_7, t4_9, t4_11, t4_13⟩

theorem c4 : Certified b4 b3 false :=
  ⟨p4_7, p4_9, p4_11, p4_13⟩

theorem l4 : Linked b3 b4 :=
  ⟨g4_9, g4_11, g4_13⟩

theorem containsSeed : f∈b0.words := by decide +kernel

theorem fuel_bounds :
    b0.size=9 ∧ b1.size=1593 ∧ b2.size=242423 ∧ b3.size=255082 ∧ b4.size=435384 := by
  decide +kernel

end HardPetal.Lanes
