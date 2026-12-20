import HardPetal.LinearFamily

open HardPetal
namespace ArchivedPaths
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem linear15 : ReachableBounded 17 (linearWord 7) [0, 4, 8, 6, 1, 5, 3, 7, 2] := by
  exact reachable_of_verifyTranscriptB 17 (linearWord 7) [0, 4, 8, 6, 1, 5, 3, 7, 2]
    [.tPlus 8 0 true, .cyc 9, .xMove 1 15, .cyc 14, .tMinus, .cyc 1, .cyc 6, .tMinus, .cyc 7, .tPlus 9 3
      true, .cyc 7, .xMove 4 7, .cyc 8, .cyc 2, .tMinus, .cyc 11, .cyc 5, .tMinus, .cyc 6, .tPlus 4 6
      true, .cyc 2, .xMove 7 10, .cyc 11, .cyc 2, .tMinus, .cyc 9, .cyc 8, .tMinus, .cyc 1]
    (by decide +kernel)

theorem linear13 : ReachableBounded 17 (linearWord 6) [0, 2, 7, 3, 5, 1, 6, 8, 4] := by
  exact reachable_of_verifyTranscriptB 17 (linearWord 6) [0, 2, 7, 3, 5, 1, 6, 8, 4]
    [.tPlus 0 2 true, .cyc 2, .tPlus 7 3 true, .cyc 1, .xMove 4 15, .cyc 16, .cyc 5, .tMinus, .cyc 10,
      .cyc 11, .tMinus, .cyc 2, .tPlus 7 2 false, .cyc 7, .xMove 0 3, .cyc 2, .cyc 8, .xMove 0 8, .cyc
      13, .cyc 1, .tMinus, .cyc 12, .cyc 8, .tMinus, .cyc 3, .tPlus 10 6 false, .cyc 11, .xMove 5 8, .cyc
      2, .cyc 1, .xMove 8 11, .cyc 12, .cyc 1, .tMinus, .cyc 10, .tPlus 0 1 false, .cyc 2, .cyc 11, .rot,
      .xMove 0 3, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .cyc 8, .cyc 7,
      .tMinus, .cyc 4, .rot, .cyc 1, .cyc 10, .tMinus, .cyc 3]
    (by decide +kernel)

theorem linear19 : ReachableBounded 21 (linearWord 9) [0, 6, 10, 8, 2, 7, 5, 9, 3, 1, 4] := by
  exact reachable_of_verifyTranscriptB 21 (linearWord 9) [0, 6, 10, 8, 2, 7, 5, 9, 3, 1, 4]
    [.tPlus 10 0 true, .cyc 11, .xMove 1 19, .cyc 18, .tMinus, .cyc 1, .cyc 8, .tMinus, .cyc 9, .tPlus 11
      3 true, .cyc 9, .xMove 4 7, .cyc 10, .cyc 2, .tMinus, .cyc 15, .cyc 7, .tMinus, .cyc 8, .tPlus 4 6
      true, .cyc 2, .xMove 7 10, .cyc 15, .cyc 2, .tMinus, .cyc 13, .cyc 10, .tMinus, .cyc 3, .tPlus 12 9
      true, .cyc 10, .xMove 10 13, .cyc 5, .cyc 10, .tMinus, .cyc 3, .tPlus 10 2 true, .xMove 1 13, .cyc
      4, .tMinus, .cyc 9, .cyc 10, .tMinus, .cyc 1]
    (by decide +kernel)

theorem linear17 : ReachableBounded 21 (linearWord 8) [0, 4, 9, 5, 7, 2, 8, 10, 6, 1, 3] := by
  exact reachable_of_verifyTranscriptB 21 (linearWord 8) [0, 4, 9, 5, 7, 2, 8, 10, 6, 1, 3]
    [.tPlus 0 2 true, .cyc 2, .tPlus 9 3 true, .cyc 1, .xMove 4 19, .cyc 20, .cyc 7, .tMinus, .cyc 12,
      .cyc 15, .tMinus, .cyc 2, .tPlus 9 2 false, .cyc 9, .xMove 0 3, .cyc 2, .cyc 10, .xMove 0 8, .cyc
      17, .cyc 1, .tMinus, .cyc 16, .cyc 10, .tMinus, .cyc 5, .tPlus 13 7 false, .cyc 13, .xMove 5 8,
      .cyc 4, .cyc 8, .xMove 2 5, .cyc 9, .cyc 7, .tMinus, .cyc 8, .tPlus 6 4 false, .cyc 6, .xMove 2 5,
      .cyc 11, .cyc 1, .xMove 0 2, .cyc 8, .cyc 10, .xMove 0 10, .cyc 15, .cyc 1, .tMinus, .cyc 14, .cyc
      8, .tMinus, .cyc 5, .tPlus 8 1 false, .cyc 9, .xMove 0 3, .cyc 14, .cyc 13, .tMinus, .tPlus 11 1
      false, .cyc 1, .xMove 2 5, .cyc 14, .cyc 5, .tMinus, .cyc 8, .cyc 11, .tMinus]
    (by decide +kernel)

theorem linear23 : ReachableBounded 25 (linearWord 11) [0, 6, 12, 8, 11, 9, 2, 7, 5, 10, 3, 1, 4] := by
  exact reachable_of_verifyTranscriptB 25 (linearWord 11) [0, 6, 12, 8, 11, 9, 2, 7, 5, 10, 3, 1, 4]
    [.tPlus 12 0 true, .cyc 13, .xMove 1 23, .cyc 22, .tMinus, .cyc 1, .cyc 10, .tMinus, .cyc 11, .tPlus
      13 3 true, .cyc 11, .xMove 4 7, .cyc 12, .cyc 2, .tMinus, .cyc 19, .cyc 9, .tMinus, .cyc 10, .tPlus
      4 6 true, .cyc 2, .xMove 7 10, .cyc 19, .cyc 2, .tMinus, .cyc 17, .cyc 12, .tMinus, .cyc 5, .tPlus
      6 12 true, .cyc 7, .xMove 10 13, .cyc 12, .cyc 4, .tMinus, .cyc 13, .tPlus 6 7 true, .cyc 2, .xMove
      8 11, .cyc 17, .cyc 14, .tMinus, .cyc 3, .cyc 4, .tMinus, .cyc 11, .tPlus 14 11 true, .cyc 12,
      .xMove 12 15, .cyc 5, .cyc 12, .tMinus, .cyc 3, .tPlus 12 2 true, .xMove 1 15, .cyc 6, .tMinus,
      .cyc 9, .cyc 12, .tMinus, .cyc 1]
    (by decide +kernel)

theorem linear21 : ReachableBounded 25 (linearWord 10) [0, 2, 10, 12, 8, 3, 5, 1, 6, 11, 7, 9, 4] := by
  exact reachable_of_verifyTranscriptB 25 (linearWord 10) [0, 2, 10, 12, 8, 3, 5, 1, 6, 11, 7, 9, 4]
    [.tPlus 0 2 true, .cyc 2, .tPlus 11 3 true, .cyc 1, .xMove 4 23, .cyc 24, .cyc 9, .tMinus, .cyc 14,
      .cyc 19, .tMinus, .cyc 2, .tPlus 11 2 false, .cyc 11, .xMove 0 3, .cyc 2, .cyc 12, .xMove 0 8, .cyc
      21, .cyc 1, .tMinus, .cyc 20, .cyc 12, .tMinus, .cyc 7, .tPlus 17 7 false, .cyc 17, .xMove 5 8,
      .cyc 4, .cyc 10, .xMove 2 5, .cyc 11, .cyc 9, .tMinus, .cyc 10, .tPlus 8 4 false, .cyc 8, .xMove 2
      5, .cyc 13, .cyc 1, .xMove 0 2, .cyc 10, .cyc 12, .xMove 0 10, .cyc 19, .cyc 1, .tMinus, .cyc 18,
      .cyc 10, .tMinus, .cyc 7, .tPlus 4 3 true, .cyc 11, .rot, .xMove 0 3, .rot, .rot, .rot, .rot, .rot,
      .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .cyc 14, .cyc 12,
      .xMove 1 4, .cyc 7, .cyc 18, .tMinus, .cyc 4, .tPlus 1 16 false, .cyc 1, .xMove 10 17, .cyc 18,
      .cyc 11, .tMinus, .cyc 6, .cyc 3, .tMinus, .cyc 12, .tPlus 7 2 false, .cyc 7, .xMove 0 3, .cyc 2,
      .cyc 10, .xMove 0 14, .cyc 15, .cyc 1, .tMinus, .cyc 14, .tPlus 0 1 false, .cyc 2, .cyc 15, .rot,
      .xMove 0 3, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot,
      .rot, .rot, .cyc 10, .cyc 9, .tMinus, .cyc 6, .rot, .cyc 1, .cyc 14, .tMinus, .cyc 5]
    (by decide +kernel)

theorem linear27 : ReachableBounded 29 (linearWord 13) [0, 4, 14, 7, 13, 9, 12, 10, 1, 5, 3, 8, 6, 11, 2] := by
  exact reachable_of_verifyTranscriptB 29 (linearWord 13) [0, 4, 14, 7, 13, 9, 12, 10, 1, 5, 3, 8, 6, 11, 2]
    [.tPlus 14 0 true, .cyc 15, .xMove 1 27, .cyc 26, .tMinus, .cyc 1, .cyc 12, .tMinus, .cyc 13, .tPlus
      15 3 true, .cyc 13, .xMove 4 7, .cyc 14, .cyc 2, .tMinus, .cyc 23, .cyc 11, .tMinus, .cyc 12,
      .tPlus 4 6 true, .cyc 2, .xMove 7 10, .cyc 23, .cyc 2, .tMinus, .cyc 21, .cyc 14, .tMinus, .cyc 7,
      .tPlus 16 9 true, .cyc 14, .xMove 10 13, .cyc 9, .cyc 5, .tMinus, .cyc 16, .cyc 12, .tMinus, .cyc
      7, .tPlus 13 15 false, .cyc 5, .xMove 11 14, .cyc 16, .cyc 17, .xMove 13 16, .cyc 4, .cyc 12,
      .tMinus, .cyc 7, .tPlus 15 13 true, .cyc 15, .xMove 12 15, .cyc 6, .cyc 12, .xMove 15 18, .cyc 9,
      .cyc 18, .tMinus, .cyc 1, .tPlus 1 16 true, .cyc 14, .rot, .xMove 0 18, .rot, .rot, .rot, .rot,
      .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot,
      .cyc 16, .tMinus, .cyc 9, .rot, .cyc 1, .cyc 18, .tMinus, .cyc 9, .tPlus 13 7 true, .cyc 13, .xMove
      6 9, .cyc 6, .cyc 6, .xMove 9 12, .cyc 13, .cyc 5, .tMinus, .cyc 12, .tPlus 6 9 true, .cyc 4,
      .xMove 10 13, .cyc 15, .cyc 4, .tMinus, .cyc 13, .tPlus 8 10 true, .cyc 4, .xMove 11 14, .cyc 15,
      .cyc 16, .tMinus, .cyc 1, .cyc 6, .tMinus, .cyc 9]
    (by decide +kernel)

theorem linear25 : ReachableBounded 29 (linearWord 12) [0, 4, 1, 3, 12, 14, 10, 5, 7, 2, 8, 13, 9, 11, 6] := by
  exact reachable_of_verifyTranscriptB 29 (linearWord 12) [0, 4, 1, 3, 12, 14, 10, 5, 7, 2, 8, 13, 9, 11, 6]
    [.tPlus 0 2 true, .cyc 2, .tPlus 13 3 true, .cyc 1, .xMove 4 27, .cyc 28, .cyc 11, .tMinus, .cyc 16,
      .cyc 23, .tMinus, .cyc 2, .tPlus 13 2 false, .cyc 13, .xMove 0 3, .cyc 2, .cyc 14, .xMove 0 8, .cyc
      25, .cyc 1, .tMinus, .cyc 24, .cyc 14, .tMinus, .cyc 9, .tPlus 21 7 false, .cyc 21, .xMove 5 8,
      .cyc 4, .cyc 12, .xMove 2 5, .cyc 13, .cyc 11, .tMinus, .cyc 12, .tPlus 10 4 false, .cyc 10, .xMove
      2 5, .cyc 15, .cyc 1, .xMove 0 2, .cyc 12, .cyc 14, .xMove 0 10, .cyc 23, .cyc 1, .tMinus, .cyc 22,
      .cyc 12, .tMinus, .cyc 9, .tPlus 6 3 true, .cyc 13, .rot, .xMove 0 3, .rot, .rot, .rot, .rot, .rot,
      .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot,
      .rot, .cyc 18, .cyc 14, .xMove 1 4, .cyc 9, .cyc 22, .tMinus, .cyc 4, .tPlus 1 20 false, .cyc 1,
      .xMove 10 21, .cyc 22, .cyc 13, .tMinus, .cyc 8, .cyc 3, .tMinus, .cyc 16, .tPlus 9 2 false, .cyc
      9, .xMove 0 3, .cyc 2, .cyc 12, .xMove 0 18, .cyc 19, .cyc 1, .tMinus, .cyc 18, .tPlus 0 1 false,
      .cyc 2, .cyc 19, .rot, .xMove 0 3, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot,
      .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .cyc 12, .cyc 4, .rot, .xMove 0 15,
      .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot,
      .rot, .rot, .rot, .rot, .cyc 7, .cyc 11, .tMinus, .cyc 8, .cyc 1, .tMinus, .cyc 16, .tPlus 0 14
      false, .cyc 2, .cyc 1, .rot, .xMove 0 16, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot,
      .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .cyc 7, .cyc 11, .tMinus, .cyc 6, .tPlus 11 3
      false, .cyc 7, .rot, .xMove 0 3, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot,
      .rot, .rot, .rot, .rot, .rot, .rot, .rot, .cyc 3, .cyc 9, .tMinus, .cyc 8, .rot, .cyc 16, .tMinus,
      .cyc 13]
    (by decide +kernel)

theorem linear29 : ReachableBounded 33 (linearWord 14) [0, 2, 14, 10, 12, 3, 8, 4, 6, 1, 13, 15, 11, 16, 7, 9, 5] := by
  exact reachable_of_verifyTranscriptB 33 (linearWord 14) [0, 2, 14, 10, 12, 3, 8, 4, 6, 1, 13, 15, 11, 16, 7, 9, 5]
    [.tPlus 0 2 true, .cyc 2, .tPlus 15 3 true, .cyc 1, .xMove 4 31, .cyc 32, .cyc 13, .tMinus, .cyc 18,
      .cyc 27, .tMinus, .cyc 2, .tPlus 15 2 false, .cyc 15, .xMove 0 3, .cyc 2, .cyc 16, .xMove 0 8, .cyc
      29, .cyc 1, .tMinus, .cyc 28, .cyc 16, .tMinus, .cyc 11, .tPlus 25 7 false, .cyc 25, .xMove 5 8,
      .cyc 4, .cyc 14, .xMove 2 5, .cyc 15, .cyc 13, .tMinus, .cyc 14, .tPlus 12 4 false, .cyc 12, .xMove
      2 5, .cyc 17, .cyc 1, .xMove 0 2, .cyc 14, .cyc 16, .xMove 0 10, .cyc 27, .cyc 1, .tMinus, .cyc 26,
      .cyc 14, .tMinus, .cyc 11, .tPlus 8 3 true, .cyc 15, .rot, .xMove 0 3, .rot, .rot, .rot, .rot,
      .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot,
      .rot, .rot, .rot, .rot, .rot, .rot, .cyc 22, .cyc 16, .xMove 1 4, .cyc 11, .cyc 26, .tMinus, .cyc
      4, .tPlus 1 24 false, .cyc 1, .xMove 10 25, .cyc 26, .cyc 15, .tMinus, .cyc 10, .cyc 3, .tMinus,
      .cyc 20, .tPlus 11 2 false, .cyc 11, .xMove 0 3, .cyc 2, .cyc 14, .xMove 0 22, .cyc 23, .cyc 1,
      .tMinus, .cyc 22, .tPlus 0 1 false, .cyc 2, .cyc 23, .rot, .xMove 0 3, .rot, .rot, .rot, .rot,
      .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot,
      .rot, .rot, .rot, .rot, .cyc 14, .cyc 6, .rot, .xMove 0 15, .rot, .rot, .rot, .rot, .rot, .rot,
      .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot,
      .rot, .rot, .cyc 7, .cyc 13, .tMinus, .cyc 10, .cyc 1, .tMinus, .cyc 20, .tPlus 2 20 true, .cyc 3,
      .xMove 14 21, .cyc 20, .cyc 13, .tMinus, .cyc 8, .tPlus 12 20 false, .cyc 12, .xMove 18 21, .cyc
      11, .cyc 5, .xMove 15 18, .cyc 18, .cyc 4, .tMinus, .cyc 17, .tPlus 11 15 true, .cyc 16, .rot,
      .xMove 0 15, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot,
      .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .cyc 20, .cyc 13, .xMove 15 20, .cyc 10, .cyc 13,
      .xMove 16 19, .cyc 10, .cyc 11, .xMove 15 20, .cyc 12, .cyc 12, .tMinus, .cyc 9, .tPlus 10 15
      false, .cyc 13, .xMove 16 21, .cyc 10, .cyc 13, .xMove 17 20, .cyc 10, .rot, .cyc 1, .cyc 22,
      .tMinus, .cyc 6, .cyc 4, .tMinus, .cyc 15, .tPlus 0 16 false, .cyc 2, .cyc 3, .rot, .xMove 0 18,
      .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot, .rot,
      .rot, .rot, .rot, .rot, .cyc 7, .cyc 20, .tMinus, .cyc 11, .rot, .cyc 18, .tMinus, .cyc 5]
    (by decide +kernel)

theorem perturb4 : ReachableBounded 11 [0, 2, 4, 1, 5, 7, 3, 8, 6] (linearWord 0) := by
  exact reachable_of_verifyTranscriptB 11 [0, 2, 4, 1, 5, 7, 3, 8, 6] (linearWord 0)
    [.tPlus 7 5 false, .cyc 10, .xMove 6 9, .cyc 1, .cyc 9, .tMinus, .cyc 5, .xMove 0 6, .cyc 7, .cyc 4,
      .tMinus, .cyc 3, .cyc 4, .tMinus, .cyc 1, .cyc 1, .tMinus, .cyc 2, .tMinus]
    (by decide +kernel)

theorem perturb6 : ReachableBounded 15 [0, 2, 4, 6, 8, 1, 9, 11, 3, 5, 7, 12, 10] (linearWord 2) := by
  exact reachable_of_verifyTranscriptB 15 [0, 2, 4, 6, 8, 1, 9, 11, 3, 5, 7, 12, 10] (linearWord 2)
    [.tPlus 11 9 false, .cyc 14, .xMove 10 13, .cyc 1, .cyc 13, .tMinus, .cyc 7, .xMove 0 10, .cyc 11,
      .cyc 6, .tMinus, .cyc 5, .cyc 6, .tMinus, .cyc 3, .cyc 1, .tMinus, .cyc 6, .tMinus, .cyc 2]
    (by decide +kernel)

theorem perturb8 : ReachableBounded 19 [0, 2, 4, 6, 8, 10, 12, 1, 13, 15, 3, 5, 7, 9, 11, 16, 14] (linearWord 4) := by
  exact reachable_of_verifyTranscriptB 19 [0, 2, 4, 6, 8, 10, 12, 1, 13, 15, 3, 5, 7, 9, 11, 16, 14] (linearWord 4)
    [.tPlus 15 13 false, .cyc 18, .xMove 14 17, .cyc 1, .cyc 17, .tMinus, .cyc 9, .xMove 0 14, .cyc 15,
      .cyc 8, .tMinus, .cyc 7, .cyc 8, .tMinus, .cyc 5, .cyc 1, .tMinus, .cyc 10, .tMinus, .cyc 4]
    (by decide +kernel)

theorem continued8 : ReachableBounded 19 [0, 2, 4, 6, 8, 10, 12, 1, 13, 15, 3, 5, 7, 9, 11, 16, 14] [0, 2, 5, 1, 4, 6, 3] :=
  perturb8.trans (ReachableBounded.mono (by decide) L9_reduces)

theorem perturb10 : ReachableBounded 23 [0, 2, 4, 6, 8, 10, 12, 14, 16, 1, 17, 19, 3, 5, 7, 9, 11, 13, 15, 20, 18] (linearWord 6) := by
  exact reachable_of_verifyTranscriptB 23 [0, 2, 4, 6, 8, 10, 12, 14, 16, 1, 17, 19, 3, 5, 7, 9, 11, 13, 15, 20, 18] (linearWord 6)
    [.tPlus 19 17 false, .cyc 22, .xMove 18 21, .cyc 1, .cyc 21, .tMinus, .cyc 11, .xMove 0 18, .cyc 19,
      .cyc 10, .tMinus, .cyc 9, .cyc 10, .tMinus, .cyc 7, .cyc 1, .tMinus, .cyc 14, .tMinus, .cyc 6]
    (by decide +kernel)

theorem continued10 : ReachableBounded 23 [0, 2, 4, 6, 8, 10, 12, 14, 16, 1, 17, 19, 3, 5, 7, 9, 11, 13, 15, 20, 18] [0, 2, 7, 3, 5, 1, 6, 8, 4] :=
  perturb10.trans (ReachableBounded.mono (by decide) linear13)

theorem perturb12 : ReachableBounded 27 [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 1, 21, 23, 3, 5, 7, 9, 11, 13, 15, 17, 19, 24, 22] (linearWord 8) := by
  exact reachable_of_verifyTranscriptB 27 [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 1, 21, 23, 3, 5, 7, 9, 11, 13, 15, 17, 19, 24, 22] (linearWord 8)
    [.tPlus 23 21 false, .cyc 26, .xMove 22 25, .cyc 1, .cyc 25, .tMinus, .cyc 13, .xMove 0 22, .cyc 23,
      .cyc 12, .tMinus, .cyc 11, .cyc 12, .tMinus, .cyc 9, .cyc 1, .tMinus, .cyc 18, .tMinus, .cyc 8]
    (by decide +kernel)

theorem continued12 : ReachableBounded 27 [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 1, 21, 23, 3, 5, 7, 9, 11, 13, 15, 17, 19, 24, 22] [0, 4, 9, 5, 7, 2, 8, 10, 6, 1, 3] :=
  perturb12.trans (ReachableBounded.mono (by decide) linear17)

theorem perturb14 : ReachableBounded 31 [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 1, 25, 27, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 28, 26] (linearWord 10) := by
  exact reachable_of_verifyTranscriptB 31 [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 1, 25, 27, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 28, 26] (linearWord 10)
    [.tPlus 27 25 false, .cyc 30, .xMove 26 29, .cyc 1, .cyc 29, .tMinus, .cyc 15, .xMove 0 26, .cyc 27,
      .cyc 14, .tMinus, .cyc 13, .cyc 14, .tMinus, .cyc 11, .cyc 1, .tMinus, .cyc 22, .tMinus, .cyc 10]
    (by decide +kernel)

theorem continued14 : ReachableBounded 31 [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 1, 25, 27, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 28, 26] [0, 2, 10, 12, 8, 3, 5, 1, 6, 11, 7, 9, 4] :=
  perturb14.trans (ReachableBounded.mono (by decide) linear21)

theorem perturb16 : ReachableBounded 35 [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 1, 29, 31, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 32, 30] (linearWord 12) := by
  exact reachable_of_verifyTranscriptB 35 [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 1, 29, 31, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 32, 30] (linearWord 12)
    [.tPlus 31 29 false, .cyc 34, .xMove 30 33, .cyc 1, .cyc 33, .tMinus, .cyc 17, .xMove 0 30, .cyc 31,
      .cyc 16, .tMinus, .cyc 15, .cyc 16, .tMinus, .cyc 13, .cyc 1, .tMinus, .cyc 26, .tMinus, .cyc 12]
    (by decide +kernel)

theorem continued16 : ReachableBounded 35 [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 1, 29, 31, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 32, 30] [0, 4, 1, 3, 12, 14, 10, 5, 7, 2, 8, 13, 9, 11, 6] :=
  perturb16.trans (ReachableBounded.mono (by decide) linear25)

theorem perturb18 : ReachableBounded 39 [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 1, 33, 35, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 36, 34] (linearWord 14) := by
  exact reachable_of_verifyTranscriptB 39 [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 1, 33, 35, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 36, 34] (linearWord 14)
    [.tPlus 35 33 false, .cyc 38, .xMove 34 37, .cyc 1, .cyc 37, .tMinus, .cyc 19, .xMove 0 34, .cyc 35,
      .cyc 18, .tMinus, .cyc 17, .cyc 18, .tMinus, .cyc 15, .cyc 1, .tMinus, .cyc 30, .tMinus, .cyc 14]
    (by decide +kernel)

theorem continued18 : ReachableBounded 39 [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 1, 33, 35, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 36, 34] [0, 2, 14, 10, 12, 3, 8, 4, 6, 1, 13, 15, 11, 16, 7, 9, 5] :=
  perturb18.trans (ReachableBounded.mono (by decide) linear29)

#print axioms linear15
#print axioms linear13
#print axioms linear19
#print axioms linear17
#print axioms linear23
#print axioms linear21
#print axioms linear27
#print axioms linear25
#print axioms linear29
#print axioms perturb4
#print axioms perturb6
#print axioms perturb8
#print axioms continued8
#print axioms perturb10
#print axioms continued10
#print axioms perturb12
#print axioms continued12
#print axioms perturb14
#print axioms continued14
#print axioms perturb16
#print axioms continued16
#print axioms perturb18
#print axioms continued18

end ArchivedPaths
