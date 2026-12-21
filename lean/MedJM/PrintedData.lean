import PrintedRead

/- S1 paths transcribed from both editions by cert/article.py. -/
namespace HardPetal.MedJM.S1

def printed : List Line := [
  ⟨gammaWord, [0], 13, 2,
    [.I 3 6 false, .I 7 7 false, .X 10 8 11, .D 10, .X 5 3 6, .D 2, .D 5, .D 4, .D 1, .D 0]⟩,
  ⟨FigureEight.f, [0,2,4,1,6,3,5], 13, 3,
    [.I 6 9 false, .I 10 10 false, .X 8 6 9, .D 5, .I 3 7 true, .X 7 5 8, .D 4, .X 3 1 4, .D 5, .D 4, .R, .R, .R]⟩,
  ⟨(linearWord 3), [0,3,1,4,2], 9, 1,
    [.I 4 0 true, .X 0 1 7, .D 6, .D 5]⟩,
  ⟨(linearWord 4), [0,2,5,1,4,6,3], 13, 2,
    [.I 0 2 true, .I 6 1 false, .X 2 0 3, .X 6 4 11, .D 10, .D 9, .D 3]⟩,
  ⟨(linearWord 5), [0,3,1,5,2,6,4], 13, 2,
    [.I 0 0 true, .R, .X 2 0 3, .D 4, .D 3, .I 5 4 true, .X 5 3 6, .D 7, .D 6, .R]⟩,
  ⟨(linearWord 6), [0,2,7,3,5,1,6,8,4], 17, 5,
    [.I 0 2 true, .I 7 3 true, .X 6 4 15, .D 14, .D 13, .I 12 4 false, .X 5 3 6, .X 8 6 13, .D 12, .D 11, .I 5 2 false, .X 2 0 3, .X 12 0 10, .D 11, .I 2 2 false, .X 0 1 11, .D 10, .R, .D 0]⟩,
  ⟨(linearWord 7), [0,4,8,6,1,5,3,7,2], 17, 3,
    [.I 0 0 true, .R, .X 2 0 3, .D 4, .D 3, .I 7 4 true, .X 5 3 6, .D 7, .D 6, .I 2 0 true, .R, .X 12 0 10, .D 11, .D 9]⟩,
  ⟨(Omega.word 9), [0], 11, 1,
    [.I 2 6 false, .X 6 4 7, .D 3, .X 5 3 6, .D 2, .D 5, .D 2, .D 0]⟩,
  ⟨(Omega.word 11), [0], 13, 1,
    [.I 8 6 false, .X 6 4 7, .D 3, .X 5 3 6, .D 2, .D 5, .D 2, .D 1, .D 0]⟩,
  ⟨(Omega.word 13), [0], 15, 1,
    [.I 8 6 false, .X 6 4 7, .D 3, .X 5 3 6, .D 2, .D 5, .D 2, .D 1, .D 0, .D 0]⟩,
  ⟨(Omega.word 15), [0], 17, 1,
    [.I 9 6 false, .X 6 4 7, .D 3, .X 5 3 6, .D 2, .D 5, .D 2, .D 1, .D 0, .D 2, .D 1]⟩,
  ⟨adams11Word, [0], 13, 2,
    [.I 5 0 true, .X 10 1 7, .D 6, .I 5 1 true, .X 10 2 8, .D 7, .X 2 0 3, .D 4, .D 3, .D 2, .D 1, .D 0]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : printed.length=12 ∧ printed.all Line.matches=true := by
  decide +kernel

theorem records (z : Line) (h : z∈printed) :
    IsPetalWord z.p ∧ Record z.H z.p z.steps z.q z.H z.k ∧
    ReachableWithInsertions z.H z.k z.p z.q ∧ Space.related z.p z.q :=
  Line.reading (List.all_eq_true.mp valid.2 _ h)

end HardPetal.MedJM.S1
