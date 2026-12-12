import ReturnGrid
namespace ReturnGrid
set_option linter.unusedSimpArgs false

theorem tipWitness {k : Int} (hk : 1≤k) (s : Move) :
    let l := layout k s.branch
    (∃ e, rest s l e ∧ ((s.cut l).tips.a=e.a ∨ (s.cut l).tips.a=e.b)) ∧
    (∃ e, rest s l e ∧ ((s.cut l).tips.b=e.a ∨ (s.cut l).tips.b=e.b)) := by
  dsimp only
  cases s with
  | plusLiftTwo =>
    let l := layout k Move.plusLiftTwo.branch
    constructor
    · refine ⟨⟨⟨l.p,l.u,0⟩,⟨l.p,l.u,1⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
    · refine ⟨⟨⟨l.p,0,1⟩,⟨l.p,0,0⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
  | plusExtendTwo =>
    let l := layout k Move.plusExtendTwo.branch
    constructor
    · refine ⟨⟨⟨l.p,l.u,1⟩,⟨l.p,l.u,l.g⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
    · refine ⟨⟨⟨l.p,0,l.g⟩,⟨l.p,0,1⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
  | plusCollarTwo =>
    let l := layout k Move.plusCollarTwo.branch
    constructor
    · refine ⟨⟨⟨l.p,l.u,1⟩,⟨l.p,l.u,l.g⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
    · refine ⟨⟨⟨l.Y,l.u,l.g⟩,⟨l.Y,0,l.g⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
  | plusLiftOne =>
    let l := layout k Move.plusLiftOne.branch
    constructor
    · refine ⟨⟨⟨l.o,l.top,0⟩,⟨l.o,l.top,1⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
    · refine ⟨⟨⟨l.o,4,1⟩,⟨l.o,4,0⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
  | plusExtendOne =>
    let l := layout k Move.plusExtendOne.branch
    constructor
    · refine ⟨⟨⟨l.o,l.top,1⟩,⟨l.o,l.top,l.h⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
    · refine ⟨⟨⟨l.o,4,l.h⟩,⟨l.o,4,1⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
  | plusCollarOne =>
    let l := layout k Move.plusCollarOne.branch
    constructor
    · refine ⟨⟨⟨l.X,l.top,l.h⟩,⟨l.X,4,l.h⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
    · refine ⟨⟨⟨l.o,4,l.h⟩,⟨l.o,4,1⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
  | plusFloor =>
    let l := layout k Move.plusFloor.branch
    constructor
    · refine ⟨⟨⟨l.Y,l.u,l.g⟩,⟨l.Y,0,l.g⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
    · refine ⟨⟨⟨l.p,0,0⟩,⟨0,0,0⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
  | plusCeiling =>
    let l := layout k Move.plusCeiling.branch
    constructor
    · refine ⟨⟨⟨col l.n (l.n-1),8*(l.n-1),1⟩,⟨col l.n (l.n-1),8*(l.n-1)+8,1⟩⟩,Or.inl (Or.inl ⟨l.n-1,?_,?_,Or.inr (Or.inl rfl)⟩),?_⟩ <;> simp [l, layout, Move.branch, Move.cut, inBox, dbl, bt, col,Layout.top] <;> omega
    · refine ⟨⟨⟨l.last,l.top,l.h⟩,⟨l.X,l.top,l.h⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
  | minusLiftOne =>
    let l := layout k Move.minusLiftOne.branch
    constructor
    · refine ⟨⟨⟨l.o,l.top,0⟩,⟨l.o,l.top,1⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
    · refine ⟨⟨⟨l.o,4,1⟩,⟨l.o,4,0⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
  | minusExtendOne =>
    let l := layout k Move.minusExtendOne.branch
    constructor
    · refine ⟨⟨⟨l.o,l.top,1⟩,⟨l.o,l.top,l.h⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
    · refine ⟨⟨⟨l.o,4,l.h⟩,⟨l.o,4,1⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
  | minusCollarOne =>
    let l := layout k Move.minusCollarOne.branch
    constructor
    · refine ⟨⟨⟨l.X,l.top,l.h⟩,⟨l.X,4,l.h⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
    · refine ⟨⟨⟨l.o,4,l.h⟩,⟨l.o,4,1⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
  | minusLiftTwo =>
    let l := layout k Move.minusLiftTwo.branch
    constructor
    · refine ⟨⟨⟨l.p,l.u,0⟩,⟨l.p,l.u,1⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
    · refine ⟨⟨⟨l.p,0,1⟩,⟨l.p,0,0⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
  | minusExtendTwo =>
    let l := layout k Move.minusExtendTwo.branch
    constructor
    · refine ⟨⟨⟨l.p,l.u,1⟩,⟨l.p,l.u,l.g⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
    · refine ⟨⟨⟨l.p,0,l.g⟩,⟨l.p,0,1⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
  | minusCollarTwo =>
    let l := layout k Move.minusCollarTwo.branch
    constructor
    · refine ⟨⟨⟨l.p,l.u,1⟩,⟨l.p,l.u,l.g⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
    · refine ⟨⟨⟨l.Y,l.u,l.g⟩,⟨l.Y,0,l.g⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
  | minusFloor =>
    let l := layout k Move.minusFloor.branch
    constructor
    · refine ⟨⟨⟨l.Y,l.u,l.g⟩,⟨l.Y,0,l.g⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega
    · refine ⟨⟨⟨l.p,0,0⟩,⟨0,0,0⟩⟩,Or.inr ?_,?_⟩
      · simp [l,Move.cut,fixedReturn,one,two,edges,Move.branch]
      · simp [l,Move.cut,inBox,dbl,bt] <;> omega

theorem tipsInDisk {k : Int} (hk : 1≤k) (s : Move) :
    let l := layout k s.branch
    inBox (s.cut l).disk (dbl (s.cut l).tips.a) ∧ inBox (s.cut l).disk (dbl (s.cut l).tips.b) := by
  cases s <;> simp [Move.cut,layout,Move.branch,Layout.top,Layout.u,Layout.X,Layout.Y,inBox,dbl,bt] <;> omega

end ReturnGrid
