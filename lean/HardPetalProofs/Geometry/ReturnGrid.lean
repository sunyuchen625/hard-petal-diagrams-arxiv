import Std

/-! Return disks for the doubling petal grid. The grid has coordinates (x,4y,z).
A point is initially represented by the cell it occupies on each integer axis:
an integer i has code 2i and its open successor interval has code 2i+1.
The real realization in ReturnReal.lean proves this encoding exact. -/

set_option linter.unusedSimpArgs false
namespace ReturnGrid

structure Pt where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr
structure Edge where
  a : Pt
  b : Pt
  deriving DecidableEq, Repr

def dbl (p : Pt) : Pt := ⟨2*p.x,2*p.y,2*p.z⟩
def bt (a b t : Int) : Prop := (a≤t ∧ t≤b) ∨ (b≤t ∧ t≤a)
@[simp] theorem bt_same (a t : Int) : bt a a t ↔ t=a := by unfold bt; omega

def inBox (e : Edge) (q : Pt) : Prop :=
  bt (2*e.a.x) (2*e.b.x) q.x ∧ bt (2*e.a.y) (2*e.b.y) q.y ∧ bt (2*e.a.z) (2*e.b.z) q.z

def edges : List Pt → List Edge
  | a::b::s => ⟨a,b⟩ :: edges (b::s)
  | _ => []

def col (n j : Int) := if j%2=0 then j/2 else n+1+j/2

/-- The unmodified portions of the two ascending arcs. The top connector
of the last even-row vertical belongs to the first return, and the bottom
horizontal of the diagram belongs to the second. -/
def core (n : Int) (e : Edge) : Prop :=
  (∃ j, 0≤j ∧ j<n ∧
    (e=⟨⟨col n j,8*j,0⟩,⟨col n j,8*j,1⟩⟩ ∨
     e=⟨⟨col n j,8*j,1⟩,⟨col n j,8*j+8,1⟩⟩ ∨
     (j+1<n ∧
       (e=⟨⟨col n j,8*j+8,1⟩,⟨col n j,8*j+8,0⟩⟩ ∨
        e=⟨⟨col n j,8*j+8,0⟩,⟨col n (j+1),8*j+8,0⟩⟩)))) ∨
  e=⟨⟨col n n,4,0⟩,⟨col n (n+1),4,0⟩⟩ ∨
  (∃ j, 0≤j ∧ j+1<n ∧
    (e=⟨⟨col n (n+1+j),8*j+4,0⟩,⟨col n (n+1+j),8*j+4,1⟩⟩ ∨
     e=⟨⟨col n (n+1+j),8*j+4,1⟩,⟨col n (n+1+j),8*j+12,1⟩⟩ ∨
     e=⟨⟨col n (n+1+j),8*j+12,1⟩,⟨col n (n+1+j),8*j+12,0⟩⟩ ∨
     e=⟨⟨col n (n+1+j),8*j+12,0⟩,⟨col n (n+2+j),8*j+12,0⟩⟩))

inductive Branch | plus | minus deriving DecidableEq, Repr
structure Layout where
  n : Int
  o : Int
  p : Int
  last : Int
  h : Int
  g : Int
def layout (k : Int) : Branch → Layout
  | .plus => ⟨2*k,k,2*k,3*k,3,2⟩
  | .minus => ⟨2*k+1,3*k+2,2*k+1,k,2,3⟩
def Layout.top (l : Layout) := 8*l.n
def Layout.u (l : Layout) := 8*l.n-4
def Layout.X (l : Layout) := 2*l.n+2
def Layout.Y (l : Layout) := 2*l.n+3
inductive Phase | original | raised | extended | displaced | finished deriving DecidableEq, Repr
structure Stage where
  one : Phase
  two : Phase
  deriving DecidableEq, Repr
def one (branch : Branch) (l : Layout) (f : Phase) : List Edge :=
  match branch,f with
  | .plus,.original => edges [⟨l.last,l.top,1⟩,⟨l.last,l.top,0⟩,⟨l.o,l.top,0⟩,⟨l.o,l.top,1⟩,⟨l.o,4,1⟩,⟨l.o,4,0⟩]
  | .plus,.raised => edges [⟨l.last,l.top,1⟩,⟨l.last,l.top,0⟩,⟨l.o,l.top,0⟩,⟨l.o,l.top,1⟩,⟨l.o,l.top,l.h⟩,⟨l.o,4,l.h⟩,⟨l.o,4,1⟩,⟨l.o,4,0⟩]
  | .plus,.extended => edges [⟨l.last,l.top,1⟩,⟨l.last,l.top,0⟩,⟨l.o,l.top,0⟩,⟨l.o,l.top,1⟩,⟨l.o,l.top,l.h⟩,⟨l.last,l.top,l.h⟩,⟨l.X,l.top,l.h⟩,⟨l.X,4,l.h⟩,⟨l.o,4,l.h⟩,⟨l.o,4,1⟩,⟨l.o,4,0⟩]
  | .plus,.displaced => edges [⟨l.last,l.top,1⟩,⟨l.last,l.top,0⟩,⟨l.o,l.top,0⟩,⟨l.o,l.top,1⟩,⟨l.o,l.top,l.h⟩,⟨l.last,l.top,l.h⟩,⟨l.X,l.top,l.h⟩,⟨l.X,4,l.h⟩,⟨l.X,3,l.h⟩,⟨l.o,3,l.h⟩,⟨l.o,4,l.h⟩,⟨l.o,4,1⟩,⟨l.o,4,0⟩]
  | .plus,.finished => edges [⟨l.last,l.top,1⟩,⟨l.last,l.top,l.h⟩,⟨l.X,l.top,l.h⟩,⟨l.X,4,l.h⟩,⟨l.X,3,l.h⟩,⟨l.o,3,l.h⟩,⟨l.o,4,l.h⟩,⟨l.o,4,1⟩,⟨l.o,4,0⟩]
  | .minus,.original => edges [⟨l.last,l.top,1⟩,⟨l.last,l.top,0⟩,⟨l.o,l.top,0⟩,⟨l.o,l.top,1⟩,⟨l.o,4,1⟩,⟨l.o,4,0⟩]
  | .minus,.raised => edges [⟨l.last,l.top,1⟩,⟨l.last,l.top,0⟩,⟨l.o,l.top,0⟩,⟨l.o,l.top,1⟩,⟨l.o,l.top,l.h⟩,⟨l.o,4,l.h⟩,⟨l.o,4,1⟩,⟨l.o,4,0⟩]
  | .minus,.extended => edges [⟨l.last,l.top,1⟩,⟨l.last,l.top,0⟩,⟨l.o,l.top,0⟩,⟨l.o,l.top,1⟩,⟨l.o,l.top,l.h⟩,⟨l.X,l.top,l.h⟩,⟨l.X,4,l.h⟩,⟨l.o,4,l.h⟩,⟨l.o,4,1⟩,⟨l.o,4,0⟩]
  | .minus,.displaced => edges [⟨l.last,l.top,1⟩,⟨l.last,l.top,0⟩,⟨l.o,l.top,0⟩,⟨l.o,l.top,1⟩,⟨l.o,l.top,l.h⟩,⟨l.X,l.top,l.h⟩,⟨l.X,4,l.h⟩,⟨l.X,3,l.h⟩,⟨l.o,3,l.h⟩,⟨l.o,4,l.h⟩,⟨l.o,4,1⟩,⟨l.o,4,0⟩]
  | .minus,.finished => edges [⟨l.last,l.top,1⟩,⟨l.last,l.top,0⟩,⟨l.o,l.top,0⟩,⟨l.o,l.top,1⟩,⟨l.o,l.top,l.h⟩,⟨l.X,l.top,l.h⟩,⟨l.X,4,l.h⟩,⟨l.X,3,l.h⟩,⟨l.o,3,l.h⟩,⟨l.o,4,l.h⟩,⟨l.o,4,1⟩,⟨l.o,4,0⟩]
def two (branch : Branch) (l : Layout) (f : Phase) : List Edge :=
  match branch,f with
  | .plus,.original => edges [⟨l.p,l.u,0⟩,⟨l.p,l.u,1⟩,⟨l.p,0,1⟩,⟨l.p,0,0⟩,⟨0,0,0⟩]
  | .plus,.raised => edges [⟨l.p,l.u,0⟩,⟨l.p,l.u,1⟩,⟨l.p,l.u,l.g⟩,⟨l.p,0,l.g⟩,⟨l.p,0,1⟩,⟨l.p,0,0⟩,⟨0,0,0⟩]
  | .plus,.extended => edges [⟨l.p,l.u,0⟩,⟨l.p,l.u,1⟩,⟨l.p,l.u,l.g⟩,⟨l.Y,l.u,l.g⟩,⟨l.Y,0,l.g⟩,⟨l.p,0,l.g⟩,⟨l.p,0,1⟩,⟨l.p,0,0⟩,⟨0,0,0⟩]
  | .plus,.displaced => edges [⟨l.p,l.u,0⟩,⟨l.p,l.u,1⟩,⟨l.p,l.u,l.g⟩,⟨l.p,l.u+1,l.g⟩,⟨l.Y,l.u+1,l.g⟩,⟨l.Y,l.u,l.g⟩,⟨l.Y,0,l.g⟩,⟨l.p,0,l.g⟩,⟨l.p,0,1⟩,⟨l.p,0,0⟩,⟨0,0,0⟩]
  | .plus,.finished => edges [⟨l.p,l.u,0⟩,⟨l.p,l.u,1⟩,⟨l.p,l.u,l.g⟩,⟨l.p,l.u+1,l.g⟩,⟨l.Y,l.u+1,l.g⟩,⟨l.Y,l.u,l.g⟩,⟨l.Y,0,l.g⟩,⟨l.Y,0,0⟩,⟨l.p,0,0⟩,⟨0,0,0⟩]
  | .minus,.original => edges [⟨l.p,l.u,0⟩,⟨l.p,l.u,1⟩,⟨l.p,0,1⟩,⟨l.p,0,0⟩,⟨0,0,0⟩]
  | .minus,.raised => edges [⟨l.p,l.u,0⟩,⟨l.p,l.u,1⟩,⟨l.p,l.u,l.g⟩,⟨l.p,0,l.g⟩,⟨l.p,0,1⟩,⟨l.p,0,0⟩,⟨0,0,0⟩]
  | .minus,.extended => edges [⟨l.p,l.u,0⟩,⟨l.p,l.u,1⟩,⟨l.p,l.u,l.g⟩,⟨l.Y,l.u,l.g⟩,⟨l.Y,0,l.g⟩,⟨l.p,0,l.g⟩,⟨l.p,0,1⟩,⟨l.p,0,0⟩,⟨0,0,0⟩]
  | .minus,.displaced => edges [⟨l.p,l.u,0⟩,⟨l.p,l.u,1⟩,⟨l.p,l.u,l.g⟩,⟨l.p,l.u+1,l.g⟩,⟨l.Y,l.u+1,l.g⟩,⟨l.Y,l.u,l.g⟩,⟨l.Y,0,l.g⟩,⟨l.p,0,l.g⟩,⟨l.p,0,1⟩,⟨l.p,0,0⟩,⟨0,0,0⟩]
  | .minus,.finished => edges [⟨l.p,l.u,0⟩,⟨l.p,l.u,1⟩,⟨l.p,l.u,l.g⟩,⟨l.p,l.u+1,l.g⟩,⟨l.Y,l.u+1,l.g⟩,⟨l.Y,l.u,l.g⟩,⟨l.Y,0,l.g⟩,⟨l.Y,0,0⟩,⟨l.p,0,0⟩,⟨0,0,0⟩]

inductive Move
  | plusLiftTwo
  | plusExtendTwo
  | plusCollarTwo
  | plusLiftOne
  | plusExtendOne
  | plusCollarOne
  | plusFloor
  | plusCeiling
  | minusLiftOne
  | minusExtendOne
  | minusCollarOne
  | minusLiftTwo
  | minusExtendTwo
  | minusCollarTwo
  | minusFloor
  deriving DecidableEq, Repr, Inhabited
structure Cut where
  first : Bool
  src : Stage
  dst : Stage
  pre : List Edge
  old : List Edge
  fresh : List Edge
  post : List Edge
  disk : Edge
  tips : Edge
def Move.branch : Move → Branch
  | .plusLiftTwo | .plusExtendTwo | .plusCollarTwo | .plusLiftOne | .plusExtendOne | .plusCollarOne | .plusFloor | .plusCeiling => .plus
  | .minusLiftOne | .minusExtendOne | .minusCollarOne | .minusLiftTwo | .minusExtendTwo | .minusCollarTwo | .minusFloor => .minus
def Move.cut (s : Move) (l : Layout) : Cut :=
  match s with
  | .plusLiftTwo => ⟨false,⟨.original,.original⟩,⟨.original,.raised⟩,
      edges [⟨l.p,l.u,0⟩,⟨l.p,l.u,1⟩],
      edges [⟨l.p,l.u,1⟩,⟨l.p,0,1⟩],
      edges [⟨l.p,l.u,1⟩,⟨l.p,l.u,l.g⟩,⟨l.p,0,l.g⟩,⟨l.p,0,1⟩],
      edges [⟨l.p,0,1⟩,⟨l.p,0,0⟩,⟨0,0,0⟩],
      ⟨⟨l.p,l.u,1⟩,⟨l.p,0,l.g⟩⟩,⟨⟨l.p,l.u,1⟩,⟨l.p,0,1⟩⟩⟩
  | .plusExtendTwo => ⟨false,⟨.original,.raised⟩,⟨.original,.extended⟩,
      edges [⟨l.p,l.u,0⟩,⟨l.p,l.u,1⟩,⟨l.p,l.u,l.g⟩],
      edges [⟨l.p,l.u,l.g⟩,⟨l.p,0,l.g⟩],
      edges [⟨l.p,l.u,l.g⟩,⟨l.Y,l.u,l.g⟩,⟨l.Y,0,l.g⟩,⟨l.p,0,l.g⟩],
      edges [⟨l.p,0,l.g⟩,⟨l.p,0,1⟩,⟨l.p,0,0⟩,⟨0,0,0⟩],
      ⟨⟨l.p,l.u,l.g⟩,⟨l.Y,0,l.g⟩⟩,⟨⟨l.p,l.u,l.g⟩,⟨l.p,0,l.g⟩⟩⟩
  | .plusCollarTwo => ⟨false,⟨.original,.extended⟩,⟨.original,.displaced⟩,
      edges [⟨l.p,l.u,0⟩,⟨l.p,l.u,1⟩,⟨l.p,l.u,l.g⟩],
      edges [⟨l.p,l.u,l.g⟩,⟨l.Y,l.u,l.g⟩],
      edges [⟨l.p,l.u,l.g⟩,⟨l.p,l.u+1,l.g⟩,⟨l.Y,l.u+1,l.g⟩,⟨l.Y,l.u,l.g⟩],
      edges [⟨l.Y,l.u,l.g⟩,⟨l.Y,0,l.g⟩,⟨l.p,0,l.g⟩,⟨l.p,0,1⟩,⟨l.p,0,0⟩,⟨0,0,0⟩],
      ⟨⟨l.p,l.u,l.g⟩,⟨l.Y,l.u+1,l.g⟩⟩,⟨⟨l.p,l.u,l.g⟩,⟨l.Y,l.u,l.g⟩⟩⟩
  | .plusLiftOne => ⟨true,⟨.original,.displaced⟩,⟨.raised,.displaced⟩,
      edges [⟨l.last,l.top,1⟩,⟨l.last,l.top,0⟩,⟨l.o,l.top,0⟩,⟨l.o,l.top,1⟩],
      edges [⟨l.o,l.top,1⟩,⟨l.o,4,1⟩],
      edges [⟨l.o,l.top,1⟩,⟨l.o,l.top,l.h⟩,⟨l.o,4,l.h⟩,⟨l.o,4,1⟩],
      edges [⟨l.o,4,1⟩,⟨l.o,4,0⟩],
      ⟨⟨l.o,l.top,1⟩,⟨l.o,4,l.h⟩⟩,⟨⟨l.o,l.top,1⟩,⟨l.o,4,1⟩⟩⟩
  | .plusExtendOne => ⟨true,⟨.raised,.displaced⟩,⟨.extended,.displaced⟩,
      edges [⟨l.last,l.top,1⟩,⟨l.last,l.top,0⟩,⟨l.o,l.top,0⟩,⟨l.o,l.top,1⟩,⟨l.o,l.top,l.h⟩],
      edges [⟨l.o,l.top,l.h⟩,⟨l.o,4,l.h⟩],
      edges [⟨l.o,l.top,l.h⟩,⟨l.last,l.top,l.h⟩,⟨l.X,l.top,l.h⟩,⟨l.X,4,l.h⟩,⟨l.o,4,l.h⟩],
      edges [⟨l.o,4,l.h⟩,⟨l.o,4,1⟩,⟨l.o,4,0⟩],
      ⟨⟨l.o,l.top,l.h⟩,⟨l.X,4,l.h⟩⟩,⟨⟨l.o,l.top,l.h⟩,⟨l.o,4,l.h⟩⟩⟩
  | .plusCollarOne => ⟨true,⟨.extended,.displaced⟩,⟨.displaced,.displaced⟩,
      edges [⟨l.last,l.top,1⟩,⟨l.last,l.top,0⟩,⟨l.o,l.top,0⟩,⟨l.o,l.top,1⟩,⟨l.o,l.top,l.h⟩,⟨l.last,l.top,l.h⟩,⟨l.X,l.top,l.h⟩,⟨l.X,4,l.h⟩],
      edges [⟨l.X,4,l.h⟩,⟨l.o,4,l.h⟩],
      edges [⟨l.X,4,l.h⟩,⟨l.X,3,l.h⟩,⟨l.o,3,l.h⟩,⟨l.o,4,l.h⟩],
      edges [⟨l.o,4,l.h⟩,⟨l.o,4,1⟩,⟨l.o,4,0⟩],
      ⟨⟨l.X,4,l.h⟩,⟨l.o,3,l.h⟩⟩,⟨⟨l.X,4,l.h⟩,⟨l.o,4,l.h⟩⟩⟩
  | .plusFloor => ⟨false,⟨.displaced,.displaced⟩,⟨.displaced,.finished⟩,
      edges [⟨l.p,l.u,0⟩,⟨l.p,l.u,1⟩,⟨l.p,l.u,l.g⟩,⟨l.p,l.u+1,l.g⟩,⟨l.Y,l.u+1,l.g⟩,⟨l.Y,l.u,l.g⟩,⟨l.Y,0,l.g⟩],
      edges [⟨l.Y,0,l.g⟩,⟨l.p,0,l.g⟩,⟨l.p,0,1⟩,⟨l.p,0,0⟩],
      edges [⟨l.Y,0,l.g⟩,⟨l.Y,0,0⟩,⟨l.p,0,0⟩],
      edges [⟨l.p,0,0⟩,⟨0,0,0⟩],
      ⟨⟨l.Y,0,l.g⟩,⟨l.p,0,0⟩⟩,⟨⟨l.Y,0,l.g⟩,⟨l.p,0,0⟩⟩⟩
  | .plusCeiling => ⟨true,⟨.displaced,.finished⟩,⟨.finished,.finished⟩,
      edges [⟨l.last,l.top,1⟩],
      edges [⟨l.last,l.top,1⟩,⟨l.last,l.top,0⟩,⟨l.o,l.top,0⟩,⟨l.o,l.top,1⟩,⟨l.o,l.top,l.h⟩,⟨l.last,l.top,l.h⟩],
      edges [⟨l.last,l.top,1⟩,⟨l.last,l.top,l.h⟩],
      edges [⟨l.last,l.top,l.h⟩,⟨l.X,l.top,l.h⟩,⟨l.X,4,l.h⟩,⟨l.X,3,l.h⟩,⟨l.o,3,l.h⟩,⟨l.o,4,l.h⟩,⟨l.o,4,1⟩,⟨l.o,4,0⟩],
      ⟨⟨l.last,l.top,0⟩,⟨l.o,l.top,l.h⟩⟩,⟨⟨l.last,l.top,1⟩,⟨l.last,l.top,l.h⟩⟩⟩
  | .minusLiftOne => ⟨true,⟨.original,.original⟩,⟨.raised,.original⟩,
      edges [⟨l.last,l.top,1⟩,⟨l.last,l.top,0⟩,⟨l.o,l.top,0⟩,⟨l.o,l.top,1⟩],
      edges [⟨l.o,l.top,1⟩,⟨l.o,4,1⟩],
      edges [⟨l.o,l.top,1⟩,⟨l.o,l.top,l.h⟩,⟨l.o,4,l.h⟩,⟨l.o,4,1⟩],
      edges [⟨l.o,4,1⟩,⟨l.o,4,0⟩],
      ⟨⟨l.o,l.top,1⟩,⟨l.o,4,l.h⟩⟩,⟨⟨l.o,l.top,1⟩,⟨l.o,4,1⟩⟩⟩
  | .minusExtendOne => ⟨true,⟨.raised,.original⟩,⟨.extended,.original⟩,
      edges [⟨l.last,l.top,1⟩,⟨l.last,l.top,0⟩,⟨l.o,l.top,0⟩,⟨l.o,l.top,1⟩,⟨l.o,l.top,l.h⟩],
      edges [⟨l.o,l.top,l.h⟩,⟨l.o,4,l.h⟩],
      edges [⟨l.o,l.top,l.h⟩,⟨l.X,l.top,l.h⟩,⟨l.X,4,l.h⟩,⟨l.o,4,l.h⟩],
      edges [⟨l.o,4,l.h⟩,⟨l.o,4,1⟩,⟨l.o,4,0⟩],
      ⟨⟨l.o,l.top,l.h⟩,⟨l.X,4,l.h⟩⟩,⟨⟨l.o,l.top,l.h⟩,⟨l.o,4,l.h⟩⟩⟩
  | .minusCollarOne => ⟨true,⟨.extended,.original⟩,⟨.displaced,.original⟩,
      edges [⟨l.last,l.top,1⟩,⟨l.last,l.top,0⟩,⟨l.o,l.top,0⟩,⟨l.o,l.top,1⟩,⟨l.o,l.top,l.h⟩,⟨l.X,l.top,l.h⟩,⟨l.X,4,l.h⟩],
      edges [⟨l.X,4,l.h⟩,⟨l.o,4,l.h⟩],
      edges [⟨l.X,4,l.h⟩,⟨l.X,3,l.h⟩,⟨l.o,3,l.h⟩,⟨l.o,4,l.h⟩],
      edges [⟨l.o,4,l.h⟩,⟨l.o,4,1⟩,⟨l.o,4,0⟩],
      ⟨⟨l.X,4,l.h⟩,⟨l.o,3,l.h⟩⟩,⟨⟨l.X,4,l.h⟩,⟨l.o,4,l.h⟩⟩⟩
  | .minusLiftTwo => ⟨false,⟨.displaced,.original⟩,⟨.displaced,.raised⟩,
      edges [⟨l.p,l.u,0⟩,⟨l.p,l.u,1⟩],
      edges [⟨l.p,l.u,1⟩,⟨l.p,0,1⟩],
      edges [⟨l.p,l.u,1⟩,⟨l.p,l.u,l.g⟩,⟨l.p,0,l.g⟩,⟨l.p,0,1⟩],
      edges [⟨l.p,0,1⟩,⟨l.p,0,0⟩,⟨0,0,0⟩],
      ⟨⟨l.p,l.u,1⟩,⟨l.p,0,l.g⟩⟩,⟨⟨l.p,l.u,1⟩,⟨l.p,0,1⟩⟩⟩
  | .minusExtendTwo => ⟨false,⟨.displaced,.raised⟩,⟨.displaced,.extended⟩,
      edges [⟨l.p,l.u,0⟩,⟨l.p,l.u,1⟩,⟨l.p,l.u,l.g⟩],
      edges [⟨l.p,l.u,l.g⟩,⟨l.p,0,l.g⟩],
      edges [⟨l.p,l.u,l.g⟩,⟨l.Y,l.u,l.g⟩,⟨l.Y,0,l.g⟩,⟨l.p,0,l.g⟩],
      edges [⟨l.p,0,l.g⟩,⟨l.p,0,1⟩,⟨l.p,0,0⟩,⟨0,0,0⟩],
      ⟨⟨l.p,l.u,l.g⟩,⟨l.Y,0,l.g⟩⟩,⟨⟨l.p,l.u,l.g⟩,⟨l.p,0,l.g⟩⟩⟩
  | .minusCollarTwo => ⟨false,⟨.displaced,.extended⟩,⟨.displaced,.displaced⟩,
      edges [⟨l.p,l.u,0⟩,⟨l.p,l.u,1⟩,⟨l.p,l.u,l.g⟩],
      edges [⟨l.p,l.u,l.g⟩,⟨l.Y,l.u,l.g⟩],
      edges [⟨l.p,l.u,l.g⟩,⟨l.p,l.u+1,l.g⟩,⟨l.Y,l.u+1,l.g⟩,⟨l.Y,l.u,l.g⟩],
      edges [⟨l.Y,l.u,l.g⟩,⟨l.Y,0,l.g⟩,⟨l.p,0,l.g⟩,⟨l.p,0,1⟩,⟨l.p,0,0⟩,⟨0,0,0⟩],
      ⟨⟨l.p,l.u,l.g⟩,⟨l.Y,l.u+1,l.g⟩⟩,⟨⟨l.p,l.u,l.g⟩,⟨l.Y,l.u,l.g⟩⟩⟩
  | .minusFloor => ⟨false,⟨.displaced,.displaced⟩,⟨.displaced,.finished⟩,
      edges [⟨l.p,l.u,0⟩,⟨l.p,l.u,1⟩,⟨l.p,l.u,l.g⟩,⟨l.p,l.u+1,l.g⟩,⟨l.Y,l.u+1,l.g⟩,⟨l.Y,l.u,l.g⟩,⟨l.Y,0,l.g⟩],
      edges [⟨l.Y,0,l.g⟩,⟨l.p,0,l.g⟩,⟨l.p,0,1⟩,⟨l.p,0,0⟩],
      edges [⟨l.Y,0,l.g⟩,⟨l.Y,0,0⟩,⟨l.p,0,0⟩],
      edges [⟨l.p,0,0⟩,⟨0,0,0⟩],
      ⟨⟨l.Y,0,l.g⟩,⟨l.p,0,0⟩⟩,⟨⟨l.Y,0,l.g⟩,⟨l.p,0,0⟩⟩⟩
def schedule : Branch → List Move
  | .plus => [.plusLiftTwo,.plusExtendTwo,.plusCollarTwo,.plusLiftOne,.plusExtendOne,.plusCollarOne,.plusFloor,.plusCeiling]
  | .minus => [.minusLiftOne,.minusExtendOne,.minusCollarOne,.minusLiftTwo,.minusExtendTwo,.minusCollarTwo,.minusFloor]

def active (s : Move) (l : Layout) (a : Stage) := if (s.cut l).first then one s.branch l a.one else two s.branch l a.two
def fixedReturn (s : Move) (l : Layout) (a : Stage) := if (s.cut l).first then two s.branch l a.two else one s.branch l a.one

theorem exactEdit (s : Move) (l : Layout) :
    active s l (s.cut l).src = (s.cut l).pre ++ (s.cut l).old ++ (s.cut l).post ∧
    active s l (s.cut l).dst = (s.cut l).pre ++ (s.cut l).fresh ++ (s.cut l).post ∧
    fixedReturn s l (s.cut l).src = fixedReturn s l (s.cut l).dst := by
  cases s <;> exact ⟨rfl,rfl,rfl⟩

def rest (s : Move) (l : Layout) (e : Edge) := core l.n e ∨
  e∈fixedReturn s l (s.cut l).src ++ (s.cut l).pre ++ (s.cut l).post

def tips (s : Move) (l : Layout) (q : Pt) := q=dbl (s.cut l).tips.a ∨ q=dbl (s.cut l).tips.b

def chainAt (l : Layout) : List Move → Prop
  | a::b::xs => (a.cut l).dst=(b.cut l).src ∧ chainAt l (b::xs)
  | _ => True

theorem chain (b : Branch) (l : Layout) :
    ((schedule b).head! |>.cut l).src = ⟨.original,.original⟩ ∧
    ((schedule b).getLast! |>.cut l).dst = ⟨if b = .plus then .finished else .displaced,.finished⟩ ∧
    chainAt l (schedule b) := by
  cases b <;> repeat' first | constructor | rfl | trivial


local macro "coords" : tactic => `(tactic| simp only [Move.cut,Move.branch,layout, Layout.X,Layout.Y,Layout.u,Layout.top, inBox, tips, dbl, Pt.mk.injEq, bt_same] at *)
local macro "linear_box" : tactic => `(tactic| (simp only [bt,col] at *; (repeat' first | (solve | omega) | split at *); all_goals omega))
theorem coreClear (k : Int) (hk : 1≤k) (s : Move) (q : Pt) (e : Edge)
    (he : core (layout k s.branch).n e) (hd : inBox (s.cut (layout k s.branch)).disk q)
    (hit : inBox e q) : tips s (layout k s.branch) q := by
  cases q with | mk x y z =>
  rcases he with ⟨j,hj,hn,rfl|rfl|⟨hn',rfl|rfl⟩⟩|rfl|⟨j,hj,hn,rfl|rfl|rfl|rfl⟩
  all_goals cases s <;> (as_aux_lemma => coords; linear_box)

theorem returnClear (k : Int) (hk : 1≤k) (s : Move) (q : Pt) (e : Edge)
    (he : e∈fixedReturn s (layout k s.branch) (s.cut (layout k s.branch)).src ++
      (s.cut (layout k s.branch)).pre ++ (s.cut (layout k s.branch)).post)
    (hd : inBox (s.cut (layout k s.branch)).disk q) (hit : inBox e q) :
    tips s (layout k s.branch) q := by
  cases q with | mk x y z =>
  cases s <;> (as_aux_lemma =>
    simp only [fixedReturn,Move.cut,Move.branch,one,two,edges,Bool.false_eq_true,↓reduceIte,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false, false_or] at he
    repeat' first | rcases he with he|he
    all_goals try subst e
    all_goals  coords; linear_box)

theorem intersectionOnlyTips {k : Int} (hk : 1≤k) (s : Move) (q : Pt) (e : Edge)
    (he : rest s (layout k s.branch) e) (hd : inBox (s.cut (layout k s.branch)).disk q)
    (hit : inBox e q) : tips s (layout k s.branch) q := by
  rcases he with h|h
  · exact coreClear k hk s q e h hd hit
  · exact returnClear k hk s q e h hd hit

end ReturnGrid
