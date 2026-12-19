import Ribbon

/-! From signed visits to an abstract oriented triangle list.
This is combinatorial gluing data, not a realization of the complex. -/
namespace PetalProjection.Ribbon
open ReturnGrid
variable {m : ℕ} (S O : Fin m → Bool) (d : Dart m)

theorem outgoing : (edgeMate d).outgoing = !d.outgoing := by
  unfold edgeMate
  split <;> split <;> simp_all

theorem noFixed : edgeMate d ≠ d := by
  intro h
  have e := outgoing d
  rw [h] at e
  cases b : d.outgoing <;> simp [b] at e

theorem twice :
    vertexTurn S O (vertexTurn S O d) = ⟨d.label,d.firstPass,!d.outgoing⟩ := by
  obtain ⟨i,p,o⟩ := d
  cases p <;> cases s : S i <;> cases b : O i <;> simp [vertexTurn,s,b]

theorem four :
    vertexTurn S O (vertexTurn S O (vertexTurn S O (vertexTurn S O d))) = d := by
  rw [twice,twice]; simp

theorem sameLabel (e : Dart m) (h : d.label=e.label) :
    e=d ∨ e=vertexTurn S O d ∨ e=vertexTurn S O (vertexTurn S O d) ∨
    e=vertexTurn S O (vertexTurn S O (vertexTurn S O d)) := by
  rw [twice]
  obtain ⟨i,p,o⟩ := d
  obtain ⟨j,q,l⟩ := e
  change i=j at h; subst j
  simp only [vertexTurn,Dart.mk.injEq]
  generalize S i=s, O i=r
  revert p o q l s r
  decide

theorem perm : Function.Bijective (faceWalk S O) := by
  have b : Function.Bijective (vertexTurn S O) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨fun e => vertexTurn S O (vertexTurn S O (vertexTurn S O e)),four S O,four S O⟩
  exact b.comp (Function.Involutive.bijective mateTwice)

def linked (a b : Dart m) := Relation.EqvGen
  (fun i j => j=vertexTurn S O i ∨ j=edgeMate i) a b

theorem sameConnected (e : Dart m) (h : d.label=e.label) : linked S O d e := by
  have a (i : Dart m) : linked S O i (vertexTurn S O i) := .rel _ _ (.inl rfl)
  rcases sameLabel S O d e h with rfl|rfl|rfl|rfl
  · exact .refl _
  · exact a _
  · exact .trans _ _ _ (a _) (a _)
  · exact .trans _ _ _ (a _) (.trans _ _ _ (a _) (a _))

theorem connected (e : Dart m) : linked S O d e := by
  let start : Dart m := ⟨⟨0,by have := d.label.isLt; omega⟩,true,true⟩
  have path (i : ℕ) (hi : i<m) :
      linked S O start ⟨⟨i,hi⟩,true,true⟩ := by
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      let a : Dart m := ⟨⟨i,by omega⟩,true,true⟩
      have hm : linked S O a (edgeMate a) := .rel _ _ (.inr rfl)
      have h : (edgeMate a).label = ⟨i+1,hi⟩ := by simp [a,edgeMate,hi]
      exact .trans _ _ _ (ih (by omega)) (.trans _ _ _ hm (sameConnected S O _ _ h))
  have all (i : Dart m) : linked S O start i :=
    .trans _ _ _ (path i.label.val i.label.isLt) (sameConnected S O _ _ rfl)
  exact .trans _ _ _ (.symm _ _ (all d)) (all e)

def face (turn : Dart m → Dart m) (i : Dart m) : Set (Dart m) :=
  {j | Relation.EqvGen (fun x y => turn (edgeMate x)=y) i j}

theorem face_eq (turn : Dart m → Dart m) :
    face turn d = face turn (turn (edgeMate d)) := by
  let r : Dart m → Dart m → Prop := fun x y => turn (edgeMate x)=y
  have h : Relation.EqvGen r d (turn (edgeMate d)) := .rel _ _ rfl
  exact Set.ext fun _ => ⟨.trans _ _ _ (.symm _ _ h), .trans _ _ _ h⟩

inductive Node (m : ℕ)
  | crossing (i : Fin m)
  | port (i : Dart m) (k : Option Bool)
  | middle (i : Dart m) (k : Option Bool)
  | center (f : Set (Dart m))

def sourceDart (i : Dart m) := if i.outgoing then i else edgeMate i
def mid (i : Dart m) := Node.middle (sourceDart i) none
def sideL (i : Dart m) := Node.middle (sourceDart i) (some i.outgoing)
def sideR (i : Dart m) := Node.middle (sourceDart i) (some (!i.outgoing))

theorem sourceMate : sourceDart (edgeMate d) = sourceDart d := by
  unfold sourceDart; rw [mateTwice,outgoing]; cases d.outgoing <;> rfl

theorem rightMate : sideR (edgeMate d) = sideL d := by
  simp [sideR,sideL,outgoing,sourceMate]

theorem leftMate : sideL (edgeMate d) = sideR d := by
  simp [sideR,sideL,outgoing,sourceMate]

inductive Kind
  | diskR | diskL | gap
  | bandL | innerL | bandR | innerR
  | capR | capL | capGap
  deriving DecidableEq

inductive Side
  | a | b | c
  deriving DecidableEq

abbrev Slot (n : ℕ) := Dart n × Kind × Side
abbrev Triangle (n : ℕ) := Node n × Node n × Node n

def R (i : Dart m) := Node.port i (some false)
def M (i : Dart m) := Node.port i none
def L (i : Dart m) := Node.port i (some true)

def tri (turn : Dart m → Dart m) (i : Dart m) : Kind → Triangle m
  | .diskR => (.crossing i.label,R i,M i)
  | .diskL => (.crossing i.label,M i,L i)
  | .gap => (.crossing i.label,L i,R (turn i))
  | .bandL => (M i,sideL i,L i)
  | .innerL => (M i,mid i,sideL i)
  | .bandR => (M i,R i,sideR i)
  | .innerR => (M i,sideR i,mid i)
  | .capR => (.center (face turn i),sideR i,R i)
  | .capL => (.center (face turn i),L (edgeMate i),sideR i)
  | .capGap => (.center (face turn i),R (turn (edgeMate i)),L (edgeMate i))

def arc (turn : Dart m → Dart m) (s : Slot m) : Node m × Node m :=
  let (x,y,z) := tri turn s.1 s.2.1
  match s.2.2 with
  | .a => (x,y)
  | .b => (y,z)
  | .c => (z,x)

def prev (turn : Dart m → Dart m) (i : Dart m) := turn (turn (turn i))

def opposite (t : Dart m → Dart m) : Slot m → Slot m
  | (i,.diskR,.a) => (prev t i,.gap,.c)
  | (i,.diskR,.b) => (i,.bandR,.a)
  | (i,.diskR,.c) => (i,.diskL,.a)
  | (i,.diskL,.a) => (i,.diskR,.c)
  | (i,.diskL,.b) => (i,.bandL,.c)
  | (i,.diskL,.c) => (i,.gap,.a)
  | (i,.gap,.a) => (i,.diskL,.c)
  | (i,.gap,.b) => (edgeMate i,.capGap,.b)
  | (i,.gap,.c) => (t i,.diskR,.a)
  | (i,.bandL,.a) => (i,.innerL,.c)
  | (i,.bandL,.b) => (edgeMate i,.capL,.b)
  | (i,.bandL,.c) => (i,.diskL,.b)
  | (i,.innerL,.a) => (i,.innerR,.c)
  | (i,.innerL,.b) => (edgeMate i,.innerR,.b)
  | (i,.innerL,.c) => (i,.bandL,.a)
  | (i,.bandR,.a) => (i,.diskR,.b)
  | (i,.bandR,.b) => (i,.capR,.b)
  | (i,.bandR,.c) => (i,.innerR,.a)
  | (i,.innerR,.a) => (i,.bandR,.c)
  | (i,.innerR,.b) => (edgeMate i,.innerL,.b)
  | (i,.innerR,.c) => (i,.innerL,.a)
  | (i,.capR,.a) => (i,.capL,.c)
  | (i,.capR,.b) => (i,.bandR,.b)
  | (i,.capR,.c) => (edgeMate (prev t i),.capGap,.a)
  | (i,.capL,.a) => (i,.capGap,.c)
  | (i,.capL,.b) => (edgeMate i,.bandL,.b)
  | (i,.capL,.c) => (i,.capR,.a)
  | (i,.capGap,.a) => (t (edgeMate i),.capR,.c)
  | (i,.capGap,.b) => (edgeMate i,.gap,.b)
  | (i,.capGap,.c) => (i,.capL,.a)

theorem matching (s : Slot m) :
    let t := vertexTurn S O
    opposite t (opposite t s)=s ∧ opposite t s ≠ s := by
  obtain ⟨i,j,k⟩ := s
  cases j <;> cases k <;> simp [opposite,prev,four,mateTwice]

theorem nondegenerate (t : Dart m → Dart m) (s : Slot m) :
    (arc t s).1 ≠ (arc t s).2 := by
  obtain ⟨i,j,k⟩ := s
  cases j <;> cases k <;> simp [arc,tri,L,R,M,mid,sideR,sideL]

theorem faceBack :
    face (vertexTurn S O) (edgeMate (prev (vertexTurn S O) d)) =
      face (vertexTurn S O) d := by
  have eq := face_eq (edgeMate (prev (vertexTurn S O) d)) (vertexTurn S O)
  rw [mateTwice,prev,four] at eq
  exact eq

theorem oriented (s : Slot m) :
    let t := vertexTurn S O
    arc t (opposite t s) = (arc t s).swap := by
  obtain ⟨i,j,k⟩ := s
  cases j <;> cases k <;>
    simp [opposite,arc,tri,faceBack,rightMate,leftMate,mid,sourceMate,mateTwice,
          ← face_eq] <;> first | rfl | simp [prev,four]
  rfl


theorem identified (k : ℕ) (hk : 1≤k) (b : Branch) :
    let t := vertexTurn (polygonPositive k b) (polygonOver k b)
    let u := vertexTurn (fun _ : Fin (2*k+1) => decide (0<signFor b))
      (fun i => tileOver b (laneAfter i.val true))
    tri t = tri u ∧ opposite t = opposite u ∧ arc t = arc u := by
  dsimp only
  rw [(rotationAndFaceWalk k hk b).1]
  exact ⟨rfl,rfl,rfl⟩

end PetalProjection.Ribbon
#print axioms PetalProjection.Ribbon.connected
#print axioms PetalProjection.Ribbon.matching
#print axioms PetalProjection.Ribbon.nondegenerate
#print axioms PetalProjection.Ribbon.oriented
#print axioms PetalProjection.Ribbon.identified

