import RibbonCells

/-! The face classes of both signed two-braid readings, computed before
any reference to complementary disks on a sphere. -/
namespace PetalProjection.Ribbon
open ReturnGrid
variable {m k : ℕ}

def advance (i : Fin m) (o : Bool) : Fin m :=
  if o then
    if h : i.val+1<m then ⟨i.val+1,h⟩ else ⟨0,by have:=i.isLt; omega⟩
  else if h : 0 < i.val then ⟨i.val-1,by omega⟩ else ⟨m-1,by have:=i.isLt; omega⟩

theorem project (d : Dart m) :
    (edgeMate d).label = advance d.label d.outgoing := by
  unfold edgeMate advance
  split <;> split <;> rfl

theorem back (i : Fin m) (o : Bool) : advance (advance i o) (!o) = i := by
  have h := congrArg Dart.label (mateTwice (⟨i,true,o⟩ : Dart m))
  rw [project,project,outgoing] at h
  exact h

def laneDart (i : Fin m) (a o : Bool) : Dart m := ⟨i,laneAfter i.val a,o⟩

theorem stdMate (i : Fin (2*k+1)) (a o : Bool) :
    edgeMate (laneDart i a o) = laneDart (advance i o) (!a) (!o) := by
  obtain ⟨i,hi⟩ := i
  cases o <;> simp [edgeMate,advance,laneDart,laneParity] <;>
    (repeat' split) <;> simp_all <;> omega

def standard (b : Branch) :=
  vertexTurn (fun _ : Fin m => decide (0<signFor b))
     (fun i => tileOver b (laneAfter i.val true))

theorem stdTurn (b : Branch) (i : Fin m) (a o : Bool) :
    standard b (laneDart i a o) = laneDart i (!a) (if a then o else !o) := by
  cases b <;> cases a <;> by_cases h : i.val%2=0 <;>
    simp [standard,vertexTurn,signFor,tileOver,laneDart,laneParity,h]

theorem walk (b : Branch) (i : Fin (2*k+1)) (a o : Bool) :
    standard b (edgeMate (laneDart i a o)) =
    laneDart (advance i o) a (if a then o else !o) := by
  rw [stdMate,stdTurn]
  cases a <;> simp

def classOf (d : Dart m) : Fin m ⊕ Bool :=
  if laneAfter d.label.val d.firstPass then .inr d.outgoing else .inl (sourceDart d).label

theorem allLanes (d : Dart m) :
    ∃ i a o, d = laneDart i a o := by
  obtain ⟨i,p,o⟩ := d
  refine ⟨i,laneAfter i.val p,o,?_⟩
  simp [laneDart,laneParity]
  split <;> simp

theorem class_lane (i : Fin (2*k+1)) (a o : Bool) :
    classOf (laneDart i a o) =
      if a then .inr o else .inl (if o then i else advance i false) := by
  unfold classOf sourceDart
  rw [stdMate]
  cases a <;> cases o <;> simp [laneDart,laneParity]

theorem same_class (b : Branch) (d : Dart (2*k+1)) :
    classOf d = classOf (standard b (edgeMate d)) := by
  obtain ⟨i,a,o,rfl⟩ := allLanes d
  rw [walk,class_lane,class_lane]
  cases a <;> cases o <;> simp
  exact (back i true).symm

def canonical : Fin (2*k+1) ⊕ Bool → Dart (2*k+1)
  | .inl i => laneDart i false true
  | .inr o => laneDart ⟨0,by omega⟩ true o

theorem realized (x : Fin (2*k+1) ⊕ Bool) : classOf (canonical x) = x := by
  cases x <;> simp [canonical,class_lane]

theorem long_face (b : Branch) (o : Bool) (i : Fin (2*k+1)) :
    face (standard b) (laneDart i true o) =
    face (standard b) (canonical (Sum.inr o)) := by
  obtain ⟨i,h⟩ := i
  induction i with
  | zero => rfl
  | succ i ih =>
    let j : Fin (2*k+1) := ⟨i,by omega⟩
    have a : advance j true = ⟨i+1,h⟩ := by simp [j,advance,h]
    refine Eq.trans ?_ (ih (by omega))
    cases o
    · have eq := face_eq (laneDart (advance j true) true false) (standard b)
      rw [walk,show advance (advance j true) false = j from back j true,a] at eq
      exact eq
    · have eq := face_eq (laneDart j true true) (standard b)
      rw [walk,a] at eq
      exact eq.symm

theorem normal (b : Branch) (d : Dart (2*k+1)) :
    face (standard b) d = face (standard b) (canonical (classOf d)) := by
  obtain ⟨i,a,o,rfl⟩ := allLanes d
  rw [class_lane]
  cases a
  · cases o
    · have eq := face_eq (laneDart i false false) (standard b)
      rw [walk] at eq
      exact eq
    · rfl
  · exact long_face b o i

theorem class_eq (b : Branch) (d e : Dart (2*k+1)) :
    face (standard b) d = face (standard b) e ↔ classOf d = classOf e := by
  constructor
  · intro h
    have f : e ∈ face (standard b) d := by rw [h]; exact .refl _
    change Relation.EqvGen _ _ _ at f
    clear h
    induction f with
    | rel x y h => subst y; exact same_class b x
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  · intro h
    rw [normal b d,normal b e,h]

theorem polygon_faces (hk : 1≤k) (b : Branch) (d e : Dart (2*k+1)) :
    face (vertexTurn (polygonPositive k b) (polygonOver k b)) d =
    face (vertexTurn (polygonPositive k b) (polygonOver k b)) e ↔
      classOf d = classOf e := by
  rw [(rotationAndFaceWalk k hk b).1]
  exact class_eq b d e

end PetalProjection.Ribbon
#print axioms PetalProjection.Ribbon.walk
#print axioms PetalProjection.Ribbon.realized
#print axioms PetalProjection.Ribbon.polygon_faces

