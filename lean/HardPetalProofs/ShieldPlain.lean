import ShieldCover

/-! Paths of cyclic words using only the three petal moves. The height
coordinate stays fixed. No orbit equivalence is built into this relation. -/
namespace HardPetal.Shield
open HardPetal.Chords HardPetal.Block HardPetal.Omega
variable {a b c x y z d B : Nat} {p q u v t l r : Word}

inductive Step0 : Word → Word → Prop
  | cyclic {p q : Word} : CyclicEq p q → Step0 p q
  | insert {p q : Word} : TPlusStep p q → Step0 p q
  | delete {p q : Word} : TMinusAtHead p q → Step0 p q
  | exchange {p q : Word} : XMoveAtZero p q → Step0 p q

theorem Step0.step (h : Step0 p q) : StepM p q := by
  cases h with
  | cyclic e => exact .cyclic e
  | insert e => exact .tPlus e
  | delete e => exact .tMinus e
  | exchange e => exact .xMove e

inductive Plain (B : Nat) : Word → Word → Prop
  | refl (p : Word) : p.length ≤ B → Plain B p p
  | cons {p q r : Word} : p.length ≤ B → Step0 p q → Plain B q r → Plain B p r

theorem Plain.bounded (h : Plain B p q) : ReachableBounded B p q := by
  induction h with
  | refl p e => exact .refl _ e
  | cons e i _ ih => exact .step _ _ _ e i.step ih

theorem Plain.mono (h : Plain B p q) (g : B≤d) : Plain d p q := by
  induction h with
  | refl p e => exact .refl _ (e.trans g)
  | cons e i _ ih => exact .cons (e.trans g) i ih

theorem Plain.trans (h : Plain B p q) (g : Plain B q u) : Plain B p u := by
  induction h with
  | refl => exact g
  | cons e i _ ih => exact .cons e i (ih g)

theorem cut (h : CyclicEq p q) (e : p.length≤B) : Plain B p q :=
  .cons e (.cyclic h) (.refl _ (by rw [← cyclicEq_length h]; exact e))

/-- Exterior labels are those of the original word with z omitted. -/
def surround (z : Nat) (t p : Word) := raised z p ++ t.map (shift z p.length)

@[simp] theorem length (z : Nat) (t p : Word) :
    (surround z t p).length=p.length+t.length := by simp [surround,raised]

theorem singleton (z : Nat) (t : Word) : surround z t [0]=z::t := by
  have e : shift z 1 = id := by funext x; simp [shift]
  simp [surround,raised,e]

theorem lift_plus {j m : Nat} {rev : Bool} (e : z∉t) (hz : z≤t.length)
    (hj : j≤p.length) (hm : m≤p.length) :
    TPlusStep (surround z t p) (surround z t (tPlusAt p j m rev)) := by
  have mid : (raised z p).map (gShift (m+z))=raised z (p.map (gShift m)) := by
    simp only [raised,List.map_map]
    apply List.map_congr_left
    intro a _
    simp only [Function.comp_apply,gShift]; split <;> split <;> omega
  have out : (t.map (shift z p.length)).map (gShift (m+z)) =
      t.map (shift z (p.length+2)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a ha
    have ha' : a≠z := fun k => e (k ▸ ha)
    simp only [Function.comp_apply,shift,gShift]; split <;> split <;> omega
  refine ⟨j,m+z,rev,by simp;omega,?_,?_⟩
  · simp; omega
  rw [surround,surround,tPlusAt_length _ _ _ _ hj,tPlusAt.eq_def _ j (m+z),List.map_append,mid,out]
  have le : j ≤ (raised z (p.map (gShift m))).length := by simpa [raised]
  dsimp only
  rw [List.take_append_of_le_length le,List.drop_append_of_le_length le]
  cases rev <;> simp [tPlusAt,raised,List.map_take,List.map_drop,Nat.add_right_comm,
    List.append_assoc]

end HardPetal.Shield
