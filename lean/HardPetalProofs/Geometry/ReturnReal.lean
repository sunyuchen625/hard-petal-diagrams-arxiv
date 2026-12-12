import Endpoints
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Linarith
namespace ReturnGrid
noncomputable section
abbrev Space := ℝ × ℝ × ℝ
def point (a : Pt) : Space := (a.x, a.y, a.z)
def code (x : ℝ) : ℤ := if x=(⌊x⌋:ℝ) then 2*⌊x⌋ else 2*⌊x⌋+1
def encode (v : Space) : Pt := ⟨code v.1,code v.2.1,code v.2.2⟩
theorem leftCode (a : ℤ) (x : ℝ) : 2*a ≤ code x ↔ (a:ℝ)≤x := by
  rw [← Int.le_floor]
  unfold code
  split <;> omega
theorem rightCode (a : ℤ) (x : ℝ) : code x ≤ 2*a ↔ x≤(a:ℝ) := by
  have h₁ := Int.floor_le x
  have h₂ := Int.lt_floor_add_one x
  unfold code
  split
  next h => rw [h, Int.floor_intCast]; exact_mod_cast (show 2*⌊x⌋ ≤ 2*a ↔ ⌊x⌋ ≤ a by omega)
  next h =>
    have hr : ⌊x⌋ < x := lt_of_le_of_ne h₁ (Ne.symm h)
    constructor
    · intro h'
      have ha : ⌊x⌋+1 ≤ a := by omega
      have ha' : (⌊x⌋:ℝ)+1 ≤ a := by exact_mod_cast ha
      linarith
    · intro h'
      have ha : (⌊x⌋:ℝ) < a := lt_of_lt_of_le hr h'
      have ha' : ⌊x⌋ < a := by exact_mod_cast ha
      omega
theorem exactPoint (x : ℝ) (a : ℤ) : code x = 2*a ↔ x=(a:ℝ) := by
  rw [le_antisymm_iff, rightCode,leftCode,le_antisymm_iff]
theorem encode_iff (q : Space) (a : Pt) : encode q=dbl a ↔ q=point a := by
  rcases q with ⟨x,y,z⟩
  simp [encode,dbl,point,Pt.mk.injEq,exactPoint]
def coordBetween (a b : ℤ) (x : ℝ) : Prop := ((a:ℝ)≤x ∧ x≤(b:ℝ)) ∨ ((b:ℝ)≤x ∧ x≤(a:ℝ))
def rectangle (d : Edge) : Set Space := {v | coordBetween d.a.x d.b.x v.1 ∧
  coordBetween d.a.y d.b.y v.2.1 ∧ coordBetween d.a.z d.b.z v.2.2}
theorem box_iff (e : Edge) (p : Space) : inBox e (encode p) ↔ p∈rectangle e := by
  simp only [inBox,encode,bt,leftCode,rightCode,rectangle,Set.mem_ofPred_eq,coordBetween]
def line (e : Edge) : Set Space := segment ℝ (point e.a) (point e.b)
theorem inBox_of_segment (e : Edge) {p : Space} (hp : p∈line e) : p∈rectangle e := by
  rw [line, segment_eq_image] at hp
  obtain ⟨t,ht,rfl⟩ := hp
  have scalar (a b : ℤ) : coordBetween a b ((1-t)*(a:ℝ)+t*(b:ℝ)) := by
    have hm := ht.1
    have hp' := ht.2
    dsimp [coordBetween]
    rcases le_total (a:ℝ) (b:ℝ) with h|h
    · left; constructor <;> nlinarith only [mul_nonneg (sub_nonneg.mpr h) hm,
        mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hp')]
    · right; constructor <;> nlinarith only [mul_nonneg (sub_nonneg.mpr h) hm,
        mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hp')]
  exact ⟨scalar _ _,scalar _ _,scalar _ _⟩
def remaining (s : Move) (l : Layout) : Set Space := {p | ∃ e, rest s l e ∧ p∈line e}
theorem actualTipWitness {k : ℤ} (hk : 1≤k) (s : Move) :
    let l := layout k s.branch
    point (s.cut l).tips.a ∈ remaining s l ∧ point (s.cut l).tips.b ∈ remaining s l := by
  obtain ⟨a,b⟩ := tipWitness hk s
  constructor
  · obtain ⟨e,he,h|h⟩ := a <;> refine ⟨e,he,?_⟩ <;> rw [h] <;> first | apply left_mem_segment | apply right_mem_segment
  · obtain ⟨e,he,h|h⟩ := b <;> refine ⟨e,he,?_⟩ <;> rw [h] <;> first | apply left_mem_segment | apply right_mem_segment

theorem actualClosedDisk {k : ℤ} (hk : 1≤k) (s : Move) :
    let l := layout k s.branch
    rectangle (s.cut l).disk ∩ remaining s l = {point (s.cut l).tips.a, point (s.cut l).tips.b} := by
  dsimp only
  ext p
  constructor
  · rintro ⟨hd,e,he,hit⟩
    have hh := intersectionOnlyTips hk s (encode p) e he ((box_iff _ _).mpr hd)
      ((box_iff _ _).mpr (inBox_of_segment _ hit))
    exact hh.imp (encode_iff _ _).mp (encode_iff _ _).mp
  · intro h
    obtain ⟨ha,hb⟩ := tipsInDisk hk s
    obtain ⟨wa,wb⟩ := actualTipWitness hk s
    rcases h with h|h
    · subst p; exact ⟨(box_iff _ _).mp (by rwa [(encode_iff _ _).mpr rfl]),wa⟩
    · change p = _ at h; subst p
      exact ⟨(box_iff _ _).mp (by rwa [(encode_iff _ _).mpr rfl]),wb⟩
end
end ReturnGrid
