import FrequencyRebase

namespace PetalProbability.Frequency
open Finset Chance Dinner Events PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ}

open HardPetal Chords Block Omega
variable {p q u v : Word} {i j k r s : ℕ}
open HardPetal.Lanes HardPetal.FigureEight

structure Batch (m : ℕ) where
  data : Table
  width : ℕ
  skip : List ℕ

namespace Batch
variable (t : Batch m)

def more := Finset.range t.data.size \ t.skip.toFinset
abbrev Rows := Fin t.data.size ⊕ (↥t.more × Fin t.width)
def amount := t.data.size + (t.data.size-t.skip.length)*t.width

theorem enough : t.amount≤Fintype.card t.Rows := by
  unfold Rows
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  have h := Finset.le_card_sdiff t.skip.toFinset (Finset.range t.data.size)
  rw [card_range] at h
  exact le_trans (Nat.sub_le_sub_left t.skip.toFinset_card_le _) h

def index : t.Rows → ℕ
  | .inl i => i
  | .inr x => x.1
def offset : t.Rows → ℕ
  | .inl _ => 0
  | .inr x => x.2.val+1

theorem both (a : t.Rows) :
    t.index a<t.data.size ∧ t.offset a≤t.width ∧ (t.index a∈t.skip → t.offset a=0) := by
  cases a with
  | inl i => exact ⟨i.isLt,Nat.zero_le _,fun _ => rfl⟩
  | inr x =>
    have d := mem_sdiff.mp x.1.property
    exact ⟨mem_range.mp d.1,x.2.isLt,fun h => (d.2 (List.mem_toFinset.mpr h)).elim⟩

theorem inj {a b : t.Rows} (f : t.index a=t.index b) (g : t.offset a=t.offset b) :
    a=b := by
  cases a <;> cases b <;> simp only [index,offset] at f g
  · exact congrArg Sum.inl (Fin.ext f)
  · omega
  · omega
  exact congrArg Sum.inr (Prod.ext (Subtype.ext f) (Fin.ext (Nat.succ.inj g)))

def input (i : ℕ) := row i t.data.data
def atName (a : t.Rows) := centered (n m) (t.offset a) (t.input (t.index a))

structure Correct : Prop where
  width : t.width=0 ∨ t.width=n m-1
  nodup : t.data.words.Nodup
  legal : ∀ i, i<t.data.size → anchored m (t.input i)
  order : ∀ i, i<t.data.size → Principal (n m) t.width (i∈t.skip) (t.input i)

theorem nodup (c : t.Correct) : Function.Injective t.atName := by
  intro a b f
  obtain ⟨h,w,y⟩ := t.both a
  obtain ⟨j,u,z⟩ := t.both b
  obtain ⟨v,q⟩ := separate c.width (c.legal _ h) (c.legal _ j) (c.order _ h) (c.order _ j)
    w u y z f
  have k := List.inj_on_of_nodup_map c.nodup
  exact t.inj (k (List.mem_range.mpr h) (List.mem_range.mpr j) v) q

theorem contains (c : t.Correct) (R : Sample m → Prop)
    (f : ∀ i, i<t.data.size → ∀ z, Recut (t.input i) (Events.word z) → R z) :
    t.amount≤count R := by
  refine t.enough.trans (many _ (t.nodup c) ?_ R ?_)
  · exact fun a => (story (c.legal _ (t.both a).1) _).1
  intro a z e
  exact f _ (t.both a).1 z (by rw [e];exact (story (c.legal _ (t.both a).1) _).2)

end Batch
end
end PetalProbability.Frequency
