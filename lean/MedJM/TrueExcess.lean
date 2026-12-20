import TintMinimum
import HardPetal.FigureEightCounts
import HardPetal.UnknotSpectrum

/-! Here a peak is minimized over all equivalent words of minimum
size. The numeral in the middle column must itself be justified. -/
namespace HardPetal.MedJM
open Tint
variable {p q : Word} {n e : ℕ}

def Exact (p : Word) (n e : ℕ) :=
  IsPetalWord p ∧ (∀ q, IsPetalWord q → Same p q → n≤q.length) ∧ HasExcess n p e

theorem Exact.attains (h : Exact p n e) :
    ∃ q, Minimum q ∧ q.length=n ∧ ReachableBounded (p.length+e) p q := by
  obtain ⟨q,l,r⟩ := (h.2.2 _).mpr le_rfl
  exact ⟨q,⟨r.preserves_isPetalWord h.1,fun z a u => l ▸
    h.2.1 z a (.trans _ _ _ (path_same h.1 r) u)⟩,l,r⟩

theorem Exact.minimal (h : Exact p n e) (u : IsPetalWord q) (k : Same p q) :
    Minimum q ↔ q.length=n := by
  obtain ⟨s,c,l,r⟩ := h.attains
  constructor
  · intro t
    have g := t.2 s c.1 (.trans _ _ _ (.symm _ _ k) (path_same h.1 r))
    exact le_antisymm (by omega) (h.2.1 _ u k)
  · intro y
    exact ⟨u,fun z a v => y ▸ h.2.1 z a (.trans _ _ _ k v)⟩

theorem Exact.peak (h : Exact p n e) (B : ℕ) :
    (∃ q, Minimum q ∧ ReachableBounded B p q) ↔ p.length+e≤B := by
  rw [← h.2.2 B]
  constructor
  · rintro ⟨q,t,r⟩
    exact ⟨q,(h.minimal t.1 (path_same h.1 r)).mp t,r⟩
  · rintro ⟨q,t,r⟩
    exact ⟨q,(h.minimal (r.preserves_isPetalWord h.1) (path_same h.1 r)).mpr t,r⟩

theorem doubling_excess :
    Exact (linearWord 3) 5 2 ∧ Exact (linearWord 4) 7 4 ∧
    Exact (linearWord 5) 7 2 ∧ Exact (linearWord 6) 9 4 ∧ Exact (linearWord 7) 9 2 := by
  obtain ⟨a,b,c,d,e⟩ := theorem12_excess
  exact ⟨⟨linearWord_isPetalWord _,fun _ => limit below5 (by decide) l₇,a⟩,
    ⟨linearWord_isPetalWord _,fun _ => limit below7 (by decide) l₉,b⟩,
    ⟨linearWord_isPetalWord _,fun _ => limit below7 (by decide) l₁₁,c⟩,
    ⟨linearWord_isPetalWord _,fun _ => limit below9 le_rfl l₁₃,d⟩,
    ⟨linearWord_isPetalWord _,fun _ => limit below9 le_rfl l₁₅,e⟩⟩

open FigureEight

theorem reaches_figure {B : ℕ} (h : IsPetalWord p) (w : ReachableBounded B p target)
    (k : HasExcess 7 p e) : Exact p 7 e :=
  ⟨h,fun q u z => target_minimal.2 q u (.trans _ _ _ (.symm _ _ (path_same h w)) z),k⟩

theorem figure_excess :
    Exact f 7 4 ∧ Exact f₁ 7 2 ∧ Exact start 7 0 ∧ Exact v 7 0 := by
  obtain ⟨a,b,c⟩ := insertion_excess_chain
  exact ⟨reaches_figure ((isPetalWordB_true_iff _).mp (by decide)) f_reduces a,
    reaches_figure ((isPetalWordB_true_iff _).mp (by decide)) f₁_two_insertions.bounded b,
    reaches_figure ((isPetalWordB_true_iff _).mp (by decide)) bounded_reduction c,
    reaches_figure ((isPetalWordB_true_iff _).mp (by decide)) v_reduces v_excess_zero⟩

theorem figure_cost :
    Minimum target ∧ ReachableWithInsertions 13 3 f target ∧
    (∀ B k q, Minimum q → ReachableWithInsertions B k f q → 13≤B ∧ 3≤k) := by
  refine ⟨target_minimal,f_three_insertions,?_⟩
  intro B k q u w
  have t := figure_excess.1
  exact ⟨(t.peak B).mp ⟨q,u,w.bounded⟩,
    f_requires_three ((t.minimal u.1 (path_same t.1 w.bounded)).mp u) w⟩

end HardPetal.MedJM
#print axioms HardPetal.MedJM.Exact.peak
#print axioms HardPetal.MedJM.doubling_excess
#print axioms HardPetal.MedJM.figure_excess
#print axioms HardPetal.MedJM.figure_cost
