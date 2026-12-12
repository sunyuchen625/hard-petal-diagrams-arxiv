import OriginalGrid
import ReturnReal
import Mathlib.Analysis.Convex.PathConnected
namespace ReturnGrid
noncomputable section
set_option maxHeartbeats 1200000
instance : Finite Step := Finite.of_injective
  (fun s=>match s with | .up=>0 | .acrossY=>1 | .down=>2 | .acrossX=>(3:Fin 4))
  (by intro a b; cases a <;> cases b <;> simp)
instance : TopologicalSpace Step := ⊥
instance : DiscreteTopology Step := ⟨rfl⟩
abbrev EdgeIndex (n : ℕ) := Fin (2*n+1) × Step
abbrev Param (n : ℕ) := EdgeIndex n × unitInterval
def idx {n : ℕ} (u : EdgeIndex n) : ℤ×Step := ((u.1.val : ℤ),u.2)
def ge {n : ℕ} (u : EdgeIndex n) := gridEdge n (idx u).1 (idx u).2
def trace {n : ℕ} (a : Param n) := Path.segment (point (ge a.1).a) (point (ge a.1).b) a.2
def joinRel (n : ℕ) (a b : Param n) := following n (idx a.1).1 (idx a.1).2=idx b.1 ∧ a.2=1 ∧ b.2=0
abbrev Polygon (n : ℕ) := Quot (joinRel n)
theorem glue {n : ℕ} {u v : EdgeIndex n} (h : following n (idx u).1 (idx u).2=idx v) :
    (ge u).b=(ge v).a := by
  simpa [ge,h] using attached n (idx u).1 (idx u).2
theorem respect {n : ℕ} (a b : Param n) (h : joinRel n a b) : trace a=trace b := by
  obtain ⟨e,ha,hb⟩ := h
  simp [trace,ha,hb,glue e]
def embed (n : ℕ) : Polygon n → Space := Quot.lift trace respect
theorem idxInj {n : ℕ} : Function.Injective (@idx n) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp_all [idx,Prod.ext_iff,Fin.ext_iff]
theorem pointInj : Function.Injective point := by
  rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ h; simpa [point] using h
theorem bounds {n : ℕ} (u : EdgeIndex n) : 0≤(idx u).1 ∧ (idx u).1≤2*(n:ℤ) := by
  have h := u.1.isLt
  simp [idx]; omega
theorem traceInj {n : ℕ} (hn : 1≤n) (u : EdgeIndex n) :
    Function.Injective (Path.segment (point (ge u).a) (point (ge u).b)) := by
  apply Path.segment_injective_of_ne
  exact pointInj.ne (gridNondegenerate n _ (by exact_mod_cast hn) (bounds u).1 (bounds u).2 _)
theorem onEdge {n : ℕ} (a : Param n) : trace a∈line (ge a.1) := by
  rw [line,← Path.range_segment]; exact ⟨_,rfl⟩
theorem meetJoin {n : ℕ} (hn : 1≤n) (a b : Param n)
    (same : trace a=trace b) (e : following n (idx a.1).1 (idx a.1).2=idx b.1)
    (h : trace a=point (ge a.1).b) : joinRel n a b := by
  refine ⟨e,traceInj hn a.1 ?_,traceInj hn b.1 ?_⟩
  · rw [Path.target]; exact h
  · rw [Path.source]; exact same.symm.trans (h.trans (congrArg point (glue e)))
theorem embeddedGrid {n : ℕ} (hn : 1≤n) : Topology.IsClosedEmbedding (embed n) := by
  apply Continuous.isClosedEmbedding
  · apply continuous_quot_lift
    apply continuous_prod_of_discrete_left.mpr
    intro i
    exact (Path.segment (point (ge i).a) (point (ge i).b)).continuous
  · intro a b
    induction a using Quot.inductionOn with | h a =>
    induction b using Quot.inductionOn with | h b =>
    intro hab
    change trace a=trace b at hab
    let q := encode (trace a)
    have on (d : Param n) : inBox (ge d.1) (encode (trace d)) :=
      (box_iff ..).mpr (inBox_of_segment _ (onEdge d))
    obtain h|⟨e,h⟩|⟨e,h⟩ := gridIntersections n _ _ (by exact_mod_cast hn)
      (bounds a.1).1 (bounds a.1).2 (bounds b.1).1 (bounds b.1).2 _ _ q (on a) (hab ▸ on b)
    · have hi := idxInj (show idx a.1=idx b.1 from h)
      rcases a with ⟨i,t⟩; rcases b with ⟨j,v⟩
      dsimp only at hi; subst j
      have eq := traceInj hn i hab
      change t=v at eq; subst v; rfl
    · exact Quot.sound (meetJoin hn a b hab e ((encode_iff ..).mp h))
    · apply Eq.symm; apply Quot.sound
      apply meetJoin hn b a hab.symm e
      exact hab.symm.trans ((encode_iff ..).mp h)
theorem rangeGrid (n : ℕ) (p : Space) : p∈Set.range (embed n) ↔ ∃ i : EdgeIndex n, p∈line (ge i) := by
  constructor
  · rintro ⟨q,rfl⟩; induction q using Quot.inductionOn with | h a => exact ⟨a.1,onEdge a⟩
  · rintro ⟨i,hi⟩
    rw [line,←Path.range_segment] at hi
    obtain ⟨t,rfl⟩ := hi; exact ⟨Quot.mk _ (i,t),rfl⟩
end
end ReturnGrid
