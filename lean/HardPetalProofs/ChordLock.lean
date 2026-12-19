import ChordInsertion
import HardPetalReferee
import Mathlib.Data.List.Permutation

/-! The odd-run test alone certifies a peak of at least N+4.
The permutation list is used to witness finiteness, not for evaluating
the criterion on a word. -/
namespace HardPetal.Chords

theorem Recut.length {p q : Word} (h : Recut p q) : q.length=p.length := by
  induction h with
  | refl => rfl
  | cut _ c ih => exact (cyclicEq_length c).symm.trans ih
  | turn _ ih => rw [rotHeight_length,ih]
  | flip _ ih => rw [symWord_length,ih]

theorem unit_chord {p q : Word} (hp : IsPetalWord p) (ht : TMinusAtHead p q) :
    someChord p := by
  obtain ⟨a,b,l,rfl,hab,_⟩ := ht
  have ex : ∃ r x, l=r++[x] := by
    have hn := hp.1
    simp only [List.length_cons] at hn
    have he : l.reverse ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; simp [this] at hn
    generalize h : l.reverse=t at he
    cases t with
    | nil => contradiction
    | cons x t => exact ⟨t.reverse,x,by simpa using congrArg List.reverse h⟩
  obtain ⟨r,x,rfl⟩ := ex
  refine ⟨x::a::b::r,?_,a,b,by simp [pairsAtZero,pairsAdj],?_⟩
  · simpa using swapCut (a::b::r) [x]
  · intro e _; simp only [side,decide_eq_decide]; omega

theorem locks {p q : Word} (hp : IsPetalWord p) (hn : p.length ≥ 5) (ht : 1 ∉ tests p)
    (hq : q.length < p.length) : ¬ ReachableBounded (p.length+2) p q := by
  classical
  have excluded : ¬someChord p := fun h => ht ((tests_iff hp.1).mpr h)
  have pull {r : Word} (hr : Recut p r) : ¬someChord r := by
    intro h
    exact excluded ((hasAtCut_one _).mp (recut_pull hp hr ((hasAtCut_one _).mpr h)))
  let G := (List.range p.length).permutations.filter (fun u => decide (Recut p u))
  have iffG (u : Word) : u ∈ G ↔ Recut p u := by
    simp only [G,List.mem_filter,List.mem_permutations,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨by rw [← h.length]; exact (h.petal hp).perm_range,h⟩⟩
  apply super_rigid_locks_auto p.length hp.1 hn G
  · intro u hu
    have h := (iffG u).mp hu
    exact ⟨h.petal hp,h.length⟩
  · intro u hu
    exact ⟨u,hu,cyclicEq_symm ⟨1,rfl⟩⟩
  · intro u hu
    exact ⟨_,(iffG _).mpr (.turn ((iffG u).mp hu)),cyclicEq_refl _⟩
  · intro u hu
    exact ⟨_,(iffG _).mpr (.flip ((iffG u).mp hu)),cyclicEq_refl _⟩
  · intro u hu k _
    have h : Recut p (rotPos k u) := .cut ((iffG u).mp hu) ⟨k,rfl⟩
    exact Referee.boolNoDel (fun _ hm => pull h (unit_chord (h.petal hp) hm))
  · intro u hu k _
    have h : Recut p (rotPos k u) := .cut ((iffG u).mp hu) ⟨k,rfl⟩
    apply Referee.boolNoX
    intro v hv
    obtain ⟨e,_,_,he,_⟩ := two_of_exchange (h.petal hp) hv
    exact pull h ⟨_,cyclicEq_refl _,(single_iff _).mp ⟨e,he⟩⟩
  · intro u hu j hj m hm rev s _
    have h := (iffG u).mp hu
    have i : TPlusStep u (tPlusAt u j m rev) :=
      ⟨j,m,rev,by rw [h.length]; omega,by rw [h.length]; exact hm,rfl⟩
    exact Referee.boolNoX (fun _ hx => excluded (closure_to_chord hp
      ⟨_,_,_,_,h,i,.cut (.refl _) ⟨s,rfl⟩,hx⟩))
  · exact (iffG p).mpr (.refl _)
  · exact hq

private theorem odd_cap {B : Nat} {p q : Word} (hp : IsPetalWord p) (ho : B%2=1)
    (h : ReachableBounded (B+1) p q) : ReachableBounded B p q := by
  induction h with
  | refl p _ => exact .refl p (by have := hp.1; omega)
  | step p r q _ hm _ ih =>
    exact .step p r q (by have := hp.1; omega) hm (ih (hm.preserves_isPetalWord hp))

theorem first_peak {p q : Word} {B : Nat} (hp : IsPetalWord p) (hn : p.length ≥ 5)
    (ht : 1 ∉ tests p) (hq : q.length < p.length) (h : ReachableBounded B p q) :
    p.length+4 ≤ B := by
  by_contra hc
  have ho := hp.1
  exact locks hp hn ht hq (odd_cap hp (by omega) (h.mono (by omega)))

theorem both_nine {p q : Word} {B : Nat} (he : p=FigureEight.f ∨ p=g0Word)
    (hq : q.length<9) (h : ReachableBounded B p q) : 13 ≤ B := by
  have hp : IsPetalWord p := (isPetalWordB_true_iff p).mp (by rcases he with rfl|rfl <;> decide)
  have hn : p.length = 9 := by rcases he with rfl|rfl <;> rfl
  have ht : 1 ∉ tests p := by
    rcases he with rfl|rfl
    · rw [example_counts.1]; decide
    · rw [example_counts.2]; decide
  have := first_peak hp (by omega) ht (by rw [hn]; exact hq) h
  omega

end HardPetal.Chords
#print axioms HardPetal.Chords.first_peak
#print axioms HardPetal.Chords.both_nine
