import ChordOrbit
import Mathlib.Data.Nat.ModEq

/-! A single obstruction for every coprime step s with 3 ≤ s ≤ N/2.
The braid type and the upper bound for the petal number are separate. -/
namespace HardPetal.Chords

def stride (N s : Nat) : Word := (List.range N).map (fun j => (s*j)%N)

@[simp] theorem stride_length (N s : Nat) : (stride N s).length=N := by
  simp [stride]

theorem stride_petal {N s : Nat} (ho : N%2=1) (hc : s.Coprime N) :
    IsPetalWord (stride N s) := by
  apply IsPetalWord.of_nodup_lt (by simpa) (by rw [stride_length]; omega)
  · refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj he
    have z : s*i ≡ s*j [MOD N] := he
    exact (z.cancel_left_of_coprime hc.symm).eq_of_lt_of_lt (List.mem_range.mp hi)
      (List.mem_range.mp hj)
  · intro i hi
    rw [stride_length]
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact Nat.mod_lt _ (by omega)

private theorem entry {N s k i : Nat} (hn : 0<N) (hi : i < (rotPos k (stride N s)).length) :
    (rotPos k (stride N s))[i] = s*(i+k)%N := by
  rw [rotPos_getElem (by simpa)]
  simp only [stride,List.length_map,List.length_range,List.getElem_map,List.getElem_range]
  rw [Nat.mul_mod, Nat.mod_mod,← Nat.mul_mod]

def step (N s a b : Nat) := b=a+s ∨ b+N=a+s

private theorem pair_index {p : Word} {e : Edge} (he : e ∈ pairsAtZero p) :
    ∃ i, ∃ hi : i+1 < p.length, p[i]'(by omega)=e.1 ∧ p[i+1]=e.2 := by
  cases p with
  | nil => contradiction
  | cons z t =>
    obtain ⟨i,hi,ha,hb⟩ := mem_pairsAdj_consecutive t e.1 e.2 he
    exact ⟨i+1,by simp; omega,by simpa using ha,by simpa using hb⟩

private theorem paired_step {N s k : Nat} (hh : 2*s ≤ N) (hn : 0<N) {e : Edge}
    (he : e ∈ pairsAtZero (rotPos k (stride N s))) : step N s e.1 e.2 := by
  obtain ⟨i,hi,ha,hb⟩ := pair_index he
  rw [← ha,← hb]
  rw [entry hn,entry hn,show s*(i+1+k)=s*(i+k)+s by rw [show i+1+k=i+k+1 by omega,Nat.mul_succ]]
  have h := Nat.mod_lt (s*(i+k)) hn
  unfold step
  rw [← Nat.mod_add_mod]
  by_cases g : s*(i+k)%N+s<N
  · left; exact Nat.mod_eq_of_lt g
  · right
    rw [Nat.mod_eq_sub_mod (by omega : N ≤ s*(i+k)%N+s),Nat.mod_eq_of_lt (by omega)]
    omega

private def arc (N s a t : Nat) := (a<t ∧ t<a+s) ∨ (a<t+N ∧ t+N<a+s)

private theorem two_inside {N s a b : Nat} (hs : 3 ≤ s) (hn : 2*s ≤ N)
    (ha : a<N) (hb : b<N) (h : step N s a b) (z : Nat) :
    ∃ t, t<N ∧ t ≠ z ∧ t ≠ a ∧ t ≠ b ∧ arc N s a t := by
  unfold step at h
  by_cases g : a+2<N
  · by_cases e : a+1=z
    · exact ⟨a+2,by unfold arc; omega⟩
    · exact ⟨a+1,by unfold arc; omega⟩
  by_cases e : a+1=N
  · by_cases f : z=0
    · exact ⟨1,by unfold arc; omega⟩
    · exact ⟨0,by unfold arc; omega⟩
  · by_cases f : z=0
    · exact ⟨a+1,by unfold arc; omega⟩
    · exact ⟨0,by unfold arc; omega⟩

private theorem no_mate {N s a b t u : Nat} (hs : 3 ≤ s) (hn : 2*s ≤ N)
    (ha : a<N) (hb : b<N) (h : step N s a b) (hu : u<N)
    (h₁ : arc N s a t) (h₂ : u ≠ a) (h₃ : u ≠ b) (h₄ : side a b t = side a b u)
    (h₅ : step N s t u ∨ step N s u t) : False := by
  simp only [step,arc,side,decide_eq_decide] at h h₁ h₄ h₅
  omega

theorem stride_no_chord {N s : Nat} (ho : N%2=1) (hc : s.Coprime N)
    (hs : 3≤s) (hn : 2*s≤N) : ¬someChord (stride N s) := by
  rintro ⟨_,⟨k,rfl⟩,a,b,he,h⟩
  have hp := (stride_petal ho hc).rotPos k
  have len : (rotPos k (stride N s)).length=N := by simp
  have hy (e : Edge) (h : e ∈ pairsAtZero (rotPos k (stride N s))) :=
    paired_step hn (show 0<N by omega) h
  have hab : step N s a b := hy _ he
  obtain ⟨ha,hb⟩ := pair_bounds hp _ he
  simp only [len] at ha hb
  obtain ⟨t,ht,hz,h₁,h₂,h₃⟩ := two_inside hs hn ha hb hab (rotPos k (stride N s))[0]!
  obtain ⟨u,hu⟩ := Referee.partnerExists hp (z:=t) (by omega) hz
  rcases hu with hu|hu
  · have hne : (a,b) ≠ (t,u) := fun he => h₁ (Prod.mk.inj he).1.symm
    obtain ⟨_,x,_,y⟩ := disjoint_word hp _ he _ hu hne
    have hlt : u<N := len ▸ (pair_bounds hp _ hu).2
    exact no_mate hs hn ha hb hab hlt h₃ (Ne.symm x) (Ne.symm y) (h _ hu) (.inl (hy _ hu))
  · have hne : (a,b) ≠ (u,t) := fun he => h₂ (Prod.mk.inj he).2.symm
    obtain ⟨x,_,y,_⟩ := disjoint_word hp _ he _ hu hne
    have hlt : u<N := len ▸ (pair_bounds hp _ hu).1
    exact no_mate hs hn ha hb hab hlt h₃ (Ne.symm x) (Ne.symm y) (h _ hu).symm (.inr (hy _ hu))

theorem stride_peak {N s B : Nat} (ho : N%2=1) (hc : s.Coprime N)
    (hs : 3≤s) (hn : 2*s≤N) {q : Word} (hq : q.length<N)
    (path : ReachableBounded B (stride N s) q) : N+4≤B := by
  have hp := stride_petal ho hc
  have none := stride_no_chord ho hc hs hn
  have bound := first_peak hp (by rw [stride_length]; omega)
    (fun h => none ((tests_iff hp.1).mp h)) (by simpa) path
  simpa using bound

theorem torus_stride_peak {N s m B : Nat} (hs : 3≤s) (hm : 2≤m)
    (he : N = 2*s*m+1 ∨ N = 2*s*m-1) {q : Word} (hq : q.length<N)
    (path : ReachableBounded B (stride N s) q) : N+4≤B := by
  have d := Nat.gcd_dvd_right s N
  have d' := Nat.dvd_trans (Nat.gcd_dvd_left s N) (Nat.dvd_mul_right s (2*m))
  rw [show s*(2*m) = 2*s*m by rw [← Nat.mul_assoc,Nat.mul_comm s 2]] at d'
  have ge := Nat.mul_le_mul_left (2*s) hm
  have hc : s.Coprime N := by
    apply Nat.dvd_one.mp
    rcases he with e|e
    · have := Nat.dvd_sub d d'
      rwa [show N-2*s*m=1 by omega] at this
    · have := Nat.dvd_sub d' d
      rwa [show 2*s*m-N=1 by omega] at this
  simp only [Nat.mul_assoc] at he ge
  exact stride_peak (by omega) hc hs (by omega) hq path

end HardPetal.Chords
#print axioms HardPetal.Chords.stride_no_chord
#print axioms HardPetal.Chords.stride_peak
#print axioms HardPetal.Chords.torus_stride_peak

