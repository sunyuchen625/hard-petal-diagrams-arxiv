import HardPetal.OmegaBlockers
import HardPetal.OmegaOrbit

namespace HardPetal.Omega

/-- Two cyclic neighbors of `p` differ by `±1 mod p.length`. -/
def HasModUnitGap (p : Word) : Prop :=
  ∃ j, j < p.length ∧
    (Suc p.length (p[j]!) (p[(j + 1) % p.length]!) ∨
     Suc p.length (p[(j + 1) % p.length]!) (p[j]!))

private theorem orbitWord_getElem_false {p : Word} (hp : 0 < p.length) (r s i : Nat)
    (hi : i < p.length) :
    (orbitWord p r s false)[i]! = spin p.length r (p[(i + s) % p.length]!) := by
  have hlen : (orbitWord p r s false).length = p.length := orbitWord_length p r s false
  rw [getElem!_pos _ i (by omega)]
  simp only [orbitWord, Bool.false_eq_true, ↓reduceIte]
  rw [rotPos_getElem (by simpa using hp) s i (by simpa using hi)]
  simp only [List.length_map, List.getElem_map]
  rw [getElem!_pos p _ (Nat.mod_lt _ hp)]

private theorem orbitWord_getElem_true {p : Word} (hp : 0 < p.length) (r s i : Nat)
    (hi : i < p.length) :
    (orbitWord p r s true)[i]! =
      p.length - 1 - spin p.length r (p[p.length - 1 - (i + s) % p.length]!) := by
  have hlen : (orbitWord p r s true).length = p.length := orbitWord_length p r s true
  rw [getElem!_pos _ i (by omega)]
  simp only [orbitWord, ↓reduceIte]
  rw [rotPos_getElem (by simp [symWord]; exact hp) s i (by simpa [symWord] using hi)]
  simp only [symWord, List.length_map, List.length_reverse, List.getElem_map, List.getElem_reverse]
  have hidx : p.length - 1 - (i + s) % p.length < p.length := by
    have := Nat.mod_lt (i + s) hp; omega
  rw [getElem!_pos p _ hidx]

/-- Lemma 2.1 (first assertion), for every odd `N ≥ 3`: a dihedral orbit admits a deletion
    precisely when two cyclic neighbors differ by `±1 mod N`. -/
theorem orbit_admits_deletion_iff {p : Word} (hp : IsPetalWord p) (hN : 3 ≤ p.length) :
    (∃ q z, InDihedralOrbit p q ∧ TMinusAtHead q z) ↔ HasModUnitGap p := by
  have hpos : 0 < p.length := by omega
  constructor
  · rintro ⟨q, z, ⟨r, s, rev, hr, rfl⟩, a, b, rest, hq, hab, _⟩
    have h0 : (orbitWord p r s rev)[0]! = a := by rw [hq]; rfl
    have h1 : (orbitWord p r s rev)[1]! = b := by rw [hq]; rfl
    cases rev
    · rw [orbitWord_getElem_false hpos r s 0 (by omega)] at h0
      rw [orbitWord_getElem_false hpos r s 1 (by omega)] at h1
      let j := s % p.length
      have hj : j < p.length := Nat.mod_lt s hpos
      have h0' : (0 + s) % p.length = j := by simp [j]
      have h1' : (1 + s) % p.length = (j + 1) % p.length := by
        simp only [j, Nat.add_mod, Nat.mod_mod]
        rw [Nat.add_comm]
      rw [h0'] at h0; rw [h1'] at h1
      have ha_lt : p[j]! < p.length := by rw [getElem!_pos p j hj]; exact hp.getElem_lt j hj
      have hb_lt : p[(j + 1) % p.length]! < p.length := by
        have hlt := Nat.mod_lt (j + 1) hpos
        rw [getElem!_pos p _ hlt]; exact hp.getElem_lt _ hlt
      refine ⟨j, hj, ?_⟩
      rcases hab with h | h
      · left; exact spin_suc_of_unit hr ha_lt hb_lt (by omega)
      · right; exact spin_suc_of_unit hr hb_lt ha_lt (by omega)
    · rw [orbitWord_getElem_true hpos r s 0 (by omega)] at h0
      rw [orbitWord_getElem_true hpos r s 1 (by omega)] at h1
      let i0 := p.length - 1 - (0 + s) % p.length
      let j := p.length - 1 - (1 + s) % p.length
      have hj : j < p.length := by
        have := Nat.mod_lt (1 + s) hpos; dsimp [j]; omega
      let r1 := s % p.length
      have hr1 : r1 < p.length := Nat.mod_lt s hpos
      have h0s : (0 + s) % p.length = r1 := by simp [r1]
      have h1s : (1 + s) % p.length =
          if r1 + 1 < p.length then r1 + 1 else 0 := by
        rw [Nat.add_comm 1 s, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p.length)]
        change (r1 + 1) % p.length = _
        split
        · exact Nat.mod_eq_of_lt ‹_›
        · rw [show r1 + 1 = p.length by omega, Nat.mod_self]
      have hi0 : i0 = (j + 1) % p.length := by
        dsimp [i0, j]
        rw [h0s, h1s]
        by_cases hlast : r1 + 1 < p.length
        · simp only [hlast, ↓reduceIte]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · simp only [hlast, ↓reduceIte, Nat.sub_zero]
          rw [show p.length - 1 + 1 = p.length by omega, Nat.mod_self]; omega
      have hj_lt : p[j]! < p.length := by rw [getElem!_pos p j hj]; exact hp.getElem_lt j hj
      have hi0_lt : p[i0]! < p.length := by
        rw [hi0]
        have hlt := Nat.mod_lt (j + 1) hpos
        rw [getElem!_pos p _ hlt]; exact hp.getElem_lt _ hlt
      have hsj : spin p.length r (p[j]!) < p.length := spin_lt hr hj_lt
      have hsi0 : spin p.length r (p[i0]!) < p.length := spin_lt hr hi0_lt
      have h0' : p.length - 1 - spin p.length r (p[i0]!) = a := h0
      have h1' : p.length - 1 - spin p.length r (p[j]!) = b := h1
      refine ⟨j, hj, ?_⟩
      rw [← hi0]
      rcases hab with h | h
      · left; exact spin_suc_of_unit hr hj_lt hi0_lt (by omega)
      · right; exact spin_suc_of_unit hr hi0_lt hj_lt (by omega)
  · rintro ⟨j, hj, hsuc⟩
    have hj1 : (j + 1) % p.length < p.length := Nat.mod_lt _ hpos
    have ha_lt : p[j]! < p.length := by rw [getElem!_pos p j hj]; exact hp.getElem_lt j hj
    have hb_lt : p[(j + 1) % p.length]! < p.length := by
      rw [getElem!_pos p _ hj1]; exact hp.getElem_lt _ hj1
    have mk_del : ∀ r, r < p.length →
        ((orbitWord p r j false)[0]! + 1 = (orbitWord p r j false)[1]! ∨
         (orbitWord p r j false)[1]! + 1 = (orbitWord p r j false)[0]!) →
        ∃ q z, InDihedralOrbit p q ∧ TMinusAtHead q z := by
      intro r hr hunit
      let q := orbitWord p r j false
      have hqlen : q.length = p.length := orbitWord_length p r j false
      cases hq0 : q with
      | nil => simp [hq0] at hqlen; omega
      | cons x rest0 =>
        cases rest0 with
        | nil => simp [hq0] at hqlen; omega
        | cons y rest =>
          have hx : q[0]! = x := by rw [hq0]; rfl
          have hy : q[1]! = y := by rw [hq0]; rfl
          refine ⟨q, rest.map (fun t => if t < min x y then t else t - 2),
            ⟨r, j, false, hr, rfl⟩, x, y, rest, hq0, ?_, rfl⟩
          rw [← hx, ← hy]; exact hunit
    rcases hsuc with hab | hba
    · let r0 := (p.length - p[j]!) % p.length
      have hr0 : r0 < p.length := Nat.mod_lt _ hpos
      apply mk_del r0 hr0
      rw [orbitWord_getElem_false hpos r0 j 0 (by omega),
          orbitWord_getElem_false hpos r0 j 1 (by omega),
          Nat.zero_add, Nat.mod_eq_of_lt hj, Nat.add_comm 1 j]
      left
      unfold Suc at hab
      unfold spin r0
      by_cases h0 : p[j]! = 0
      · simp only [h0, Nat.sub_zero, Nat.mod_self] at hab ⊢
        split <;> split <;> omega
      · rw [Nat.mod_eq_of_lt (by omega : p.length - p[j]! < p.length)]
        split <;> split <;> omega
    · let r0 := (p.length - p[(j + 1) % p.length]!) % p.length
      have hr0 : r0 < p.length := Nat.mod_lt _ hpos
      apply mk_del r0 hr0
      rw [orbitWord_getElem_false hpos r0 j 0 (by omega),
          orbitWord_getElem_false hpos r0 j 1 (by omega),
          Nat.zero_add, Nat.mod_eq_of_lt hj, Nat.add_comm 1 j]
      right
      unfold Suc at hba
      unfold spin r0
      by_cases h0 : p[(j + 1) % p.length]! = 0
      · simp only [h0, Nat.sub_zero, Nat.mod_self] at hba ⊢
        split <;> split <;> omega
      · rw [Nat.mod_eq_of_lt (by omega : p.length - p[(j + 1) % p.length]! < p.length)]
        split <;> split <;> omega

/-- Two edges `(u, u+1)` and `(v, v+1)` on `ℤ/Nℤ` with `0 ≤ u < v < N` are vertex-disjoint. -/
def DisjointEdges (N u v : Nat) : Prop :=
  u + 2 ≤ v ∧ v < N ∧ (v + 1 < N ∨ 0 < u)

/-- General cyclic even-arc predicate: `t` starts a pair at an even offset along the
    unique even-length arc remaining after deleting `{u, u+1, v, v+1}` from `ℤ/Nℤ`, including
    wrapped offsets crossing `0`. -/
def OnFullEvenArc (N u v t : Nat) : Prop :=
  t < N ∧
  ((u % 2 = v % 2 ∧ u + 2 ≤ t ∧ t + 2 ≤ v ∧ t % 2 = u % 2) ∨
   (u % 2 ≠ v % 2 ∧
     let s := if v + 2 < N then v + 2 else v + 2 - N
     let d := if s ≤ t then t - s else t + N - s
     d + 1 < N - 2 - (v - u) ∧ d % 2 = 0))

/-- `OnFullEvenArc` strictly generalizes `OnEvenArc`. -/
theorem onFullEvenArc_of_onEvenArc {N u v t : Nat} (hodd : N % 2 = 1)
    (hd : DisjointEdges N u v) (ht : t < N) (h : OnEvenArc u v t) :
    OnFullEvenArc N u v t := by
  rcases hd with ⟨huv, hv, hwrap⟩
  refine ⟨ht, ?_⟩
  rcases h with ⟨hpar, h1, h2, htpar⟩ | ⟨hpar, h1, htpar⟩
  · exact Or.inl ⟨hpar, h1, h2, htpar⟩
  · right
    refine ⟨hpar, ?_⟩
    dsimp only
    have hlt : v + 2 < N := by omega
    simp only [hlt, ↓reduceIte, h1]
    omega

/-- Lemma 2.1 (even-arc forced pairing), in full cyclic generality including wrapped offsets. -/
theorem paired_of_fullEvenArc {N b u v t : Nat} (hodd : N % 2 = 1)
    (hb : b < N) (hd : DisjointEdges N u v)
    (pu : Paired N b u) (pv : Paired N b v) (arc : OnFullEvenArc N u v t) :
    Paired N b t := by
  rcases hd with ⟨huv, hv, hwrap⟩
  rcases arc with ⟨ht, hcase⟩
  unfold Paired at *
  rcases hcase with ⟨hpar, h1, h2, htpar⟩ | ⟨hpar, h1, h2⟩
  · split at pu <;> split at pv <;> split <;> omega
  · by_cases hlt : v + 2 < N
    · simp only [hlt, ↓reduceIte] at h1 h2
      by_cases hst : v + 2 ≤ t
      · simp only [hst, ↓reduceIte] at h1 h2
        split at pu <;> split at pv <;> split <;> omega
      · simp only [hst, ↓reduceIte] at h1 h2
        split at pu <;> split at pv <;> split <;> omega
    · simp only [hlt, ↓reduceIte] at h1 h2
      by_cases hst : v + 2 - N ≤ t
      · simp only [hst, ↓reduceIte] at h1 h2
        split at pu <;> split at pv <;> split <;> omega
      · simp only [hst, ↓reduceIte] at h1 h2
        split at pu <;> split at pv <;> split <;> omega

/-- The unmatched basepoint `b` cannot start a forced pair on the even arc. -/
theorem basepoint_not_on_fullEvenArc {N b u v : Nat} (hodd : N % 2 = 1)
    (hb : b < N) (hd : DisjointEdges N u v)
    (pu : Paired N b u) (pv : Paired N b v) :
    ¬ OnFullEvenArc N u v b := by
  intro harc
  have pb := paired_of_fullEvenArc hodd hb hd pu pv harc
  unfold Paired at pb
  simp at pb

private theorem fullEvenArc_disjoint_endpoints {N u v t : Nat} (hodd : N % 2 = 1)
    (hd : DisjointEdges N u v) (harc : OnFullEvenArc N u v t) :
    t ≠ u ∧ t ≠ (u + 1) % N ∧ t ≠ v ∧ t ≠ (v + 1) % N ∧
    (t + 1) % N ≠ u ∧ (t + 1) % N ≠ (u + 1) % N ∧
    (t + 1) % N ≠ v ∧ (t + 1) % N ≠ (v + 1) % N := by
  rcases hd with ⟨huv, hv, hwrap⟩
  rcases harc with ⟨ht, hcase⟩
  have hNpos : 0 < N := by omega
  have hu1 : (u + 1) % N = u + 1 := Nat.mod_eq_of_lt (by omega)
  have hv1 : (v + 1) % N = if v + 1 < N then v + 1 else 0 := by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [show v + 1 = N by omega, Nat.mod_self]
  have ht1 : (t + 1) % N = if t + 1 < N then t + 1 else 0 := by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [show t + 1 = N by omega, Nat.mod_self]
  rw [hu1, hv1, ht1]
  rcases hcase with ⟨hpar, h1, h2, htpar⟩ | ⟨hpar, h1, h2⟩
  · repeat' first | split | constructor | omega
  · split at h1 <;> split at h1 <;> (repeat' first | split | constructor | omega)

private theorem pairsAdj_getElem {l : Word} {i : Nat} (hi : i + 1 < l.length) (heven : i % 2 = 0) :
    (l[i]!, l[i + 1]!) ∈ pairsAdj l := by
  match l with
  | [] | [_] => simp at hi
  | a :: b :: rest =>
    cases i with
    | zero => simp [pairsAdj]
    | succ i =>
      cases i with
      | zero => omega
      | succ i =>
        simp only [pairsAdj, List.mem_cons]
        right
        simpa using pairsAdj_getElem (l := rest) (i := i) (by simp at hi; omega) (by omega)

private theorem paired_mem_pairsAtZero_orbit {p : Word} (hp : IsPetalWord p)
    (r : Nat) {b t : Nat} (hb : b < p.length) (ht : t < p.length) (pt : Paired p.length b t) :
    (spin p.length r (p[t]!), spin p.length r (p[(t + 1) % p.length]!)) ∈
      pairsAtZero (orbitWord p r b false) := by
  let q := orbitWord p r b false
  have hpos : 0 < p.length := hp.2.1
  have hqlen : q.length = p.length := orbitWord_length p r b false
  let d := if b ≤ t then t - b else t + p.length - b
  have hd_odd : d % 2 = 1 := pt
  have hd_lt : d < p.length := by dsimp [d]; split <;> omega
  have hd1_lt : d + 1 < q.length := by rw [hqlen]; have := hp.1; omega
  have hmem : (q[d]!, q[d + 1]!) ∈ pairsAtZero q := by
    cases hq : q with
    | nil => simp [hq] at hqlen; omega
    | cons x rest =>
      simp only [pairsAtZero]
      obtain ⟨k, hk⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      have h1 : k + 1 < rest.length := by simp [hq] at hd1_lt; omega
      have h2 : k % 2 = 0 := by omega
      have hpair := pairsAdj_getElem (l := rest) h1 h2
      simpa [hk] using hpair
  have hq_d : q[d]! = spin p.length r (p[t]!) := by
    rw [orbitWord_getElem_false hpos r b d hd_lt]
    congr 2
    dsimp [d]
    split
    · rw [show t - b + b = t by omega, Nat.mod_eq_of_lt ht]
    · rw [show t + p.length - b + b = t + p.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  have hq_d1 : q[d + 1]! = spin p.length r (p[(t + 1) % p.length]!) := by
    rw [orbitWord_getElem_false hpos r b (d + 1) (by omega)]
    congr 2
    dsimp [d]
    split
    · rw [show t - b + 1 + b = t + 1 by omega]
    · rw [show t + p.length - b + 1 + b = (t + 1) + p.length by omega, Nat.add_mod_right]
  rwa [hq_d, hq_d1] at hmem

/-- Lemma 2.1 (second assertion, full cyclic generality for every odd `N ≥ 3`):
    if two disjoint edges `(u, u+1)` and `(v, v+1)` occur as the distinguished pairs of an exchange
    after height rotation `r` and basepoint cut `b`, then each pair `(t, t+1)` starting at an even
    offset on the unique even-length cyclic arc is forced in `P_b` and its two rotated heights lie in the
    same open height interval between `{m, m+1}` and `{w, w+1}`. -/
theorem lemma21_evenArc {p : Word} (hp : IsPetalWord p) {r b u v m w : Nat}
    (_hr : r < p.length) (hb : b < p.length) (hd : DisjointEdges p.length u v)
    (pu : Paired p.length b u) (pv : Paired p.length b v)
    (_hmw : m + 2 ≤ w) (_hw : w + 1 < p.length)
    (hdist : Distinguished p.length r m w
      (p[u]!, p[(u + 1) % p.length]!) (p[v]!, p[(v + 1) % p.length]!))
    (hall : ∀ uv ∈ pairsAtZero (orbitWord p r b false), validOtherPair m w uv.1 uv.2 = true)
    {t : Nat} (harc : OnFullEvenArc p.length u v t) :
    Paired p.length b t ∧
    let x := spin p.length r (p[t]!)
    let y := spin p.length r (p[(t + 1) % p.length]!)
    x ≠ m ∧ x ≠ m + 1 ∧ x ≠ w ∧ x ≠ w + 1 ∧
    y ≠ m ∧ y ≠ m + 1 ∧ y ≠ w ∧ y ≠ w + 1 ∧
    ((m + 2 ≤ x ∧ x ≤ w - 1) ↔ (m + 2 ≤ y ∧ y ≤ w - 1)) := by
  have pt : Paired p.length b t := paired_of_fullEvenArc hp.1 hb hd pu pv harc
  refine ⟨pt, ?_⟩
  have hmem := paired_mem_pairsAtZero_orbit hp r hb harc.1 pt
  have hval := hall _ hmem
  have hpos : 0 < p.length := hp.2.1
  have hdisj := fullEvenArc_disjoint_endpoints hp.1 hd harc
  have nodup_inj : ∀ (l : Word), l.Nodup → ∀ i j, (hi : i < l.length) → (hj : j < l.length) →
      l[i] = l[j] → i = j := by
    intro l
    induction l with
    | nil => intro _ _ _ hi; simp at hi
    | cons a t ih =>
      intro hnd i j hi hj heq
      rcases List.nodup_cons.mp hnd with ⟨ha, ht⟩
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact (ha (heq ▸ List.getElem_mem (by simp at hj; omega))).elim
      | succ i =>
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact (ha (heq.symm ▸ List.getElem_mem (by simp at hi; omega))).elim
        | succ j => exact congrArg Nat.succ (ih ht i j (by simp at hi; omega) (by simp at hj; omega) heq)
  have hinj : ∀ i j, i < p.length → j < p.length →
      spin p.length r (p[i]!) = spin p.length r (p[j]!) → i = j := by
    intro i j hi hj heq
    have hpi : p[i]! < p.length := by rw [getElem!_pos p i hi]; exact hp.getElem_lt i hi
    have hpj : p[j]! < p.length := by rw [getElem!_pos p j hj]; exact hp.getElem_lt j hj
    have hpeq : p[i]! = p[j]! := by
      unfold spin at heq; split at heq <;> split at heq <;> omega
    rw [getElem!_pos p i hi, getElem!_pos p j hj] at hpeq
    exact nodup_inj p hp.nodup i j hi hj hpeq
  have hu : u < p.length := by rcases hd with ⟨h1, h2, _⟩; omega
  have hv : v < p.length := hd.2.1
  have hu1 : (u + 1) % p.length < p.length := Nat.mod_lt _ hpos
  have hv1 : (v + 1) % p.length < p.length := Nat.mod_lt _ hpos
  have ht1 : (t + 1) % p.length < p.length := Nat.mod_lt _ hpos
  have hne_idx : ∀ k, k < p.length → k ≠ u → k ≠ (u + 1) % p.length →
      k ≠ v → k ≠ (v + 1) % p.length →
      let z := spin p.length r (p[k]!)
      z ≠ m ∧ z ≠ m + 1 ∧ z ≠ w ∧ z ≠ w + 1 := by
    intro k hk hku hku1 hkv hkv1
    dsimp only
    rcases hdist with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1 h2
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; rcases h1 with ⟨ha, _⟩ | ⟨_, hb'⟩
        · exact hku (hinj k u hk hu (h.trans ha.symm))
        · exact hku1 (hinj k _ hk hu1 (h.trans hb'.symm))
      · intro h; rcases h2 with ⟨ha, _⟩ | ⟨_, hb'⟩
        · exact hkv (hinj k v hk hv (h.trans ha.symm))
        · exact hkv1 (hinj k _ hk hv1 (h.trans hb'.symm))
      · intro h; rcases h2 with ⟨_, hb'⟩ | ⟨ha, _⟩
        · exact hkv1 (hinj k _ hk hv1 (h.trans hb'.symm))
        · exact hkv (hinj k v hk hv (h.trans ha.symm))
      · intro h; rcases h1 with ⟨_, hb'⟩ | ⟨ha, _⟩
        · exact hku1 (hinj k _ hk hu1 (h.trans hb'.symm))
        · exact hku (hinj k u hk hu (h.trans ha.symm))
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; rcases h1 with ⟨ha, _⟩ | ⟨_, hb'⟩
        · exact hkv (hinj k v hk hv (h.trans ha.symm))
        · exact hkv1 (hinj k _ hk hv1 (h.trans hb'.symm))
      · intro h; rcases h2 with ⟨ha, _⟩ | ⟨_, hb'⟩
        · exact hku (hinj k u hk hu (h.trans ha.symm))
        · exact hku1 (hinj k _ hk hu1 (h.trans hb'.symm))
      · intro h; rcases h2 with ⟨_, hb'⟩ | ⟨ha, _⟩
        · exact hku1 (hinj k _ hk hu1 (h.trans hb'.symm))
        · exact hku (hinj k u hk hu (h.trans ha.symm))
      · intro h; rcases h1 with ⟨_, hb'⟩ | ⟨ha, _⟩
        · exact hkv1 (hinj k _ hk hv1 (h.trans hb'.symm))
        · exact hkv (hinj k v hk hv (h.trans ha.symm))
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hne_idx t harc.1 hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2.1
  obtain ⟨hy1, hy2, hy3, hy4⟩ :=
    hne_idx ((t + 1) % p.length) ht1 hdisj.2.2.2.2.1 hdisj.2.2.2.2.2.1
      hdisj.2.2.2.2.2.2.1 hdisj.2.2.2.2.2.2.2
  refine ⟨hx1, hx2, hx3, hx4, hy1, hy2, hy3, hy4, ?_⟩
  simp only [validOtherPair, samePair, Bool.or_eq_true, Bool.and_eq_true,
    ← Bool.decide_and, beq_iff_eq, decide_eq_decide, decide_eq_true_eq] at hval
  rcases hval with ((⟨h1, _⟩ | ⟨_, h2⟩) | (⟨h1, _⟩ | ⟨_, h2⟩)) | hiff
  · exact (hx1 h1).elim
  · exact (hy1 h2).elim
  · exact (hx2 h1).elim
  · exact (hy2 h2).elim
  · exact hiff

end HardPetal.Omega
