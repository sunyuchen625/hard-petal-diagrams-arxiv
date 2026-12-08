namespace HardPetal

abbrev Word := List Nat

def IsPetalWord (p : Word) : Prop :=
  p.length % 2 = 1 ∧ p.length ≥ 1 ∧ ∀ x, x < p.length → p.count x = 1

def isPetalWordB (p : Word) : Bool :=
  p.length % 2 == 1 && (p.length ≥ 1) && (List.range p.length).all (fun x => p.count x == 1)

def rotPos (k : Nat) (p : Word) : Word :=
  if p.length = 0 then [] else p.drop (k % p.length) ++ p.take (k % p.length)

def CyclicEq (p q : Word) : Prop :=
  ∃ k, rotPos k p = q

def cyclicEqB (p q : Word) : Bool :=
  p.length == q.length && (List.range (p.length + 1)).any (fun k => rotPos k p == q)

def rotHeight (p : Word) : Word :=
  p.map (fun x => (x + 1) % p.length)

def symWord (p : Word) : Word :=
  p.reverse.map (fun x => p.length - 1 - x)

def adjPairs (p : Word) : List (Nat × Nat) :=
  p.zip (rotPos 1 p)

@[simp] theorem rotPos_length (k : Nat) (p : Word) : (rotPos k p).length = p.length := by
  unfold rotPos
  split
  · next h => simp [h]
  · next h =>
    simp only [List.length_append, List.length_drop, List.length_take]
    have hlt : k % p.length < p.length := Nat.mod_lt k (Nat.pos_of_ne_zero h)
    omega

@[simp] theorem rotHeight_length (p : Word) : (rotHeight p).length = p.length := by
  simp [rotHeight]

@[simp] theorem symWord_length (p : Word) : (symWord p).length = p.length := by
  simp [symWord]

theorem rotPos_zero (p : Word) : rotPos 0 p = p := by
  unfold rotPos
  split
  · next h => exact (List.length_eq_zero_iff.mp h).symm
  · simp

theorem rotPos_mod (k : Nat) (p : Word) : rotPos (k % p.length) p = rotPos k p := by
  unfold rotPos
  split
  · rfl
  · next h =>
    have hp : 0 < p.length := Nat.pos_of_ne_zero h
    simp [Nat.mod_eq_of_lt (Nat.mod_lt k hp)]

theorem rotPos_getElem {p : Word} (hp : 0 < p.length) (k i : Nat) (hi : i < (rotPos k p).length) :
    (rotPos k p)[i] = p[(i + k) % p.length]'(Nat.mod_lt _ hp) := by
  have hi' : i < p.length := by simpa [rotPos_length] using hi
  unfold rotPos
  have hne : p.length ≠ 0 := Nat.ne_of_gt hp
  simp only [hne, ↓reduceIte]
  let r := k % p.length
  have hr : r < p.length := Nat.mod_lt k hp
  have hd : (p.drop r).length = p.length - r := List.length_drop
  by_cases hlt : i < p.length - r
  · have hlt' : i < (p.drop r).length := by omega
    rw [List.getElem_append_left hlt']
    rw [List.getElem_drop]
    have heq : (i + k) % p.length = r + i := by
      rw [Nat.add_mod, show k % p.length = r from rfl, Nat.add_comm (i % p.length) r,
          Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt (by omega)]
    congr 1
    omega
  · have hge : (p.drop r).length ≤ i := by omega
    rw [List.getElem_append_right hge]
    rw [List.getElem_take]
    have heq : (i + k) % p.length = i - (p.length - r) := by
      rw [Nat.add_mod, show k % p.length = r from rfl, Nat.mod_eq_of_lt hi']
      have h2 : i + r ≥ p.length := by omega
      rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)]
      omega
    congr 1
    omega

theorem rotPos_add (a b : Nat) (p : Word) : rotPos a (rotPos b p) = rotPos (a + b) p := by
  by_cases hp : p.length = 0
  · have hp0 : p = [] := List.length_eq_zero_iff.mp hp
    subst hp0; simp [rotPos]
  · have hpos : 0 < p.length := Nat.pos_of_ne_zero hp
    apply List.ext_getElem
    · simp [rotPos_length]
    · intro i h1 h2
      rw [rotPos_getElem (by simpa [rotPos_length] using hpos) a i h1]
      have hlen1 : (rotPos b p).length = p.length := rotPos_length b p
      rw [rotPos_getElem hpos b _ (by rw [hlen1]; exact Nat.mod_lt _ hpos)]
      rw [rotPos_getElem hpos (a + b) i h2]
      congr 1
      simp only [hlen1, Nat.mod_add_mod]
      congr 1
      omega

theorem cyclicEq_refl (p : Word) : CyclicEq p p := ⟨0, rotPos_zero p⟩

theorem cyclicEq_trans {p q r : Word} : CyclicEq p q → CyclicEq q r → CyclicEq p r := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨b + a, ?_⟩
  rw [← rotPos_add, ha, hb]

theorem cyclicEq_symm {p q : Word} : CyclicEq p q → CyclicEq q p := by
  rintro ⟨k, hk⟩
  by_cases hp : p.length = 0
  · have hp0 : p = [] := List.length_eq_zero_iff.mp hp
    subst hp0; rw [← hk]; simp [rotPos]; exact ⟨0, rfl⟩
  · have hpos : 0 < p.length := Nat.pos_of_ne_zero hp
    refine ⟨p.length - k % p.length, ?_⟩
    rw [← hk, rotPos_add]
    have hmod : (p.length - k % p.length + k) % p.length = 0 := by
      have h1 : k % p.length < p.length := Nat.mod_lt k hpos
      rw [Nat.add_mod]
      by_cases hk0 : k % p.length = 0
      · simp [hk0]
      · have hlt : p.length - k % p.length < p.length := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have hsum : p.length - k % p.length + k % p.length = p.length := by omega
        rw [hsum, Nat.mod_self]
    rw [← rotPos_mod, hmod, rotPos_zero]

theorem cyclicEq_length {p q : Word} (h : CyclicEq p q) : p.length = q.length := by
  rcases h with ⟨k, rfl⟩
  exact (rotPos_length k p).symm

theorem cyclicEqB_true_iff (p q : Word) : cyclicEqB p q = true ↔ CyclicEq p q := by
  unfold cyclicEqB CyclicEq
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨_, k, _, hk⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    refine ⟨(rotPos_length k p).symm, ?_⟩
    by_cases hp : p.length = 0
    · refine ⟨0, Nat.zero_lt_succ _, ?_⟩
      have hp0 : p = [] := List.length_eq_zero_iff.mp hp
      subst hp0; simp [rotPos]
    · have hpos : 0 < p.length := Nat.pos_of_ne_zero hp
      refine ⟨k % p.length, Nat.lt_trans (Nat.mod_lt k hpos) (Nat.lt_succ_self _), ?_⟩
      exact rotPos_mod k p

theorem rotHeight_rotPos (k : Nat) (p : Word) :
    rotHeight (rotPos k p) = rotPos k (rotHeight p) := by
  by_cases hp : p.length = 0
  · have hp0 : p = [] := List.length_eq_zero_iff.mp hp
    subst hp0; simp [rotHeight, rotPos]
  · have hpos : 0 < p.length := Nat.pos_of_ne_zero hp
    apply List.ext_getElem
    · simp [rotHeight_length, rotPos_length]
    · intro i h1 h2
      simp only [rotHeight, List.getElem_map, rotPos_length]
      rw [rotPos_getElem hpos k i (by simpa [rotHeight_length, rotPos_length] using h1)]
      rw [rotPos_getElem (by simpa [rotHeight_length] using hpos) k i (by simpa [rotHeight_length, rotPos_length] using h2)]
      simp

theorem symWord_rotPos (k : Nat) (p : Word) :
    CyclicEq (symWord (rotPos k p)) (symWord p) := by
  by_cases hp : p.length = 0
  · have hp0 : p = [] := List.length_eq_zero_iff.mp hp
    subst hp0; exact ⟨0, by simp [symWord, rotPos]⟩
  · have hpos : 0 < p.length := Nat.pos_of_ne_zero hp
    refine ⟨k, ?_⟩
    apply List.ext_getElem
    · simp [rotPos_length, symWord_length]
    · intro i h1 h2
      have hi : i < p.length := by simpa [rotPos_length, symWord_length] using h1
      have hlen_sym : (symWord (rotPos k p)).length = p.length := by simp [symWord_length, rotPos_length]
      have hpos_sym : 0 < (symWord (rotPos k p)).length := by rw [hlen_sym]; exact hpos
      rw [rotPos_getElem hpos_sym k i h1]
      simp only [symWord, List.getElem_map, List.getElem_reverse, List.length_map,
        List.length_reverse, rotPos_length]
      let r := (i + k) % p.length
      have hr : r < p.length := Nat.mod_lt _ hpos
      have hidx : p.length - 1 - r < (rotPos k p).length := by rw [rotPos_length]; omega
      rw [rotPos_getElem hpos k (p.length - 1 - r) hidx]
      congr 1
      congr 1
      have hmod_sum : ((p.length - 1 - r + k) % p.length + i) % p.length = p.length - 1 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h1' : p.length - 1 - r + k + i = (p.length - 1 - r) + (i + k) := by omega
        rw [h1', Nat.add_mod, show (i + k) % p.length = r from rfl]
        have h2' : (p.length - 1 - r) % p.length = p.length - 1 - r := Nat.mod_eq_of_lt (by omega)
        rw [h2']
        have h3' : p.length - 1 - r + r = p.length - 1 := by omega
        rw [h3', Nat.mod_eq_of_lt (by omega)]
      have hlt1 : (p.length - 1 - r + k) % p.length < p.length := Nat.mod_lt _ hpos
      by_cases hge : p.length ≤ (p.length - 1 - r + k) % p.length + i
      · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hmod_sum
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hmod_sum
        omega

-- ---------- IsPetalWord properties and symmetry preservation ----------

theorem isPetalWordB_true_iff (p : Word) : isPetalWordB p = true ↔ IsPetalWord p := by
  unfold isPetalWordB IsPetalWord
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨hodd, hge⟩, hcnt⟩
    exact ⟨hodd, hge, hcnt⟩
  · rintro ⟨hodd, hge, hcnt⟩
    exact ⟨⟨hodd, hge⟩, hcnt⟩

theorem perm_range_of_count_one :
    ∀ (l p : List Nat), l.Nodup → l.length = p.length → (∀ x ∈ l, p.count x = 1) → p.Perm l
  | [], p, _, hlen, _ => by
    have hp0 : p = [] := List.length_eq_zero_iff.mp hlen.symm
    subst hp0; exact List.Perm.nil
  | a :: t, p, hnd, hlen, hcnt => by
    have ha_mem : a ∈ p := List.count_pos_iff.mp (by rw [hcnt a (by simp)]; omega)
    have hnd_a : a ∉ t := (List.nodup_cons.mp hnd).1
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    have hperm_a : p.Perm (a :: p.erase a) := List.perm_cons_erase ha_mem
    have hlen' : t.length = (p.erase a).length := by
      rw [List.length_erase_of_mem ha_mem]
      simp only [List.length_cons] at hlen
      omega
    have hcnt' : ∀ x ∈ t, (p.erase a).count x = 1 := by
      intro x hx
      have hne : x ≠ a := fun h => hnd_a (h ▸ hx)
      rw [List.count_erase]
      have hb : (a == x) = false := beq_false_of_ne hne.symm
      rw [hb]
      simpa using hcnt x (by simp [hx])
    have hpt := perm_range_of_count_one t (p.erase a) hnd_t hlen' hcnt'
    exact hperm_a.trans (List.Perm.cons a hpt)

theorem perm_of_nodup_subset :
    ∀ (L l : List Nat), L.Nodup → l.Nodup → L.length = l.length → (∀ x ∈ L, x ∈ l) → L.Perm l
  | [], l, _, _, hlen, _ => by
    have hl0 : l = [] := List.length_eq_zero_iff.mp hlen.symm
    subst hl0; exact List.Perm.nil
  | a :: t, l, hndL, hndl, hlen, hsub => by
    have ha_l : a ∈ l := hsub a (by simp)
    have hnd_a : a ∉ t := (List.nodup_cons.mp hndL).1
    have hnd_t : t.Nodup := (List.nodup_cons.mp hndL).2
    have hndl' : (l.erase a).Nodup := hndl.erase a
    have hlen' : t.length = (l.erase a).length := by
      rw [List.length_erase_of_mem ha_l]
      simp only [List.length_cons] at hlen
      omega
    have hsub' : ∀ x ∈ t, x ∈ l.erase a := by
      intro x hx
      exact (List.mem_erase_of_ne (fun h => hnd_a (by subst h; exact hx))).mpr (hsub x (by simp [hx]))
    have ih := perm_of_nodup_subset t (l.erase a) hnd_t hndl' hlen' hsub'
    exact (List.Perm.cons a ih).trans (List.perm_cons_erase ha_l).symm

theorem count_eq_one_of_nodup_mem : ∀ (l : List Nat), l.Nodup → ∀ x ∈ l, l.count x = 1
  | [], _, _, hx => by simp at hx
  | a :: t, hnd, x, hx => by
    have hnd_a : a ∉ t := (List.nodup_cons.mp hnd).1
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    rw [List.count_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · have hc0 : t.count x = 0 := List.count_eq_zero.mpr hnd_a
      simp [hc0]
    · have hne : (a == x) = false := beq_false_of_ne (fun h => hnd_a (h ▸ hxt))
      rw [hne, count_eq_one_of_nodup_mem t hnd_t x hxt]
      simp

theorem IsPetalWord.perm_range {p : Word} (hp : IsPetalWord p) : p.Perm (List.range p.length) := by
  apply perm_range_of_count_one (List.range p.length) p List.nodup_range (by simp)
  intro x hx
  exact hp.2.2 x (List.mem_range.mp hx)

theorem IsPetalWord.nodup {p : Word} (hp : IsPetalWord p) : p.Nodup :=
  hp.perm_range.symm.nodup List.nodup_range

theorem IsPetalWord.mem_lt {p : Word} (hp : IsPetalWord p) {x : Nat} (hx : x ∈ p) : x < p.length :=
  List.mem_range.mp (hp.perm_range.mem_iff.mp hx)

theorem IsPetalWord.getElem_lt {p : Word} (hp : IsPetalWord p) (i : Nat) (hi : i < p.length) :
    p[i] < p.length :=
  hp.mem_lt (List.getElem_mem hi)

theorem IsPetalWord.of_perm_range {p : Word} (hodd : p.length % 2 = 1) (hge : p.length ≥ 1)
    (hperm : p.Perm (List.range p.length)) : IsPetalWord p := by
  refine ⟨hodd, hge, fun x hx => ?_⟩
  rw [List.perm_iff_count.mp hperm x]
  exact count_eq_one_of_nodup_mem (List.range p.length) List.nodup_range x (List.mem_range.mpr hx)

theorem IsPetalWord.of_nodup_lt {p : Word} (hodd : p.length % 2 = 1) (hge : p.length ≥ 1)
    (hnd : p.Nodup) (hlt : ∀ x ∈ p, x < p.length) : IsPetalWord p := by
  apply IsPetalWord.of_perm_range hodd hge
  exact perm_of_nodup_subset p (List.range p.length) hnd List.nodup_range (by simp)
    (fun x hx => List.mem_range.mpr (hlt x hx))

theorem nodup_map_mem (L : List Nat) (hnd : L.Nodup)
    (f : Nat → Nat) (hinj : ∀ x y, x ∈ L → y ∈ L → f x = f y → x = y) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x y hx hy => hinj x y (by simp [hx]) (by simp [hy]))⟩
    rw [List.mem_map]
    rintro ⟨b, hb, hfab⟩
    have heq := hinj b a (by simp [hb]) (by simp) hfab
    subst heq
    exact hnd.1 hb

theorem nodup_map_lt_gen (N : Nat) (L : List Nat) (hnd : L.Nodup) (hlt : ∀ x ∈ L, x < N)
    (f : Nat → Nat) (hinj : ∀ x y, x < N → y < N → f x = f y → x = y) :
    (L.map f).Nodup :=
  nodup_map_mem L hnd f (fun x y hx hy => hinj x y (hlt x hx) (hlt y hy))

theorem IsPetalWord.rotPos {p : Word} (hp : IsPetalWord p) (k : Nat) :
    IsPetalWord (HardPetal.rotPos k p) := by
  have hodd : (HardPetal.rotPos k p).length % 2 = 1 := by rw [rotPos_length]; exact hp.1
  have hge : (HardPetal.rotPos k p).length ≥ 1 := by rw [rotPos_length]; exact hp.2.1
  have hperm : (HardPetal.rotPos k p).Perm p := by
    unfold HardPetal.rotPos
    split
    · next h =>
      have hp0 : p = [] := List.length_eq_zero_iff.mp h
      subst hp0; exact List.Perm.refl _
    · exact (List.perm_append_comm).trans (by rw [List.take_append_drop])
  refine ⟨hodd, hge, fun x hx => ?_⟩
  rw [rotPos_length] at hx
  rw [List.perm_iff_count.mp hperm x]
  exact hp.2.2 x hx

theorem CyclicEq.isPetalWord {p q : Word} (hc : CyclicEq p q) (hp : IsPetalWord p) :
    IsPetalWord q := by
  rcases hc with ⟨k, rfl⟩
  exact hp.rotPos k

theorem IsPetalWord.rotHeight {p : Word} (hp : IsPetalWord p) :
    IsPetalWord (HardPetal.rotHeight p) := by
  have hlen : (HardPetal.rotHeight p).length = p.length := rotHeight_length p
  apply IsPetalWord.of_nodup_lt (by rw [hlen]; exact hp.1) (by rw [hlen]; exact hp.2.1)
  · unfold HardPetal.rotHeight
    apply nodup_map_lt_gen p.length p hp.nodup (fun x hx => hp.mem_lt hx)
    intro x y hx hy hxy
    have hpos : 0 < p.length := hp.2.1
    by_cases hx1 : x + 1 < p.length <;> by_cases hy1 : y + 1 < p.length
    · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hxy; omega
    · rw [Nat.mod_eq_of_lt hx1, show y + 1 = p.length by omega, Nat.mod_self] at hxy; omega
    · rw [show x + 1 = p.length by omega, Nat.mod_self, Nat.mod_eq_of_lt hy1] at hxy; omega
    · omega
  · intro z hz
    unfold HardPetal.rotHeight at hz
    rw [List.mem_map] at hz
    rcases hz with ⟨x, _, rfl⟩
    rw [hlen]
    exact Nat.mod_lt _ hp.2.1

theorem IsPetalWord.symWord {p : Word} (hp : IsPetalWord p) :
    IsPetalWord (HardPetal.symWord p) := by
  have hlen : (HardPetal.symWord p).length = p.length := symWord_length p
  apply IsPetalWord.of_nodup_lt (by rw [hlen]; exact hp.1) (by rw [hlen]; exact hp.2.1)
  · unfold HardPetal.symWord
    have hrev_nd : p.reverse.Nodup := (List.reverse_perm p).symm.nodup hp.nodup
    apply nodup_map_lt_gen p.length p.reverse hrev_nd
      (fun x hx => hp.mem_lt (List.mem_reverse.mp hx))
    intro x y hx hy hxy
    omega
  · intro z hz
    unfold HardPetal.symWord at hz
    rw [List.mem_map] at hz
    rcases hz with ⟨x, hx, rfl⟩
    have hxlt := hp.mem_lt (List.mem_reverse.mp hx)
    rw [hlen]
    omega

end HardPetal
