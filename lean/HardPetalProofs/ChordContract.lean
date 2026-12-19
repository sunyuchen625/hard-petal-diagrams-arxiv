import ChordPair

/-! Delete two consecutive traversal entries. The resulting matching
loses one edge or joins two edges. Consecutive heights ensure that two
isolated edges before the deletion give at least one afterwards. -/
namespace HardPetal.Chords

def contraction (a b : Nat) (P Q : Matching) : Prop :=
  (∃ g, ∀ t, t ∈ P ↔ t = g ∨ t ∈ Q) ∨
  ∃ (x y : Nat) (R : Edge → Prop),
    (∀ t, t ∈ P ↔ t = (x,a) ∨ t = (b,y) ∨ R t) ∧
    (∀ t, t ∈ Q ↔ t = (x,y) ∨ R t)

private theorem join {a b x y : Nat} {P Q : Matching} (R : Edge → Prop)
    (hp : ∀ t, t ∈ P ↔ t = (x,a) ∨ t = (b,y) ∨ R t)
    (hq : ∀ t, t ∈ Q ↔ t = (x,y) ∨ R t)
    (hab : a+1=b ∨ b+1=a)
    (hd : disjoint P) (hd' : disjoint Q) (hs : double P) : single Q := by
  have h₁ := (hp (x,a)).mpr (.inl rfl)
  have h₂ := (hp (b,y)).mpr (.inr (.inl rfl))
  have h : (x,y) ∈ Q := (hq _).mpr (.inl rfl)
  have mem : ∀ e, R e → e ∈ P := fun e he => (hp e).mpr (.inr (.inr he))
  have same : ∀ e, R e → side e.1 e.2 a = side e.1 e.2 b := by
    intro e he
    by_cases he₁ : e = (x,a)
    · subst e
      by_cases t : (x,a) = (b,y)
      · simp only [Prod.mk.injEq] at t
        simp only [side,decide_eq_decide]; omega
      have := hd _ h₁ _ h₂ t
      simp only [apart,side,decide_eq_decide] at this ⊢
      -- This case is ruled out below by the old endpoints condition.
      have neq : (x,a) ≠ (x,y) := by simp; omega
      have bad := hd' _ ((hq (x,a)).mpr (.inr he)) _ h neq
      exact (bad.1 rfl).elim
    by_cases he₂ : e = (b,y)
    · subst e
      by_cases t : (x,a) = (b,y)
      · simp only [Prod.mk.injEq] at t
        simp only [side,decide_eq_decide]; omega
      have := hd _ h₁ _ h₂ t
      simp only [apart] at this
      have neq : (b,y) ≠ (x,y) := by simp; omega
      have bad := hd' _ ((hq (b,y)).mpr (.inr he)) _ h neq
      exact (bad.2.2.2 rfl).elim
    have u := hd _ (mem e he) _ h₁ he₁
    have v := hd _ (mem e he) _ h₂ he₂
    simp only [apart,side,decide_eq_decide] at u v ⊢
    omega
  have passes (e : Edge) (he : R e) (g : inside e (x,a)) (k : inside e (b,y)) :
      inside e (x,y) := g.trans ((same e he).trans k)
  have keep (e : Edge) (he : R e) (hc : clear P e) : single Q := by
    refine ⟨e,(hq e).mpr (.inr he),?_⟩
    intro f hf
    rcases (hq f).mp hf with rfl|h'
    · exact passes e he (hc.2 _ h₁) (hc.2 _ h₂)
    · exact hc.2 _ (mem _ h')
  obtain ⟨e,f,hn,he,hf⟩ := hs
  by_cases er : R e
  · exact keep e er he
  by_cases fr : R f
  · exact keep f fr hf
  have eq : (e = (x,a) ∧ f = (b,y)) ∨ (e = (b,y) ∧ f = (x,a)) := by
    rcases (hp e).mp he.1 with rfl|rfl|g <;>
      rcases (hp f).mp hf.1 with rfl|rfl|h' <;> simp_all
  have both : clear P (x,a) ∧ clear P (b,y) := by
    rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨he,hf⟩
    · exact ⟨hf,he⟩
  refine ⟨_,h,?_⟩
  intro g hg
  rcases (hq g).mp hg with rfl|hr
  · exact inside_self _
  have gp := mem g hr
  apply interchange hd' hg h
  exact passes g hr (interchange hd h₁ gp (both.1.2 g gp))
    (interchange hd h₂ gp (both.2.2 g gp))

theorem contraction_single {a b : Nat} {P Q : Matching} (hab : a+1=b ∨ b+1=a)
    (hd : disjoint P) (hd' : disjoint Q) (hc : contraction a b P Q)
    (hs : double P) : single Q := by
  rcases hc with ⟨g,h⟩|⟨x,y,R,hp,hq⟩
  · have keep (e : Edge) (he : clear P e) (ne : e ≠ g) : single Q := by
      refine ⟨e,((h e).mp he.1).resolve_left ne,?_⟩
      intro f hf; exact he.2 f ((h _).mpr (.inr hf))
    obtain ⟨e,f,ne,he,hf⟩ := hs
    by_cases eg : e = g
    · exact keep f hf (eg ▸ Ne.symm ne)
    · exact keep e he eg
  · exact join R hp hq hab hd hd' hs

private theorem end_split {l : Word} (ho : l.length%2=1) : ∃ r x, l = r ++ [x] := by
  have h : l.reverse ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; simp [this] at ho
  generalize h' : l.reverse = t at h
  cases t with
  | nil => contradiction
  | cons x t =>
    exact ⟨t.reverse,x,by simpa using congrArg List.reverse h'⟩

private theorem rotated_cases {a b : Nat} {l w : Word} (hc : CyclicEq (a::b::l) w) :
    w = a::b::l ∨ w = b::(l++[a]) ∨
    ∃ u z v, l = u ++ z::v ∧ w = z::(v ++ a::b::u) := by
  obtain ⟨i,rfl⟩ := hc
  rw [rotPos_eq_drop_append_take _ _ (by simp)]
  have h := Nat.mod_lt i (show (a::b::l).length > 0 by simp)
  generalize i % (a::b::l).length = j at h ⊢
  match j with
  | 0 => left; simp
  | 1 => right; left; simp
  | k+2 =>
    right; right
    have hk : k < l.length := by simp only [List.length_cons] at h; omega
    have t := List.take_append_drop k l
    have ne : l.drop k ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    generalize e : l.drop k = d at ne t
    cases d with
    | nil => contradiction
    | cons z v => exact ⟨l.take k,z,v,t.symm,by simp [e]⟩


theorem matching_contract {a b : Nat} {l w : Word} (ho : l.length%2=1)
    (hc : CyclicEq (a::b::l) w) :
    ∃ v, CyclicEq l v ∧ contraction a b (pairsAtZero w) (pairsAtZero v) := by
  rcases rotated_cases hc with rfl|rfl|⟨u,z,v,rfl,rfl⟩
  · cases l with
    | nil => contradiction
    | cons z t =>
      refine ⟨_,cyclicEq_refl _,.inl ⟨(b,z),?_⟩⟩
      simp [pairsAtZero,pairsAdj]
  · obtain ⟨r,x,rfl⟩ := end_split ho
    have hr : r.length%2 = 0 := by simp at ho; omega
    refine ⟨_,swapCut r [x],.inl ⟨(x,a),?_⟩⟩
    simp only [List.singleton_append,pairsAtZero,List.append_assoc,
      pairsAdj_append_even _ _ hr,pairsAdj,List.mem_append,List.mem_cons,List.not_mem_nil,
      or_false]
    exact fun _ => or_comm
  · refine ⟨_,swapCut u (z::v),?_⟩
    simp only [List.length_append,List.length_cons] at ho
    by_cases even : v.length%2=0
    · left
      refine ⟨(a,b),?_⟩
      simp only [List.cons_append,pairsAtZero,pairsAdj_append_even _ _ even,
        pairsAdj,List.mem_append,List.mem_cons]
      exact fun _ => or_left_comm
    · obtain ⟨s,x,rfl⟩ := end_split (show v.length%2=1 by omega)
      cases u with
      | nil =>
        simp only [List.length_append,List.length_nil,List.length_cons] at ho even; omega
      | cons y u =>
        have es : s.length%2=0 := by simp at even; omega
        right
        refine ⟨x,y,fun e => e ∈ pairsAdj s ∨ e ∈ pairsAdj u,?_,?_⟩
        · simp only [List.cons_append,pairsAtZero,List.append_assoc,List.nil_append,
            pairsAdj_append_even _ _ es,pairsAdj,List.mem_append,List.mem_cons]
          intro e
          rw [or_left_comm]; exact or_congr Iff.rfl or_left_comm
        · simp only [List.cons_append,pairsAtZero,List.append_assoc,List.nil_append,
            pairsAdj_append_even _ _ es,pairsAdj,List.mem_append,List.mem_cons]
          exact fun _ => or_left_comm

theorem side_shift (m a b c : Nat) :
    side (gShift m a) (gShift m b) (gShift m c) = side a b c := by
  have lt (x y : Nat) : gShift m x < gShift m y ↔ x < y := by
    unfold gShift
    split <;> split <;> omega
  simp only [side,decide_eq_decide]
  have h (x y z : Nat) : min x y < z ↔ x < z ∨ y < z := by omega
  have h' (x y z : Nat) : x < max y z ↔ x < y ∨ x < z := by omega
  simp only [h,h',lt]

private theorem unshift {l w : Word} {m : Nat} (hc : CyclicEq (l.map (gShift m)) w)
    (hs : single (pairsAtZero w)) : someChord l := by
  obtain ⟨i,rfl⟩ := hc
  rw [← rotPos_map] at hs
  refine ⟨_,⟨i,rfl⟩,(single_iff _).mp ?_⟩
  let φ : Edge → Edge := fun e => (gShift m e.1,gShift m e.2)
  refine quota_pull (two:=false) (Q:=pairsAtZero ((rotPos i l).map (gShift m))) φ ?_ ?_ hs
  · intro f; rw [pairsAtZero_map,List.mem_map]
  · intro e _ f _ _ h
    simpa only [inside,φ,side_shift] using h

theorem two_contract {u : Word} {a b m : Nat} (hp : IsPetalWord u) (hab : a+1=b ∨ b+1=a)
    (hv : IsPetalWord (a::b::u.map (gShift m))) (h : hasAtCut true (a::b::u.map (gShift m))) :
    someChord u := by
  obtain ⟨w,hc,hs⟩ := h
  have hw : IsPetalWord w := by obtain ⟨i,rfl⟩ := hc; exact hv.rotPos i
  obtain ⟨v,he,hc'⟩ := matching_contract (by simpa using hp.1) hc
  have hd : disjoint (pairsAtZero v) := by
    have hn : (u.map (gShift m)).Nodup :=
      (List.nodup_cons.mp (List.nodup_cons.mp hv.nodup).2).2
    have hnd : v.Nodup := by obtain ⟨i,rfl⟩ := he; exact rotPos_nodup i _ hn
    cases v with
    | nil => simp [disjoint,pairsAtZero]
    | cons z t => exact disjoint_adj _ (List.nodup_cons.mp hnd).2
  exact unshift he (contraction_single hab (disjoint_word hw) hd hc' hs)

theorem after_contraction {p q : Word} (hp : IsPetalWord p) (hi : TPlusStep p q)
    (h : hasAtCut true q) : someChord p := by
  obtain ⟨j,m,rev,hj,hm,rfl⟩ := hi
  have c := tPlusAt_cyclicEq_zero p j m hj rev
  have hq := (Recut.cut (.refl _) c).petal (hp.tPlusAt j m hj hm rev)
  have hs := recut_pull hq (.cut (.refl _) (cyclicEq_symm c)) h
  have r : someChord (rotPos j p) := by
    cases rev
    · exact two_contract (m:=m) (a:=m) (b:=m+1) (hp.rotPos j) (.inl rfl) hq hs
    · exact two_contract (m:=m) (a:=m+1) (b:=m) (hp.rotPos j) (.inr rfl) hq hs
  obtain ⟨w,hw,hw'⟩ := r
  exact ⟨w,cyclicEq_trans ⟨j,rfl⟩ hw,hw'⟩

end HardPetal.Chords
#print axioms HardPetal.Chords.matching_contract
#print axioms HardPetal.Chords.after_contraction

