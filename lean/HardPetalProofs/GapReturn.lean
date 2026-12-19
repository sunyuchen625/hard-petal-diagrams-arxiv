import ChordOrbit

/-! The return lemma and its converse. A cyclic descent count
distinguishes a word with an ordinary unit pair from the result of
interchanging that pair, even modulo both dihedral generators. -/
namespace HardPetal.Chords
open HardPetal.Omega

def descEdge (x y : Nat) := if y < x then 1 else 0

def trail (x : Nat) (l : Word) (y : Nat) : Nat :=
  match l with
  | [] => descEdge x y
  | z::t => descEdge x z + trail z t y

def desc : Word → Nat
  | [] => 0
  | x::l => trail x l x

theorem split_trail (x y z : Nat) (l r : Word) :
    trail x (l++y::r) z = trail x l y + trail y r z := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp [trail,ih,Nat.add_assoc]

theorem cut_desc (l r : Word) : desc (l++r) = desc (r++l) := by
  cases l with
  | nil => simp
  | cons x l =>
    cases r with
    | nil => simp
    | cons y r => simp only [List.cons_append,desc,split_trail,Nat.add_comm]

theorem cyclic_desc {p q : Word} (hc : CyclicEq p q) : desc p = desc q := by
  obtain ⟨k,rfl⟩ := hc
  by_cases he : p.length=0
  · rw [List.length_eq_zero_iff.mp he]; simp [rotPos]
  · rw [rotPos_eq_drop_append_take k p (by omega),cut_desc,List.take_append_drop]

private theorem flip_trail (N x y : Nat) (l : Word) (hx : x<N) (hy : y<N)
    (hl : ∀ t ∈ l, t<N) :
    trail (N-1-y) (l.reverse.map fun a => N-1-a) (N-1-x) = trail x l y := by
  have edge (u v : Nat) (hu : u<N) (hv : v<N) :
      descEdge (N-1-v) (N-1-u) = descEdge u v := by
    unfold descEdge; split <;> split <;> omega
  induction l generalizing x with
  | nil => exact edge _ _ hx hy
  | cons a l ih =>
    have ha := hl a (by simp)
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      split_trail,trail,edge x a hx ha,ih a ha (fun z hz => hl z (by simp [hz]))]
    omega

private def wrap (N r x : Nat) := if x+r < N then 0 else 1

theorem spin_trail (N r x y : Nat) (l : Word) (hx : x<N) (hy : y<N)
    (hl : ∀ t ∈ l, t<N) :
    trail (spin N r x) (l.map (spin N r)) (spin N r y) + wrap N r x =
    trail x l y + wrap N r y := by
  have edge (u v : Nat) (hu : u<N) (hv : v<N) :
      descEdge (spin N r u) (spin N r v) + wrap N r u =
        descEdge u v + wrap N r v := by
    unfold spin wrap descEdge
    repeat' first | omega | split
  induction l generalizing x with
  | nil => exact edge _ _ hx hy
  | cons a l ih =>
    have ha := hl a (by simp)
    have h₁ := edge x a hx ha
    have h₂ := ih a ha (fun z hz => hl z (by simp [hz]))
    simp only [List.map_cons,trail]
    omega

theorem orbit_desc {p q : Word} (hp : IsPetalWord p) (h : InDihedralOrbit p q) :
    desc p = desc q := by
  obtain ⟨r,s,rev,hr,rfl⟩ := h
  have preserved : desc p = desc (p.map (spin p.length r)) := by
    cases p with
    | nil => rfl
    | cons x l =>
      have hx := hp.mem_lt (show x ∈ x::l by simp)
      have h := spin_trail _ r x x l hx hx (fun z hz => hp.mem_lt (by simp [hz]))
      exact (Nat.add_right_cancel h).symm
  refine preserved.trans ?_
  let u := p.map (spin p.length r)
  have hu : ∀ x ∈ u, x < u.length := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    simpa [u] using spin_lt hr (hp.mem_lt hv)
  refine Eq.trans ?_ (cyclic_desc (p:=if rev then symWord u else u) ⟨s,rfl⟩)
  change desc u = _
  cases rev
  · rfl
  change desc u = desc (symWord u)
  clear_value u
  cases u with
  | nil => rfl
  | cons x l =>
    have hx := hu x (by simp)
    let f := fun a => (x::l).length-1-a
    have he : symWord (x::l) = l.reverse.map f ++ [f x] := by simp [symWord,f]
    rw [he,cut_desc]
    exact (flip_trail _ x x l hx hx (fun z hz => hu z (by simp [hz]))).symm

private theorem tail_change (z a b : Nat) (l : Word) (h : a+1=b ∨ b+1=a)
    (ha : a ∉ z::l) (hb : b ∉ z::l) :
    trail z l a = trail z l b := by
  induction l generalizing z with
  | nil =>
    simp only [List.mem_singleton] at ha hb
    simp only [trail,descEdge]
    split <;> split <;> omega
  | cons x l ih =>
    have ht := ih x (fun hx => ha (.tail _ hx)) (fun hx => hb (.tail _ hx))
    rw [trail,trail,ht]

theorem swap_changes {a b : Nat} {l : Word} (hab : a+1=b ∨ b+1=a)
    (hn : 0 < l.length) (hd : (a::b::l).Nodup) :
    desc (a::b::l) ≠ desc (b::a::l) := by
  match l with
  | [] => contradiction
  | x::t =>
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp hd
    have ha : a ∉ x::t := fun hx => h₁ (.tail _ hx)
    have hb := (List.nodup_cons.mp h₂).1
    have h := tail_change x a b t hab ha hb
    have ax : a ≠ x := fun eq => ha (by simp [eq])
    have bx : b ≠ x := fun eq => hb (by simp [eq])
    simp only [desc,trail,descEdge,h]
    repeat' first | omega | split

def returns (p : Word) : Prop := ∀ r q w v, InDihedralOrbit p r → TPlusStep r q →
  InDihedralOrbit q w → TMinusAtHead w v → InDihedralOrbit p v

private theorem swap_path {a b : Nat} (l : Word) (hab : a+1=b ∨ b+1=a)
    (ha' : a < (a::b::l).length) :
    ∃ q w, TPlusStep (a::b::l) q ∧ CyclicEq q w ∧ TMinusAtHead w (l++[b,a]) := by
  let m := min a b
  let f := fun x => if x < min (a+2) (b+2) then x else x-2
  have ha : gShift m a = a+2 := by unfold gShift m; split <;> omega
  have hb : gShift m b = b+2 := by unfold gShift m; split <;> omega
  have hi (hm : m ≤ (a::b::l).length) :
      TPlusStep (a::b::l) (b::a::(a+2)::(b+2)::l.map (gShift m)) := by
    refine ⟨0,m,decide (a<b),by simp,hm,?_⟩
    simp only [tPlusAt,List.map_cons,ha,hb,List.take_zero,List.drop_zero,List.nil_append]
    split <;> simp_all [m] <;> omega
  have fg (z : Nat) : f (gShift m z) = z := by
    unfold f gShift m; split <;> split <;> omega
  have fm : (l.map (gShift m)).map f = l := by
    rw [List.map_map]
    calc
      _ = l.map id := List.map_congr_left (fun z _ => fg z)
      _ = _ := List.map_id _
  have hfab : [b,a].map f = [b,a] := by
    have h₁ : a < min (a+2) (b+2) := by omega
    have h₂ : b < min (a+2) (b+2) := by omega
    simp only [List.map_cons,List.map_nil,f,ite_eq_left h₁,ite_eq_left h₂]
  refine ⟨_,_,hi (by unfold m; omega),swapCut [b,a] ((a+2)::(b+2)::l.map (gShift m)),a+2,b+2,_,rfl,by omega,?_⟩
  · change l++[b,a] = (l.map (gShift m)++[b,a]).map f
    rw [List.map_append,fm,hfab]


theorem no_gaps_of_returns {p : Word} (hp : IsPetalWord p) (hn : 3 ≤ p.length)
    (h : returns p) : ¬ HasModUnitGap p := by
  intro gap
  obtain ⟨_,_,hr,a,b,l,rfl,hab,_⟩ := (orbit_admits_deletion_iff hp hn).mpr gap
  have hc := (recut_iff_orbit hp).mpr hr
  have hu := hc.petal hp
  have hlen := hc.length
  obtain ⟨q,w,hi,he,hd⟩ := swap_path l hab (hu.mem_lt (by simp))
  have hq : IsPetalWord q := by
    obtain ⟨j,m,s,hj,hm,rfl⟩ := hi; exact hu.tPlusAt _ _ hj hm s
  have out := h _ _ _ _ hr hi (orbit_cyclic (orbit_self hq) he) hd
  have eq := (orbit_desc hp hr).symm.trans (orbit_desc hp out)
  rw [cut_desc] at eq
  exact swap_changes hab (by simp only [List.length_cons] at hlen; omega) hu.nodup eq


private theorem reverse_shift {q : Word} (hq : IsPetalWord q) {r : Nat} (hr : r < q.length) :
    symWord (q.map (spin q.length r)) =
      (symWord q).map (fun x => (x+(if r=0 then 0 else q.length-r)) % q.length) := by
  simp only [symWord,List.length_map,List.map_reverse,List.map_map]
  apply congrArg List.reverse
  apply List.map_congr_left
  intro x hx
  have h := hq.mem_lt hx
  have hs : (if r=0 then 0 else q.length-r) < q.length := by split <;> omega
  simp only [Function.comp_apply]
  rw [← spin_eq_mod hs (by omega : q.length-1-x < q.length)]
  unfold spin
  repeat' first | omega | split

private theorem spin_lift {q : Word} (hq : IsPetalWord q) {r : Nat} (hr : r < q.length) :
    q.map (spin q.length r) = q.map (fun x => (x+r)%q.length) :=
  List.map_congr_left (fun _ hx => spin_eq_mod hr (hq.mem_lt hx))

theorem returns_of_no_gaps {p : Word} (hp : IsPetalWord p) (hn : 5 ≤ p.length)
    (ng : ¬ HasModUnitGap p) : returns p := by
  classical
  let G := (List.range p.length).permutations.filter (fun u => decide (InDihedralOrbit p u))
  have iffG (u : Word) : u ∈ G ↔ InDihedralOrbit p u := by
    simp only [G,List.mem_filter,List.mem_permutations,decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    intro h
    have hs := (recut_iff_orbit hp).mpr h
    exact ⟨by rw [← hs.length]; exact (hs.petal hp).perm_range,h⟩
  have valid : ∀ u ∈ G, IsPetalWord u ∧ u.length=p.length := by
    intro u hu
    have h := (recut_iff_orbit hp).mpr ((iffG u).mp hu)
    exact ⟨h.petal hp,h.length⟩
  have rotate : ∀ u ∈ G, ∃ v ∈ G, CyclicEq (rotHeight u) v :=
    fun u hu => ⟨_,(iffG _).mpr (orbit_rot hp ((iffG u).mp hu)),cyclicEq_refl _⟩
  have noDel : ∀ u ∈ G, ∀ k < p.length, hasTMinusHeadB (rotPos k u)=false := by
    intro u hu k _
    exact Referee.boolNoDel fun v hd => ng ((orbit_admits_deletion_iff hp (by omega)).mp
      ⟨_,v,orbit_cyclic ((iffG u).mp hu) ⟨k,rfl⟩,hd⟩)
  rintro u q w v hu hi ⟨r,s,rev,hr,rfl⟩ ht
  have post {u' q' : Word} (ho : InDihedralOrbit p u') (hi' : TPlusStep u' q')
      (r₁ : Nat) (hrr : r₁ < p.length+2)
      (hc : CyclicEq (orbitWord q r s rev)
        (q'.map (fun x => (x+r₁)%(p.length+2)))) : InDihedralOrbit p v := by
    obtain ⟨j,m,t,hj,hm,rfl⟩ := hi'
    rw [((recut_iff_orbit hp).mpr ho).length] at hj hm
    obtain ⟨z,hz,he⟩ := tMinus_after_tPlus_in_orbit hn valid rotate noDel
      ((iffG _).mpr ho) j hj m hm t r₁ hrr hc ht
    exact orbit_cyclic ((iffG z).mp hz) (cyclicEq_symm he)
  have hup := (recut_iff_orbit hp).mpr hu
  have hlen : q.length = p.length+2 := by
    obtain ⟨j,m,t,hj,hm,rfl⟩ := hi
    rw [tPlusAt_length _ _ _ _ hj,hup.length]
  have hq : IsPetalWord q := by
    obtain ⟨j,m,t,hj,hm,rfl⟩ := hi
    exact (hup.petal hp).tPlusAt _ _ hj hm t
  cases rev
  · apply post hu hi r (by omega)
    rw [← hlen,← spin_lift hq hr]
    exact cyclicEq_symm ⟨s,rfl⟩
  · have hs : TPlusStep (symWord u) (symWord q) := by
      obtain ⟨j,m,t,hj,hm,rfl⟩ := hi
      refine ⟨u.length-j,u.length-m,t,by simp,by simp,?_⟩
      exact symWord_tPlusAt_gen _ _ _ _ _ rfl (fun _ hx => (hup.petal hp).mem_lt hx) hj hm
    apply post (orbit_sym hp hu) hs (if r=0 then 0 else q.length-r) (by split <;> omega)
    rw [← hlen,← reverse_shift hq hr]
    exact cyclicEq_symm ⟨s,rfl⟩

theorem return_iff {p : Word} (hp : IsPetalWord p) (hn : 5 ≤ p.length) :
    returns p ↔ ¬ HasModUnitGap p :=
  ⟨no_gaps_of_returns hp (by omega), returns_of_no_gaps hp hn⟩

end HardPetal.Chords
#print axioms HardPetal.Chords.orbit_desc
#print axioms HardPetal.Chords.no_gaps_of_returns
#print axioms HardPetal.Chords.return_iff

