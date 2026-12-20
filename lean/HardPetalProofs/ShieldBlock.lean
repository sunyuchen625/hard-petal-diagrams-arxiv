import ShieldRuns

/-! The four finite blocks will satisfy one set of inequalities.  The
cover of the old bad edges records exactly what a substitution still
has to fix. -/
namespace HardPetal.Shield
open HardPetal.Chords HardPetal.Block HardPetal.Omega
variable {a b c x y z d : Nat} {p q u v t : Word}

def covers (q v : Word) : Prop :=
  ∀ a b t, CyclicEq q (a::b::t) → oddRuns (side a b) t = 1 → a∈v ∨ b∈v

theorem covers.cut (h : covers q v) (e : CyclicEq q u) : covers u v :=
  fun a b t g => h a b t (cyclicEq_trans e g)

theorem cleared (h : covers p []) : 1 ∉ tests p := by
  intro e
  obtain ⟨i,_,r⟩ := List.mem_map.mp e
  have c : CyclicEq p (rotPos i p) := ⟨i,rfl⟩
  generalize rotPos i p = w at r c
  match w with
  | [] | [_] => contradiction
  | a::b::t => simpa using h a b t c r

/-- Both choices of exterior side, for an edge at either end. -/
def border (a : Nat) (t : Word) : Bool :=
  decide (4 ≤ oddRuns (fun i => decide (i < a)) t ∧
          4 ≤ oddRuns (fun i => decide (a < i)) t)

def protectedEnds (p : Word) : Bool :=
  (match p with | [] => false | a::s => border a s) &&
  (match p.reverse with | [] => false | a::s => border a s.reverse)

def valid (p : Word) : Bool :=
  isPetalWordB p && decide (9≤p.length) && (tests p).all (3≤·) && protectedEnds p

theorem word (h : valid p) : IsPetalWord p := by
  simp only [valid,Bool.and_eq_true] at h
  exact (isPetalWordB_true_iff _).mp h.1.1.1

theorem size (h : valid p) : 9 ≤ p.length := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.2

theorem inside (h : valid p) (e : CyclicEq p (a::b::t)) : 3 ≤ oddRuns (side a b) t := by
  have l := size h
  obtain ⟨i,hi⟩ := e
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at h
  have k : edgeTest (a::b::t) ∈ tests p := by
    refine List.mem_map.mpr ⟨i%p.length,List.mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩
    rw [rotPos_mod,hi]
  exact of_decide_eq_true (h.1.2 _ k)

theorem left_border (h : valid (a::t)) : border a t := by
  simp only [valid,protectedEnds,Bool.and_eq_true] at h
  exact h.2.1

theorem right_border (h : valid (t++[a])) : border a t := by
  simp only [valid,protectedEnds,Bool.and_eq_true,List.reverse_append,List.reverse_singleton,
    List.singleton_append,List.reverse_reverse] at h
  exact h.2.2

def shift (z d x : Nat) := if x<z then x else x+d-1

theorem interval (hd : 1≤d) (e : a≠z) :
    shift z d a < z ∨ z+d ≤ shift z d a := by
  unfold shift; split <;> omega

theorem shift_side (hd : 1≤d) (z a b x : Nat) :
    side (shift z d a) (shift z d b) (shift z d x) = side a b x := by
  unfold side
  apply decide_eq_decide.mpr
  unfold shift
  split <;> split <;> split <;> omega

theorem whole (hp : IsPetalWord p) (hq : IsPetalWord (z::q)) :
    IsPetalWord (raised z p ++ q.map (shift z p.length)) := by
  obtain ⟨fresh,nd⟩ := List.nodup_cons.mp hq.nodup
  have ext (x) (hx : x∈q) : x≠z := fun e => fresh (e ▸ hx)
  have hn := hp.2.1
  have hz := hq.mem_lt (x:=z) (by simp)
  simp only [List.length_cons] at hz
  apply IsPetalWord.of_nodup_lt
  · have := hq.1; have := hp.1
    simp only [raised,List.length_append,List.length_map,List.length_cons] at *; omega
  · simp [raised]; omega
  · apply List.nodup_append.mpr
    refine ⟨?_,?_,?_⟩
    · exact nodup_map_mem _ hp.nodup _ (by intro i j _ _ e; simp at e; exact e)
    · apply nodup_map_mem _ nd
      intro i j _ _ e
      unfold shift at e
      split at e <;> split at e <;> omega
    · intro i hi j hj
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
      have := hp.mem_lt ha; have := interval hn (ext _ hb); omega
  · intro i hi
    simp only [raised,List.length_append,List.length_map]
    rcases List.mem_append.mp hi with e|e
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp e
      have := hp.mem_lt ha; omega
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp e
    have t := hq.mem_lt (List.mem_cons_of_mem z hb)
    simp only [List.length_cons] at t; unfold shift;split <;> omega

theorem same_cut (h : IsPetalWord p) (e : CyclicEq p (a::u)) (g : CyclicEq p (a::v)) :
    u = v := by
  obtain ⟨i,hi⟩ := cyclicEq_trans (cyclicEq_symm e) g
  have hn := (List.nodup_cons.mp (cut_petal h e).nodup).1
  rw [rotPos_eq_drop_append_take _ _ (by simp)] at hi
  have hl := Nat.mod_lt i (show 0<(a::u).length by simp)
  generalize i%(a::u).length = k at hi hl
  cases k with
  | zero => simpa using hi
  | succ k =>
    have hlen : k<u.length := by simp at hl; omega
    rw [List.drop_succ_cons,List.drop_eq_getElem_cons hlen,List.cons_append] at hi
    exact (hn ((List.cons.inj hi).1 ▸ List.getElem_mem hlen)).elim

end HardPetal.Shield
