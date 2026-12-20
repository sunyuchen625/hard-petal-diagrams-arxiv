import HardPetal.Lanes.Book
import Std.Data.HashSet.Lemmas

namespace HardPetal.Lanes
open FigureEight

abbrev Bag := Std.HashSet Word
abbrev State := Bag × List Word

def enqueue (st : State) (v : Word) : State :=
  let u := fromZero v
  if st.1.contains u then st else (st.1.insert u, u::st.2)

theorem distinct (s : Bag) : s.toList.Nodup :=
  Std.HashSet.distinct_toList.imp fun h e => by cases e; simp at h

/-- Each fresh record adds exactly one unit to the queue and the set.
Already visited records add none. -/
theorem batch (vs : List Word) (s : Bag) (todo : List Word) :
    let out := vs.foldl enqueue (s,todo)
    (∀ w, w ∈ out.1 ↔ w ∈ s ∨ ∃ v∈vs, w=fromZero v) ∧
    (∀ w, w ∈ out.2 ↔ w ∈ todo ∨ w ∈ out.1 ∧ w ∉ s) ∧
    out.1.size + todo.length = s.size + out.2.length := by
  induction vs generalizing s todo with
  | nil => simp
  | cons v vs ih =>
    rw [List.foldl_cons]
    by_cases e : fromZero v ∈ s
    · have k : enqueue (s,todo) v = (s,todo) := by
        simp [enqueue,Std.HashSet.contains_iff_mem,e]
      rw [k]
      obtain ⟨a,b,c⟩ := ih s todo
      exact ⟨fun w => by rw [a]; simp only [List.mem_cons]; grind,b,c⟩
    · have k : enqueue (s,todo) v = (s.insert (fromZero v),fromZero v::todo) := by
        simp [enqueue,Std.HashSet.contains_iff_mem,e]
      rw [k]
      obtain ⟨a,b,c⟩ := ih (s.insert (fromZero v)) (fromZero v::todo)
      simp only [Std.HashSet.mem_insert,beq_iff_eq,List.mem_cons] at a b
      refine ⟨fun w => ?_,fun w => ?_,?_⟩
      · rw [a]; simp only [List.mem_cons]; grind
      · rw [b,a]; grind
      · rw [List.length_cons,Std.HashSet.size_insert,ite_eq_right e] at c
        omega

abbrev Loop := Nat → List Word → Bag → Bag

/-- The three equations of the original worklist, with no assumption
about either its result or its termination within the supplied fuel. -/
structure Rules (loop : Loop) (succ : Word → List Word) : Prop where
  stop : ∀ todo s, loop 0 todo s=s
  done : ∀ n s, loop (n+1) [] s=s
  step : ∀ n p todo s, loop (n+1) (p::todo) s =
    let out := (succ p).foldl enqueue (s,todo)
    loop n out.2 out.1

variable {loop : Loop} {succ : Word → List Word} {D : List Word}

theorem Rules.exhaust (recurrence : Rules loop succ)
    (stable : ∀ p∈D, ∀ v∈succ p, fromZero v∈D)
    (fuel : Nat) (todo : List Word) (seen : Bag)
    (inside : ∀ w∈seen, w∈D)
    (added : ∀ w∈todo, w∈seen)
    (pending : ∀ w∈seen, w∈todo ∨ ∀ v∈succ w, fromZero v∈seen)
    (budget : D.length+todo.length ≤ fuel+seen.size) :
    let out := loop fuel todo seen
    (∀ w∈seen, w∈out) ∧ (∀ w∈out, w∈D) ∧ (∀ w∈out, ∀ v∈succ w, fromZero v∈out) := by
  induction fuel generalizing seen todo with
  | zero =>
    have l := (distinct seen).length_le_of_subset (l₂:=D)
      (fun w hw => inside w (Std.HashSet.mem_toList.mp hw))
    rw [Std.HashSet.length_toList] at l
    have null : todo=[] := List.length_eq_zero_iff.mp (by omega)
    rw [recurrence.stop]
    exact ⟨fun _ h => h,inside, fun w hw => (pending w hw).resolve_left (by simp [null])⟩
  | succ n ih =>
    cases todo with
    | nil =>
      rw [recurrence.done]
      exact ⟨fun _ h => h,inside,fun w hw => (pending w hw).resolve_left (by simp)⟩
    | cons p todo =>
      have hp := added p List.mem_cons_self
      let st := (succ p).foldl enqueue (seen,todo)
      obtain ⟨reached,queued,size⟩ := batch (succ p) seen todo
      have old : ∀ w∈seen, w∈st.1 := fun w hw => (reached w).mpr (.inl hw)
      have inc : ∀ w∈st.1, w∈D := by
        intro w hw
        rcases (reached w).mp hw with h|⟨v,hv,rfl⟩
        · exact inside w h
        · exact stable p (inside p hp) v hv
      have add : ∀ w∈st.2, w∈st.1 := by
        intro w hw
        rcases (queued w).mp hw with h|h
        · exact old w (added w (List.mem_cons_of_mem _ h))
        · exact h.1
      have pend : ∀ w∈st.1, w∈st.2 ∨ ∀ v∈succ w, fromZero v∈st.1 := by
        intro w hw
        by_cases prev : w∈seen
        · rcases pending w prev with h|h
          · rcases List.mem_cons.mp h with rfl|h
            · exact .inr fun v hv => (reached _).mpr (.inr ⟨v,hv,rfl⟩)
            · exact .inl ((queued w).mpr (.inl h))
          · exact .inr (fun v hv => old _ (h v hv))
        · exact .inl ((queued w).mpr (.inr ⟨hw,prev⟩))
      have fuel : D.length+st.2.length ≤ n+st.1.size := by
        change st.1.size+todo.length=seen.size+st.2.length at size
        rw [List.length_cons] at budget
        omega
      rw [recurrence.step]
      obtain ⟨lo,hi,cl⟩ := ih st.2 st.1 inc add pend fuel
      exact ⟨fun w hw => lo w (old w hw),hi,cl⟩

def Identifies (s : Bag) (b : Book) := ∀ p, p∈s ↔ p∈b.words

def ExactNext (succ : Word → List Word) :=
  ∀ p q, Follows p q ↔ ∃ v∈succ p, q=fromZero v

def ExactPlus (plus : Word → List Word) :=
  ∀ p q, Inserted p q ↔ ∃ v∈plus p, q=fromZero v

variable {b a : Book} {initial : Bool} {s : Bag}

theorem identify (c : Certified b a initial) (recurrence : Rules loop succ)
    (correct : ExactNext succ) {fuel : Nat} (bound : b.size ≤ fuel)
    (incl : ∀ p∈s, p∈b.words)
    (start : initial=true → f∈s)
    (step : ∀ p∈a.inputs, ∀ q, Inserted p q → q∈s) :
    Identifies (loop fuel s.toList s) b := by
  have stable : ∀ p∈b.words, ∀ v∈succ p, fromZero v∈b.words :=
    fun p hp v hv => (c.stable hp ((correct _ _).mpr ⟨v,hv,rfl⟩)).1
  have budget : b.words.length+s.toList.length ≤ fuel+s.size := by
    rw [Std.HashSet.length_toList,Book.len]
    exact Nat.add_le_add_right bound _
  obtain ⟨lo,hi,cl⟩ := recurrence.exhaust stable fuel s.toList s incl
    (fun _ h => Std.HashSet.mem_toList.mp h) (fun _ h => .inl (Std.HashSet.mem_toList.mpr h)) budget
  intro p
  refine ⟨hi p,fun hp => c.induction (· ∈ loop fuel s.toList s)
    (fun e => lo _ (start e)) (fun u m q i => lo _ (step u m q i)) ?_ hp⟩
  intro u hu v hv
  obtain ⟨w,m,rfl⟩ := (correct _ _).mp hv
  exact cl _ hu w m

def seedSet (plus : Word → List Word) (s : Bag) := s.fold (fun (acc : Bag) p =>
  (plus p).foldl (fun t v => t.insert (fromZero v)) acc) ∅

theorem seed_mem {plus : Word → List Word} (correct : ExactPlus plus) (q : Word) :
    q ∈ seedSet plus s ↔ ∃ p∈s, Inserted p q := by
  have inner (l : List Word) (t : Bag) :
      q ∈ l.foldl (fun (a : Bag) v => a.insert (fromZero v)) t ↔
      q∈t ∨ ∃ v∈l, q=fromZero v := by
    induction l generalizing t with
    | nil => simp
    | cons x l ih =>
      simp only [List.foldl_cons,ih,Std.HashSet.mem_insert,beq_iff_eq,List.mem_cons]
      grind
  have outer (l : List Word) (t : Bag) :
      q ∈ l.foldl (fun (acc : Bag) p =>
        (plus p).foldl (fun t v => t.insert (fromZero v)) acc) t ↔
      q∈t ∨ ∃ p∈l, Inserted p q := by
    induction l generalizing t with
    | nil => simp
    | cons x l ih =>
      rw [List.foldl_cons,ih,inner,←correct]
      simp only [List.mem_cons]; grind
  rw [seedSet,Std.HashSet.fold_eq_foldl_toList,outer]
  simp only [Std.HashSet.mem_toList,Std.HashSet.not_mem_empty, false_or]

theorem identify_next {plus : Word → List Word}
    (recurrence : Rules loop succ) (correct : ExactNext succ) (more : ExactPlus plus)
    (c : Certified b a false) (l : Linked a b)
    {fuel : Nat} (bound : b.size ≤ fuel) (src : ∀ p, p∈s ↔ p∈a.inputs) :
    Identifies (loop fuel (seedSet plus s).toList (seedSet plus s)) b := by
  apply identify c recurrence correct bound
  · intro q hq
    obtain ⟨p,hp,e⟩ := (seed_mem more q).mp hq
    exact l.grow ((src p).mp hp) e
  · simp
  · intro p hp q e
    exact (seed_mem more q).mpr ⟨p,(src p).mpr hp,e⟩

theorem Identifies.perm (m : Identifies s b) (c : Certified b a initial) :
    s.toList.Perm b.words :=
  (List.perm_ext_iff_of_nodup (distinct s) c.nodup).mpr
    (fun p => Std.HashSet.mem_toList.trans (m p))

theorem Identifies.filter (m : Identifies s b) (c : Certified b a initial) (k : Nat) :
    (s.toList.filter fun p => p.length == k).Perm
    ((if 7=k then b.a.words else []) ++ ((if 9=k then b.b.words else []) ++
    ((if 11=k then b.c.words else []) ++ (if 13=k then b.d.words else [])))) := by
  rw [←c.filter k]
  exact List.Perm.filter _ (m.perm c)

theorem Identifies.count (m : Identifies s b) (c : Certified b a initial) (k : Nat) :
    (s.toList.countP fun p => p.length == k) =
    (if 7=k then b.a.size else 0) + ((if 9=k then b.b.size else 0) +
    ((if 11=k then b.c.size else 0) + (if 13=k then b.d.size else 0))) := by
  rw [List.countP_eq_length_filter,(m.filter c k).length_eq]
  simp only [List.length_append,apply_ite List.length,Table.length,List.length_nil]

end HardPetal.Lanes
