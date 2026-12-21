import Obstructions

namespace HardPetal.Trail
open MedJM Shield PetalDescent
variable {p q r u v : Word} {N B k : ℕ}

/-! A path records its intermediate words. A deletion of a cyclic
pair includes the cuts to put the pair first and to read the output.
These two cuts preserve size. They contribute no ordinary moves. -/
inductive Op where
  | cut | turn | reflect | add | exchange | drop
  deriving DecidableEq

def Allows : Op → Word → Word → Prop
  | .cut => CyclicEq
  | .turn => fun x y => y=rotHeight x
  | .reflect => fun x y => y=symWord x
  | .add => TPlusStep
  | .exchange => XMoveAtZero
  | .drop => DeleteCyclic

inductive Path : Word → Word → Type where
  | stop (p : Word) : Path p p
  | step {p q r : Word} (e : Op) : Allows e p q → Path q r → Path p r

def Path.peak : {a b : Word} → Path a b → ℕ
  | a, _, .stop _ => a.length
  | a, _, .step _ _ t => max a.length t.peak

def Path.steps : {a b : Word} → Path a b → List (Op × ℕ)
  | _, _, .stop _ => []
  | _, _, @Path.step _ _ _ .cut _ t => t.steps
  | _, _, @Path.step _ q _ e _ t => (e,q.length) :: t.steps

def Path.inserts (t : Path p q) := (t.steps.map Prod.fst).count Op.add

def Path.ordinary (t : Path p q) : Prop :=
  ∀ x∈t.steps, x.1=.add ∨ x.1=.exchange ∨ x.1=.drop

def Path.first (t : Path p q) : Prop :=
  q.length<p.length ∧ ∀ x∈t.steps.dropLast, p.length≤x.2

theorem cut_seg (a : CyclicEq p q) : ReachableNonincreasing p q :=
  .step (.cyclic a) (cyclicEq_length a).ge (.refl _)

theorem drop_seg (h : DeleteCyclic p q) : ReachableNonincreasing p q := by
  obtain ⟨u,v,a,b,c⟩ := h
  have := tMinusAtHead_length b
  exact (cut_seg a).trans (.step (.tMinus b) (by omega) (cut_seg c))

theorem down {e : Op} (h : Allows e p q) (j : e≠.add) :
    ReachableNonincreasing p q := by
  cases e <;> simp only [Allows] at h
  · exact cut_seg h
  · subst q; exact .step .rot (by simp) (.refl _)
  · subst q; exact .step .sym (by simp) (.refl _)
  · exact (j rfl).elim
  · exact .step (.xMove h) (xMoveAtZero_length h).le (.refl _)
  · exact drop_seg h

theorem prepend (a : ReachableNonincreasing p q) (hp : p.length≤B)
    (h : ReachableWithInsertions B k q r) : ReachableWithInsertions B k p r := by
  cases h with
  | finish _ l => exact .finish hp (a.trans l)
  | insert _ l i g => exact .insert hp (a.trans l) i g

theorem Path.counted (t : Path p q) (g : t.peak≤B) :
    ReachableWithInsertions B t.inserts p q := by
  induction t with
  | stop p => exact .finish g (.refl _)
  | @step p q r e h t ih =>
    obtain ⟨l,u⟩ := max_le_iff.mp g
    by_cases a : e=.add
    · subst e
      simpa [Path.inserts,Path.steps] using
        (ReachableWithInsertions.insert l (.refl p) h (ih u))
    have w : (Path.step e h t).inserts=t.inserts := by
      cases e <;> simp_all [Path.inserts,Path.steps]
    rw [w]
    exact prepend (down h a) l (ih u)

theorem Path.bounded (t : Path p q) : ReachableBounded t.peak p q :=
  (t.counted le_rfl).bounded

theorem Path.plain (t : Path p q) (o : t.ordinary) (g : t.peak≤B) : Plain B p q := by
  induction t with
  | stop p => exact .refl _ g
  | @step p q r e h t ih =>
    obtain ⟨l,u⟩ := max_le_iff.mp g
    have x : Plain B q r := ih (by
      intro y k
      apply o
      cases e <;> simp [steps,k]) u
    cases e <;> simp only [Allows] at h
    · exact .cons l (.cyclic h) x
    · have a := o (.turn,q.length) (by simp [steps]);simp at a
    · have a := o (.reflect,q.length) (by simp [steps]);simp at a
    · exact .cons l (.insert h) x
    · exact .cons l (.exchange h) x
    · exact (script_delete l h).plain.trans x

theorem bounded_iff : ReachableBounded B p q ↔ ∃ t : Path p q, t.peak≤B := by
  refine ⟨?_,fun ⟨t,x⟩ => t.bounded.mono x⟩
  intro h
  induction h with
  | refl p g => exact ⟨.stop p,g⟩
  | step p r q g a _ ih =>
    obtain ⟨t,u⟩ := ih
    have v := max_le g u
    cases a with
    | cyclic h => exact ⟨.step .cut h t,v⟩
    | rot => exact ⟨.step .turn rfl t,v⟩
    | sym => exact ⟨.step .reflect rfl t,v⟩
    | tPlus h => exact ⟨.step .add h t,v⟩
    | tMinus h => exact ⟨.step .drop ⟨_,_,cyclicEq_refl _,h,cyclicEq_refl _⟩ t,v⟩
    | xMove h => exact ⟨.step .exchange h t,v⟩

theorem ordinary_iff : Plain B p q ↔ ∃ t : Path p q, t.ordinary ∧ t.peak≤B := by
  refine ⟨?_,fun ⟨t,o,u⟩ => t.plain o u⟩
  intro h
  induction h with
  | refl p g => exact ⟨.stop p,by simp [Path.ordinary,Path.steps],g⟩
  | cons g a _ ih =>
    obtain ⟨t,o,u⟩ := ih
    have v := max_le g u
    unfold Path.ordinary at o
    cases a with
    | cyclic h => exact ⟨.step .cut h t,o,v⟩
    | insert h => exact ⟨.step .add h t,by simpa [Path.ordinary,Path.steps] using o,v⟩
    | delete h =>
      exact ⟨.step .drop ⟨_,_,cyclicEq_refl _,h,cyclicEq_refl _⟩ t,
        by simpa [Path.ordinary,Path.steps] using o,v⟩
    | exchange h => exact ⟨.step .exchange h t,by simpa [Path.ordinary,Path.steps] using o,v⟩

end HardPetal.Trail
