import FrequencyBatch

namespace PetalProbability.Frequency
open HardPetal Chords Block Omega Lanes FigureEight
variable {m u i j k a b d r : ℕ} {p q w v : Word} {t : Table}

def fresh (u : ℕ) : Matrix → ℕ
  | [] => u
  | x::xs => allMask u (diff x) xs &&& fresh u xs

theorem fresh_ok {xs : Matrix} (h : on u i) :
    on (fresh u xs) i ↔ (row i xs).Nodup := by
  induction xs with
  | nil => exact iff_of_true h List.nodup_nil
  | cons x xs ih =>
    rw [fresh,on_and,on_all h,ih]
    simp only [row,List.map_cons,List.nodup_cons,List.mem_map,on_diff]
    grind

def basic (t : Table) (n : ℕ) : Bool :=
  t.sane && t.sorted && t.data.length==n && subset (span t.size) (fresh (span t.size) t.data)

theorem base_ok (e : basic t (Dinner.n m)=true) :
    t.words.Nodup ∧ ∀ i, i<t.size → anchored m (row i t.data) := by
  simp only [basic,Bool.and_eq_true,beq_iff_eq] at e
  obtain ⟨⟨⟨a,b⟩,l⟩,f⟩ := e
  refine ⟨Table.nodup b,?_⟩
  intro i k
  have h := on_span.mpr k
  obtain ⟨g,y⟩ := Table.sane_spec a k
  refine ⟨IsPetalWord.of_nodup_lt ?_ ?_ ((fresh_ok h).mp (subset_spec f h)) ?_,by rw [row_len,l],g⟩
  · rw [row_len,l,Dinner.n];omega
  · rw [row_len,l,Dinner.n];omega
  rw [row_len]
  exact y

def exceptions (skip : List ℕ) := someMask (fun j => 1 <<< j) skip

theorem exception_iff (skip : List ℕ) : on (exceptions skip) i ↔ i∈skip := by
  simp [exceptions,on_some,on,Nat.testBit_shiftLeft]
  grind

def atShift (u mask : ℕ) (p : Matrix) (j : ℕ) :=
  let q := norm u (Lanes.Orbit.shifted u p j)
  before u p q ||| (mask &&& eqRow u p q)

theorem shift_ok (h : on u i) (p : Matrix) (v : ∀ a∈row i p, a<p.length) (j : ℕ)
    (skip : List ℕ) :
    on (atShift u (exceptions skip) p j) i ↔
    earlier (row i p) (centered p.length j (row i p)) ∨
      i∈skip ∧ row i p=centered p.length j (row i p) := by
  simp only [atShift,on_or,on_and,on_eqRow h,on_before h,row_norm h,
    Lanes.Orbit.shifted_spec h p v,exception_iff,centered,tint]


def segment (t : Batch m) (a k : ℕ) :=
  let u := span t.data.size
  (List.range' a k).all fun j =>
    subset u (atShift u (exceptions t.skip) t.data.data j)

def Batch.check (t : Batch m) : Bool :=
  (t.width==0 || t.width==Dinner.n m-1) && basic t.data (Dinner.n m) && segment t 1 t.width

theorem Batch.sound (t : Batch m) (h : t.check=true) : t.Correct := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨⟨l,b⟩,p⟩ := h
  obtain ⟨u,v⟩ := base_ok b
  refine ⟨l,u,v,?_⟩
  intro i hi j a k
  have r := (v i hi).1
  have w : ∀ z∈row i t.data.data, z<t.data.data.length := by
    intro z m
    simpa only [row_len] using r.mem_lt m
  have g := on_span.mpr hi
  have f := List.all_eq_true.mp p j (List.mem_range'.mpr ⟨j-1,by omega,by omega⟩)
  have e := (shift_ok g _ w _ t.skip).mp (subset_spec f g)
  rw [show t.data.data.length=Dinner.n m from by
    simpa only [row_len] using (v i hi).2.1] at e
  exact e

end PetalProbability.Frequency
