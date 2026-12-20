import SignInvariant

/-! Each witness is a finite list of residues and one coordinate.
The checker reads all gaps appearing in the definition of Clear.
It computes in ZMod 105 by kernel reduction. -/
namespace HardPetal.Sign
open PetalSmall
noncomputable section

def value : List ℕ → ℕ → Vec → F
  | [],_,_ => 0
  | x::xs,i,v => (x:F)*v i+value xs (i+1) v

def evalList (xs : List ℕ) (i : ℕ) : Dual where
  toFun := value xs i
  map_add' a b := by
    induction xs generalizing i with
    | nil => simp [value]
    | cons _ _ ih => simp only [value,Pi.add_apply,ih]; ring
  map_smul' a b := by
    simp only [RingHom.id_apply,smul_eq_mul]
    induction xs generalizing i with
    | nil => simp [value]
    | cons _ _ ih => simp only [value,Pi.smul_apply,smul_eq_mul,ih]; ring

theorem used (xs : List ℕ) (i : ℕ) : Uses (evalList xs i) (xs.length+i) := by
  intro a b h
  change value xs i a=value xs i b
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at h
    rw [value,value,h i (by omega),ih (i+1) (fun j hj => h j (by omega))]

def check (p w : Word) (j : ℕ) : Bool :=
  w.length==p.length && decide (value w 0 (delta j)≠0) &&
  (List.range (p.length+1)).all fun i =>
    (i%2!=0 || decide (value w 0 (mask (p.take i))=0)) &&
    ((p.length-i)%2!=0 || decide (value w 0 (mask (p.drop i))=0))

theorem checked {p w : Word} {j : ℕ} (h : check p w j=true) : Marked p := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,bne_iff_ne] at h
  obtain ⟨⟨e,r⟩,g⟩ := h
  refine ⟨evalList w 0,by simpa [e] using used w 0,
    fun f => r (DFunLike.congr_fun f (delta j)),?_⟩
  intro a b t
  subst p
  have z := g a.length (by simp)
  rw [List.take_left,List.drop_left,List.length_append,Nat.add_sub_cancel_left] at z
  exact ⟨fun q => z.1.resolve_left (not_not.mpr q),fun q => z.2.resolve_left (not_not.mpr q)⟩

abbrev Table := List (Word × Word × ℕ)
def certify (n : ℕ) (rows : Table) : Bool :=
  ((((List.range n).map (·+1)).permutations'.map (0::·)).filter gapFree).all fun p =>
    rows.any fun r => p==r.1 && check p r.2.1 r.2.2

theorem certified {n : ℕ} {rows : Table} (h : certify n rows=true) (p : Word)
    (a : p∈words n) (b : gapFree p=true) : Marked p := by
  have u := ((List.permutations_perm_permutations' ((List.range n).map (·+1))).map (0::·)).mem_iff.mp a
  obtain ⟨⟨q,w,i⟩,_,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp h p
    (List.mem_filter.mpr ⟨u,b⟩))
  simp only [Bool.and_eq_true,beq_iff_eq] at e
  exact checked e.2

end
end HardPetal.Sign
