import TintTests
import HardPetal.FigureEight

namespace HardPetal.Tint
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

def check (d : Dye) (p w : Word) (j : ℕ) : Bool :=
  w.length==p.length && decide (value w 0 (delta j)≠0) &&
  (List.range (p.length+1)).all fun i =>
    (i%2!=0 || decide (value w 0 (mask d (p.take i))=0)) &&
    ((p.length-i)%2!=0 || decide (value w 0 (mask d.turn (p.drop i))=0))

theorem checked {d : Dye} {p w : Word} {j : ℕ} (h : check d p w j=true) : Marked d p := by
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

theorem l₅ : Detect three (linearWord 2) :=
  .inl (checked (w:=[20,400,21,400,1]) (j:=0) (by decide +kernel))

theorem l₇ : Detect three (linearWord 3) :=
  .inl (checked (w:=[400,21,400,20,1,420,1]) (j:=0) (by decide +kernel))

theorem l₉ : Detect five (linearWord 4) :=
  .inl (checked (w:=[354,279,142,279,252,377,44,377,1]) (j:=0) (by decide +kernel))

theorem l₁₁ : Detect five (linearWord 5) :=
  .inl (checked (w:=[377,44,377,252,279,142,279,354,1,420,1]) (j:=0) (by decide +kernel))

theorem l₁₃ : Detect seven (linearWord 6) :=
  .inl (checked (w:=[152,370,51,370,247,75,346,75,33,385,36,385,1]) (j:=0) (by decide +kernel))

theorem l₁₅ : Detect seven (linearWord 7) :=
  .inl (checked (w:=[385,36,385,33,75,346,75,247,370,51,370,152,1,420,1]) (j:=0)
    (by decide +kernel))

theorem figure : Detect eight FigureEight.target :=
  .inl (checked (w:=[109,312,109,311,111,310,1]) (j:=0) (by decide +kernel))

theorem controls : nonsingular seven (linearWord 6)=false ∧
    nonsingular five (linearWord 4)=false ∧ nonsingular three (linearWord 2)=false ∧
    nonsingular eight FigureEight.target=false ∧
    check seven (linearWord 6) [152,370,51,370,247,75,346,75,33,385,36,385,0] 0=false := by
  decide +kernel

end
end HardPetal.Tint
