import AffineRow

namespace HardPetal.AffineTest
open Angular Flat Zone
noncomputable section
variable {n i j k b d e p : ℕ} {w : Word} {G H : Type} [Group G] [CommGroup H] {a : ℕ → G}

variable {R : Type} [Field R]
def Uses (L : Dual R) (n : ℕ) :=
  ∀ a b : Vec R, (∀ i, i<n → a i=b i) → L a=L b

theorem used (z : ℕ → Aff R) (n : ℕ) : Uses (functional z n) (N n) := by
  intro x y h
  change (∑ i ∈ Finset.range (N n), x i*(z i).offset) = ∑ i ∈ Finset.range (N n), y i*(z i).offset
  exact Finset.sum_congr rfl (fun i g => by rw [h i (Finset.mem_range.mp g)])

variable [DecidableEq R]
def eliminate (x : Vec R) (i : ℕ) (v : Vec R) : Vec R := x i • v - v i • x
def echelon : ℕ → ℕ → List (Vec R) → Bool
  | 0,_,_ => true
  | n+1,i,rs =>
    match rs.find? (fun x => decide (x i≠0)) with
    | none => false
    | some x => echelon n (i+1) (rs.map (eliminate x i))

def Early (i : ℕ) (v : Vec R) := ∀ j, j < i → v j=0

omit [DecidableEq R] in
theorem advance {i : ℕ} {x v : Vec R} (a : Early i x) (b : Early i v) : Early (i+1) (eliminate x i v) := by
  intro j h
  simp only [eliminate,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  by_cases t : j=i
  · rw [t,mul_comm,sub_self]
  · rw [a j (by omega),b j (by omega),mul_zero,mul_zero,sub_self]

theorem clear_all (L : Dual R) (n i : ℕ) (rs : List (Vec R))
    (u : Uses L (i+n)) (c : ∀ x∈rs, L x=0 ∧ Early i x)
    (h : echelon n i rs=true) (v : Vec R) (e : Early i v) : L v=0 := by
  induction n generalizing i rs v with
  | zero =>
    exact (u v 0 (fun j a => e j a)).trans (map_zero L)
  | succ n ih =>
    rw [echelon] at h
    split at h
    · contradiction
    next x t =>
      have q := c x (List.mem_of_find?_eq_some t)
      have z := List.find?_some t
      have r : x i≠0 := of_decide_eq_true z
      have b : ∀ w∈rs.map (eliminate x i), L w=0 ∧ Early (i+1) w := by
        intro w z
        obtain ⟨y,j,rfl⟩ := List.mem_map.mp z
        obtain ⟨l,o⟩ := c y j
        exact ⟨by simp [eliminate,l,q.1],advance q.2 o⟩
      have a := ih (i+1) _ (by rwa [show i+1+n=i+n.succ by omega]) b h _ (advance q.2 e)
      rw [eliminate,map_sub,map_smul,map_smul,q.1,smul_zero,sub_zero,smul_eq_mul] at a
      exact (mul_eq_zero.mp a).resolve_left r

def full (m r : R) (n : ℕ) (w : Word) :=
  echelon (N n) 0 (delta 0 :: (List.range (N n-1)).map
    fun j => (row m r n w (j+1) (N n)).2)

theorem ruled {z : ℕ → Aff R} (f : Legal w n) (l : law n w z) {m r : R}
    (g : ((z 0).slope:R)=m) (t : ((z 0).slope⁻¹:Rˣ).val=r) (u : (z 0).offset=0)
    (h : full m r n w=true) (k : i<N n) : (z i).offset=0 := by
  rw [←unit_eval z k]
  refine clear_all _ (N n) 0 _ (by rw [zero_add];exact used z n) ?_ h _ (by intro j e;omega)
  intro x a
  refine ⟨?_,by intro j e;omega⟩
  rcases List.mem_cons.mp a with rfl|a
  · rw [unit_eval z (by unfold N;omega),u]
  obtain ⟨j,d,rfl⟩ := List.mem_map.mp a
  have b := List.mem_range.mp d
  rw [←(row_eval f l m r g t _ _).2,l _ (by omega) (by omega)]
  rfl

end
end HardPetal.AffineTest
