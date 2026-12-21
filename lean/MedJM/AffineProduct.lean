import AngularAtlas

namespace HardPetal.AffineTest
open Angular Flat Zone
noncomputable section
variable {n i j k b d e p : ℕ} {w : Word} {G H : Type} [Group G] [CommGroup H] {a : ℕ → G}

open Finset

theorem perm (n : ℕ) :
    (List.range (N n)).Perm ((List.range (N n)).map (slot n)) := by
  apply (List.nodup_range.subperm ?_).perm_of_length_le (by simp)
  intro i l
  obtain ⟨j,m,rfl⟩ := slots (List.mem_range.mp l)
  exact List.mem_map.mpr ⟨_,List.mem_range.mpr m,rfl⟩

theorem reorder (n : ℕ) (f : ℕ → H) :
    ∏ j ∈ range (N n), f (slot n j)=∏ i ∈ range (N n), f i := by
  rw [←List.toFinset_range,List.prod_toFinset _ List.nodup_range,
    List.prod_toFinset _ List.nodup_range,((perm n).map f).prod_eq,List.map_map]
  rfl

theorem run_image (m : G →* H) (n : ℕ) (w : Word) (a : ℕ → G) (b k : ℕ) :
    m (run n w a b k) = (∏ i ∈ range k, m (step n w a b i)) := by
  induction k with
  | zero => simp [run]
  | succ k ih => rw [run,map_mul,ih,prod_range_succ]

def side (w : Word) (z : ℕ → H) (b d i : ℕ) : H :=
  if level w (i+d)<b then 1 else z i

def product (n : ℕ) (w : Word) (z : ℕ → H) (b d : ℕ) :=
  ∏ i ∈ range (N n), side w z b d i

theorem ends (f : Legal w n) (m : G →* H) (h : law n w a) (b : ℕ) :
    product n w (m ∘ a) b 0=product n w (m ∘ a) b 1 := by
  have l (i : ℕ) : level w i<N n := lt_of_lt_of_eq (Board.height_index f.valid _) f.width
  by_cases g : b=0
  · simp [g,product,side]
  by_cases t : b<N n
  · have u := congrArg m (h b (by omega) t)
    rw [map_one,run_image] at u
    have s (i) : m (step n w a b i) =
        (side w (m ∘ a) b 0 (slot n i))⁻¹ * side w (m ∘ a) b 1 (slot n i) := by
      simp only [side,add_zero,Function.comp_apply,step,enter,leave,mark,map_mul,map_inv]
      split_ifs <;> simp
    simp only [s] at u
    rw [prod_mul_distrib,prod_inv_distrib,reorder,reorder,inv_mul_eq_one] at u
    exact u
  have q (i : ℕ) : level w i<b := by have := l i;omega
  simp [product,side,q]

theorem isolate (w : Word) (z : ℕ → H) (d j : ℕ) (l : j<N n)
    (b : ℕ) (h : ∀ i<N n, level w (i+d)=b ↔ i=j) :
    product n w z b d * (product n w z (b+1) d)⁻¹=z j := by
  unfold product
  rw [←prod_inv_distrib,←prod_mul_distrib,prod_eq_single_of_mem j (mem_range.mpr l)]
  · simp [side,(h j l).mpr rfl]
  intro i t e
  have r := mt (h i (mem_range.mp t)).mp e
  unfold side
  split_ifs <;> first | omega | simp

theorem separate (f : Legal w n) (l : i<N n) (k : j<N n) :
    level w i=level w j ↔ i=j := by
  refine ⟨fun h => (Board.row_height f.valid).uniq (by rw [f.width];exact l)
    (by rw [f.width];exact k) (congrArg (Nat.cast (R:=ℝ)) h),by rintro rfl;rfl⟩

theorem next_eq (f : Legal w n) (l : i<N n) (k : j+1<N n) :
    level w (i+1)=level w (j+1) ↔ i=j := by
  rcases (show i+1≤N n from l).eq_or_lt with e|e
  · have z : level w (i+1)=level w 0 := by simp [level,e,f.width]
    rw [z,separate f (by omega) k];omega
  rw [separate f e k];omega

/-- Consecutive cuts differ at one height. Hence every abelian
image of the sector labels is constant, including across the seam. -/
theorem uniform (f : Legal w n) (m : G →* H) (h : law n w a) (l : i<N n) :
    m (a i)=m (a 0) := by
  induction i with
  | zero => rfl
  | succ j ih =>
    have x := isolate w (m ∘ a) 0 (j+1) l (level w (j+1))
      (fun i g => separate f g l)
    have y := isolate w (m ∘ a) 1 j (by omega : j<N n) (level w (j+1))
      (fun i g => next_eq f g l)
    rw [ends f m h,ends f m h] at x
    exact x.symm.trans (y.trans (ih (by omega)))

end
end HardPetal.AffineTest
