import CapClass

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

open Finset
variable {N : ℕ} {v : Labels}

def below (N : ℕ) (y : Labels) (i : ℕ) := (Finset.range N).filter fun j => y j<y i

def rank (N : ℕ) (y : Labels) (i : ℕ) := (below N y i).card

def scan (N : ℕ) (y : Labels) : Word := (List.range N).map (rank N y)

theorem rank_lt (a : i<N) : rank N y i<N := by
  have t : below N y i ⊂ Finset.range N := by
    refine ⟨filter_subset _ _,fun e => ?_⟩
    exact lt_irrefl _ (mem_filter.mp (e (Finset.mem_range.mpr a))).2
  simpa [rank] using Finset.card_lt_card t

theorem rank_strict (a : i<N) (s : y i<y j) : rank N y i<rank N y j := by
  apply Finset.card_lt_card
  refine ⟨fun q h => mem_filter.mpr
    ⟨(mem_filter.mp h).1,((mem_filter.mp h).2).trans s⟩,fun e => ?_⟩
  exact lt_irrefl _ (mem_filter.mp (e (mem_filter.mpr ⟨Finset.mem_range.mpr a,s⟩))).2

theorem rank_le (_a : i<N) (b : j<N) : rank N y i≤rank N y j ↔ y i≤y j := by
  constructor
  · intro t
    exact le_of_not_gt (fun v => not_lt_of_ge t (rank_strict b v))
  intro h
  apply Finset.card_le_card
  intro k g
  exact mem_filter.mpr ⟨(mem_filter.mp g).1,((mem_filter.mp g).2).trans_le h⟩

theorem scan_valid (s : Row N y) (o : N%2=1) : IsPetalWord (scan N y) := by
  have a : Set.InjOn (rank N y) (Set.Iio N) := by
    intro i u j v k
    exact s.uniq u v (le_antisymm ((rank_le u v).mp k.le) ((rank_le v u).mp k.ge))
  have e : (Finset.range N).image (rank N y)=Finset.range N := by
    apply Finset.eq_of_subset_of_card_le
    · intro z h
      obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_range.mpr (rank_lt (Finset.mem_range.mp m))
    rw [Finset.card_image_of_injOn (by simpa [Set.InjOn] using a)]
  have d : (scan N y).Nodup :=
    List.nodup_range.map_on (by simpa [Set.InjOn] using a)
  have l : (scan N y).length=N := by simp [scan]
  refine ⟨by omega,by omega,fun x g => ?_⟩
  have h : x∈(Finset.range N).image (rank N y) := by rwa [e,Finset.mem_range,←l]
  obtain ⟨i,k,rfl⟩ := Finset.mem_image.mp h
  exact List.count_eq_one_of_mem d (List.mem_map_of_mem (List.mem_range.mpr (Finset.mem_range.mp k)))

theorem scan_length (N : ℕ) (y : Labels) : (scan N y).length=N := by simp [scan]

theorem scanned_height (a : i<N) :
    heights (scan N y) i=(rank N y i : ℝ) := by
  rw [height_at (by rw [scan_length];exact a)]
  simp [scan]

theorem scan_order (s : Row (2*n+1) y) :
    Sorted n (heights (scan (2*n+1) y)) y := by
  let w := scan (2*n+1) y
  have g := row_height (scan_valid s (by omega))
  rw [scan_length] at g
  have main (i : ℕ) (l : i≤2*n+1) : ∃ j<2*n+1, y i=y j ∧ heights w i=(rank (2*n+1) y j:ℝ) := by
    rcases l.eq_or_lt with rfl|k
    · exact ⟨0,by omega,s.seam,g.seam.trans (scanned_height (by omega))⟩
    exact ⟨_,k,rfl,scanned_height k⟩
  intro i a j b
  obtain ⟨i',u,e,f⟩ := main i a
  obtain ⟨j',v,h,k⟩ := main j b
  change y i≤y j ↔ heights w i≤heights w j
  rw [e,h,f,k,Nat.cast_le,rank_le u v]

theorem Sorted.row (s : Sorted n y v) (t : Row (2*n+1) y) : Row (2*n+1) v := by
  have g {i j} (l : i≤2*n+1) (k : j≤2*n+1) : v i=v j ↔ y i=y j := by
    rw [le_antisymm_iff,le_antisymm_iff (a:=y i),s i l j k,s j k i l]
  exact ⟨(g le_rfl (by omega)).mpr t.seam,fun u w h =>
    t.uniq u w ((g u.le w.le).mp h)⟩

theorem Sorted.scan_eq (s : Sorted n y v) :
    scan (2*n+1) v=scan (2*n+1) y := by
  unfold scan
  apply List.map_congr_left
  intro i m
  have l := (List.mem_range.mp m).le
  unfold rank below
  congr 1
  apply Finset.filter_congr
  intro j k
  rw [←not_le,←not_le (a:=y i),s i l j (Finset.mem_range.mp k).le]

theorem rank_word {w : Word} (g : IsPetalWord w) (k : i<w.length) :
    rank w.length (heights w) i=w[i] := by
  let f (j : ℕ) := w[j]!
  have at_j (j : ℕ) (l : j<w.length) : f j=w[j] := by unfold f;rw [getElem!_pos w j l]
  have a : (below w.length (heights w) i).image f=Finset.range w[i] := by
    ext x
    rw [Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨j,m,rfl⟩
      have l := Finset.mem_range.mp (mem_filter.mp m).1
      have h := (mem_filter.mp m).2
      rw [height_at l,height_at k,Nat.cast_lt] at h
      rwa [at_j _ l]
    intro e
    have m := g.perm_range.mem_iff.mpr
      (List.mem_range.mpr (e.trans (g.mem_lt (List.getElem_mem ..))))
    obtain ⟨j,l,rfl⟩ := List.mem_iff_getElem.mp m
    exact ⟨j,mem_filter.mpr ⟨Finset.mem_range.mpr l,
      by rwa [height_at l,height_at k,Nat.cast_lt]⟩,at_j _ l⟩
  have b : Set.InjOn f ↑(below w.length (heights w) i) := by
    intro j u l v e
    rw [at_j _ (Finset.mem_range.mp (mem_filter.mp u).1),
      at_j _ (Finset.mem_range.mp (mem_filter.mp v).1)] at e
    exact g.nodup.getElem_inj_iff.mp e
  unfold rank
  rw [←Finset.card_image_of_injOn b,a,Finset.card_range]

theorem scan_word {w : Word} (g : IsPetalWord w) : scan w.length (heights w)=w := by
  apply List.ext_getElem
  · exact scan_length ..
  intro i a b
  simp [scan,rank_word g b]

end
end HardPetal.Petal.Fill
