import SeriesNext

namespace PetalProbability.Series
open Finset Chance Local Marks
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}

def halo (x : H m) := insert x (insert (x▹6) (window x))
def far (x y : H m) := Disjoint (halo x) (halo y)
def close (x : H m) := univ.filter fun y => ¬far x y
theorem near_iff : y∈close x ↔ ¬far x y := by simp [close]
theorem in_halo : i∈halo x ↔ ∃ j∈range 7, i=x▹j := by
  simp only [halo,mem_insert,window_eq,mem_range]
  constructor
  · rintro (rfl|rfl|⟨k,a,b,rfl⟩)
    · exact ⟨0,by decide,(at0 _).symm⟩
    · exact ⟨6,by decide,rfl⟩
    exact ⟨_,by omega,rfl⟩
  rintro ⟨j,h,rfl⟩
  by_cases k : j=0
  · exact .inl (by rw [k,at0])
  by_cases b : j=6
  · exact .inr (.inl (by rw [b]))
  exact .inr (.inr ⟨_,by omega,by omega,rfl⟩)

theorem inner (x : H m) : window x⊆halo x := fun _ a =>
  mem_insert_of_mem (mem_insert_of_mem a)
theorem radius (x : H m) : (halo x).card≤7 := by
  have k : halo x=(range 7).image (atN x) := by
    ext i;rw [in_halo,mem_image];simp [eq_comm]
  rw [k]
  exact card_image_le.trans_eq (card_range _)
theorem close_count (x : H m) : (close x).card ≤ 49 := by
  let f := fun v : H m × ℕ => v.1-Fin.ofNat (2*m+5) v.2
  have b : close x⊆(halo x ×ˢ range 7).image f := by
    intro y k
    obtain ⟨z,a,t⟩ := not_disjoint_iff.mp (near_iff.mp k)
    obtain ⟨j,w,rfl⟩ := in_halo.mp t
    rw [mem_image]
    refine ⟨(y▹j,j),?_,?_⟩
    · rw [mem_product];exact ⟨a,w⟩
    change y+Fin.ofNat (2*m+5) j-Fin.ofNat (2*m+5) j=y
    rw [add_sub_cancel_right]
  exact (card_le_card b).trans (card_image_le.trans (by
    rw [card_product,card_range];have := radius x;omega))

theorem far_ne (g : far x y) : x≠y := fun k => disjoint_left.mp g
  (show x∈halo x from mem_insert_self ..) (show x∈halo y by rw [k];exact mem_insert_self ..)

theorem unrelated (g : far x y) : Disjoint (window x) (window y) :=
  Disjoint.mono (inner x) (inner y) g
theorem rooms (x y : H m) : Free (on (fun p => mark x p ∧ mark y p)) (window x∪window y) := by
  intro p q w
  have a : (p∈room x)=(q∈room x) := samples x (fun j k => w j (mem_union_left _ k))
  have b : (p∈room y)=(q∈room y) := samples y (fun j k => w j (mem_union_right _ k))
  rw [mem_room,mem_room] at a b
  dsimp only
  simp [on,a,b]

end
end PetalProbability.Series
