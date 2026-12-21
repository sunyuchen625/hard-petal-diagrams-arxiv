import StrandRead

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

def clasp (D : ℕ) (a b : ℝ) := ⋃ j∈Iio D, Gate.bridge j a b

theorem finish (D : ℕ) {a b c d : ℝ} (l : Stretch a b c d A B) :
    Iso (A∪clasp D a b) (B∪clasp D c d) := by
  obtain ⟨p,h,s,t⟩ := l
  have bridge (x : ℝ) : Wires .Y (graph p) (Gate.bridge x a b) (Gate.bridge x c d) := by
    apply Wires.join
    · apply Wires.join
      · apply Wires.Y
        intro r _ _
        simp only [stay]
        exact h.start
      · exact t x 2
    · apply Wires.Y
      intro r _ _
      simp only [stay]
      exact h.finish
  exact (s.join (Wires.finite (Set.finite_Iio D) (fun j _ => bridge j))).iso fun _ _ => h.step


/-- Time runs along y, and each letter denotes a full traversal
of D−1 successive generators in the indicated direction. -/
def closure (D : ℕ) (w : List Bool) :=
  path D (tick w.length) (-4) (centers 0 w) ∪ clasp D (-4) (tick w.length)

namespace Trace
variable {g : Web N D} (v : Trace g)

def word := (List.range N).filterMap v.signed

theorem read : (v.list 0).map Prod.snd=v.word := by
  rw [list,word,Nat.sub_zero,List.range_eq_range',List.map_filterMap]
  apply List.filterMap_congr
  intro i _
  simp [event]

theorem at_zero : g.trimmed = v.rest 0 ∪ Web.closing N D := by
  suffices h : (⋃ i∈Ico 0 N, v.sound i) =
      (⋃ i∈Iio N, g.tight i) ∪ g.waiting by
    have e : Icc 0 N=Iic N := by ext; simp
    rw [Web.trimmed,rest,h,e]
    change _= (_ ∪ Web.parallels N D) ∪ Web.closing N D
    ac_rfl
  ext x
  simp only [Web.waiting,mem_union,mem_iUnion,mem_Iio,mem_Ico,Nat.zero_le,true_and]
  constructor
  · rintro ⟨i,h,u⟩
    rw [←v.sounds h] at u
    exact u.elim (fun t => .inl ⟨i,h,t⟩) (fun t => .inr ⟨i,h,by simpa only [mem_iUnion] using t⟩)
  · rintro (⟨i,h,r⟩|⟨i,h,r⟩)
    · exact ⟨i,h,by rw [←v.sounds h]; exact .inl r⟩
    · exact ⟨i,h,by rw [←v.sounds h]; simpa only [mem_union,mem_iUnion] using Or.inr (a:=x∈g.tight i) r⟩

theorem to_closed : Iso g.raw (closure D v.word) := by
  obtain ⟨h,m⟩ := v.rest_eq (Nat.zero_le N)
  have u := centers_spaced 0 v.word
  rw [Nat.zero_add] at u
  apply g.tighten.trans
  rw [v.at_zero,m,closure]
  exact finish D (stretch_path D h u (v.read.trans (centers_signs _ _).symm))


end Trace
end
end HardPetal.Strand
