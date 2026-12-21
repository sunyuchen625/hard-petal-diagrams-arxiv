import StrandWeb

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

variable (g : Web N D)
namespace Web

def rest (i : ℕ) := g.base ∪ ⋃ j∈(Iio D \ {i}), g.part i j

theorem remaining (a : i<D) :
    ∀ y z, (g.c i,y,z)∈g.rest i → z<1 ∨ z=1 ∧ (y=tick i ∨ y=tick (N+i-D)) := by
  rintro y z (h|h)
  · exact g.clear_base a _ _ h
  obtain ⟨j,⟨l,r⟩,p⟩ := mem_iUnion₂.mp h
  change j<D at l
  change j≠i at r
  have t : g.c j≠g.c i := by
    have := g.less
    rw [Ne,g.same _ _ (by omega) (by omega)]
    omega
  rw [part] at p
  split at p
  · rcases p with (p|((p|p)|p))|p <;> exact (t (Loom.in_plane p)).elim
  exact (t (Loom.in_plane p)).elim

theorem extract (l : i<D) (h : k=i ∨ k=i+1) :
    g.stage k=g.rest i∪g.part k i := by
  ext x
  simp only [stage,rest,mem_union,mem_iUnion,mem_sdiff,mem_Iio,mem_singleton_iff]
  have a (j : ℕ) (t : j≠i) : g.part k j=g.part i j := by
    unfold part;split_ifs <;> first | rfl | omega
  constructor
  · rintro (p|⟨j,d,t⟩)
    · exact .inl (.inl p)
    by_cases e : j=i
    · subst j;exact .inr t
    rw [a j e] at t
    exact .inl (.inr ⟨j,⟨d,e⟩,t⟩)
  rintro ((p|⟨j,⟨d,e⟩,t⟩)|p)
  · exact .inl p
  · exact .inr ⟨j,d,by rw [a j e];exact t⟩
  exact .inr ⟨i,l,p⟩

theorem advance (h : i<D) : Iso (g.stage i) (g.stage (i+1)) := by
  have m : Poly (g.rest i) := g.poly_base.join <|
    Poly.finite ((Set.finite_Iio D).sdiff) (fun j _ => g.poly_part j _)
  have l := g.less
  rw [g.extract h (.inl rfl),g.extract h (.inr rfl),part,part,
    ite_eq_right (lt_irrefl i),ite_eq_left (Nat.lt_succ_self i)]
  exact around (by linarith [tick_nn i]) (tick_lt (by omega))
    (by linarith [tick_lt (show N+i-D<N by omega)]) m (g.remaining h)

theorem serial (l : k≤D) : Iso g.raw (g.stage k) := by
  induction k with
  | zero =>
    have a : g.stage 0=g.raw := by simp [stage,raw,part]
    rw [a]
    exact Board.reflexive (g.poly_base.join (Poly.finite (Set.finite_Iio _) (fun _ _ => .line ..)))
  | succ k ih => exact (ih (by omega)).trans (g.advance (by omega))

theorem joins (h : i<D) :
    g.finish i=g.link 0 i ∪ Gate.bridge (g.c i) (-4) (tick N) ∪ g.link 0 (N+i) := by
  have t := g.less
  simp only [finish,bend,link,low,high,Loom.high,ite_eq_left h,ite_eq_left (show i<N by omega),
    ite_eq_right (show ¬N+i<D by omega),ite_eq_right (show ¬N+i<N by omega),
    g.back h,add_zero,sub_zero]
  rw [turn _ _ (tick i) (-4),turn _ _ (tick N) (tick (N+i-D))]

theorem wrap : Iso g.raw (g.threaded 0) := by
  have e (i) (l : i<D) : g.part D i=g.link 0 i ∪
      Gate.bridge (g.c i) (-4) (tick N) ∪ g.link 0 (N+i) :=
    (ite_eq_left l).trans (g.joins l)
  have d := g.less
  suffices t : g.stage D=g.threaded 0 by rw [←t];exact g.serial le_rfl
  ext x
  simp only [stage,base,middle,threaded,allRails,ends,mem_union,mem_iUnion,mem_Iio,mem_Ico]
  constructor
  · rintro ((a|⟨i,⟨_,_⟩,b⟩)|⟨i,l,c⟩)
    · exact .inl (.inl a)
    · exact .inl (.inr ⟨i,by omega,b⟩)
    rw [e _ l] at c
    rcases c with (c|c)|c
    · exact .inl (.inr ⟨i,by omega,c⟩)
    · exact .inr ⟨i,l,c⟩
    exact .inl (.inr ⟨N+i,by omega,c⟩)
  rintro ((a|⟨i,l,b⟩)|⟨i,l,c⟩)
  · exact .inl (.inl a)
  · by_cases t : i<D
    · exact .inr ⟨i,t,by rw [e _ t];exact .inl (.inl b)⟩
    by_cases k : i<N
    · exact .inl (.inr ⟨i,⟨by omega,k⟩,b⟩)
    refine .inr ⟨i-N,by omega,?_⟩
    rw [e _ (by omega),Nat.add_sub_of_le (by omega)]
    exact .inr b
  exact .inr ⟨i,l,by rw [e _ l];exact .inl (.inr c)⟩

end Web

end
end HardPetal.Strand
