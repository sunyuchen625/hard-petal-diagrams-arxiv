import TorusShear

namespace HardPetal.Torus
open AmbientTriangle Warp Set
noncomputable section

open ReturnGrid PetalProjection Warp.CompactSphere

/-- The constant-speed (2,n) curve in product circle coordinates.
Both angular periods are explicit. -/
def linear (q : ℕ) (n : ℤ) (r : ℝ) : Parameters q :=
  (↑(2*period q*r),↑(8*(n:ℝ)*r))

theorem sweep {q : ℕ} (b : Bool) {r : ℝ} (a : 0≤r) (h : r≤1) :
    shear q b (1,linear q (count q b) r) =
      (1,curve q b ↑(2*period q*r)) := by
  have l : 0≤2*period q*r := mul_nonneg (double_period q).out.le a
  have k : 2*period q*r≤2*period q := mul_le_of_le_one_right (double_period q).out.le h
  have v : 8*(count q b:ℝ)*r=rate q b*(2*period q*r) := by
    rw [show rate q b*(2*period q*r)=(rate q b*period q)*(2*r) by ring,rate_period]
    cases b <;> simp [count,wind,oriented,tick] <;> ring
  rw [linear,v,curve_at l k,end_point l k]

def target (q : ℕ) (b : Bool) := range (surface q ∘ curve q b)

theorem identification (k : ℕ) (b : Bool) :
    let q := 2*k+1
    Topology.IsClosedEmbedding (solid q) ∧
    Topology.IsClosedEmbedding (surface q) ∧
    range (surface q)=solid q '' {z | boundary z.2.val} ∧
    Topology.IsClosedEmbedding (curve q b) ∧
    target q b=closed (List.replicate q b) ∧
    liftAngle q b 0=0 ∧ liftAngle q b (2*period q)=8*(count q b:ℝ) ∧
    ∃ H : Cylinder q ≃ₜ Cylinder q, (∀ x, (H x).1=x.1) ∧ (∀ x, H (0,x)=(0,x)) ∧
      ∀ r : ℝ, 0≤r → r≤1 → H (1,linear q (count q b) r)=(1,curve q b ↑(2*period q*r)) :=
  ⟨solid_embed _,surface_embed _,on_boundary _,curve_embed k b,curve_range k b,
    start_angle ..,(displacements ..).2,shear _ b,fun _ => rfl,start _ b,fun _ => sweep b⟩

/-- From the actual grid and both intermediate sets to the same
curve on a fixed embedded torus. All three motions below are
compactly supported PL ambient isotopies. -/
theorem knot_type {k : ℕ} (hk : 1≤k) (b : Branch) :
    let l := layout k b
    let K := target (2*k+1) (over b)
    (count (2*k+1) (over b):ℤ)=signFor b*(2*(k:ℤ)+1) ∧
    Iso (range (embed l.n.toNat)) K ∧ Iso (diagram b l (finalStage b)) K ∧
    Iso (chordDiagram b l) K ∧ Knot K ∧
    ∃ L : ℝ, 0<L ∧ ∀ R≥L, SphereIso R (diagram b l (finalStage b)) K ∧
      SphereIso R (chordDiagram b l) K := by
  dsimp only [target]
  rw [curve_range]
  obtain ⟨_,kn,f,c,u⟩ := original hk b
  obtain ⟨r,h,w⟩ := Warp.CompactSphere.lemma32 hk b
  exact ⟨by cases b <;> simp [over,signFor,count],u,f.symm.trans u,c.symm.trans u,u.knot kn,
    r,h,fun R p => ⟨(w R p).1,(w R p).2.1⟩⟩

end
end HardPetal.Torus
