import AffineEliminate

namespace HardPetal.AffineTest
open Angular Flat Zone
noncomputable section
variable {n i j k b d e p : ℕ} {w : Word} {G H : Type} [Group G] [CommGroup H] {a : ℕ → G}

variable [Fact (Nat.Prime p)]
abbrev F (p : ℕ) := ZMod p
def reject (p : ℕ) [Fact (Nat.Prime p)] (d e n : ℕ) (w : Word) :=
  (List.range p).all fun c =>
    let m : F p := c
    decide (m^d≠1) || decide (m^e=1) || full m (m^(d-1)) n w

theorem rejected (f : Legal w n) (o : 0<d) (t : reject p d e n w=true) :
    ¬distinguish (F p) d e w := by
  rw [detects f]
  rintro ⟨z,l,j,k,r⟩
  obtain ⟨u,a,g,s,i,h,x⟩ := center_solution f l k r
  let m := (z 0).slope.val
  have y : m^d=1 := by
    have v := congrArg Units.val j
    simpa [m] using v
  have b : m^e≠1 := fun v => k (Units.ext (by simpa [m] using v))
  have v := List.all_eq_true.mp t m.val (List.mem_range.mpr m.val_lt)
  simp only [Bool.or_eq_true,decide_eq_true_eq,ZMod.natCast_zmod_val] at v
  have c : ((u 0).slope⁻¹:(F p)ˣ).val=m^(d-1) := by
    rw [s]
    apply mul_left_cancel₀ (show m≠0 from Units.ne_zero _)
    rw [←pow_succ',Nat.sub_add_cancel o,y]
    exact Units.mul_inv _
  exact x (ruled f a (congrArg Units.val s) c g
    (v.resolve_left (not_or.mpr ⟨not_not.mpr y,b⟩)) h)

instance prime3 : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩
instance prime5 : Fact (Nat.Prime 5) := ⟨by decide +kernel⟩
instance prime7 : Fact (Nat.Prime 7) := ⟨by decide +kernel⟩
instance prime29 : Fact (Nat.Prime 29) := ⟨by decide +kernel⟩

end
end HardPetal.AffineTest
