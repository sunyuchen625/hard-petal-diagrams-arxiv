import FlatPlan

namespace HardPetal.Zone
open AmbientTriangle Set Filter Topology Petal Flat
noncomputable section

variable {G : Type} [Group G] {n i j k : ℕ} {x y z : Plane} {K : Set V} {u v : V → G}

def turn (x y : Plane) : Set Plane := {z | 0<det x z ∧ 0<det z y}
def inner (n i : ℕ) : Set Plane :=
  let a := tip n i 0
  let b := tip n i 1
  turn a b ∩ {z | det a z+det z b<det a b}

theorem reverse (x y : Plane) : det x y= -det y x := by unfold det;ring
theorem self (x : Plane) : det x x=0 := sub_self _
theorem det_left (a : ℝ) (x y : Plane) : det (a • x) y=a * det x y := by
  simp [det];ring
theorem det_right (a : ℝ) (x y : Plane) : det x (a • y)=a * det x y := by
  simp [det];ring

theorem coordinates (x y : Plane) (a b : ℝ) :
    det x (a • x + b • y)=b*det x y ∧ det (a • x+b • y) y=a*det x y := by
  simp [det];constructor <;> ring

theorem recover (h : 0<det x y) (z : Plane) :
    z=(det z y/det x y) • x+(det x z/det x y) • y := by
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    field_simp <;> unfold det <;> ring

theorem tip_eq (n i : ℕ) (t : ℝ) : tip n i t=(1-t) • tip n i 0+t • tip n i 1 := by
  ext <;> simp [tip,Fan.outerX,Fan.outerZ,Vertical.blend]
  ring

theorem ray_eq (n i : ℕ) (r t : ℝ) :
    ray n i r t=(r*(1-t)) • tip n i 0+(r*t) • tip n i 1 := by
  rw [show ray n i r t=r • tip n i t by rfl,tip_eq,smul_add,smul_smul,smul_smul]

theorem inner_at (h : 1≤n) (l : i<2*n+1) (r t : ℝ) :
    ray n i r t∈inner n i ↔ 0<r ∧ r<1 ∧ 0<t ∧ t<1 := by
  have p := orientation h l
  rw [ray_eq]
  simp only [inner,turn,mem_inter_iff,mem_ofPred_eq,(coordinates ..).1,(coordinates ..).2,
    mul_pos_iff_of_pos_right p,←add_mul,mul_lt_iff_lt_one_left p]
  have e : r*t+r*(1-t)=r := by ring
  constructor
  · rintro ⟨⟨a,b⟩,d⟩
    have k : 0<r := by linarith
    exact ⟨k,by nlinarith,(mul_pos_iff_of_pos_left k).mp a,
      sub_pos.mp ((mul_pos_iff_of_pos_left k).mp b)⟩
  rintro ⟨a,b,c,d⟩
  exact ⟨⟨mul_pos a c,mul_pos a (sub_pos.mpr d)⟩,by linarith⟩

end
end HardPetal.Zone
