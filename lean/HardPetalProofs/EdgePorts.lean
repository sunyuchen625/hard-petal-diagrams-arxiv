import TerminalCarrier
import RoundedJoin
namespace PetalProjection
open ReturnGrid Set
noncomputable section
def planar (q : XY) : Plane := ((q.1:ℝ),(q.2:ℝ))
def ray (p : XY) (d : Dir) (s : ℝ) : Plane := ((p.1:ℝ)+s*vx d,(p.2:ℝ)+s*vy d)
def lengthXY (e : Edge) : ℤ := |e.b.x-e.a.x|+|e.b.y-e.a.y|
theorem lengthData {e : Edge} (ha : (e.a.x=e.b.x ∧ e.a.y≠e.b.y) ∨ (e.a.y=e.b.y ∧ e.a.x≠e.b.x)) :
    1≤lengthXY e ∧ (e.b.x:ℝ)=e.a.x+(lengthXY e:ℝ)*vx (direction e) ∧
                    (e.b.y:ℝ)=e.a.y+(lengthXY e:ℝ)*vy (direction e) := by
  unfold lengthXY direction
  rcases ha with ⟨h,n⟩|⟨h,n⟩ <;> rcases lt_or_gt_of_ne n with hn|hn <;>
    simp (disch := omega) [h,hn,abs_of_nonneg,abs_of_nonpos,not_lt_of_ge (le_of_lt hn),vx,vy] <;>
    push_cast <;> first | omega | constructor <;> first | omega | linarith
def inner (p : XY) : Set Plane := {q | |q.1-(p.1:ℝ)|≤delta ∧ |q.2-(p.2:ℝ)|≤delta}
theorem inner_sub (p : XY) : inner p ⊆ square p := by
  rintro q ⟨x,y⟩
  exact ⟨lt_of_le_of_lt x (by norm_num [delta]),lt_of_le_of_lt y (by norm_num [delta])⟩
theorem ray_inner (p : XY) (d : Dir) (s : ℝ) : ray p d s∈inner p ↔ -delta≤s ∧ s≤delta := by
  cases d <;> simp [ray,inner,vx,vy,abs_le,delta] <;> constructor <;> intro g <;> constructor <;> linarith
def atZ (p : Plane) (z : ℝ) : Space := (p.1,p.2,z)
theorem edgeParam {e : Edge} (hz : e.a.z=e.b.z)
    (ha : (e.a.x=e.b.x ∧ e.a.y≠e.b.y) ∨ (e.a.y=e.b.y ∧ e.a.x≠e.b.x)) (q : Space) :
    q∈rectangle e ↔ ∃s∈Icc (0:ℝ) (lengthXY e:ℝ),q=atZ (ray (xy e.a) (direction e) s) e.a.z := by
  obtain ⟨hL,hx,hy⟩ := lengthData ha
  have hp : (0:ℝ)<lengthXY e := by exact_mod_cast (show 0<lengthXY e by omega)
  have aa : axisAligned e := ha.elim (fun h=>Or.inr (Or.inl ⟨h.1,hz⟩)) (fun h=>Or.inr (Or.inr ⟨h.1,hz⟩))
  rw [←axisBox aa,line,segment_eq_image]
  constructor
  · rintro ⟨t,⟨h₀,h₁⟩,rfl⟩
    refine ⟨t*lengthXY e,⟨mul_nonneg h₀ hp.le,by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) hp.le]⟩,?_⟩
    apply Prod.ext
    · dsimp [point,atZ,ray,xy]; rw [hx]; ring
    · apply Prod.ext
      · dsimp [point,atZ,ray,xy]; rw [hy]; ring
      · dsimp [point,atZ]; rw [hz]; ring
  · rintro ⟨s,⟨h₀,h₁⟩,rfl⟩
    refine ⟨s/lengthXY e,⟨div_nonneg h₀ hp.le,(div_le_one hp).mpr h₁⟩,?_⟩
    apply Prod.ext
    · dsimp [point,atZ,ray,xy]; rw [hx]; field_simp; ring
    · apply Prod.ext
      · dsimp [point,atZ,ray,xy]; rw [hy]; field_simp; ring
      · dsimp [point,atZ]; rw [hz]; ring
theorem rayEnd {e : Edge} (ha : (e.a.x=e.b.x ∧ e.a.y≠e.b.y) ∨ (e.a.y=e.b.y ∧ e.a.x≠e.b.x)) (s : ℝ) :
    ray (xy e.a) (direction e) s = ray (xy e.b) (direction e) (s-lengthXY e) := by
  obtain ⟨_,x,y⟩:=lengthData ha
  apply Prod.ext <;> dsimp [xy,ray] <;> first | rw [x]; ring | rw [y]; ring
theorem startPort {e : Edge} (hz : e.a.z=e.b.z)
    (ha : (e.a.x=e.b.x ∧ e.a.y≠e.b.y) ∨ (e.a.y=e.b.y ∧ e.a.x≠e.b.x)) (q : Space) :
    q∈rectangle e ∧ proj q∈inner (xy e.a) ↔
    ∃s∈Icc (0:ℝ) delta,q=atZ (ray (xy e.a) (direction e) s) e.a.z := by
  have L : (1:ℝ)≤lengthXY e := by exact_mod_cast (lengthData ha).1
  rw [edgeParam hz ha]
  constructor
  · rintro ⟨⟨s,hs,rfl⟩,H⟩
    exact ⟨s,⟨hs.1,((ray_inner _ _ s).mp H).2⟩,rfl⟩
  · rintro ⟨s,hs,rfl⟩; obtain ⟨a,b⟩:=hs
    exact ⟨⟨s,⟨a,by unfold delta at b; linarith⟩,rfl⟩,(ray_inner _ _ s).mpr ⟨by unfold delta; linarith,b⟩⟩
theorem endPort {e : Edge} (hz : e.a.z=e.b.z)
    (ha : (e.a.x=e.b.x ∧ e.a.y≠e.b.y) ∨ (e.a.y=e.b.y ∧ e.a.x≠e.b.x)) (q : Space) :
    q∈rectangle e ∧ proj q∈inner (xy e.b) ↔
    ∃s∈Icc (-delta) (0:ℝ),q=atZ (ray (xy e.b) (direction e) s) e.b.z := by
  have L : (1:ℝ)≤lengthXY e := by exact_mod_cast (lengthData ha).1
  rw [edgeParam hz ha]
  constructor
  · rintro ⟨⟨s,hs,rfl⟩,H⟩
    change ray _ _ s∈_ at H
    rw [rayEnd ha s] at H
    exact ⟨s-lengthXY e,⟨((ray_inner _ _ _).mp H).1,sub_nonpos.mpr hs.2⟩,by rw [rayEnd ha s,hz]⟩
  · rintro ⟨s,⟨hs,hs'⟩,rfl⟩
    refine ⟨⟨s+lengthXY e,⟨by unfold delta at hs; linarith,by linarith⟩,?_⟩,(ray_inner _ _ s).mpr ⟨hs,by unfold delta; linarith⟩⟩
    rw [rayEnd ha,hz]; simp
end
end PetalProjection
