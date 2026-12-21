import PetalInjective

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

variable {n i j k : ℕ} {t r : ℝ} {y : Labels}

def det (a b : Plane) := a.1*b.2-b.1*a.2

theorem orientation (h : 1≤n) (l : i<2*n+1) :
    0 < det (tip n i 0) (tip n i 1) := by
  unfold det tip;dsimp only
  rcases (show i≤2*n by omega).eq_or_lt with rfl|b
  · rw [center_z,center_z,Fan.outerX,Fan.outerX,(axis_top n).1,(axis_top n).2]
    unfold blend
    have a : (0:ℝ)<n := by exact_mod_cast h
    linarith
  rw [(sides b 0).1,(sides b 0).2,(sides b 1).1,(sides b 1).2]
  have v : axis n i≠n := fun v => b.ne ((axis_row n).uniq l
    (show 2*n<2*n+1 by omega) (v.trans (middle n).symm))
  linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr v)]

theorem ray_zero (n i : ℕ) (t : ℝ) : ray n i 0 t=0 := by ext <;> simp [ray]

theorem ray_ne (h : 1≤n) (l : i<2*n+1) (k : 0<r) (t : ℝ) : ray n i r t≠0 := by
  intro g
  rcases parity l with rfl|⟨i,a,rfl|rfl⟩
  · rw [top_ray] at g
    exact (by positivity : 0<r*(n/2)).ne' (congrArg Prod.fst g)
  · exact (left_neg a k t).ne (congrArg Prod.snd g)
  exact (right_pos a k t).ne' (congrArg Prod.snd g)

theorem triangles (n i : ℕ) : sector n i =
    {p | ∃ a b : ℝ, 0≤a ∧ 0≤b ∧ a+b≤1 ∧
      p=a • tip n i 0 + b • tip n i 1} := by
  have u (r t : ℝ) :
      ray n i r t=(r*(1-t)) • tip n i 0 + (r*t) • tip n i 1 := by
    ext <;> simp [ray,tip,Fan.outerX,Fan.outerZ,blend] <;> ring
  ext p
  constructor
  · rintro ⟨r,⟨a,b⟩,t,⟨l,k⟩,rfl⟩
    exact ⟨_,_,mul_nonneg a (sub_nonneg.mpr k),mul_nonneg a l,by linarith,u r t⟩
  rintro ⟨a,b,l,k,c,rfl⟩
  rcases (add_nonneg l k).eq_or_lt with e|g
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,0,⟨le_rfl,zero_le_one⟩,?_⟩
    rw [show a=0 by linarith,show b=0 by linarith,ray_zero];simp
  refine ⟨a+b,⟨g.le,c⟩,b/(a+b),⟨div_nonneg k g.le,(div_le_one g).mpr (by linarith)⟩,?_⟩
  rw [u,show (a+b)*(1-b/(a+b))=a by field_simp;ring,mul_div_cancel₀ _ g.ne']

theorem no_nesting (h : 1≤n) (l : i<2*n+1) (g : j<2*n+1) (m : i≠j) :
    sector n i ∩ sector n j={(0:Plane)} := by
  have center (x : ℕ) : (0:Plane)∈sector n x :=
    ⟨0,⟨le_rfl,zero_le_one⟩,0,⟨le_rfl,zero_le_one⟩,(ray_zero ..).symm⟩
  ext w
  constructor
  · rintro ⟨⟨r,⟨k,_⟩,t,⟨a,b⟩,e⟩,⟨u,⟨w',_⟩,v,⟨c,d⟩,f⟩⟩
    rcases k.eq_or_lt with rfl|k
    · exact e.trans (ray_zero ..)
    rcases w'.eq_or_lt with rfl|w'
    · exact f.trans (ray_zero ..)
    exact (m (radial h l g k w' a b c d (e.symm.trans f)).1).elim
  rintro rfl
  exact ⟨center _,center _⟩

end
end HardPetal.Petal
