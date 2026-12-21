import PetalArc

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

variable {n i j k : ℕ} {t r : ℝ} {y : Labels}

theorem on_petal (n i : ℕ) (y : Labels) (p : V) :
    p∈petal n y i ↔ ∃ r t, border r t ∧ proj n p=ray n i r t ∧
      p.2.1=blend t (y i) (y (i+1)) := by
  simp only [petal,outArm,inArm,leaf,root,mem_union,ray_at,on_rim]
  have a (r) : ray n i r 0=(r*(fan n).u i,r*((fan n).a i-n)) := by
    simp [ray,tip,Fan.outerX,Fan.outerZ,blend]
  have b (r) : ray n i r 1=(r*(fan n).v i,r*((fan n).b i-n)) := by
    simp [ray,tip,Fan.outerX,Fan.outerZ,blend]
  constructor
  · rintro ((⟨r,l,k,e,h⟩|⟨t,l,k,e,h⟩)|⟨r,l,k,e,h⟩)
    · exact ⟨r,0,⟨l,k,le_rfl,zero_le_one,.inl rfl⟩,by rw [a];exact e,by simpa [blend] using h⟩
    · exact ⟨1,t,⟨zero_le_one,le_rfl,l,k,.inr (.inl rfl)⟩,e,h⟩
    exact ⟨r,1,⟨l,k,zero_le_one,le_rfl,.inr (.inr rfl)⟩,by rw [b];exact e,by simpa [blend] using h⟩
  rintro ⟨r,t,⟨l,k,c,d,m⟩,e,h⟩
  rcases m with rfl|rfl|rfl
  · exact .inl (.inl ⟨r,l,k,by rw [←a];exact e,by simpa [blend] using h⟩)
  · exact .inl (.inr ⟨t,c,d,e,h⟩)
  exact .inr ⟨r,l,k,by rw [←b];exact e,by simpa [blend] using h⟩

theorem image (n i : ℕ) (y : Labels) :
    proj n '' petal n y i=outline n i := by
  ext p
  constructor
  · rintro ⟨w,l,rfl⟩
    obtain ⟨r,t,b,g,_⟩ := (on_petal ..).mp l
    exact ⟨r,t,b,g⟩
  rintro ⟨r,t,b,rfl⟩
  let z := ray n i r t
  let w : V := (z.2+n,blend t (y i) (y (i+1)),z.1)
  have g : proj n w=z := by simp [w,proj]
  exact ⟨w,(on_petal ..).mpr ⟨r,t,b,g,rfl⟩,g⟩

theorem off_center (h : 1≤n) (y : Labels) {p q : V}
    (l : p∈display n y) (g : q∈display n y)
    (e : proj n p=proj n q) (k : proj n p≠0) : p=q := by
  simp only [display,slots,mem_iUnion,mem_Iio,on_petal] at l g
  obtain ⟨i,a,r,t,⟨c,d,b,f,_⟩,m,u⟩ := l
  obtain ⟨j,z,o,v,⟨w,_,y',s,_⟩,p',q'⟩ := g
  have r' : 0<r := c.lt_of_ne (fun x => k (m.trans (by rw [←x,ray_zero])))
  have o' : 0<o := w.lt_of_ne (fun x => k (e.trans (p'.trans (by rw [←x,ray_zero]))))
  obtain ⟨rfl,rfl,rfl⟩ := radial h a z r' o' b f y' s (m.symm.trans (e.trans p'))
  simp only [proj,Prod.mk.injEq,sub_left_inj] at e
  exact Prod.ext e.2 (Prod.ext (u.trans q'.symm) e.1)

end
end HardPetal.Petal
