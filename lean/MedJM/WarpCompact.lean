import WarpTime

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

namespace Cutoff

variable {A B U : Set V}

theorem bound (h : IsCompact A) : ∃ r : ℝ, 0<r ∧ ∀ x∈A, size x<r := by
  have k : Continuous size := by unfold size; fun_prop
  obtain ⟨m,a⟩ := h.bddAbove_image k.continuousOn
  refine ⟨max 0 m+1,by positivity,?_⟩
  intro x t
  have e : size x≤m := a (mem_image_of_mem _ t)
  linarith [le_max_right (0:ℝ) m]

/-- Retain the entire motion on a prescribed compact set and its
fixed points everywhere, while turning it off outside a larger box. -/
theorem localized (h : RelMove U A B) (a : IsCompact A) :
    ∃ r : ℝ, 0<r ∧ ∃ g : RelMove (far r ∪ U) A B,
      ∀ t : ℝ, 0≤t → t≤1 → ∀ x∈A, g.H (t,x)=h.H (t,x) := by
  obtain ⟨R,p,q⟩ := bound a
  obtain ⟨L,l⟩ := solve (expand (control_pl h.backward))
  let M := max 0 L+1
  have k : 0<M := by unfold M;positivity
  obtain ⟨u,c⟩ := l M (by unfold M;linarith [le_max_right (0:ℝ) L]) R
  have f := adjust_pl h.forward (reduced_pl M R)
  have b := adjust_pl h.backward (when_pl c.1)
  let H : W ≃ₜ W :=
    ⟨⟨_,_,undo h.level k c,redo h.level k c⟩,continuous_map f,continuous_map b⟩
  have stays (t : ℝ) (x : V) (e : localTime M R t x=0) : H (t,x)=(t,x) := by
    change (t,(h.H (localTime M R t x,x)).2)=(t,x)
    rw [e,h.start]
  have fixed : ∀ t : ℝ, ∀ x∈far (M+R) ∪ U, H (t,x)=(t,x) := by
    rintro t x (e|e)
    · exact stays _ _ (home k _ _ e)
    · change (t,(h.H (localTime M R t x,x)).2)=(t,x)
      rw [h.fixed _ x e]
  have same (t : ℝ) (v : 0≤t) (w : t≤1) (x : V) (e : x∈A) : H (t,x)=h.H (t,x) := by
    have g : t≤M⁻¹*(M+R + -size x) := w.trans ((scale_le k).mp (by linarith [q x e]))
    have z : localTime M R t x=t := by rw [localTime,min_eq_left g,max_eq_right v]
    change (t,(h.H (localTime M R t x,x)).2)=_
    rw [z,splitTime h.H h.level]
  have endp : (fun x => (H (1,x)).2) '' A=B := by
    refine Eq.trans ?_ h.finish
    exact Set.image_congr fun x e => congrArg Prod.snd (same 1 zero_le_one le_rfl x e)
  exact ⟨M+R,by positivity,⟨H,fun _ => rfl,f,b,fun x => stays _ _ (begin_time _ _ _),
    fixed,endp⟩,same⟩

theorem compact (h : RelMove U A B) (a : IsCompact A) : Iso A B := by
  obtain ⟨r,p,g,_⟩ := localized h a
  exact ⟨r,p,⟨narrow g subset_union_left⟩⟩

end Cutoff

end
end HardPetal.Warp
