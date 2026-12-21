import FlatTwo

namespace HardPetal.Flat
open AmbientTriangle Set Filter Topology
noncomputable section

variable {G : Type} [Group G] {A B : Set V}

open scoped unitInterval
variable {K : Set V} {s c : ℝ}

def aligned (p q : V) := p.1=q.1 ∧ p.2.2=q.2.2
def sky (K : Set V) (s : ℝ) := {p | ∀ q∈K, aligned p q → s*q.2.1<s*p.2.1}
abbrev up (K : Set V) := sky K 1
abbrev down (K : Set V) := sky K (-1)

theorem inside (K : Set V) (s : ℝ) : sky K s ⊆ Kᶜ :=
  fun p h m => (h p m ⟨rfl,rfl⟩).false

theorem sky_open (k : IsCompact K) (s : ℝ) : IsOpen (sky K s) := by
  rw [isOpen_iff_forall_mem_open]
  intro x h
  let W : Set (V × V) := {v | aligned v.1 v.2 → s*v.2.2.1<s*v.1.2.1}
  have g : IsOpen W := by
    have z : W={v : V × V | aligned v.1 v.2}ᶜ ∪
        {v | s*v.2.2.1<s*v.1.2.1} := by ext;simp [W,imp_iff_not_or]
    rw [z]
    apply IsOpen.union _ (isOpen_lt (by fun_prop) (by fun_prop))
    exact (IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop))
      (isClosed_eq (by fun_prop) (by fun_prop))).isOpen_compl
  obtain ⟨u,v,o,_,a,b,d⟩ := generalized_tube_lemma (isCompact_singleton (x:=x)) k g
    (by rintro ⟨p,q⟩ ⟨e,m⟩;obtain rfl : p=x := e;exact h q m)
  exact ⟨u,fun p l q m => d (mk_mem_prod l (b m)),o,a (mem_singleton _)⟩

def flight (c : ℝ) (v : I × V) : V :=
  (min (2*v.1.val) 1*v.2.1,
    Vertical.blend (max (2*v.1.val-1) 0) c v.2.2.1,
    min (2*v.1.val) 1*v.2.2.2)

theorem start (c : ℝ) (p : V) : flight c (0,p)=(0,c,0) := by
  norm_num [flight,Vertical.blend]
theorem finish (c : ℝ) (p : V) : flight c (1,p)=p := by
  norm_num [flight,Vertical.blend]
theorem flight_con (c : ℝ) : Continuous (flight c) := by unfold flight Vertical.blend;fun_prop

theorem high (k : IsCompact K) (g : s≠0) : ∃ c : ℝ, ∀ q∈K, s*q.2.1<s*c := by
  obtain ⟨a,b⟩ := k.bddAbove_image (f:=fun p => s*p.2.1) (by fun_prop)
  refine ⟨(a+1)/s,fun q t => ?_⟩
  rw [mul_div_cancel₀ _ g]
  exact (show s*q.2.1≤a from b (mem_image_of_mem _ t)).trans_lt (by linarith)

theorem air (h : ∀ q∈K, s*q.2.1<s*c) (t : I) (p : V) (e : p∈sky K s) :
    flight c (t,p)∈sky K s := by
  intro q m g
  by_cases l : 2*(t:ℝ)≤1
  · simpa only [flight,max_eq_right (by linarith : 2*(t:ℝ)-1≤0),Vertical.blend,
      sub_zero,one_mul,zero_mul,add_zero] using h q m
  have u : 1≤2*(t:ℝ) := le_of_not_ge l
  have g' : aligned p q := by simpa [flight,aligned,min_eq_right u] using g
  have b := Board.order_blend (show 0≤2*(t:ℝ)-1 by linarith)
    (show 2*(t:ℝ)-1≤1 by linarith [t.2.2]) (h q m) (e q m g')
  rw [Warp.stay] at b
  change s*q.2.1<s*Vertical.blend _ c p.2.1
  rw [max_eq_left (by linarith : 0≤2*(t:ℝ)-1)]
  unfold Vertical.blend at *
  linarith

theorem sky_connected (k : IsCompact K) (g : s≠0) : IsPreconnected (sky K s) := by
  obtain ⟨c,h⟩ := high k g
  apply isPreconnected_of_forall (0,c,0)
  intro p e
  refine ⟨range (fun t => flight c (t,p)),?_,⟨0,start ..⟩,⟨1,finish ..⟩,
    isPreconnected_range ((flight_con c).comp (continuous_id.prodMk continuous_const))⟩
  rintro _ ⟨t,rfl⟩
  exact air h _ _ e

theorem panels (C : Atlas Kᶜ G) (k : IsCompact K) (g : s≠0) :
    ∃ u, Panel C (sky K s) u := by
  obtain ⟨c,h⟩ := high k g
  obtain ⟨u,m⟩ := transport (flight_con c)
    (fun t p b => inside K s (air h t p b)) (C:=C) (f:=fun _ => 1)
    (by simpa only [start] using constant (p:=(0,c,0)) (S:=sky K s) C)
  rw [show (fun p => flight c (1,p))=id by funext p;exact finish ..] at m
  exact ⟨u,inside K s,sky_open k _,sky_connected k g,m⟩

end
end HardPetal.Flat
