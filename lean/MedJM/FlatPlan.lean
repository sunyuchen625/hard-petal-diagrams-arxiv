import FlatAxis

namespace HardPetal.Flat
open AmbientTriangle Set Filter Topology
noncomputable section

variable {G : Type} [Group G] {A B : Set V}

open Petal
variable {K : Set V} {n : ℕ} {p q : V}

theorem align (n : ℕ) : aligned p q ↔ proj n p=proj n q := by
  simp [aligned,proj,and_comm]

theorem top : p∈up K ↔ ∀ q∈K, aligned p q → q.2.1<p.2.1 := by simp [up,sky]
theorem low : p∈down K ↔ ∀ q∈K, aligned p q → p.2.1<q.2.1 := by simp [down,sky]

theorem overlap (n : ℕ) : p∈up K ∩ down K ↔ proj n p∉proj n '' K := by
  rw [mem_inter_iff,top,low]
  constructor
  · rintro ⟨a,b⟩ ⟨q,c,d⟩
    have k := (align n).mpr d.symm
    exact (a _ c k).not_ge (b _ c k).le
  intro g
  have h : ∀ q∈K, ¬aligned p q :=
    fun q h a => g ⟨q,h,((align n).mp a).symm⟩
  exact ⟨fun q e k => (h q e k).elim,fun q e k => (h q e k).elim⟩

def Simple (K : Set V) (n : ℕ) := ∀ p∈K, ∀ q∈K, proj n p=proj n q → proj n p≠0 → p=q

theorem outside (h : Simple K n) : Kᶜ ∩ away n 0 ⊆ up K ∪ down K := by
  rintro ⟨x,y,z⟩ ⟨g,v⟩
  have b : proj n (x,y,z)≠0 := by
    change (z,x-(n:ℝ))≠(0,0)
    intro d
    obtain ⟨e,k⟩ := Prod.mk.inj d
    exact v.elim (fun r => r (sub_eq_zero.mp k)) (fun r => r e)
  rw [mem_union,top,low]
  by_contra! a
  obtain ⟨⟨p,t,d,u⟩,⟨q,e,f,w⟩⟩ := a
  have l := (align n).mp d
  obtain rfl := h p t q e (l.symm.trans ((align n).mp f)) (l ▸ b)
  have r := le_antisymm u w
  exact g (by rwa [show (x,y,z)=p from Prod.ext d.1 (Prod.ext r d.2)])

theorem Simple.thick (e : Simple K n) (k : IsCompact K) : Thick Kᶜ (up K ∪ down K) :=
  thick_axis k.isClosed.isOpen_compl ((sky_open k _).union (sky_open k _)) _ _ (outside e)

theorem regular {w : Word} (v : IsPetalWord w) :
    Simple (curve w) (w.length/2) := by
  rcases (realization v).2.2.2.2 with ⟨l,k⟩|d
  · rw [k]
    have flat : ∀ p∈Board.plate 0 1 0, p.2.1=0 := by
      rintro _ (((a|a)|a)|a) <;> obtain ⟨_,_,_,rfl⟩ := Warp.interp.mp a <;> simp
    intro p a q b t _
    have g := (align _).mpr t
    exact Prod.ext g.1 (Prod.ext ((flat _ a).trans (flat _ b).symm) g.2)
  exact d.single

end
end HardPetal.Flat
