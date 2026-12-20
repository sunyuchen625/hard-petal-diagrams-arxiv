import ShieldCertificates

/-! Cover the old bad edges. Repeated heights are harmless. At the
repeated height, shift selects the largest label of the new block. -/
namespace HardPetal.Shield
open HardPetal.Chords HardPetal.Block HardPetal.Omega
variable {a b z B N : Nat} {p q t v u : Word}

def below (p v : Word) : Prop := ∀ x∈v, x<p.length

theorem expand {ops : List Op} (h : certified p ops)
    (hq : IsPetalWord q) (c : covers q (z::v)) (b : below q (z::v)) :
    ∃ w : Word, IsPetalWord w ∧ w.length=q.length+p.length-1 ∧
      covers w (v.map (shift z p.length)) ∧ below w (v.map (shift z p.length)) ∧
      Plain (w.length+4) w q := by
  have hp : valid p := (Bool.and_eq_true _ _).mp h |>.1
  have hz := b z (by simp)
  obtain ⟨l,r,rfl,_,_⟩ := circle hq hz
  have cut0 : CyclicEq (l++z::r) (z::(r++l)) := swapCut l (z::r)
  have h0 := cut_petal hq cut0
  let w := surround z (r++l) p
  have len : w.length=(l++z::r).length+p.length-1 := by
    simp [w];omega
  have big := size hp
  refine ⟨w,whole (word hp) h0,len,cover_step hp h0 (c.cut cut0),?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have := b x (by simp [hx])
    unfold shift
    split <;> omega
  · exact (relative h h0).trans (cut (cyclicEq_symm cut0) (by change _ ≤ w.length+4; rw [← cyclicEq_length cut0,len];omega))

theorem repeat_nine {q v : Word} (hq : IsPetalWord q) (c : covers q v) (b : below q v) :
    ∃ w : Word, IsPetalWord w ∧ w.length=q.length+8*v.length ∧
      covers w [] ∧ Plain (w.length+4) w q := by
  match v with
  | [] => exact ⟨q,hq,by simp,c,.refl _ (by omega)⟩
  | z::v =>
    obtain ⟨w,hw,lw,cw,bw,s⟩ := expand nine hq c b
    obtain ⟨u,hu,lu,cu,t⟩ := repeat_nine hw cw bw
    change w.length=q.length+9-1 at lw
    rw [List.length_map] at lu
    exact ⟨u,hu,by rw [List.length_cons];omega,cu,t.trans (s.mono (by omega))⟩
termination_by v.length

theorem from_cover (hq : IsPetalWord q) (c : covers q v) (b : below q v)
    (pos : 0<v.length) (hn : q.length+8*v.length≤N) (o : N%2=1) :
    ∃ w : Word, IsPetalWord w ∧ w.length=N ∧ covers w [] ∧ Plain (N+4) w q := by
  cases v with
  | nil => contradiction
  | cons z v =>
    rw [List.length_cons] at hn
    let k := N-(q.length+8*(v.length+1))
    have kdef : k=N-(q.length+8*(v.length+1)) := rfl
    have ev : k%2=0 := by have := hq.1;omega
    obtain ⟨p,ops,cp,lp⟩ := choose (Nat.mod_lt k (by decide : 0<8)) (by omega)
    obtain ⟨w,hw,lw,cw,bw,s⟩ := expand cp hq c b
    let v' := v.map (shift z p.length) ++ List.replicate (k/8) 0
    have cv : covers w v' := by
      intro a b t e bad
      exact (cw _ _ _ e bad).imp (fun m => List.mem_append_left _ m) (fun m => List.mem_append_left _ m)
    have bv : below w v' := by
      intro x hx
      rcases List.mem_append.mp hx with g|g
      · exact bw x g
      have eq := (List.mem_replicate.mp g).2
      have := hw.2.1
      omega
    obtain ⟨u,hu,lu,cu,t⟩ := repeat_nine hw cv bv
    simp only [v',List.length_append,List.length_map,List.length_replicate] at lu
    have e : u.length=N := by omega
    exact ⟨u,hu,e,cu,(t.trans (s.mono (by omega))).mono (by omega)⟩

def alternate : Word → Word
  | [] => []
  | [a] => [a]
  | a::_::t => a::alternate t

theorem alt_size (p : Word) : (alternate p).length=(p.length+1)/2 := by
  match p with
  | [] | [_] => simp [alternate]
  | a::b::t =>
    rw [alternate,List.length_cons,alt_size t]
    simp only [List.length_cons];omega

theorem alt_mem {p : Word} (h : a∈alternate p) : a∈p := by
  match p with
  | [] | [_] => exact h
  | x::y::t =>
    rcases List.mem_cons.mp h with e|e
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (alt_mem (p:=t) e))

theorem alt_pair (p t : Word) :
    a∈alternate (p++a::b::t) ∨ b∈alternate (p++a::b::t) := by
  match p with
  | [] => left; exact List.mem_cons_self
  | [_] =>
    right
    cases t <;> simp [alternate]
  | x::y::s =>
    simp only [List.cons_append,alternate]
    exact (alt_pair s t).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

theorem alt_cover (p : Word) : covers p (alternate p) := by
  intro a b t e _
  rcases (edge.describe (p:=p) (x:=a) (y:=b) ⟨t,e⟩) with ⟨s,r,rfl⟩ | ⟨_,s,rfl⟩
  · exact alt_pair s r
  · right;cases s <;> simp [alternate]

end HardPetal.Shield
#print axioms HardPetal.Shield.from_cover
#print axioms HardPetal.Shield.alt_cover
