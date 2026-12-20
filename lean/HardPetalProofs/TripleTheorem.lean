import TriplePaths

/-! Only the first block undone has to use the triple. The remaining
blocks start at least eight below the original size. -/
namespace HardPetal.Shield
open HardPetal.Chords HardPetal.Block HardPetal.Omega
variable {p q w t x y u v : Word} {z B C N : Nat}

def faster (w q : Word) : Prop :=
  q.length+8≤w.length ∧ Once (w.length+2) w q

theorem faster.prepend (g : faster w q) (r : u=w ∨ faster u w) : faster u q := by
  rcases r with rfl|⟨l,h⟩
  · exact g
  obtain ⟨big,c⟩ := g
  exact ⟨by omega,h.append (c.expand.mono (by omega))⟩

theorem short_expand {ops : List Op} (h : checked p ops)
    (hq : IsPetalWord q) (c : covers q (z::v)) (b : below q (z::v)) :
    ∃ w : Word, IsPetalWord w ∧ w.length=q.length+p.length-1 ∧
      covers w (v.map (shift z p.length)) ∧ below w (v.map (shift z p.length)) ∧
      faster w q := by
  have ch : certified p ops := (Bool.and_eq_true _ _).mp h |>.1
  have hp : valid p := (Bool.and_eq_true _ _).mp ch |>.1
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
  · exact ⟨by omega,(short_relative h h0).append (cut (cyclicEq_symm cut0) (by change _ ≤ w.length+2; rw [← cyclicEq_length cut0,len];omega))⟩

theorem repeat_short {q v : Word} (hq : IsPetalWord q) (c : covers q v) (b : below q v) :
    ∃ w : Word, IsPetalWord w ∧ w.length=q.length+8*v.length ∧
      covers w [] ∧ (w=q ∨ faster w q) := by
  match v with
  | [] => exact ⟨q,hq,by simp,c,.inl rfl⟩
  | z::v =>
    obtain ⟨w,hw,lw,cw,bw,s⟩ := short_expand nine_short hq c b
    obtain ⟨u,hu,lu,cu,t⟩ := repeat_short hw cw bw
    change w.length=q.length+9-1 at lw
    rw [List.length_map] at lu
    exact ⟨u,hu,by rw [List.length_cons];omega,cu,.inr (s.prepend t)⟩
termination_by v.length

theorem fast_cover (hq : IsPetalWord q) (c : covers q v) (b : below q v)
    (pos : 0<v.length) (hn : q.length+8*v.length≤N) (o : N%2=1) :
    ∃ w : Word, IsPetalWord w ∧ w.length=N ∧ covers w [] ∧ faster w q := by
  cases v with
  | nil => contradiction
  | cons z v =>
    rw [List.length_cons] at hn
    let k := N-(q.length+8*(v.length+1))
    have kdef : k=N-(q.length+8*(v.length+1)) := rfl
    have ev : k%2=0 := by have := hq.1;omega
    obtain ⟨p,ops,cp,lp⟩ := choose_short (Nat.mod_lt k (by decide : 0<8)) (by omega)
    obtain ⟨w,hw,lw,cw,bw,s⟩ := short_expand cp hq c b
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
    obtain ⟨u,hu,lu,cu,t⟩ := repeat_short hw cv bv
    simp only [v',List.length_append,List.length_map,List.length_replicate] at lu
    have e : u.length=N := by omega
    exact ⟨u,hu,e,cu,s.prepend t⟩

/-- The same word works for both move systems. The lower bounds apply
to every shorter target. The paths to the given list use only the
three original moves, and in the second case also one triple. -/
def bothCaps (p : Word) (N : Nat) : Prop :=
  ∃ w : Word, IsPetalWord w ∧ w.length=N ∧ p.length<N ∧ 1 ∉ tests w ∧ Rigid w ∧
    (∀ B u, u.length<N → ReachableBounded B w u → N+4≤B) ∧
    Plain (N+4) w p ∧
    (∀ B u, u.length<N → Enlarged B w u → N+2≤B) ∧
    Once (N+2) w p ∧ Enlarged (N+2) w p ∧
    (∀ B k u, u.length<N → ReachableWithInsertions B k w u → 2≤k)

theorem composite_cover (hp : IsPetalWord p) (b : below p v) (c : covers p v)
    (pos : 0<v.length) (hn : p.length+8*v.length≤N) (o : N%2=1) : bothCaps p N := by
  obtain ⟨w,hw,lw,clear,big,once⟩ := fast_cover hp c b pos hn o
  have ht := cleared clear
  have h : 5≤w.length := by omega
  have lb : ∀ B u, u.length<N → ReachableBounded B w u → N+4≤B := by
    intro B u small g
    exact lw ▸ first_peak hw h ht (by omega : u.length<w.length) g
  rw [lw] at once
  refine ⟨w,hw,lw,by omega,ht,rigid hw ht,lb,once.expand,?_,once,once.enlarged,?_⟩
  · intro B u small g
    have := lb _ u small g.expand
    omega
  · intro B k u small g
    have := lb _ u small g.bounded_by_count
    omega

theorem composite15 (hp : IsPetalWord p) (hn : 5*p.length+4≤N) (o : N%2=1) :
    bothCaps p N := by
  have odd := hp.1
  have l := alt_size p
  exact composite_cover hp (fun _ m => hp.mem_lt (alt_mem m))
    (alt_cover p) (by omega) (by omega) o

end HardPetal.Shield
#print axioms HardPetal.Shield.composite_cover
#print axioms HardPetal.Shield.composite15
