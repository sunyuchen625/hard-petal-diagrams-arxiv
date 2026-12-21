import BoardCutThree

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

variable {k : ℕ} {x y X Y : Labels}

structure Added (k : ℕ) (x y X Y : Labels) : Prop where
  oldX : Row (k+1) x
  oldY : Row (k+1) y
  newX : Row (k+3) X
  newY : Row (k+3) Y
  sameX : ∀ i≤k, X i=x i
  sameY : ∀ i≤k, Y i=y i
  pos : x k<X (k+2)
  gapX : ∀ i<k, ¬span (x k) (X (k+2)) (x i)
  gapY : ∀ i≤k, ¬span (Y (k+1)) (Y (k+2)) (y i)
  outside : ∀ i≤k, X (k+1)<x i

theorem Added.replace (t : Added k x y X Y) (h : 0<k) :
    Iso (board (k+3) X Y) (board (k+1) x y) := by
  have e : Y (k+1)≠Y (k+2) := fun g => by
    have := t.newY.uniq (by omega) (by omega) g
    omega
  have sep : y k≠y 0 := fun g => (ne_of_gt h) (t.oldY.uniq (by omega) (by omega) g)
  have f : ∀ i j, (X (k+1),i,j)∉chain k x y := by
    intro i j m
    rcases over m with ⟨i,l,r⟩|⟨_,i,l,g⟩
    · exact (t.outside i l.le).ne r
    exact (not_le.mpr (lt_min (t.outside i (by omega)) (t.outside (i+1) l.le))) g.1
  have a := clear_chain t.pos e t.gapY t.gapX
  have v : Base (chain k x y) (x k) (X (k+2)) (y k) (y 0) (Y (k+1)) (Y (k+2))
      (x (k-1)) (x 0) (X (k+1)) :=
    ⟨a,sep,t.gapX _ h,fun _ => endB t.oldY,t.outside k le_rfl,f,
      t.outside _ (by omega),t.outside _ (by omega)⟩
  rw [leave h t.oldX t.oldY,triple_cut t.newX t.newY h,chain_eq (fun i (l : i<k) =>
    t.sameX _ l.le) t.sameY,t.sameX _ le_rfl,t.sameX 0 (by omega),t.sameX (k-1) (by omega),
    t.sameY _ le_rfl,t.sameY 0 (by omega)]
  exact v.replace

theorem Added.single (t : Added 0 x y X Y) (u : X 0=1) (v : X 2=2) :
    Iso (board 3 X Y) (plate 0 1 0) := by
  have e : Y 1≠Y 2 := fun g => by
    have := t.newY.uniq (by decide : 1<0+3) (by decide : 2<0+3) g
    omega
  have s : X 1<X 0 := by rw [t.sameX 0 le_rfl];exact t.outside 0 le_rfl
  have k : ¬span (Y 1) (Y 2) (Y 0) := by rw [t.sameY 0 le_rfl];exact t.gapY 0 le_rfl
  rw [third_cut t.newX t.newY]
  refine (sole (by rw [u,v];norm_num) s e k).trans ?_
  rw [u,v];exact plate_one

end
end HardPetal.Board
