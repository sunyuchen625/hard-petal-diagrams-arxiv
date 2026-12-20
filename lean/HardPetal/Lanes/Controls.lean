import HardPetal.Lanes.Grow

/-! Positive controls and deliberate corruptions of the same proof inputs. -/
namespace HardPetal.Lanes.Controls
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def t : Table := laneTable% "0_9_table.bin"
private def y : Table := laneTable% "1_11_table.bin"
private def x : Table := laneTable% "4_9_table.bin"
private def r : List Hint := laneHints% "0_9_out0.bin"
private def e : List Hint := laneHints% "1_11_out2.bin"
private def h : List Hint := laneHints% "4_9_out3.bin"
private def p : List Hint := laneHints% "0_9_in0.bin"

theorem ordered : t.sorted=true ∧ t.sane=true := by decide +kernel

theorem duplicate_rows : ({t with data := t.data.map (fun _ => [])} : Table).sorted=false := by
  decide +kernel

theorem nonzero_head : ({t with data := [span t.size] :: t.data.tail} : Table).sane=false := by
  decide +kernel

theorem rotation : allUsed t r=true ∧ r.all (sent t t .rotate)=true := by decide +kernel
theorem no_rotation : allUsed t []=false := by decide +kernel
theorem wrong_image : r.all (fun a => sent t t .rotate {a with tr:=[]})=false := by decide +kernel
theorem out_of_range : r.all (sent t {t with size:=0} .rotate)=false := by decide +kernel

theorem strict_rank : p.all (back t t .rotate)=true := by decide +kernel
theorem cyclic_rank : p.all (back {t with rank:=[]} {t with rank:=[]} .rotate)=false := by
  decide +kernel

theorem deletion : deleteCover y e=true := by decide +kernel
theorem omitted_delete : deleteCover y e.tail=false := by decide +kernel
theorem exchange : exchangeCover x h=true := by decide +kernel
theorem omitted_exchange : exchangeCover x h.tail=false := by decide +kernel
theorem wrong_cut : exchangeCover x (h.map fun a => {a with c:=[]})=false := by decide +kernel

private def l : Route := laneRoute% "1_11_insert.bin"
theorem insertion : insertionTest t y l=true := by decide +kernel
theorem wrong_block : insertionTest t y []=false := by decide +kernel
theorem missing_parent : accounting t true [] [] [] [] []=false := by decide +kernel

end HardPetal.Lanes.Controls
