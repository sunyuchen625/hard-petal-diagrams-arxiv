import HardPetal.Basic
import HardPetal.Moves

namespace HardPetal

def orbitGamma : List Word :=
  [ [0, 2, 4, 7, 3, 8, 6, 1, 5], [0, 2, 4, 8, 3, 7, 5, 1, 6], [0, 2, 5, 1, 6, 4, 8, 3, 7]
  , [0, 2, 6, 1, 5, 3, 8, 4, 7], [0, 3, 5, 7, 2, 6, 1, 8, 4], [0, 3, 8, 4, 2, 6, 1, 5, 7]
  , [0, 4, 2, 7, 3, 6, 8, 1, 5], [0, 4, 6, 8, 2, 7, 3, 1, 5], [0, 4, 8, 1, 3, 6, 2, 7, 5]
  , [0, 4, 8, 3, 1, 6, 2, 5, 7], [0, 4, 8, 3, 5, 7, 1, 6, 2], [0, 4, 8, 6, 2, 7, 1, 3, 5]
  , [0, 5, 1, 4, 6, 8, 3, 7, 2], [0, 5, 1, 8, 3, 7, 2, 4, 6], [0, 5, 3, 7, 2, 6, 8, 1, 4]
  , [0, 5, 8, 1, 3, 7, 2, 6, 4], [0, 7, 2, 6, 1, 3, 5, 8, 4], [0, 7, 3, 8, 2, 4, 6, 1, 5] ]

def g0Word : Word := [0, 2, 4, 7, 3, 8, 6, 1, 5]

def g0R (r : Nat) : Word := g0Word.map (fun x => (x + r) % 9)

def gammaUM18 : List (Word × Nat) :=
  [ (g0Word, 0), (g0Word, 1), (g0Word, 2), (g0Word, 3), (g0Word, 4)
  , (g0Word, 5), (g0Word, 6), (g0Word, 7), (g0Word, 8), (g0Word, 9)
  , (g0R 1, 0), (g0R 2, 0), (g0R 3, 0), (g0R 4, 0)
  , (g0R 5, 0), (g0R 6, 0), (g0R 7, 0), (g0R 8, 0) ]

def samePairFast (u v a b : Nat) : Bool :=
  (Nat.beq u a && Nat.beq v b) || (Nat.beq u b && Nat.beq v a)

def pairOKFast (m2 w1 : Nat) (uv : Nat × Nat) : Bool :=
  Bool.beq (Nat.ble m2 uv.1 && Nat.ble uv.1 w1) (Nat.ble m2 uv.2 && Nat.ble uv.2 w1)

def tryEdgeAt0 (u v a2 b2 a3 b3 a4 b4 a5 b5 : Nat) : Bool :=
  let m := if Nat.ble u v then u else v
  let hi := if Nat.ble u v then v else u
  if Nat.ble (m + 3) hi && Nat.ble hi 10 then
    let w := hi - 1
    (samePairFast a2 b2 (m + 1) w || samePairFast a3 b3 (m + 1) w ||
     samePairFast a4 b4 (m + 1) w || samePairFast a5 b5 (m + 1) w) &&
    pairOKFast (m + 2) (w - 1) (a2, b2) && pairOKFast (m + 2) (w - 1) (a3, b3) &&
    pairOKFast (m + 2) (w - 1) (a4, b4) && pairOKFast (m + 2) (w - 1) (a5, b5)
  else false

def hasXRot5 (a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : Nat) : Bool :=
  tryEdgeAt0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 ||
  tryEdgeAt0 a2 b2 a1 b1 a3 b3 a4 b4 a5 b5 ||
  tryEdgeAt0 a3 b3 a1 b1 a2 b2 a4 b4 a5 b5 ||
  tryEdgeAt0 a4 b4 a1 b1 a2 b2 a3 b3 a5 b5 ||
  tryEdgeAt0 a5 b5 a1 b1 a2 b2 a3 b3 a4 b4

def hasXAnyRot11Ultra : Word → Bool
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10] =>
    hasXRot5 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ||
    hasXRot5 x2 x3 x4 x5 x6 x7 x8 x9 x10 x0 ||
    hasXRot5 x3 x4 x5 x6 x7 x8 x9 x10 x0 x1 ||
    hasXRot5 x4 x5 x6 x7 x8 x9 x10 x0 x1 x2 ||
    hasXRot5 x5 x6 x7 x8 x9 x10 x0 x1 x2 x3 ||
    hasXRot5 x6 x7 x8 x9 x10 x0 x1 x2 x3 x4 ||
    hasXRot5 x7 x8 x9 x10 x0 x1 x2 x3 x4 x5 ||
    hasXRot5 x8 x9 x10 x0 x1 x2 x3 x4 x5 x6 ||
    hasXRot5 x9 x10 x0 x1 x2 x3 x4 x5 x6 x7 ||
    hasXRot5 x10 x0 x1 x2 x3 x4 x5 x6 x7 x8 ||
    hasXRot5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  | _ => true

def canon9 : Word → Word
  | [x0,x1,x2,x3,x4,x5,x6,x7,x8] =>
    if Nat.beq x0 0 then [x0,x1,x2,x3,x4,x5,x6,x7,x8]
    else if Nat.beq x1 0 then [x1,x2,x3,x4,x5,x6,x7,x8,x0]
    else if Nat.beq x2 0 then [x2,x3,x4,x5,x6,x7,x8,x0,x1]
    else if Nat.beq x3 0 then [x3,x4,x5,x6,x7,x8,x0,x1,x2]
    else if Nat.beq x4 0 then [x4,x5,x6,x7,x8,x0,x1,x2,x3]
    else if Nat.beq x5 0 then [x5,x6,x7,x8,x0,x1,x2,x3,x4]
    else if Nat.beq x6 0 then [x6,x7,x8,x0,x1,x2,x3,x4,x5]
    else if Nat.beq x7 0 then [x7,x8,x0,x1,x2,x3,x4,x5,x6]
    else [x8,x0,x1,x2,x3,x4,x5,x6,x7]
  | w => w

def memWordFast (w : Word) (l : List Word) : Bool :=
  l.any (fun u => List.beq w u)

def checkTMinusRot (a b : Nat) (rest : Word) : Bool :=
  if Nat.beq (a + 1) b || Nat.beq (b + 1) a then
    let m := if Nat.ble a b then a else b
    let v := rest.map (fun x => if Nat.ble m x then x - 2 else x)
    memWordFast (canon9 v) orbitGamma
  else true

def checkAllTMinus11 : Word → Bool
  | [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] =>
    checkTMinusRot x0 x1 [x2,x3,x4,x5,x6,x7,x8,x9,x10] &&
    checkTMinusRot x1 x2 [x3,x4,x5,x6,x7,x8,x9,x10,x0] &&
    checkTMinusRot x2 x3 [x4,x5,x6,x7,x8,x9,x10,x0,x1] &&
    checkTMinusRot x3 x4 [x5,x6,x7,x8,x9,x10,x0,x1,x2] &&
    checkTMinusRot x4 x5 [x6,x7,x8,x9,x10,x0,x1,x2,x3] &&
    checkTMinusRot x5 x6 [x7,x8,x9,x10,x0,x1,x2,x3,x4] &&
    checkTMinusRot x6 x7 [x8,x9,x10,x0,x1,x2,x3,x4,x5] &&
    checkTMinusRot x7 x8 [x9,x10,x0,x1,x2,x3,x4,x5,x6] &&
    checkTMinusRot x8 x9 [x10,x0,x1,x2,x3,x4,x5,x6,x7] &&
    checkTMinusRot x9 x10 [x0,x1,x2,x3,x4,x5,x6,x7,x8] &&
    checkTMinusRot x10 x0 [x1,x2,x3,x4,x5,x6,x7,x8,x9]
  | _ => false

def tPlusFast (u : Word) (j m : Nat) (rev : Bool) : Word :=
  let gp := u.map (fun x => if Nat.ble m x then x + 2 else x)
  let pair := if rev then [m + 1, m] else [m, m + 1]
  gp.take j ++ pair ++ gp.drop j

def checkAll18X : Bool :=
  gammaUM18.all (fun (u, m) =>
    [0,1,2,3,4,5,6,7,8].all (fun j =>
      [false, true].all (fun rev =>
        let y := tPlusFast u j m rev
        [0,1,2,3,4,5,6,7,8,9,10].all (fun r =>
          !hasXAnyRot11Ultra (y.map (fun x => (x + r) % 11))))))

def checkAll18TMinus : Bool :=
  gammaUM18.all (fun (u, m) =>
    [0,1,2,3,4,5,6,7,8].all (fun j =>
      [false, true].all (fun rev =>
        let y := tPlusFast u j m rev
        [0,1,2,3,4,5,6,7,8,9,10].all (fun r =>
          checkAllTMinus11 (y.map (fun x => (x + r) % 11))))))

theorem orbitGamma_len : orbitGamma.all (fun u => u.length == 9) = true := by decide
theorem orbitGamma_lt9 : orbitGamma.all (fun u => u.all (fun x => x < 9)) = true := by decide
theorem orbitGamma_rotH : orbitGamma.all (fun u => orbitGamma.any (fun v => cyclicEqB (rotHeight u) v)) = true := by decide
theorem orbitGamma_sym : orbitGamma.all (fun u => orbitGamma.any (fun v => cyclicEqB (symWord u) v)) = true := by decide
theorem orbitGamma_noTm : orbitGamma.all (fun u => (List.range 9).all (fun k => !hasTMinusHeadB (rotPos k u))) = true := by decide
theorem orbitGamma_noX : orbitGamma.all (fun u => (List.range 9).all (fun k => !hasXMoveAtZeroB (rotPos k u))) = true := by decide
theorem orbitGamma_in_g0R :
    orbitGamma.all (fun u => (List.range 9).any (fun r => cyclicEqB u (g0R r) || cyclicEqB u (symWord (g0R r)))) = true := by decide
theorem gammaUM18_props :
    gammaUM18.all (fun um => um.1.length == 9 && um.2 ≤ 9 && um.1.all (fun x => x < 9)) = true := by decide
theorem gammaUM18_nodup :
    gammaUM18.all (fun um =>
      [0,1,2,3,4,5,6,7,8].all (fun j =>
        [false, true].all (fun rev =>
          (tPlusFast um.1 j um.2 rev).Nodup))) = true := by decide

set_option maxHeartbeats 800000 in
theorem gamma_all_18_X_ok : checkAll18X = true := by decide

set_option maxHeartbeats 800000 in
theorem gamma_all_18_TMinus_ok : checkAll18TMinus = true := by decide

end HardPetal
