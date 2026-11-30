/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.ChoiSandwich
import Entanglement.SymPowerMul
import Entanglement.LowDimK3Mul0
import Entanglement.LowDimK3Mul1
import Entanglement.LowDimK3Mul2

/-!
# Section 6: `k = 3`, `d = 5` Symmetric-Power Algebra (`N = 92`)

Defines the `N = 92` double-coset basis `T3 a`, verifies adjoints, partial-transpose
conjugation, stabilizer orbits `RStab(a) \ (S_3 × S_3) / LStab(b)`, and the full
multiplication table `mulTable3` using on-the-fly orbit-representative computation.
-/

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace Entanglement

namespace LowDimK3

open SymPower

private def s3FwdArr : Array (Array Nat) := #[
  #[0, 1, 2],
  #[0, 2, 1],
  #[1, 0, 2],
  #[1, 2, 0],
  #[2, 0, 1],
  #[2, 1, 0]
]

private def s3BwdArr : Array (Array Nat) := #[
  #[0, 1, 2],
  #[0, 2, 1],
  #[1, 0, 2],
  #[2, 0, 1],
  #[1, 2, 0],
  #[2, 1, 0]
]

private def s3MulArr : Array (Array Nat) := #[
  #[0, 1, 2, 3, 4, 5],
  #[1, 0, 4, 5, 2, 3],
  #[2, 3, 0, 1, 5, 4],
  #[3, 2, 5, 4, 0, 1],
  #[4, 5, 1, 0, 3, 2],
  #[5, 4, 3, 2, 1, 0]
]

private def repFwd3Arr : Array (Array Nat) := #[
  #[3, 6, 7, 0, 4, 5, 1, 2],
  #[3, 6, 7, 0, 1, 4, 5, 2],
  #[3, 6, 7, 0, 1, 4, 2, 5],
  #[3, 6, 7, 0, 1, 2, 4, 5],
  #[3, 4, 7, 0, 5, 6, 1, 2],
  #[3, 4, 7, 0, 1, 6, 5, 2],
  #[3, 4, 7, 0, 1, 6, 2, 5],
  #[3, 4, 7, 0, 1, 5, 6, 2],
  #[3, 4, 7, 0, 1, 5, 2, 6],
  #[3, 4, 7, 0, 1, 2, 6, 5],
  #[3, 4, 7, 0, 1, 2, 5, 6],
  #[3, 4, 6, 0, 5, 7, 1, 2],
  #[3, 4, 6, 0, 1, 7, 5, 2],
  #[3, 4, 6, 0, 1, 7, 2, 5],
  #[3, 4, 6, 0, 1, 5, 7, 2],
  #[3, 4, 6, 0, 1, 5, 2, 7],
  #[3, 4, 6, 0, 1, 2, 7, 5],
  #[3, 4, 6, 0, 1, 2, 5, 7],
  #[3, 4, 5, 0, 6, 7, 1, 2],
  #[3, 4, 5, 0, 1, 7, 6, 2],
  #[3, 4, 5, 0, 1, 7, 2, 6],
  #[3, 4, 5, 0, 1, 6, 7, 2],
  #[3, 4, 5, 0, 1, 6, 2, 7],
  #[3, 4, 5, 0, 1, 2, 7, 6],
  #[3, 4, 5, 0, 1, 2, 6, 7],
  #[0, 6, 7, 3, 4, 5, 1, 2],
  #[0, 6, 7, 1, 3, 4, 5, 2],
  #[0, 6, 7, 1, 3, 4, 2, 5],
  #[0, 6, 7, 1, 2, 3, 4, 5],
  #[0, 3, 7, 4, 5, 6, 1, 2],
  #[0, 3, 7, 1, 4, 6, 5, 2],
  #[0, 3, 7, 1, 4, 6, 2, 5],
  #[0, 3, 7, 1, 4, 5, 6, 2],
  #[0, 3, 7, 1, 4, 5, 2, 6],
  #[0, 3, 7, 1, 2, 6, 4, 5],
  #[0, 3, 7, 1, 2, 4, 6, 5],
  #[0, 3, 7, 1, 2, 4, 5, 6],
  #[0, 3, 6, 4, 5, 7, 1, 2],
  #[0, 3, 6, 1, 4, 7, 5, 2],
  #[0, 3, 6, 1, 4, 7, 2, 5],
  #[0, 3, 6, 1, 4, 5, 7, 2],
  #[0, 3, 6, 1, 4, 5, 2, 7],
  #[0, 3, 6, 1, 2, 7, 4, 5],
  #[0, 3, 6, 1, 2, 4, 7, 5],
  #[0, 3, 6, 1, 2, 4, 5, 7],
  #[0, 3, 4, 5, 6, 7, 1, 2],
  #[0, 3, 4, 1, 6, 7, 5, 2],
  #[0, 3, 4, 1, 6, 7, 2, 5],
  #[0, 3, 4, 1, 5, 7, 6, 2],
  #[0, 3, 4, 1, 5, 7, 2, 6],
  #[0, 3, 4, 1, 5, 6, 7, 2],
  #[0, 3, 4, 1, 5, 6, 2, 7],
  #[0, 3, 4, 1, 2, 7, 6, 5],
  #[0, 3, 4, 1, 2, 7, 5, 6],
  #[0, 3, 4, 1, 2, 6, 7, 5],
  #[0, 3, 4, 1, 2, 6, 5, 7],
  #[0, 3, 4, 1, 2, 5, 7, 6],
  #[0, 3, 4, 1, 2, 5, 6, 7],
  #[0, 1, 7, 3, 4, 6, 5, 2],
  #[0, 1, 7, 3, 4, 6, 2, 5],
  #[0, 1, 7, 3, 4, 5, 6, 2],
  #[0, 1, 7, 3, 4, 5, 2, 6],
  #[0, 1, 7, 2, 3, 6, 4, 5],
  #[0, 1, 7, 2, 3, 4, 6, 5],
  #[0, 1, 7, 2, 3, 4, 5, 6],
  #[0, 1, 6, 3, 4, 7, 5, 2],
  #[0, 1, 6, 3, 4, 7, 2, 5],
  #[0, 1, 6, 3, 4, 5, 7, 2],
  #[0, 1, 6, 3, 4, 5, 2, 7],
  #[0, 1, 6, 2, 3, 7, 4, 5],
  #[0, 1, 6, 2, 3, 4, 7, 5],
  #[0, 1, 6, 2, 3, 4, 5, 7],
  #[0, 1, 3, 4, 6, 7, 5, 2],
  #[0, 1, 3, 4, 6, 7, 2, 5],
  #[0, 1, 3, 4, 5, 7, 6, 2],
  #[0, 1, 3, 4, 5, 7, 2, 6],
  #[0, 1, 3, 4, 5, 6, 7, 2],
  #[0, 1, 3, 4, 5, 6, 2, 7],
  #[0, 1, 3, 2, 6, 7, 4, 5],
  #[0, 1, 3, 2, 4, 7, 6, 5],
  #[0, 1, 3, 2, 4, 7, 5, 6],
  #[0, 1, 3, 2, 4, 6, 7, 5],
  #[0, 1, 3, 2, 4, 6, 5, 7],
  #[0, 1, 3, 2, 4, 5, 7, 6],
  #[0, 1, 3, 2, 4, 5, 6, 7],
  #[0, 1, 2, 3, 6, 7, 4, 5],
  #[0, 1, 2, 3, 4, 7, 6, 5],
  #[0, 1, 2, 3, 4, 7, 5, 6],
  #[0, 1, 2, 3, 4, 6, 7, 5],
  #[0, 1, 2, 3, 4, 6, 5, 7],
  #[0, 1, 2, 3, 4, 5, 7, 6],
  #[0, 1, 2, 3, 4, 5, 6, 7]
]

private def repBwd3Arr : Array (Array Nat) := #[
  #[3, 6, 7, 0, 4, 5, 1, 2],
  #[3, 4, 7, 0, 5, 6, 1, 2],
  #[3, 4, 6, 0, 5, 7, 1, 2],
  #[3, 4, 5, 0, 6, 7, 1, 2],
  #[3, 6, 7, 0, 1, 4, 5, 2],
  #[3, 4, 7, 0, 1, 6, 5, 2],
  #[3, 4, 6, 0, 1, 7, 5, 2],
  #[3, 4, 7, 0, 1, 5, 6, 2],
  #[3, 4, 6, 0, 1, 5, 7, 2],
  #[3, 4, 5, 0, 1, 7, 6, 2],
  #[3, 4, 5, 0, 1, 6, 7, 2],
  #[3, 6, 7, 0, 1, 4, 2, 5],
  #[3, 4, 7, 0, 1, 6, 2, 5],
  #[3, 4, 6, 0, 1, 7, 2, 5],
  #[3, 4, 7, 0, 1, 5, 2, 6],
  #[3, 4, 6, 0, 1, 5, 2, 7],
  #[3, 4, 5, 0, 1, 7, 2, 6],
  #[3, 4, 5, 0, 1, 6, 2, 7],
  #[3, 6, 7, 0, 1, 2, 4, 5],
  #[3, 4, 7, 0, 1, 2, 6, 5],
  #[3, 4, 6, 0, 1, 2, 7, 5],
  #[3, 4, 7, 0, 1, 2, 5, 6],
  #[3, 4, 6, 0, 1, 2, 5, 7],
  #[3, 4, 5, 0, 1, 2, 7, 6],
  #[3, 4, 5, 0, 1, 2, 6, 7],
  #[0, 6, 7, 3, 4, 5, 1, 2],
  #[0, 3, 7, 4, 5, 6, 1, 2],
  #[0, 3, 6, 4, 5, 7, 1, 2],
  #[0, 3, 4, 5, 6, 7, 1, 2],
  #[0, 6, 7, 1, 3, 4, 5, 2],
  #[0, 3, 7, 1, 4, 6, 5, 2],
  #[0, 3, 6, 1, 4, 7, 5, 2],
  #[0, 3, 7, 1, 4, 5, 6, 2],
  #[0, 3, 6, 1, 4, 5, 7, 2],
  #[0, 3, 4, 1, 6, 7, 5, 2],
  #[0, 3, 4, 1, 5, 7, 6, 2],
  #[0, 3, 4, 1, 5, 6, 7, 2],
  #[0, 6, 7, 1, 3, 4, 2, 5],
  #[0, 3, 7, 1, 4, 6, 2, 5],
  #[0, 3, 6, 1, 4, 7, 2, 5],
  #[0, 3, 7, 1, 4, 5, 2, 6],
  #[0, 3, 6, 1, 4, 5, 2, 7],
  #[0, 3, 4, 1, 6, 7, 2, 5],
  #[0, 3, 4, 1, 5, 7, 2, 6],
  #[0, 3, 4, 1, 5, 6, 2, 7],
  #[0, 6, 7, 1, 2, 3, 4, 5],
  #[0, 3, 7, 1, 2, 6, 4, 5],
  #[0, 3, 6, 1, 2, 7, 4, 5],
  #[0, 3, 7, 1, 2, 4, 6, 5],
  #[0, 3, 6, 1, 2, 4, 7, 5],
  #[0, 3, 7, 1, 2, 4, 5, 6],
  #[0, 3, 6, 1, 2, 4, 5, 7],
  #[0, 3, 4, 1, 2, 7, 6, 5],
  #[0, 3, 4, 1, 2, 6, 7, 5],
  #[0, 3, 4, 1, 2, 7, 5, 6],
  #[0, 3, 4, 1, 2, 6, 5, 7],
  #[0, 3, 4, 1, 2, 5, 7, 6],
  #[0, 3, 4, 1, 2, 5, 6, 7],
  #[0, 1, 7, 3, 4, 6, 5, 2],
  #[0, 1, 6, 3, 4, 7, 5, 2],
  #[0, 1, 7, 3, 4, 5, 6, 2],
  #[0, 1, 6, 3, 4, 5, 7, 2],
  #[0, 1, 3, 4, 6, 7, 5, 2],
  #[0, 1, 3, 4, 5, 7, 6, 2],
  #[0, 1, 3, 4, 5, 6, 7, 2],
  #[0, 1, 7, 3, 4, 6, 2, 5],
  #[0, 1, 6, 3, 4, 7, 2, 5],
  #[0, 1, 7, 3, 4, 5, 2, 6],
  #[0, 1, 6, 3, 4, 5, 2, 7],
  #[0, 1, 3, 4, 6, 7, 2, 5],
  #[0, 1, 3, 4, 5, 7, 2, 6],
  #[0, 1, 3, 4, 5, 6, 2, 7],
  #[0, 1, 7, 2, 3, 6, 4, 5],
  #[0, 1, 6, 2, 3, 7, 4, 5],
  #[0, 1, 7, 2, 3, 4, 6, 5],
  #[0, 1, 6, 2, 3, 4, 7, 5],
  #[0, 1, 7, 2, 3, 4, 5, 6],
  #[0, 1, 6, 2, 3, 4, 5, 7],
  #[0, 1, 3, 2, 6, 7, 4, 5],
  #[0, 1, 3, 2, 4, 7, 6, 5],
  #[0, 1, 3, 2, 4, 6, 7, 5],
  #[0, 1, 3, 2, 4, 7, 5, 6],
  #[0, 1, 3, 2, 4, 6, 5, 7],
  #[0, 1, 3, 2, 4, 5, 7, 6],
  #[0, 1, 3, 2, 4, 5, 6, 7],
  #[0, 1, 2, 3, 6, 7, 4, 5],
  #[0, 1, 2, 3, 4, 7, 6, 5],
  #[0, 1, 2, 3, 4, 6, 7, 5],
  #[0, 1, 2, 3, 4, 7, 5, 6],
  #[0, 1, 2, 3, 4, 6, 5, 7],
  #[0, 1, 2, 3, 4, 5, 7, 6],
  #[0, 1, 2, 3, 4, 5, 6, 7]
]

private def scale3Arr : Array Nat := #[18, 18, 18, 6, 18, 9, 9, 9, 9, 3, 3, 18, 9, 9, 9, 9, 3, 3, 6, 3, 3, 3, 3, 1, 1, 6, 18, 18, 18, 18, 36, 36, 18, 18, 18, 18, 18, 18, 36, 36, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 9, 9, 9, 9, 9, 9, 9, 9, 3, 3, 18, 9, 9, 9, 9, 3, 3, 18, 9, 9, 18, 18, 9, 9, 9, 9, 18, 18, 18, 18, 18, 9, 9, 6, 3, 3, 3, 3, 1, 1]

private def adj3Arr : Array Nat := #[0, 4, 11, 18, 1, 5, 12, 7, 14, 19, 21, 2, 6, 13, 8, 15, 20, 22, 3, 9, 16, 10, 17, 23, 24, 25, 29, 37, 45, 26, 30, 38, 32, 40, 46, 48, 50, 27, 31, 39, 33, 41, 47, 49, 51, 28, 34, 42, 35, 43, 36, 44, 52, 54, 53, 55, 56, 57, 58, 65, 60, 67, 72, 74, 76, 59, 66, 61, 68, 73, 75, 77, 62, 69, 63, 70, 64, 71, 78, 79, 81, 80, 82, 83, 84, 85, 86, 88, 87, 89, 90, 91]

private def ptSwap3Arr : Array Nat := #[78, 47, 46, 18, 42, 13, 12, 52, 53, 19, 20, 34, 6, 5, 54, 55, 21, 22, 3, 9, 10, 16, 17, 23, 24, 85, 73, 72, 45, 69, 39, 38, 79, 80, 11, 48, 49, 62, 31, 30, 81, 82, 4, 50, 51, 28, 2, 1, 35, 36, 43, 44, 7, 8, 14, 15, 56, 57, 66, 65, 86, 87, 37, 74, 75, 59, 58, 88, 89, 29, 76, 77, 27, 26, 63, 64, 70, 71, 0, 32, 33, 40, 41, 83, 84, 25, 60, 61, 67, 68, 90, 91]

private def contKey3Arr : Array Nat := #[358629440, 361762880, 361775120, 364908560, 559169600, 562303040, 562315280, 563086400, 563101700, 566232080, 566235140, 609304640, 612438080, 612450320, 613417280, 613433345, 616562960, 616566785, 809844800, 813761600, 813776900, 813957440, 813973505, 817889540, 817890305, 1160790080, 1163923520, 1163935760, 1167069200, 1361330240, 1364463680, 1364475920, 1365247040, 1365262340, 1367609360, 1368392720, 1368395780, 1411465280, 1414598720, 1414610960, 1415577920, 1415593985, 1417744400, 1418723600, 1418727425, 1612005440, 1615138880, 1615151120, 1615922240, 1615937540, 1616118080, 1616134145, 1619067920, 1619070980, 1619263760, 1619267585, 1620050180, 1620050945, 2166624320, 2166636560, 2167407680, 2167422980, 2169770000, 2170553360, 2170556420, 2216759360, 2216771600, 2217738560, 2217754625, 2219905040, 2220884240, 2220888065, 2417299520, 2417311760, 2418082880, 2418098180, 2418278720, 2418294785, 2420445200, 2421228560, 2421231620, 2421424400, 2421428225, 2422210820, 2422211585, 3222605840, 3223389200, 3223392260, 3223585040, 3223588865, 3224371460, 3224372225]

private def rStab3Arr : Array (Array Nat) := #[
  #[0, 37],
  #[0, 504],
  #[0, 504],
  #[0, 252, 504, 792, 972, 1260],
  #[14],
  #[14, 518],
  #[14, 518],
  #[14, 518],
  #[14, 518],
  #[14, 266, 518, 806, 986, 1274],
  #[14, 266, 518, 806, 986, 1274],
  #[14],
  #[14, 518],
  #[14, 518],
  #[14, 518],
  #[14, 518],
  #[14, 266, 518, 806, 986, 1274],
  #[14, 266, 518, 806, 986, 1274],
  #[35],
  #[35, 539],
  #[35, 539],
  #[35, 539],
  #[35, 539],
  #[35, 287, 539, 827, 1007, 1295],
  #[35, 287, 539, 827, 1007, 1295],
  #[0, 37, 74, 111, 148, 185],
  #[0, 38],
  #[0, 38],
  #[0, 288],
  #[0, 73],
  #[0],
  #[0],
  #[0, 37],
  #[0, 37],
  #[0, 288],
  #[0, 288],
  #[0, 288],
  #[0, 73],
  #[0],
  #[0],
  #[0, 37],
  #[0, 37],
  #[0, 288],
  #[0, 288],
  #[0, 288],
  #[8],
  #[8],
  #[8],
  #[8],
  #[8],
  #[8],
  #[8],
  #[8, 296],
  #[8, 296],
  #[8, 296],
  #[8, 296],
  #[8, 296],
  #[8, 296],
  #[0, 74, 444, 518],
  #[0, 74, 444, 518],
  #[0, 37, 74, 111, 148, 185, 444, 481, 518, 555, 592, 629],
  #[0, 37, 74, 111, 148, 185, 444, 481, 518, 555, 592, 629],
  #[0, 444],
  #[0, 38, 444, 482],
  #[0, 38, 444, 482],
  #[0, 74, 444, 518],
  #[0, 74, 444, 518],
  #[0, 37, 74, 111, 148, 185, 444, 481, 518, 555, 592, 629],
  #[0, 37, 74, 111, 148, 185, 444, 481, 518, 555, 592, 629],
  #[0, 444],
  #[0, 38, 444, 482],
  #[0, 38, 444, 482],
  #[0, 444],
  #[0, 444],
  #[0, 73, 444, 517],
  #[0, 73, 444, 517],
  #[0, 73, 444, 517],
  #[0, 73, 444, 517],
  #[0, 444],
  #[0, 444],
  #[0, 444],
  #[0, 444],
  #[0, 444],
  #[0, 37, 444, 481],
  #[0, 37, 444, 481],
  #[0, 222, 444, 666, 888, 1110],
  #[0, 74, 222, 296, 444, 518, 666, 740, 888, 962, 1110, 1184],
  #[0, 74, 222, 296, 444, 518, 666, 740, 888, 962, 1110, 1184],
  #[0, 74, 222, 296, 444, 518, 666, 740, 888, 962, 1110, 1184],
  #[0, 74, 222, 296, 444, 518, 666, 740, 888, 962, 1110, 1184],
  #[0, 37, 74, 111, 148, 185, 222, 259, 296, 333, 370, 407, 444, 481, 518, 555, 592, 629, 666, 703, 740, 777, 814, 851, 888, 925, 962, 999, 1036, 1073, 1110, 1147, 1184, 1221, 1258, 1295],
  #[0, 37, 74, 111, 148, 185, 222, 259, 296, 333, 370, 407, 444, 481, 518, 555, 592, 629, 666, 703, 740, 777, 814, 851, 888, 925, 962, 999, 1036, 1073, 1110, 1147, 1184, 1221, 1258, 1295]
]

private def lStab3Arr : Array (Array Nat) := #[
  #[0, 37],
  #[14],
  #[14],
  #[35],
  #[0, 504],
  #[14, 518],
  #[14, 518],
  #[14, 518],
  #[14, 518],
  #[35, 539],
  #[35, 539],
  #[0, 504],
  #[14, 518],
  #[14, 518],
  #[14, 518],
  #[14, 518],
  #[35, 539],
  #[35, 539],
  #[0, 252, 504, 792, 972, 1260],
  #[14, 266, 518, 806, 986, 1274],
  #[14, 266, 518, 806, 986, 1274],
  #[14, 266, 518, 806, 986, 1274],
  #[14, 266, 518, 806, 986, 1274],
  #[35, 287, 539, 827, 1007, 1295],
  #[35, 287, 539, 827, 1007, 1295],
  #[0, 37, 74, 111, 148, 185],
  #[0, 73],
  #[0, 73],
  #[8],
  #[0, 38],
  #[0],
  #[0],
  #[0, 37],
  #[0, 37],
  #[8],
  #[8],
  #[8],
  #[0, 38],
  #[0],
  #[0],
  #[0, 37],
  #[0, 37],
  #[8],
  #[8],
  #[8],
  #[0, 288],
  #[0, 288],
  #[0, 288],
  #[0, 288],
  #[0, 288],
  #[0, 288],
  #[0, 288],
  #[8, 296],
  #[8, 296],
  #[8, 296],
  #[8, 296],
  #[8, 296],
  #[8, 296],
  #[0, 74, 444, 518],
  #[0, 74, 444, 518],
  #[0, 37, 74, 111, 148, 185, 444, 481, 518, 555, 592, 629],
  #[0, 37, 74, 111, 148, 185, 444, 481, 518, 555, 592, 629],
  #[0, 444],
  #[0, 73, 444, 517],
  #[0, 73, 444, 517],
  #[0, 74, 444, 518],
  #[0, 74, 444, 518],
  #[0, 37, 74, 111, 148, 185, 444, 481, 518, 555, 592, 629],
  #[0, 37, 74, 111, 148, 185, 444, 481, 518, 555, 592, 629],
  #[0, 444],
  #[0, 73, 444, 517],
  #[0, 73, 444, 517],
  #[0, 444],
  #[0, 444],
  #[0, 38, 444, 482],
  #[0, 38, 444, 482],
  #[0, 38, 444, 482],
  #[0, 38, 444, 482],
  #[0, 444],
  #[0, 444],
  #[0, 444],
  #[0, 444],
  #[0, 444],
  #[0, 37, 444, 481],
  #[0, 37, 444, 481],
  #[0, 222, 444, 666, 888, 1110],
  #[0, 74, 222, 296, 444, 518, 666, 740, 888, 962, 1110, 1184],
  #[0, 74, 222, 296, 444, 518, 666, 740, 888, 962, 1110, 1184],
  #[0, 74, 222, 296, 444, 518, 666, 740, 888, 962, 1110, 1184],
  #[0, 74, 222, 296, 444, 518, 666, 740, 888, 962, 1110, 1184],
  #[0, 37, 74, 111, 148, 185, 222, 259, 296, 333, 370, 407, 444, 481, 518, 555, 592, 629, 666, 703, 740, 777, 814, 851, 888, 925, 962, 999, 1036, 1073, 1110, 1147, 1184, 1221, 1258, 1295],
  #[0, 37, 74, 111, 148, 185, 222, 259, 296, 333, 370, 407, 444, 481, 518, 555, 592, 629, 666, 703, 740, 777, 814, 851, 888, 925, 962, 999, 1036, 1073, 1110, 1147, 1184, 1221, 1258, 1295]
]


def s3Fwd (i : Fin 6) (m : Fin 3) : Fin 3 :=
  let v := (s3FwdArr.getD i.1 #[]).getD m.1 0
  if h : v < 3 then ⟨v, h⟩ else 0

def s3Bwd (i : Fin 6) (m : Fin 3) : Fin 3 :=
  let v := (s3BwdArr.getD i.1 #[]).getD m.1 0
  if h : v < 3 then ⟨v, h⟩ else 0

lemma s3Perm_valid (i : Fin 6) : isPermPair (s3Fwd i) (s3Bwd i) = true := by
  revert i; decide

def s3Perm (i : Fin 6) : Equiv.Perm (Fin 3) :=
  permOfPair (s3Fwd i) (s3Bwd i) (s3Perm_valid i)

def s3Mul (i j : Fin 6) : Fin 6 :=
  let v := (s3MulArr.getD i.1 #[]).getD j.1 0
  if h : v < 6 then ⟨v, h⟩ else 0

lemma s3Perm_mul (i j : Fin 6) : s3Perm i * s3Perm j = s3Perm (s3Mul i j) := by
  revert i j; decide

def s3Idx (p : Equiv.Perm (Fin 3)) : Fin 6 :=
  match (p 0).1, (p 1).1 with
  | 0, 1 => 0
  | 0, 2 => 1
  | 1, 0 => 2
  | 1, 2 => 3
  | 2, 0 => 4
  | _, _ => 5

def s3Equiv : Equiv.Perm (Fin 3) ≃ Fin 6 where
  toFun := s3Idx
  invFun := s3Perm
  left_inv p := by
    have h01 : p 0 ≠ p 1 := fun h => by have := p.injective h; omega
    have h02 : p 0 ≠ p 2 := fun h => by have := p.injective h; omega
    have h12 : p 1 ≠ p 2 := fun h => by have := p.injective h; omega
    have hidx : ∀ (i : Fin 6), s3Idx p = i → s3Perm i 0 = p 0 → s3Perm i 1 = p 1 → s3Perm i 2 = p 2 → s3Perm (s3Idx p) = p := by
      intro i hi h0 h1 h2; rw [hi]; ext x; fin_cases x <;> assumption
    generalize hp0 : p 0 = a0
    generalize hp1 : p 1 = a1
    generalize hp2 : p 2 = a2
    fin_cases a0 <;> fin_cases a1 <;> fin_cases a2
    all_goals rw [hp0] at h01 h02; rw [hp1] at h01 h12; rw [hp2] at h02 h12
    all_goals try exact absurd rfl h01
    all_goals try exact absurd rfl h02
    all_goals try exact absurd rfl h12
    all_goals (first
      | exact hidx 0 (by simp [s3Idx, hp0, hp1]) (by rw [hp0]; decide) (by rw [hp1]; decide) (by rw [hp2]; decide)
      | exact hidx 1 (by simp [s3Idx, hp0, hp1]) (by rw [hp0]; decide) (by rw [hp1]; decide) (by rw [hp2]; decide)
      | exact hidx 2 (by simp [s3Idx, hp0, hp1]) (by rw [hp0]; decide) (by rw [hp1]; decide) (by rw [hp2]; decide)
      | exact hidx 3 (by simp [s3Idx, hp0, hp1]) (by rw [hp0]; decide) (by rw [hp1]; decide) (by rw [hp2]; decide)
      | exact hidx 4 (by simp [s3Idx, hp0, hp1]) (by rw [hp0]; decide) (by rw [hp1]; decide) (by rw [hp2]; decide)
      | exact hidx 5 (by simp [s3Idx, hp0, hp1]) (by rw [hp0]; decide) (by rw [hp1]; decide) (by rw [hp2]; decide))
  right_inv i := by revert i; decide

def h3Equiv : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ≃ Fin 36 where
  toFun p := ⟨(s3Equiv p.1).1 * 6 + (s3Equiv p.2).1, by have := (s3Equiv p.1).isLt; have := (s3Equiv p.2).isLt; omega⟩
  invFun i := (s3Perm ⟨i.1 / 6, by omega⟩, s3Perm ⟨i.1 % 6, by omega⟩)
  left_inv p := by
    rcases p with ⟨p0, p1⟩
    apply Prod.ext
    · have hlt := (s3Equiv p1).isLt
      have hdiv : ((s3Equiv p0).1 * 6 + (s3Equiv p1).1) / 6 = (s3Equiv p0).1 := by omega
      simp only [hdiv, Fin.eta]
      exact s3Equiv.left_inv p0
    · have hlt := (s3Equiv p1).isLt
      have hmod : ((s3Equiv p0).1 * 6 + (s3Equiv p1).1) % 6 = (s3Equiv p1).1 := by omega
      simp only [hmod, Fin.eta]
      exact s3Equiv.left_inv p1
  right_inv i := by
    have h0 : s3Equiv (s3Perm ⟨i.1 / 6, by omega⟩) = ⟨i.1 / 6, by omega⟩ := s3Equiv.right_inv _
    have h1 : s3Equiv (s3Perm ⟨i.1 % 6, by omega⟩) = ⟨i.1 % 6, by omega⟩ := s3Equiv.right_inv _
    apply Fin.ext
    simp only [h0, h1]
    omega

def repFwd3 (a : Fin 92) (m : Fin 8) : Fin 8 :=
  let v := (repFwd3Arr.getD a.1 #[]).getD m.1 0
  if h : v < 8 then ⟨v, h⟩ else 0

def repBwd3 (a : Fin 92) (m : Fin 8) : Fin 8 :=
  let v := (repBwd3Arr.getD a.1 #[]).getD m.1 0
  if h : v < 8 then ⟨v, h⟩ else 0

lemma repPerm3_valid (a : Fin 92) : isPermPair (repFwd3 a) (repBwd3 a) = true := by
  revert a; decide

def repPerm3 (a : Fin 92) : Equiv.Perm (Fin 8) :=
  permOfPair (repFwd3 a) (repBwd3 a) (repPerm3_valid a)

def scale3 (a : Fin 92) : ℚ := (scale3Arr.getD a.1 1 : ℚ)

lemma scale3_ne_zero (a : Fin 92) : scale3 a ≠ 0 := by
  revert a; decide

def adj3 (a : Fin 92) : Fin 92 :=
  let v := adj3Arr.getD a.1 0
  if h : v < 92 then ⟨v, h⟩ else 0

def ptSwap3 (a : Fin 92) : Fin 92 :=
  let v := ptSwap3Arr.getD a.1 0
  if h : v < 92 then ⟨v, h⟩ else 0

def T3 (a : Fin 92) : Matrix (Fin 8 → Fin 5) (Fin 8 → Fin 5) ℂ :=
  symOp 3 5 (scale3 a) (repPerm3 a)

private def checkDoubleCosetEq3 (π1 π2 : Equiv.Perm (Fin 8)) : Bool :=
  let ((p0, p1, q0, q1)) := computeDoubleCosetH 3 π2 π1
  if hp0 : isPermPair p0.1 p0.2 = true then
    if hp1 : isPermPair p1.1 p1.2 = true then
      if hq0 : isPermPair q0.1 q0.2 = true then
        if hq1 : isPermPair q1.1 q1.2 = true then
          let P := embedH 3 (permOfPair p0.1 p0.2 hp0) (permOfPair p1.1 p1.2 hp1)
          let Q := embedH 3 (permOfPair q0.1 q0.2 hq0) (permOfPair q1.1 q1.2 hq1)
          (List.finRange 8).all fun m => (P * π2 * Q) m == π1 m
        else false
      else false
    else false
  else false

private lemma symOp3_eq_of_checkDoubleCosetEq (s : ℚ) (π1 π2 : Equiv.Perm (Fin 8))
    (h : checkDoubleCosetEq3 π1 π2 = true) :
    symOp 3 5 s π1 = symOp 3 5 s π2 := by
  unfold checkDoubleCosetEq3 at h
  dsimp only at h
  split_ifs at h with hp0 hp1 hq0 hq1
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  have hEq : embedH 3 (permOfPair _ _ hp0) (permOfPair _ _ hp1) * π2 *
      embedH 3 (permOfPair _ _ hq0) (permOfPair _ _ hq1) = π1 := Equiv.ext h
  simp only [symOp]
  rw [← hEq, symProj_wbOp_double_coset]

lemma T3_adj (a : Fin 92) : (T3 a)ᴴ = T3 (adj3 a) := by
  have hsc : scale3 a = scale3 (adj3 a) := by revert a; decide
  have hdc : checkDoubleCosetEq3 (repPerm3 a)⁻¹ (repPerm3 (adj3 a)) = true := by revert a; decide
  simp only [T3, symOp_conjTranspose, hsc]
  exact symOp3_eq_of_checkDoubleCosetEq (scale3 (adj3 a)) (repPerm3 a)⁻¹ (repPerm3 (adj3 a)) hdc

set_option maxHeartbeats 2000000 in
lemma T3_ptSwap (a : Fin 92) :
    (partialTransposeIn ((T3 a).submatrix (eKFin 3 5) (eKFin 3 5))).submatrix
      (swapInEquiv 3 5) (swapInEquiv 3 5) =
    (T3 (ptSwap3 a)).submatrix (eKFin 3 5) (eKFin 3 5) := by
  have hsc : scale3 a = scale3 (ptSwap3 a) := by revert a; decide
  have hdc : checkDoubleCosetEq3 (swap01Perm 3 * repPerm3 a * swap01Perm 3) (repPerm3 (ptSwap3 a)) = true := by
    revert a; decide
  simp only [T3]
  rw [partialTransposeIn_conj_symOp, hsc]
  congr 1
  exact symOp3_eq_of_checkDoubleCosetEq (scale3 (ptSwap3 a)) _ _ hdc

/-! ### Stabilizer Verification & On-The-Fly Orbit Representatives -/

private def unpackQuad (code : Nat) : Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
  (⟨(code / 216) % 6, by omega⟩, ⟨(code / 36) % 6, by omega⟩,
   ⟨(code / 6) % 6, by omega⟩, ⟨code % 6, by omega⟩)

private def checkRStabAll : Bool :=
  (List.finRange 92).all fun a =>
    (rStab3Arr.getD a.1 #[]).toList.all fun code =>
      let (r0, r1, u0, u1) := unpackQuad code
      isRStab (repPerm3 a) (s3Perm r0) (s3Perm r1) (s3Perm u0) (s3Perm u1)

private def checkLStabAll : Bool :=
  (List.finRange 92).all fun b =>
    (lStab3Arr.getD b.1 #[]).toList.all fun code =>
      let (l0, l1, v0, v1) := unpackQuad code
      isLStab (repPerm3 b) (s3Perm l0) (s3Perm l1) (s3Perm v0) (s3Perm v1)

private lemma rStab3_ok : checkRStabAll = true := by decide
private lemma lStab3_ok : checkLStabAll = true := by decide

private def inOrbit3 (a b : Fin 92) (hRep h : Fin 36) : Bool :=
  let h0 : Fin 6 := ⟨hRep.1 / 6, by omega⟩
  let h1 : Fin 6 := ⟨hRep.1 % 6, by omega⟩
  let t0 : Fin 6 := ⟨h.1 / 6, by omega⟩
  let t1 : Fin 6 := ⟨h.1 % 6, by omega⟩
  (rStab3Arr.getD a.1 #[]).toList.any fun rc =>
    let (r0, r1, _, _) := unpackQuad rc
    (lStab3Arr.getD b.1 #[]).toList.any fun lc =>
      let (l0, l1, _, _) := unpackQuad lc
      s3Mul l0 (s3Mul h0 r0) == t0 && s3Mul r1 (s3Mul h1 l1) == t1

private def isCanonPair3 (a b : Fin 92) : Bool :=
  a.1 * 92 + b.1 ≤ (adj3 b).1 * 92 + (adj3 a).1

private def orbitReps3 (a b : Fin 92) : List (Fin 36) :=
  (List.finRange 36).foldl (fun acc h =>
    if acc.any (fun r => inOrbit3 a b r h) then acc else acc ++ [h]) []

private def contKey3 (f : Fin 8 → Fin 8) : Nat :=
  (List.finRange 4).foldl (fun acc r =>
    (List.finRange 4).foldl (fun acc2 s =>
      let cnt := (List.finRange 8).countP fun m => symBlock 3 m == r && symBlock 3 (f m) == s
      acc2 * 4 + cnt) acc) 0

private def findContKey3 (target : Nat) : Fin 92 :=
  match (List.finRange 92).find? (fun c => contKey3Arr.getD c.1 0 == target) with
  | some c => c
  | none => 0

private def canonRepsOf (a b : Fin 92) : List (Fin 36 × Fin 92 × ℕ) :=
  (orbitReps3 a b).map fun hRep =>
    let p := h3Equiv.symm hRep
    let π1 := repPerm3 a
    let π2 := embedH 3 1 p.2 * repPerm3 b * embedH 3 p.1 1
    let fwd := wbComputeFwd (symDual 3) π1 π2
    let c := findContKey3 (contKey3 fwd)
    let L := (wbComputeLoops (symDual 3) π1 π2).length
    (hRep, c, L)

private def orbitOut3With (reps : List (Fin 36 × Fin 92 × ℕ)) (a b : Fin 92) (h : Fin 36) : Fin 92 × ℕ :=
  match reps.find? (fun r => inOrbit3 a b r.1 h) with
  | some (_, c, L) => (c, L)
  | none => (0, 0)

private def orbitOut3 (a b : Fin 92) (h : Fin 36) : Fin 92 × ℕ :=
  orbitOut3With (canonRepsOf a b) a b h

private def unpackMul3 (code : Nat) : Fin 92 × ℤ :=
  let c := code % 92
  (if h : c < 92 then ⟨c, h⟩ else 0, ((code / 92 : Nat) : ℤ))

def mkIntVec3 (l : List (Nat × ℤ)) : List (Fin 92 × ℤ) :=
  l.map fun p => (if h : p.1 < 92 then ⟨p.1, h⟩ else 0, p.2)

private def mulRawCanon3 (a b : Fin 92) : Array Nat :=
  if a.1 < 31 then (mulRows3Part0.getD a.1 #[]).getD b.1 #[]
  else if a.1 < 62 then (mulRows3Part1.getD (a.1 - 31) #[]).getD b.1 #[]
  else (mulRows3Part2.getD (a.1 - 62) #[]).getD b.1 #[]

def mulTable3 (a b : Fin 92) : List (Fin 92 × ℤ) :=
  if isCanonPair3 a b then
    (mulRawCanon3 a b).toList.map unpackMul3
  else
    ((mulRawCanon3 (adj3 b) (adj3 a)).toList.map unpackMul3).map fun p => (adj3 p.1, p.2)

private def verifyCanonRepsRow (a : Fin 92) : Bool :=
  (List.finRange 92).all fun b =>
    if isCanonPair3 a b then
      (canonRepsOf a b).all fun r =>
        let p := h3Equiv.symm r.1
        verifySingleHStep repPerm3 a b r.2.1 p.1 p.2 r.2.2
    else true

private def verifyCanonSumRow (a : Fin 92) : Bool :=
  let sa := scale3Arr.getD a.1 1
  (List.finRange 92).all fun b =>
    if isCanonPair3 a b then
      let sb := scale3Arr.getD b.1 1
      let reps := canonRepsOf a b
      let okCov := (List.finRange 36).all fun h =>
        reps.any fun r => inOrbit3 a b r.1 h
      let outs := (List.finRange 36).map (orbitOut3With reps a b)
      let ml := mulTable3 a b
      let okSum := (List.finRange 92).all fun c =>
        let sc := scale3Arr.getD c.1 1
        let lhs : ℕ := outs.foldl (fun acc o =>
          if o.1 == c then acc + (36 * sa * sb * (5 ^ o.2)) / sc else acc) 0
        let rhs : ℤ := ml.foldr (fun p acc => if p.1 == c then p.2 + acc else acc) 0
        (lhs : ℤ) == rhs
      okCov && okSum
    else true

set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_0 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 0, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_1 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 3, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_2 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 6, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_3 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 9, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_4 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 12, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_5 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 15, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_6 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 18, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_7 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 21, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_8 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 24, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_9 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 27, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_10 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 30, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_11 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 33, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_12 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 36, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_13 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 39, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_14 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 42, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_15 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 45, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_16 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 48, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_17 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 51, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_18 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 54, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_19 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 57, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_20 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 60, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_21 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 63, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_22 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 66, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_23 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 69, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_24 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 72, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_25 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 75, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_26 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 78, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_27 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 81, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_28 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 84, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_29 : ∀ a : Fin 3, verifyCanonRepsRow ⟨a.1 + 87, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonReps_30 : ∀ a : Fin 2, verifyCanonRepsRow ⟨a.1 + 90, by omega⟩ = true := by decide

private lemma verifyCanonReps_all (a : Fin 92) : verifyCanonRepsRow a = true := by
  if h0 : a.1 < 3 then
    simpa [Nat.sub_add_cancel (by omega : 0 ≤ a.1)] using verifyCanonReps_0 ⟨a.1 - 0, by omega⟩
  else if h1 : a.1 < 6 then
    simpa [Nat.sub_add_cancel (by omega : 3 ≤ a.1)] using verifyCanonReps_1 ⟨a.1 - 3, by omega⟩
  else if h2 : a.1 < 9 then
    simpa [Nat.sub_add_cancel (by omega : 6 ≤ a.1)] using verifyCanonReps_2 ⟨a.1 - 6, by omega⟩
  else if h3 : a.1 < 12 then
    simpa [Nat.sub_add_cancel (by omega : 9 ≤ a.1)] using verifyCanonReps_3 ⟨a.1 - 9, by omega⟩
  else if h4 : a.1 < 15 then
    simpa [Nat.sub_add_cancel (by omega : 12 ≤ a.1)] using verifyCanonReps_4 ⟨a.1 - 12, by omega⟩
  else if h5 : a.1 < 18 then
    simpa [Nat.sub_add_cancel (by omega : 15 ≤ a.1)] using verifyCanonReps_5 ⟨a.1 - 15, by omega⟩
  else if h6 : a.1 < 21 then
    simpa [Nat.sub_add_cancel (by omega : 18 ≤ a.1)] using verifyCanonReps_6 ⟨a.1 - 18, by omega⟩
  else if h7 : a.1 < 24 then
    simpa [Nat.sub_add_cancel (by omega : 21 ≤ a.1)] using verifyCanonReps_7 ⟨a.1 - 21, by omega⟩
  else if h8 : a.1 < 27 then
    simpa [Nat.sub_add_cancel (by omega : 24 ≤ a.1)] using verifyCanonReps_8 ⟨a.1 - 24, by omega⟩
  else if h9 : a.1 < 30 then
    simpa [Nat.sub_add_cancel (by omega : 27 ≤ a.1)] using verifyCanonReps_9 ⟨a.1 - 27, by omega⟩
  else if h10 : a.1 < 33 then
    simpa [Nat.sub_add_cancel (by omega : 30 ≤ a.1)] using verifyCanonReps_10 ⟨a.1 - 30, by omega⟩
  else if h11 : a.1 < 36 then
    simpa [Nat.sub_add_cancel (by omega : 33 ≤ a.1)] using verifyCanonReps_11 ⟨a.1 - 33, by omega⟩
  else if h12 : a.1 < 39 then
    simpa [Nat.sub_add_cancel (by omega : 36 ≤ a.1)] using verifyCanonReps_12 ⟨a.1 - 36, by omega⟩
  else if h13 : a.1 < 42 then
    simpa [Nat.sub_add_cancel (by omega : 39 ≤ a.1)] using verifyCanonReps_13 ⟨a.1 - 39, by omega⟩
  else if h14 : a.1 < 45 then
    simpa [Nat.sub_add_cancel (by omega : 42 ≤ a.1)] using verifyCanonReps_14 ⟨a.1 - 42, by omega⟩
  else if h15 : a.1 < 48 then
    simpa [Nat.sub_add_cancel (by omega : 45 ≤ a.1)] using verifyCanonReps_15 ⟨a.1 - 45, by omega⟩
  else if h16 : a.1 < 51 then
    simpa [Nat.sub_add_cancel (by omega : 48 ≤ a.1)] using verifyCanonReps_16 ⟨a.1 - 48, by omega⟩
  else if h17 : a.1 < 54 then
    simpa [Nat.sub_add_cancel (by omega : 51 ≤ a.1)] using verifyCanonReps_17 ⟨a.1 - 51, by omega⟩
  else if h18 : a.1 < 57 then
    simpa [Nat.sub_add_cancel (by omega : 54 ≤ a.1)] using verifyCanonReps_18 ⟨a.1 - 54, by omega⟩
  else if h19 : a.1 < 60 then
    simpa [Nat.sub_add_cancel (by omega : 57 ≤ a.1)] using verifyCanonReps_19 ⟨a.1 - 57, by omega⟩
  else if h20 : a.1 < 63 then
    simpa [Nat.sub_add_cancel (by omega : 60 ≤ a.1)] using verifyCanonReps_20 ⟨a.1 - 60, by omega⟩
  else if h21 : a.1 < 66 then
    simpa [Nat.sub_add_cancel (by omega : 63 ≤ a.1)] using verifyCanonReps_21 ⟨a.1 - 63, by omega⟩
  else if h22 : a.1 < 69 then
    simpa [Nat.sub_add_cancel (by omega : 66 ≤ a.1)] using verifyCanonReps_22 ⟨a.1 - 66, by omega⟩
  else if h23 : a.1 < 72 then
    simpa [Nat.sub_add_cancel (by omega : 69 ≤ a.1)] using verifyCanonReps_23 ⟨a.1 - 69, by omega⟩
  else if h24 : a.1 < 75 then
    simpa [Nat.sub_add_cancel (by omega : 72 ≤ a.1)] using verifyCanonReps_24 ⟨a.1 - 72, by omega⟩
  else if h25 : a.1 < 78 then
    simpa [Nat.sub_add_cancel (by omega : 75 ≤ a.1)] using verifyCanonReps_25 ⟨a.1 - 75, by omega⟩
  else if h26 : a.1 < 81 then
    simpa [Nat.sub_add_cancel (by omega : 78 ≤ a.1)] using verifyCanonReps_26 ⟨a.1 - 78, by omega⟩
  else if h27 : a.1 < 84 then
    simpa [Nat.sub_add_cancel (by omega : 81 ≤ a.1)] using verifyCanonReps_27 ⟨a.1 - 81, by omega⟩
  else if h28 : a.1 < 87 then
    simpa [Nat.sub_add_cancel (by omega : 84 ≤ a.1)] using verifyCanonReps_28 ⟨a.1 - 84, by omega⟩
  else if h29 : a.1 < 90 then
    simpa [Nat.sub_add_cancel (by omega : 87 ≤ a.1)] using verifyCanonReps_29 ⟨a.1 - 87, by omega⟩
  else
    simpa [Nat.sub_add_cancel (by omega : 90 ≤ a.1)] using verifyCanonReps_30 ⟨a.1 - 90, by omega⟩
set_option maxHeartbeats 4000000 in
private lemma verifyCanonSum_0 : ∀ a : Fin 6, verifyCanonSumRow ⟨a.1 + 0, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonSum_1 : ∀ a : Fin 6, verifyCanonSumRow ⟨a.1 + 6, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonSum_2 : ∀ a : Fin 6, verifyCanonSumRow ⟨a.1 + 12, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonSum_3 : ∀ a : Fin 6, verifyCanonSumRow ⟨a.1 + 18, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonSum_4 : ∀ a : Fin 6, verifyCanonSumRow ⟨a.1 + 24, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonSum_5 : ∀ a : Fin 6, verifyCanonSumRow ⟨a.1 + 30, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonSum_6 : ∀ a : Fin 6, verifyCanonSumRow ⟨a.1 + 36, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonSum_7 : ∀ a : Fin 6, verifyCanonSumRow ⟨a.1 + 42, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonSum_8 : ∀ a : Fin 6, verifyCanonSumRow ⟨a.1 + 48, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonSum_9 : ∀ a : Fin 6, verifyCanonSumRow ⟨a.1 + 54, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonSum_10 : ∀ a : Fin 6, verifyCanonSumRow ⟨a.1 + 60, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonSum_11 : ∀ a : Fin 6, verifyCanonSumRow ⟨a.1 + 66, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonSum_12 : ∀ a : Fin 6, verifyCanonSumRow ⟨a.1 + 72, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonSum_13 : ∀ a : Fin 6, verifyCanonSumRow ⟨a.1 + 78, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonSum_14 : ∀ a : Fin 6, verifyCanonSumRow ⟨a.1 + 84, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonSum_15 : ∀ a : Fin 2, verifyCanonSumRow ⟨a.1 + 90, by omega⟩ = true := by decide

private lemma verifyCanonSum_all (a : Fin 92) : verifyCanonSumRow a = true := by
  if h0 : a.1 < 6 then
    simpa [Nat.sub_add_cancel (by omega : 0 ≤ a.1)] using verifyCanonSum_0 ⟨a.1 - 0, by omega⟩
  else if h1 : a.1 < 12 then
    simpa [Nat.sub_add_cancel (by omega : 6 ≤ a.1)] using verifyCanonSum_1 ⟨a.1 - 6, by omega⟩
  else if h2 : a.1 < 18 then
    simpa [Nat.sub_add_cancel (by omega : 12 ≤ a.1)] using verifyCanonSum_2 ⟨a.1 - 12, by omega⟩
  else if h3 : a.1 < 24 then
    simpa [Nat.sub_add_cancel (by omega : 18 ≤ a.1)] using verifyCanonSum_3 ⟨a.1 - 18, by omega⟩
  else if h4 : a.1 < 30 then
    simpa [Nat.sub_add_cancel (by omega : 24 ≤ a.1)] using verifyCanonSum_4 ⟨a.1 - 24, by omega⟩
  else if h5 : a.1 < 36 then
    simpa [Nat.sub_add_cancel (by omega : 30 ≤ a.1)] using verifyCanonSum_5 ⟨a.1 - 30, by omega⟩
  else if h6 : a.1 < 42 then
    simpa [Nat.sub_add_cancel (by omega : 36 ≤ a.1)] using verifyCanonSum_6 ⟨a.1 - 36, by omega⟩
  else if h7 : a.1 < 48 then
    simpa [Nat.sub_add_cancel (by omega : 42 ≤ a.1)] using verifyCanonSum_7 ⟨a.1 - 42, by omega⟩
  else if h8 : a.1 < 54 then
    simpa [Nat.sub_add_cancel (by omega : 48 ≤ a.1)] using verifyCanonSum_8 ⟨a.1 - 48, by omega⟩
  else if h9 : a.1 < 60 then
    simpa [Nat.sub_add_cancel (by omega : 54 ≤ a.1)] using verifyCanonSum_9 ⟨a.1 - 54, by omega⟩
  else if h10 : a.1 < 66 then
    simpa [Nat.sub_add_cancel (by omega : 60 ≤ a.1)] using verifyCanonSum_10 ⟨a.1 - 60, by omega⟩
  else if h11 : a.1 < 72 then
    simpa [Nat.sub_add_cancel (by omega : 66 ≤ a.1)] using verifyCanonSum_11 ⟨a.1 - 66, by omega⟩
  else if h12 : a.1 < 78 then
    simpa [Nat.sub_add_cancel (by omega : 72 ≤ a.1)] using verifyCanonSum_12 ⟨a.1 - 72, by omega⟩
  else if h13 : a.1 < 84 then
    simpa [Nat.sub_add_cancel (by omega : 78 ≤ a.1)] using verifyCanonSum_13 ⟨a.1 - 78, by omega⟩
  else if h14 : a.1 < 90 then
    simpa [Nat.sub_add_cancel (by omega : 84 ≤ a.1)] using verifyCanonSum_14 ⟨a.1 - 84, by omega⟩
  else
    simpa [Nat.sub_add_cancel (by omega : 90 ≤ a.1)] using verifyCanonSum_15 ⟨a.1 - 90, by omega⟩

private lemma find?_ex_of_any {α : Type*} (l : List α) (p : α → Bool)
    (hex : ∃ r ∈ l, p r = true) :
    ∃ r ∈ l, p r = true ∧ l.find? p = some r := by
  cases hf : l.find? p with
  | none =>
    exfalso
    rcases hex with ⟨r, hr, hp⟩
    have := List.find?_eq_none.mp hf r hr
    rw [hp] at this; exact absurd this (by decide)
  | some r =>
    exact ⟨r, List.mem_of_find?_eq_some hf, List.find?_some hf, rfl⟩

private lemma T3_mul_canon (a b : Fin 92) (hc : isCanonPair3 a b = true) :
    T3 a * T3 b = ((1 / 1296 : ℚ) : ℂ) • intLinComb T3 (mulTable3 a b) := by
  have hreps := verifyCanonReps_all a
  simp only [verifyCanonRepsRow, List.all_eq_true, List.mem_finRange, true_implies] at hreps
  have hreps_b := hreps b
  simp only [hc, ↓reduceIte, List.all_eq_true] at hreps_b
  have hsum := verifyCanonSum_all a
  simp only [verifyCanonSumRow, List.all_eq_true, List.mem_finRange, true_implies] at hsum
  have hsum_b := hsum b
  simp only [hc, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    List.any_eq_true, beq_iff_eq] at hsum_b
  rcases hsum_b with ⟨hcov, hsum_c⟩
  have horb_eq : ∀ h, orbitOut3With (canonRepsOf a b) a b h = orbitOut3 a b h := fun _ => rfl
  simp only [List.foldl_map, horb_eq] at hsum_c
  have hstep : ∀ h : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3),
      symProj 3 5 * (wbOp (d := 5) (symDual 3) (repPerm3 a) *
        (wbOp (d := 5) (symDual 3) (embedH 3 h.1 h.2) * wbOp (d := 5) (symDual 3) (repPerm3 b))) *
        symProj 3 5 =
      ((5 : ℂ) ^ (orbitOut3 a b (h3Equiv h)).2) •
        (symProj 3 5 * wbOp (d := 5) (symDual 3) (repPerm3 (orbitOut3 a b (h3Equiv h)).1) * symProj 3 5) := by
    intro h
    let hi := h3Equiv h
    have hex := hcov hi
    have hfind : ∃ r ∈ canonRepsOf a b, inOrbit3 a b r.1 hi = true ∧
        (canonRepsOf a b).find? (fun r => inOrbit3 a b r.1 hi) = some r :=
      find?_ex_of_any (canonRepsOf a b) (fun r => inOrbit3 a b r.1 hi) hex
    rcases hfind with ⟨⟨hRep, c0, L0⟩, hmem, horb, hfeq⟩
    have hout : orbitOut3 a b hi = (c0, L0) := by unfold orbitOut3 orbitOut3With; rw [hfeq]
    rw [hout]
    have hrep_ok := hreps_b (hRep, c0, L0) hmem
    have hbase := symProj_wbOp_mul_of_verifySingleHStep (d := 5) repPerm3 a b c0
      (h3Equiv.symm hRep).1 (h3Equiv.symm hRep).2 L0 hrep_ok
    -- Extract stabilizer elements from `horb`
    simp only [inOrbit3, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at horb
    rcases horb with ⟨rc, hrc_mem, lc, hlc_mem, heq0, heq1⟩
    have hr_stab : isRStab (repPerm3 a) (s3Perm (unpackQuad rc).1) (s3Perm (unpackQuad rc).2.1)
        (s3Perm (unpackQuad rc).2.2.1) (s3Perm (unpackQuad rc).2.2.2) = true := by
      have hR := rStab3_ok
      simp only [checkRStabAll, List.all_eq_true, List.mem_finRange, true_implies] at hR
      exact hR a rc hrc_mem
    have hl_stab : isLStab (repPerm3 b) (s3Perm (unpackQuad lc).1) (s3Perm (unpackQuad lc).2.1)
        (s3Perm (unpackQuad lc).2.2.1) (s3Perm (unpackQuad lc).2.2.2) = true := by
      have hL := lStab3_ok
      simp only [checkLStabAll, List.all_eq_true, List.mem_finRange, true_implies] at hL
      exact hL b lc hlc_mem
    have hp_eq : h = (s3Perm (unpackQuad lc).1 * (h3Equiv.symm hRep).1 * s3Perm (unpackQuad rc).1,
        s3Perm (unpackQuad rc).2.1 * (h3Equiv.symm hRep).2 * s3Perm (unpackQuad lc).2.1) := by
      have hh0 : h.1 = (h3Equiv.symm hi).1 := by simp [hi]
      have hh1 : h.2 = (h3Equiv.symm hi).2 := by simp [hi]
      apply Prod.ext
      · rw [hh0]; simp only [h3Equiv, Equiv.coe_fn_symm_mk]
        rw [s3Perm_mul, s3Perm_mul]; congr 1
        have hassoc : ∀ x y z : Fin 6, s3Mul x (s3Mul y z) = s3Mul (s3Mul x y) z := by decide
        have := hassoc (unpackQuad lc).1 ⟨hRep.1 / 6, by omega⟩ (unpackQuad rc).1
        rw [← this, heq0]
      · rw [hh1]; simp only [h3Equiv, Equiv.coe_fn_symm_mk]
        rw [s3Perm_mul, s3Perm_mul]; congr 1
        have hassoc : ∀ x y z : Fin 6, s3Mul x (s3Mul y z) = s3Mul (s3Mul x y) z := by decide
        have := hassoc (unpackQuad rc).2.1 ⟨hRep.1 % 6, by omega⟩ (unpackQuad lc).2.1
        rw [← this, heq1]
    rw [hp_eq]
    rw [symProj_wbOp_mul_orbit_eq (repPerm3 a) (repPerm3 b)
      (h3Equiv.symm hRep).1 (h3Equiv.symm hRep).2
      (s3Perm (unpackQuad rc).1) (s3Perm (unpackQuad rc).2.1)
      (s3Perm (unpackQuad rc).2.2.1) (s3Perm (unpackQuad rc).2.2.2)
      (s3Perm (unpackQuad lc).1) (s3Perm (unpackQuad lc).2.1)
      (s3Perm (unpackQuad lc).2.2.1) (s3Perm (unpackQuad lc).2.2.2) hr_stab hl_stab]
    exact hbase
  -- Now apply `symOp_mul_eq_sum_H` directly
  have hmul := symOp_mul_eq_sum_H (k := 3) (d := 5) (scale3 a) (scale3 b) (repPerm3 a) (repPerm3 b)
  simp only [T3] at hmul ⊢
  rw [hmul]
  simp_rw [hstep]
  have hre :
      ∑ h : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3),
        ((5 : ℂ) ^ (orbitOut3 a b (h3Equiv h)).2) •
          (symProj 3 5 * wbOp (d := 5) (symDual 3) (repPerm3 (orbitOut3 a b (h3Equiv h)).1) * symProj 3 5) =
      ∑ c : Fin 92,
        ((∑ h : Fin 36,
          if (orbitOut3 a b h).1 = c then ((5 : ℚ) ^ (orbitOut3 a b h).2) / scale3 c else 0 : ℚ) : ℂ) •
          symOp 3 5 (scale3 c) (repPerm3 c) := by
    rw [Fintype.sum_equiv h3Equiv _ (fun h : Fin 36 =>
      ((5 : ℂ) ^ (orbitOut3 a b h).2) •
        (symProj 3 5 * wbOp (d := 5) (symDual 3) (repPerm3 (orbitOut3 a b h).1) * symProj 3 5)) (fun _ => rfl)]
    have hsplit : ∀ h : Fin 36,
        ((5 : ℂ) ^ (orbitOut3 a b h).2) •
          (symProj 3 5 * wbOp (d := 5) (symDual 3) (repPerm3 (orbitOut3 a b h).1) * symProj 3 5) =
        ∑ c : Fin 92,
          (((if (orbitOut3 a b h).1 = c then ((5 : ℚ) ^ (orbitOut3 a b h).2) / scale3 c else 0 : ℚ)) : ℂ) •
            symOp 3 5 (scale3 c) (repPerm3 c) := by
      intro h
      rw [Finset.sum_eq_single (orbitOut3 a b h).1]
      · simp only [↓reduceIte, symOp, smul_smul]
        congr 1
        have hsc : ((scale3 (orbitOut3 a b h).1 : ℚ) : ℂ) ≠ 0 := by exact_mod_cast scale3_ne_zero _
        push_cast; field_simp [hsc]
      · intro c _ hc; simp [Ne.symm hc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Rat.cast_sum, Finset.sum_smul]
  rw [hre, Finset.smul_sum]
  have hlin : intLinComb T3 (mulTable3 a b) =
      ∑ c : Fin 92,
        (((mulTable3 a b).foldr (fun p (acc : ℤ) => if p.1 = c then p.2 + acc else acc) 0 : ℤ) : ℂ) • T3 c := by
    induction (mulTable3 a b) with
    | nil => simp [intLinComb]
    | cons p rest ih =>
      rcases p with ⟨c0, m0⟩
      simp only [intLinComb, List.foldr_cons] at ih ⊢
      rw [ih]
      have hs : ((m0 : ℤ) : ℂ) • T3 c0 =
          ∑ c : Fin 92, (if c0 = c then ((m0 : ℤ) : ℂ) else 0) • T3 c := by
        rw [Finset.sum_eq_single c0]; · simp
        · intro c _ hc; simp [Ne.symm hc]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h : c0 = c
      · subst h; simp only [↓reduceIte, ← add_smul]; congr 1; push_cast; ring
      · simp [h]
  rw [hlin, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [T3, smul_smul]
  congr 1
  have hsc_dvd : ∀ x : Fin 92, scale3Arr.getD x.1 1 ∣ 36 := by decide
  have hfold_eq : ∀ (l : List (Fin 36)) (init : ℕ),
      (l.foldl (fun acc h =>
        if (orbitOut3 a b h).1 == c then
          acc + (36 * scale3Arr.getD a.1 1 * scale3Arr.getD b.1 1 * 5 ^ (orbitOut3 a b h).2) / scale3Arr.getD c.1 1
        else acc) init : ℚ) =
      (init : ℚ) + (l.map fun h =>
        if (orbitOut3 a b h).1 = c then
          (36 * scale3 a * scale3 b * (5 : ℚ) ^ (orbitOut3 a b h).2) / scale3 c
        else 0).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons h rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      by_cases hEq : (orbitOut3 a b h).1 = c
      · simp only [hEq, beq_self_eq_true, ↓reduceIte, Nat.cast_add]
        have hdvd : scale3Arr.getD c.1 1 ∣
            (36 * scale3Arr.getD a.1 1 * scale3Arr.getD b.1 1 * 5 ^ (orbitOut3 a b h).2) :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hsc_dvd c) _) _) _
        have hne : scale3Arr.getD c.1 1 ≠ 0 := by
          have h0 := scale3_ne_zero c; simp only [scale3, Nat.cast_eq_zero] at h0; exact h0
        rw [Nat.cast_div hdvd (by exact_mod_cast hne)]
        simp only [scale3]; push_cast; ring
      · have hbeq : ((orbitOut3 a b h).1 == c) = false := beq_false_of_ne hEq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hEq]; ring
  have hc_int : (((List.finRange 36).foldl (fun acc h =>
      if (orbitOut3 a b h).1 == c then
        acc + (36 * scale3Arr.getD a.1 1 * scale3Arr.getD b.1 1 * 5 ^ (orbitOut3 a b h).2) / scale3Arr.getD c.1 1
      else acc) 0 : ℕ) : ℤ) =
      (mulTable3 a b).foldr (fun p (acc : ℤ) => if p.1 == c then p.2 + acc else acc) 0 := hsum_c c
  have hc_q : (((mulTable3 a b).foldr (fun p (acc : ℤ) => if p.1 = c then p.2 + acc else acc) 0 : ℤ) : ℚ) =
      ∑ h : Fin 36,
        if (orbitOut3 a b h).1 = c then
          (36 * scale3 a * scale3 b * (5 : ℚ) ^ (orbitOut3 a b h).2) / scale3 c
        else 0 := by
    have h1 : (mulTable3 a b).foldr (fun p (acc : ℤ) => if p.1 = c then p.2 + acc else acc) 0 =
        (mulTable3 a b).foldr (fun p (acc : ℤ) => if p.1 == c then p.2 + acc else acc) 0 := by
      congr 1; funext p acc; simp [beq_iff_eq]
    rw [h1, ← hc_int, Int.cast_natCast, hfold_eq, Nat.cast_zero, zero_add]
    rw [Fin.sum_univ_def]
  have hq :
      ((scale3 a * scale3 b / ((Nat.factorial 3 : ℚ) * (Nat.factorial 3 : ℚ))) *
        ∑ h : Fin 36, if (orbitOut3 a b h).1 = c then ((5 : ℚ) ^ (orbitOut3 a b h).2) / scale3 c else 0) =
      (1 / 1296 : ℚ) * (((mulTable3 a b).foldr (fun p (acc : ℤ) => if p.1 = c then p.2 + acc else acc) 0 : ℤ) : ℚ) := by
    rw [hc_q, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hEq : (orbitOut3 a b h).1 = c
    · simp only [hEq, ↓reduceIte, show Nat.factorial 3 = 6 by decide, Nat.cast_ofNat]; ring
    · simp [hEq]
  have hqc := congr_arg (fun q : ℚ => (q : ℂ)) hq
  simpa [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_sum] using hqc

lemma T3_mul (a b : Fin 92) :
    T3 a * T3 b = ((1 / 1296 : ℚ) : ℂ) • intLinComb T3 (mulTable3 a b) := by
  by_cases hc : isCanonPair3 a b = true
  · exact T3_mul_canon a b hc
  · have hadj_inv : ∀ x : Fin 92, adj3 (adj3 x) = x := by decide
    have hcanon_sym : isCanonPair3 (adj3 b) (adj3 a) = true := by
      simp only [isCanonPair3, decide_eq_true_eq, hadj_inv] at hc ⊢; omega
    have hmul_sym := T3_mul_canon (adj3 b) (adj3 a) hcanon_sym
    have hlhs : T3 a * T3 b = (T3 (adj3 b) * T3 (adj3 a))ᴴ := by
      rw [Matrix.conjTranspose_mul, T3_adj, T3_adj, hadj_inv, hadj_inv]
    rw [hlhs, hmul_sym, Matrix.conjTranspose_smul]
    have hstar : star (((1 / 1296 : ℚ) : ℂ)) = ((1 / 1296 : ℚ) : ℂ) := by
      simp only [Complex.star_def, map_ratCast]
    rw [hstar]
    congr 1
    have hmt : mulTable3 a b = (mulTable3 (adj3 b) (adj3 a)).map fun p => (adj3 p.1, p.2) := by
      simp only [mulTable3, hc, hcanon_sym, Bool.false_eq_true, ↓reduceIte]
    rw [hmt]
    induction (mulTable3 (adj3 b) (adj3 a)) with
    | nil => simp [intLinComb]
    | cons p rest ih =>
      simp only [intLinComb] at ih ⊢
      simp only [List.map_cons, List.foldr_cons, Matrix.conjTranspose_add,
        Matrix.conjTranspose_smul, ih, T3_adj, Complex.star_def, map_intCast]

lemma T3_canonical_4 :
    symOp 3 5 1 1 = T3 ⟨91, by omega⟩ ∧
    symOp 3 5 3 (Equiv.swap ⟨0, by omega⟩ ⟨6, by omega⟩) = T3 ⟨68, by omega⟩ ∧
    symOp 3 5 3 (Equiv.swap ⟨3, by omega⟩ ⟨7, by omega⟩) = T3 ⟨86, by omega⟩ ∧
    symOp 3 5 ((3 : ℚ) ^ 2) (Equiv.swap ⟨0, by omega⟩ ⟨6, by omega⟩ * Equiv.swap ⟨3, by omega⟩ ⟨7, by omega⟩) =
      T3 ⟨66, by omega⟩ ∧
    symOp 3 5 1 (swap01Perm 3) = T3 ⟨24, by omega⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact symOp3_eq_of_checkDoubleCosetEq 1 _ _ (by decide)
  · exact symOp3_eq_of_checkDoubleCosetEq 3 _ _ (by decide)
  · exact symOp3_eq_of_checkDoubleCosetEq 3 _ _ (by decide)
  · exact symOp3_eq_of_checkDoubleCosetEq 9 _ _ (by decide)
  · exact symOp3_eq_of_checkDoubleCosetEq 1 _ _ (by decide)



end LowDimK3

end Entanglement
