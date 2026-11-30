/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.ChoiSandwich
import Entanglement.SymPowerNat
import Entanglement.LowDimK3Mul0
import Entanglement.LowDimK3Mul1
import Entanglement.LowDimK3Mul2
import Entanglement.LowDimK3Reps0
import Entanglement.LowDimK3Reps1
import Entanglement.LowDimK3Reps2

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

def s3FwdArr : Array (Array Nat) := #[
  #[0, 1, 2],
  #[0, 2, 1],
  #[1, 0, 2],
  #[1, 2, 0],
  #[2, 0, 1],
  #[2, 1, 0]
]

def s3BwdArr : Array (Array Nat) := #[
  #[0, 1, 2],
  #[0, 2, 1],
  #[1, 0, 2],
  #[2, 0, 1],
  #[1, 2, 0],
  #[2, 1, 0]
]

def s3MulArr : Array (Array Nat) := #[
  #[0, 1, 2, 3, 4, 5],
  #[1, 0, 4, 5, 2, 3],
  #[2, 3, 0, 1, 5, 4],
  #[3, 2, 5, 4, 0, 1],
  #[4, 5, 1, 0, 3, 2],
  #[5, 4, 3, 2, 1, 0]
]

def repFwd3Arr : Array (Array Nat) := #[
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

def repBwd3Arr : Array (Array Nat) := #[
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

def scale3Arr : Array Nat := #[18, 18, 18, 6, 18, 9, 9, 9, 9, 3, 3, 18, 9, 9, 9, 9, 3, 3, 6, 3, 3, 3, 3, 1, 1, 6, 18, 18, 18, 18, 36, 36, 18, 18, 18, 18, 18, 18, 36, 36, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 9, 9, 9, 9, 9, 9, 9, 9, 3, 3, 18, 9, 9, 9, 9, 3, 3, 18, 9, 9, 18, 18, 9, 9, 9, 9, 18, 18, 18, 18, 18, 9, 9, 6, 3, 3, 3, 3, 1, 1]

def adj3Arr : Array Nat := #[0, 4, 11, 18, 1, 5, 12, 7, 14, 19, 21, 2, 6, 13, 8, 15, 20, 22, 3, 9, 16, 10, 17, 23, 24, 25, 29, 37, 45, 26, 30, 38, 32, 40, 46, 48, 50, 27, 31, 39, 33, 41, 47, 49, 51, 28, 34, 42, 35, 43, 36, 44, 52, 54, 53, 55, 56, 57, 58, 65, 60, 67, 72, 74, 76, 59, 66, 61, 68, 73, 75, 77, 62, 69, 63, 70, 64, 71, 78, 79, 81, 80, 82, 83, 84, 85, 86, 88, 87, 89, 90, 91]

def ptSwap3Arr : Array Nat := #[78, 47, 46, 18, 42, 13, 12, 52, 53, 19, 20, 34, 6, 5, 54, 55, 21, 22, 3, 9, 10, 16, 17, 23, 24, 85, 73, 72, 45, 69, 39, 38, 79, 80, 11, 48, 49, 62, 31, 30, 81, 82, 4, 50, 51, 28, 2, 1, 35, 36, 43, 44, 7, 8, 14, 15, 56, 57, 66, 65, 86, 87, 37, 74, 75, 59, 58, 88, 89, 29, 76, 77, 27, 26, 63, 64, 70, 71, 0, 32, 33, 40, 41, 83, 84, 25, 60, 61, 67, 68, 90, 91]

def contKey3Arr : Array Nat := #[358629440, 361762880, 361775120, 364908560, 559169600, 562303040, 562315280, 563086400, 563101700, 566232080, 566235140, 609304640, 612438080, 612450320, 613417280, 613433345, 616562960, 616566785, 809844800, 813761600, 813776900, 813957440, 813973505, 817889540, 817890305, 1160790080, 1163923520, 1163935760, 1167069200, 1361330240, 1364463680, 1364475920, 1365247040, 1365262340, 1367609360, 1368392720, 1368395780, 1411465280, 1414598720, 1414610960, 1415577920, 1415593985, 1417744400, 1418723600, 1418727425, 1612005440, 1615138880, 1615151120, 1615922240, 1615937540, 1616118080, 1616134145, 1619067920, 1619070980, 1619263760, 1619267585, 1620050180, 1620050945, 2166624320, 2166636560, 2167407680, 2167422980, 2169770000, 2170553360, 2170556420, 2216759360, 2216771600, 2217738560, 2217754625, 2219905040, 2220884240, 2220888065, 2417299520, 2417311760, 2418082880, 2418098180, 2418278720, 2418294785, 2420445200, 2421228560, 2421231620, 2421424400, 2421428225, 2422210820, 2422211585, 3222605840, 3223389200, 3223392260, 3223585040, 3223588865, 3224371460, 3224372225]

def rStab3Arr : Array (Array Nat) := #[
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

def lStab3Arr : Array (Array Nat) := #[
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
      intro i hi h0 h1 h2; rw [hi]; ext x; fin_cases x <;> first | exact congr_arg Fin.val h0 | exact congr_arg Fin.val h1 | exact congr_arg Fin.val h2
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

def checkDoubleCosetEq3 (π1 π2 : Equiv.Perm (Fin 8)) : Bool :=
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

lemma symOp3_eq_of_checkDoubleCosetEq (s : ℚ) (π1 π2 : Equiv.Perm (Fin 8))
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


/-! ### Stabilizer Verification & On-The-Fly Orbit Representatives -/

def unpackQuad (code : Nat) : Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
  (⟨(code / 216) % 6, by omega⟩, ⟨(code / 36) % 6, by omega⟩,
   ⟨(code / 6) % 6, by omega⟩, ⟨code % 6, by omega⟩)

def checkRStabAll : Bool :=
  (List.finRange 92).all fun a =>
    (rStab3Arr.getD a.1 #[]).toList.all fun code =>
      let (r0, r1, u0, u1) := unpackQuad code
      isRStab (repPerm3 a) (s3Perm r0) (s3Perm r1) (s3Perm u0) (s3Perm u1)

def checkLStabAll : Bool :=
  (List.finRange 92).all fun b =>
    (lStab3Arr.getD b.1 #[]).toList.all fun code =>
      let (l0, l1, v0, v1) := unpackQuad code
      isLStab (repPerm3 b) (s3Perm l0) (s3Perm l1) (s3Perm v0) (s3Perm v1)

lemma rStab3_ok : checkRStabAll = true := by decide
lemma lStab3_ok : checkLStabAll = true := by decide


def isCanonPair3 (a b : Fin 92) : Bool :=
  a.1 * 92 + b.1 ≤ (adj3 b).1 * 92 + (adj3 a).1

def unpackRep3 (code : Nat) : Fin 36 × Fin 92 × ℕ × ℕ :=
  let mult := code % 37
  let q1 := code / 37
  let L := q1 % 9
  let q2 := q1 / 9
  let c := q2 % 92
  let h := q2 / 92
  (if hh : h < 36 then ⟨h, hh⟩ else 0,
   if hc : c < 92 then ⟨c, hc⟩ else 0,
   L, mult)

def canonRepsRaw3 (a b : Fin 92) : Array Nat :=
  if a.1 < 25 then (canonReps3Part0.getD a.1 #[]).getD b.1 #[]
  else if a.1 < 50 then (canonReps3Part1.getD (a.1 - 25) #[]).getD b.1 #[]
  else (canonReps3Part2.getD (a.1 - 50) #[]).getD b.1 #[]

def pow2Arr36 : Array Nat := #[
  1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048,
  4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608,
  16777216, 33554432, 67108864, 134217728, 268435456, 536870912, 1073741824, 2147483648,
  4294967296, 8589934592, 17179869184, 34359738368
]

def getBit36 (m i : Nat) : Bool := (m / pow2Arr36.getD i 1) % 2 == 1

def setBit36 (m i : Nat) : Nat :=
  let p := pow2Arr36.getD i 1
  if (m / p) % 2 == 0 then m + p else m

def orbitMask3 (a b : Fin 92) (hRep : Fin 36) : Nat :=
  let h0 : Fin 6 := ⟨hRep.1 / 6, by omega⟩
  let h1 : Fin 6 := ⟨hRep.1 % 6, by omega⟩
  (rStab3Arr.getD a.1 #[]).toList.foldl (fun acc rc =>
    let (r0, r1, _, _) := unpackQuad rc
    let hr0 := s3Mul h0 r0
    let rh1 := s3Mul r1 h1
    (lStab3Arr.getD b.1 #[]).toList.foldl (fun acc2 lc =>
      let (l0, l1, _, _) := unpackQuad lc
      let t := (s3Mul l0 hr0).1 * 6 + (s3Mul rh1 l1).1
      setBit36 acc2 t) acc) 0

def checkDisjAndCount36Aux (acc m : Nat) : Nat → Nat → Bool
  | 0, cnt => cnt == 0
  | n + 1, cnt =>
    let p := pow2Arr36.getD n 1
    let bm := (m / p) % 2
    if bm == 1 then
      if (acc / p) % 2 == 1 then false
      else if cnt == 0 then false
      else checkDisjAndCount36Aux acc m n (cnt - 1)
    else checkDisjAndCount36Aux acc m n cnt

def checkOrbitMasks3 (a b : Fin 92) (acc : Nat) : List Nat → Bool
  | [] => acc == 68719476735
  | code :: rest =>
    let (hRep, _, _, mult) := unpackRep3 code
    let m := orbitMask3 a b hRep
    checkDisjAndCount36Aux acc m 36 mult && checkOrbitMasks3 a b (acc + m) rest

def orbitRepCode3 (a b : Fin 92) (h : Fin 36) : Nat :=
  ((canonRepsRaw3 a b).toList.find? (fun code => getBit36 (orbitMask3 a b (unpackRep3 code).1) h.1)).getD 0

def orbitOut3 (a b : Fin 92) (h : Fin 36) : Fin 92 × ℕ :=
  let (_, c, L, _) := unpackRep3 (orbitRepCode3 a b h)
  (c, L)

def unpackMul3 (code : Nat) : Fin 92 × ℤ :=
  let c := code % 92
  (if h : c < 92 then ⟨c, h⟩ else 0, ((code / 92 : Nat) : ℤ))

def mkIntVec3 (l : List (Nat × ℤ)) : List (Fin 92 × ℤ) :=
  l.map fun p => (if h : p.1 < 92 then ⟨p.1, h⟩ else 0, p.2)

def mulRawCanon3 (a b : Fin 92) : Array Nat :=
  if a.1 < 31 then (mulRows3Part0.getD a.1 #[]).getD b.1 #[]
  else if a.1 < 62 then (mulRows3Part1.getD (a.1 - 31) #[]).getD b.1 #[]
  else (mulRows3Part2.getD (a.1 - 62) #[]).getD b.1 #[]

def mulTable3 (a b : Fin 92) : List (Fin 92 × ℤ) :=
  if isCanonPair3 a b then
    (mulRawCanon3 a b).toList.map unpackMul3
  else
    ((mulRawCanon3 (adj3 b) (adj3 a)).toList.map unpackMul3).map fun p => (adj3 p.1, p.2)

def s3FwdPack : Array Nat := #[136, 80, 129, 17, 66, 10]
def s3BwdPack : Array Nat := #[136, 80, 129, 66, 17, 10]
def repFwd3Pack : Array Nat := #[
  4637171, 5640691, 11145715, 11604467, 4674019, 5706211, 11211235, 5935587, 13275619, 12128739,
  13963747, 4706723, 5738915, 11243939, 6197667, 15372707, 12390819, 16060835, 4710755, 6000995,
  13341027, 6230371, 15405411, 14487907, 16322915, 4638704, 5649392, 11154416, 11641840, 4676056,
  5719000, 11224024, 5948376, 13288408, 11740120, 12198872, 14033880, 4708760, 5751704, 11256728,
  6210456, 15385496, 11772824, 12460952, 16130968, 4713240, 5759768, 11264792, 6017816, 13357848,
  6247192, 15422232, 12296984, 14131992, 12526360, 16196376, 14590744, 16425752, 5720008, 11225032,
  5949384, 13289416, 11744712, 12203464, 14038472, 5752712, 11257736, 6211464, 15386504, 11777416,
  12465544, 16135560, 5761224, 11266248, 6019272, 13359304, 6248648, 15423688, 11789512, 12305608,
  14140616, 12534984, 16205000, 14599368, 16434376, 11789960, 12306056, 14141064, 12535432, 16205448,
  14599816, 16434824
]
def repBwd3Pack : Array Nat := #[
  4637171, 4674019, 4706723, 4710755, 5640691, 5706211, 5738915, 5935587, 6197667, 6000995,
  6230371, 11145715, 11211235, 11243939, 13275619, 15372707, 13341027, 15405411, 11604467, 12128739,
  12390819, 13963747, 16060835, 14487907, 16322915, 4638704, 4676056, 4708760, 4713240, 5649392,
  5719000, 5751704, 5948376, 6210456, 5759768, 6017816, 6247192, 11154416, 11224024, 11256728,
  13288408, 15385496, 11264792, 13357848, 15422232, 11641840, 11740120, 11772824, 12198872, 12460952,
  14033880, 16130968, 12296984, 12526360, 14131992, 16196376, 14590744, 16425752, 5720008, 5752712,
  5949384, 6211464, 5761224, 6019272, 6248648, 11225032, 11257736, 13289416, 15386504, 11266248,
  13359304, 15423688, 11744712, 11777416, 12203464, 12465544, 14038472, 16135560, 11789512, 12305608,
  12534984, 14140616, 16205000, 14599368, 16434376, 11789960, 12306056, 12535432, 14141064, 16205448,
  14599816, 16434824
]

lemma s3FwdPack_eq (i : Fin 6) (x : Fin 3) :
    pGet3 (s3FwdPack.getD i.1 0) x.1 = (s3Perm i x).1 := by revert i x; decide

lemma s3BwdPack_eq (i : Fin 6) (x : Fin 3) :
    pGet3 (s3BwdPack.getD i.1 0) x.1 = ((s3Perm i)⁻¹ x).1 := by revert i x; decide

lemma repFwd3Pack_eq (a : Fin 92) (x : Fin 8) :
    pGet3 (repFwd3Pack.getD a.1 0) x.1 = (repPerm3 a x).1 := by revert a x; decide

lemma repBwd3Pack_eq (a : Fin 92) (x : Fin 8) :
    pGet3 (repBwd3Pack.getD a.1 0) x.1 = ((repPerm3 a)⁻¹ x).1 := by revert a x; decide

def accumLhs3 (sa sb : ℕ) (reps : List ℕ) : Array ℕ :=
  reps.foldl (fun arr code =>
    let (_, c0, L0, m0) := unpackRep3 code
    let sc := scale3Arr.getD c0.1 1
    let v := m0 * ((36 * sa * sb * (5 ^ L0)) / sc)
    arr.setIfInBounds c0.1 (arr.getD c0.1 0 + v)) (Array.replicate 92 0)

def accumRhs3 (muls : List ℕ) : Array ℕ :=
  muls.foldl (fun arr code =>
    let c0 := code % 92
    let v := code / 92
    arr.setIfInBounds c0 (arr.getD c0 0 + v)) (Array.replicate 92 0)

def verifyCanonRow3 (a : Fin 92) : Bool :=
  let sa := scale3Arr.getD a.1 1
  (List.finRange 92).all fun b =>
    if isCanonPair3 a b then
      let sb := scale3Arr.getD b.1 1
      let okReps := (canonRepsRaw3 a b).toList.all fun code =>
        let (hRep, c, L, _) := unpackRep3 code
        verifySingleHStepNat 3 6 s3FwdPack s3BwdPack repFwd3Pack repBwd3Pack
          a.1 b.1 c.1 (hRep.1 / 6) (hRep.1 % 6) L
      let okPart := checkOrbitMasks3 a b 0 (canonRepsRaw3 a b).toList
      let lhsArr := accumLhs3 sa sb (canonRepsRaw3 a b).toList
      let rhsArr := accumRhs3 (mulRawCanon3 a b).toList
      let okSum := allRange 92 (fun c => lhsArr.getD c 0 == rhsArr.getD c 0)
      okReps && okPart && okSum
    else true

def ptSwap3WitArr : Array Nat := #[882, 660, 660, 0, 456, 0, 0, 672, 672, 0, 0, 456, 0, 0, 672, 672, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 866, 866, 651, 90, 518, 518, 956, 956, 75, 735, 735, 90, 518, 518, 956, 956, 75, 735, 735, 168, 146, 146, 602, 602, 602, 602, 147, 147, 147, 147, 819, 819, 0, 0, 0, 0, 436, 868, 868, 0, 0, 0, 0, 436, 868, 868, 120, 120, 126, 126, 126, 126, 112, 556, 556, 556, 556, 994, 994, 0, 0, 0, 0, 0, 0, 0]

private lemma ptSwap3_scale_ok (a : Fin 92) : scale3 a = scale3 (ptSwap3 a) := by
  revert a; decide

set_option maxHeartbeats 4000000 in
private lemma ptSwap3_dc_ok (a : Fin 92) :
    checkDoubleCosetWitNat 3 6 s3FwdPack
      (conjSwap01Pack 3 (repFwd3Pack.getD a.1 0))
      (repFwd3Pack.getD (ptSwap3 a).1 0)
      (ptSwap3WitArr.getD a.1 0) = true := by
  revert a; decide

lemma T3_ptSwap (a : Fin 92) :
    (partialTransposeIn ((T3 a).submatrix (eKFin 3 5) (eKFin 3 5))).submatrix
      (swapInEquiv 3 5) (swapInEquiv 3 5) =
    (T3 (ptSwap3 a)).submatrix (eKFin 3 5) (eKFin 3 5) := by
  have h1 : (partialTransposeIn ((symOp 3 5 (scale3 a) (repPerm3 a)).submatrix
        (eKFin 3 5) (eKFin 3 5))).submatrix (swapInEquiv 3 5) (swapInEquiv 3 5) =
      (symOp 3 5 (scale3 a) (swap01Perm 3 * repPerm3 a * swap01Perm 3)).submatrix
        (eKFin 3 5) (eKFin 3 5) :=
    partialTransposeIn_conj_symOp 3 5 (scale3 a) (repPerm3 a)
  have h2 : symOp 3 5 (scale3 (ptSwap3 a)) (swap01Perm 3 * repPerm3 a * swap01Perm 3) =
      symOp 3 5 (scale3 (ptSwap3 a)) (repPerm3 (ptSwap3 a)) :=
    symOp_eq_of_checkDoubleCosetWitNat (k := 3) (d := 5) (M := 6) (Nat.zero_lt_succ 5)
      (scale3 (ptSwap3 a)) s3Perm s3FwdPack s3FwdPack_eq
      (swap01Perm 3 * repPerm3 a * swap01Perm 3) (repPerm3 (ptSwap3 a))
      (conjSwap01Pack 3 (repFwd3Pack.getD a.1 0)) (repFwd3Pack.getD (ptSwap3 a).1 0)
      (ptSwap3WitArr.getD a.1 0)
      (conjSwap01Pack_eq (k := 3) (by omega) (repPerm3 a) (repFwd3Pack.getD a.1 0) (repFwd3Pack_eq a))
      (repFwd3Pack_eq (ptSwap3 a)) (ptSwap3_dc_ok a)
  have h3 : symOp 3 5 (scale3 a) (swap01Perm 3 * repPerm3 a * swap01Perm 3) =
      symOp 3 5 (scale3 (ptSwap3 a)) (repPerm3 (ptSwap3 a)) :=
    (congrArg (fun s => symOp 3 5 s (swap01Perm 3 * repPerm3 a * swap01Perm 3)) (ptSwap3_scale_ok a)).trans h2
  exact h1.trans (congrArg (fun (M : Matrix (Fin (2 * 3 + 2) → Fin 5) (Fin (2 * 3 + 2) → Fin 5) ℂ) =>
    M.submatrix (eKFin 3 5) (eKFin 3 5)) h3)

end LowDimK3

end Entanglement
