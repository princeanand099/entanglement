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
import Entanglement.LowDimK3Wit0
import Entanglement.LowDimK3Wit1
import Entanglement.LowDimK3Wit2

/-!
# Section 6: `k = 3`, `d = 5` Symmetric-Power Algebra (`N = 92`)

Defines the `N = 92` double-coset basis `T3 a`, verifies adjoints, PT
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

def adj3Big : Nat := 52301879600965792459911896275442464077016181451167402009525527426471950733462185201659349861065250194739926371575027307116677874609140581587663170252268526662843125912943278814392552092034318848

def adj3 (a : Fin 92) : Fin 92 :=
  (if a.1 < 46 then (if a.1 < 23 then (if a.1 < 11 then (if a.1 < 5 then (if a.1 < 2 then (if a.1 < 1 then ⟨0, by omega⟩ else ⟨4, by omega⟩) else (if a.1 < 3 then ⟨11, by omega⟩ else (if a.1 < 4 then ⟨18, by omega⟩ else ⟨1, by omega⟩))) else (if a.1 < 8 then (if a.1 < 6 then ⟨5, by omega⟩ else (if a.1 < 7 then ⟨12, by omega⟩ else ⟨7, by omega⟩)) else (if a.1 < 9 then ⟨14, by omega⟩ else (if a.1 < 10 then ⟨19, by omega⟩ else ⟨21, by omega⟩)))) else (if a.1 < 17 then (if a.1 < 14 then (if a.1 < 12 then ⟨2, by omega⟩ else (if a.1 < 13 then ⟨6, by omega⟩ else ⟨13, by omega⟩)) else (if a.1 < 15 then ⟨8, by omega⟩ else (if a.1 < 16 then ⟨15, by omega⟩ else ⟨20, by omega⟩))) else (if a.1 < 20 then (if a.1 < 18 then ⟨22, by omega⟩ else (if a.1 < 19 then ⟨3, by omega⟩ else ⟨9, by omega⟩)) else (if a.1 < 21 then ⟨16, by omega⟩ else (if a.1 < 22 then ⟨10, by omega⟩ else ⟨17, by omega⟩))))) else (if a.1 < 34 then (if a.1 < 28 then (if a.1 < 25 then (if a.1 < 24 then ⟨23, by omega⟩ else ⟨24, by omega⟩) else (if a.1 < 26 then ⟨25, by omega⟩ else (if a.1 < 27 then ⟨29, by omega⟩ else ⟨37, by omega⟩))) else (if a.1 < 31 then (if a.1 < 29 then ⟨45, by omega⟩ else (if a.1 < 30 then ⟨26, by omega⟩ else ⟨30, by omega⟩)) else (if a.1 < 32 then ⟨38, by omega⟩ else (if a.1 < 33 then ⟨32, by omega⟩ else ⟨40, by omega⟩)))) else (if a.1 < 40 then (if a.1 < 37 then (if a.1 < 35 then ⟨46, by omega⟩ else (if a.1 < 36 then ⟨48, by omega⟩ else ⟨50, by omega⟩)) else (if a.1 < 38 then ⟨27, by omega⟩ else (if a.1 < 39 then ⟨31, by omega⟩ else ⟨39, by omega⟩))) else (if a.1 < 43 then (if a.1 < 41 then ⟨33, by omega⟩ else (if a.1 < 42 then ⟨41, by omega⟩ else ⟨47, by omega⟩)) else (if a.1 < 44 then ⟨49, by omega⟩ else (if a.1 < 45 then ⟨51, by omega⟩ else ⟨28, by omega⟩)))))) else (if a.1 < 69 then (if a.1 < 57 then (if a.1 < 51 then (if a.1 < 48 then (if a.1 < 47 then ⟨34, by omega⟩ else ⟨42, by omega⟩) else (if a.1 < 49 then ⟨35, by omega⟩ else (if a.1 < 50 then ⟨43, by omega⟩ else ⟨36, by omega⟩))) else (if a.1 < 54 then (if a.1 < 52 then ⟨44, by omega⟩ else (if a.1 < 53 then ⟨52, by omega⟩ else ⟨54, by omega⟩)) else (if a.1 < 55 then ⟨53, by omega⟩ else (if a.1 < 56 then ⟨55, by omega⟩ else ⟨56, by omega⟩)))) else (if a.1 < 63 then (if a.1 < 60 then (if a.1 < 58 then ⟨57, by omega⟩ else (if a.1 < 59 then ⟨58, by omega⟩ else ⟨65, by omega⟩)) else (if a.1 < 61 then ⟨60, by omega⟩ else (if a.1 < 62 then ⟨67, by omega⟩ else ⟨72, by omega⟩))) else (if a.1 < 66 then (if a.1 < 64 then ⟨74, by omega⟩ else (if a.1 < 65 then ⟨76, by omega⟩ else ⟨59, by omega⟩)) else (if a.1 < 67 then ⟨66, by omega⟩ else (if a.1 < 68 then ⟨61, by omega⟩ else ⟨68, by omega⟩))))) else (if a.1 < 80 then (if a.1 < 74 then (if a.1 < 71 then (if a.1 < 70 then ⟨73, by omega⟩ else ⟨75, by omega⟩) else (if a.1 < 72 then ⟨77, by omega⟩ else (if a.1 < 73 then ⟨62, by omega⟩ else ⟨69, by omega⟩))) else (if a.1 < 77 then (if a.1 < 75 then ⟨63, by omega⟩ else (if a.1 < 76 then ⟨70, by omega⟩ else ⟨64, by omega⟩)) else (if a.1 < 78 then ⟨71, by omega⟩ else (if a.1 < 79 then ⟨78, by omega⟩ else ⟨79, by omega⟩)))) else (if a.1 < 86 then (if a.1 < 83 then (if a.1 < 81 then ⟨81, by omega⟩ else (if a.1 < 82 then ⟨80, by omega⟩ else ⟨82, by omega⟩)) else (if a.1 < 84 then ⟨83, by omega⟩ else (if a.1 < 85 then ⟨84, by omega⟩ else ⟨85, by omega⟩))) else (if a.1 < 89 then (if a.1 < 87 then ⟨86, by omega⟩ else (if a.1 < 88 then ⟨88, by omega⟩ else ⟨87, by omega⟩)) else (if a.1 < 90 then ⟨89, by omega⟩ else (if a.1 < 91 then ⟨90, by omega⟩ else ⟨91, by omega⟩)))))))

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

def canonWitRaw3 (a b : Fin 92) : Nat :=
  if a.1 < 31 then (canonWit3Part0.getD a.1 #[]).getD b.1 0
  else if a.1 < 62 then (canonWit3Part1.getD (a.1 - 31) #[]).getD b.1 0
  else (canonWit3Part2.getD (a.1 - 62) #[]).getD b.1 0

def canonRepsRaw3 (a b : Fin 92) : Array Nat :=
  if a.1 < 25 then (canonReps3Part0.getD a.1 #[]).getD b.1 #[]
  else if a.1 < 50 then (canonReps3Part1.getD (a.1 - 25) #[]).getD b.1 #[]
  else (canonReps3Part2.getD (a.1 - 50) #[]).getD b.1 #[]

def getBit36 (m i : Nat) : Bool := (m / 2 ^ i) % 2 == 1

def setBit36 (m i : Nat) : Nat :=
  let p := 2 ^ i
  if (m / p) % 2 == 0 then m + p else m

def s3MulPack : Nat := 6622109294235548718800921085576

def s3MulNat (i j : Nat) : Nat := (s3MulPack / 8 ^ (i * 6 + j)) % 8

lemma s3MulNat_eq (i j : Fin 6) : s3MulNat i.1 j.1 = (s3Mul i j).1 := by
  revert i j; decide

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

def orbitMask3Fast (rStab lStab : List Nat) (hRep : Nat) : Nat :=
  let h0 := hRep / 6
  let h1 := hRep % 6
  rStab.foldl (fun acc rc =>
    let r0 := (rc / 216) % 6
    let r1 := (rc / 36) % 6
    let hr0 := s3MulNat h0 r0
    let rh1 := s3MulNat r1 h1
    lStab.foldl (fun acc2 lc =>
      let l0 := (lc / 216) % 6
      let l1 := (lc / 36) % 6
      let t := s3MulNat l0 hr0 * 6 + s3MulNat rh1 l1
      setBit36 acc2 t) acc) 0

def checkDisjAndCount36Aux : Nat → Nat → Nat → Nat → Bool
  | _, _, 0, cnt => cnt == 0
  | acc, m, n + 1, cnt =>
    if m % 2 == 1 then
      if acc % 2 == 1 then false
      else if cnt == 0 then false
      else checkDisjAndCount36Aux (acc / 2) (m / 2) n (cnt - 1)
    else checkDisjAndCount36Aux (acc / 2) (m / 2) n cnt

def checkOrbitMasks3Fast (rStab lStab : List Nat) (acc : Nat) : List Nat → Bool
  | [] => acc == 68719476735
  | code :: rest =>
    let (hRep, _, _, mult) := unpackRep3 code
    let m := orbitMask3Fast rStab lStab hRep.1
    checkDisjAndCount36Aux acc m 36 mult && checkOrbitMasks3Fast rStab lStab (acc + m) rest

def checkOrbitMasks3 (a b : Fin 92) (acc : Nat) (l : List Nat) : Bool :=
  checkOrbitMasks3Fast (rStab3Arr.getD a.1 #[]).toList (lStab3Arr.getD b.1 #[]).toList acc l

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

def listGetD {α : Type*} (d : α) : List α → ℕ → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetD d xs n

def mulRawCanon3 (a b : Fin 92) : Array Nat :=
  let row :=
    if a.1 < 31 then listGetD #[] mulRows3Part0.toList a.1
    else if a.1 < 62 then listGetD #[] mulRows3Part1.toList (a.1 - 31)
    else listGetD #[] mulRows3Part2.toList (a.1 - 62)
  listGetD #[] row.toList b.1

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

def repFwd3Big : Nat := 46267454945569318218031278809728108550191547625141059430883162285862399365808672549813609315287598273332092375610284613973650023379490442553757035671625494500993958430891637097712561584314477260290667299739998650132328789984372558372810238919097246209347666474680116240144642550497242411948306502665610529838122005760834935733117249718551474264234124180990774326006963791660910023105427359376042609741901321438612784014862450115983859742149068805797657733119157823313867220883427343115078165130861176280955465083233938125034900445610894562366471215659133958391078689910540595644961584704285110399758260646695816171984776368839389202936940642294456774586229938635251
def repBwd3Big : Nat := 46267454945569318218032235996815835890306902235713110780154465537522154719063113771900101509491849302057540997039224706399836469043235958474268392478609596975577771223961921111093893345032973789378982979169763619938818183224508240989205408120249904194199549676959379093846088101904443220311397193920065042733171294860126966189469803757307212528803122212999130995503840047580109111238796055521087372703938593325191404701103347533002546620788051285216144141364109650106186216084310700513401906091484790341379008920881943881927817344927200218500495025822280328545634256466765523297099939997417437276600105892480988386961982506964253192539372694543738691462512240935411
def scale3Big : Nat := 234114904518794492430470348558901482833891936787744619803717059426715168006100188999522573702990494855135444971246268382658764575285170314655282799632285773629826194

def repFwd3Nat (c : Nat) : Nat := (repFwd3Big / 16777216 ^ c) % 16777216
def repBwd3Nat (c : Nat) : Nat := (repBwd3Big / 16777216 ^ c) % 16777216
def scale3Nat (c : Nat) : Nat := (scale3Big / 64 ^ c) % 64

lemma repFwd3Nat_eq (c : Fin 92) : repFwd3Nat c.1 = repFwd3Pack.getD c.1 0 := by revert c; decide
lemma repBwd3Nat_eq (c : Fin 92) : repBwd3Nat c.1 = repBwd3Pack.getD c.1 0 := by revert c; decide
lemma scale3Nat_eq (c : Fin 92) : scale3Nat c.1 = scale3Arr.getD c.1 1 := by revert c; decide

def polyBase3 : Nat := 1099511627776

def accumLhs3 (sa sb : ℕ) (reps : List ℕ) : ℕ :=
  reps.foldl (fun acc code =>
    let (_, c0, L0, m0) := unpackRep3 code
    let sc := scale3Nat c0.1
    let v := m0 * ((36 * sa * sb * (5 ^ L0)) / sc)
    acc + v * polyBase3 ^ c0.1) 0

def accumRhs3 (muls : List ℕ) : ℕ :=
  muls.foldl (fun acc code =>
    let c0 := code % 92
    let v := code / 92
    acc + v * polyBase3 ^ c0) 0

def checkRepsWit3 (p1f p1b pbf pbb : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | code :: rest, w =>
    let (hRep, c, L, _) := unpackRep3 code
    verifySingleHStepWitNat 3 6 s3FwdPack s3BwdPack p1f p1b pbf pbb
      (repFwd3Nat c.1) (repBwd3Nat c.1) (hRep.1 / 6) (hRep.1 % 6) L (w % 1296) &&
    checkRepsWit3 p1f p1b pbf pbb rest (w / 1296)

def verifyCanonRow3 (a : Fin 92) : Bool :=
  let sa := scale3Nat a.1
  let p1f := repFwd3Nat a.1
  let p1b := repBwd3Nat a.1
  let rStab := (rStab3Arr.getD a.1 #[]).toList
  (List.finRange 92).all fun b =>
    if isCanonPair3 a b then
      let sb := scale3Nat b.1
      let pbf := repFwd3Nat b.1
      let pbb := repBwd3Nat b.1
      let lStab := (lStab3Arr.getD b.1 #[]).toList
      let reps := (canonRepsRaw3 a b).toList
      let muls := (mulRawCanon3 a b).toList
      let okReps := checkRepsWit3 p1f p1b pbf pbb reps (canonWitRaw3 a b)
      let okPart := checkOrbitMasks3Fast rStab lStab 0 reps
      let okBnd := decide (muls.foldl (fun acc code => acc + code / 92) 0 < polyBase3)
      let okSum := okBnd && (accumLhs3 sa sb reps == accumRhs3 muls)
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
