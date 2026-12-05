/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK8Types
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace Entanglement.LowDimK8

def B64 : Nat := Nat.pow 2 64
def B44 : Nat := Nat.pow 2 44

def packedValidB : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, x =>
    if x == 0 then true
    else ((x % P48) % 512 < 262) && packedValidB fuel (x / P48)

def rowValidB : List Nat → Bool
  | [] => true
  | p :: ps => packedValidB 130 p && rowValidB ps

def chunkValidB : List (List Nat) → Bool
  | [] => true
  | r :: rs => rowValidB r && chunkValidB rs

def addRowPack (pow : Pow33) : List Nat → Acc8 → Acc8
  | [], acc => acc
  | p :: ps, acc => addRowPack pow ps (addPackedPos pow 1 130 p acc)

def addChunkPack (pow : Pow33) : List (List Nat) → Acc8 → Acc8
  | [], acc => acc
  | r :: rs, acc => addChunkPack pow rs (addRowPack pow r acc)

def addChunksPack (pow : Pow33) : List (List (List Nat)) → Acc8 → Acc8
  | [], acc => acc
  | ch :: chs, acc => addChunksPack pow chs (addChunkPack pow ch acc)

def getPosB64 (pow : Pow33) (a : Acc8) (ci : Nat) : Nat :=
  let l := ci / 33
  let s := pow.get (ci % 33)
  let limb :=
    if l ≤ 3 then
      if l ≤ 1 then if l ≤ 0 then a.p0 else a.p1
      else if l ≤ 2 then a.p2 else a.p3
    else
      if l ≤ 5 then if l ≤ 4 then a.p4 else a.p5
      else if l ≤ 6 then a.p6 else a.p7
  (limb / s) % B64

def checkPackBound (pow : Pow33) (a : Acc8) (bound : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => (getPosB64 pow a n < bound) && checkPackBound pow a bound n

end Entanglement.LowDimK8
