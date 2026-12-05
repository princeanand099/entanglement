/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace Entanglement.LowDimK8

def B416 : Nat := Nat.pow 2 416
def P48 : Nat := 281474976710656

structure Pow33 where
  p0 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat
  p5 : Nat
  p6 : Nat
  p7 : Nat
  p8 : Nat
  p9 : Nat
  p10 : Nat
  p11 : Nat
  p12 : Nat
  p13 : Nat
  p14 : Nat
  p15 : Nat
  p16 : Nat
  p17 : Nat
  p18 : Nat
  p19 : Nat
  p20 : Nat
  p21 : Nat
  p22 : Nat
  p23 : Nat
  p24 : Nat
  p25 : Nat
  p26 : Nat
  p27 : Nat
  p28 : Nat
  p29 : Nat
  p30 : Nat
  p31 : Nat
  p32 : Nat

def mkPow33 (b : Nat) : Pow33 :=
  let p0 := 1
  let p1 := p0 * b
  let p2 := p1 * b
  let p3 := p2 * b
  let p4 := p3 * b
  let p5 := p4 * b
  let p6 := p5 * b
  let p7 := p6 * b
  let p8 := p7 * b
  let p9 := p8 * b
  let p10 := p9 * b
  let p11 := p10 * b
  let p12 := p11 * b
  let p13 := p12 * b
  let p14 := p13 * b
  let p15 := p14 * b
  let p16 := p15 * b
  let p17 := p16 * b
  let p18 := p17 * b
  let p19 := p18 * b
  let p20 := p19 * b
  let p21 := p20 * b
  let p22 := p21 * b
  let p23 := p22 * b
  let p24 := p23 * b
  let p25 := p24 * b
  let p26 := p25 * b
  let p27 := p26 * b
  let p28 := p27 * b
  let p29 := p28 * b
  let p30 := p29 * b
  let p31 := p30 * b
  let p32 := p31 * b
  ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32⟩

def Pow33.get (p : Pow33) (r : Nat) : Nat :=
  if r ≤ 16 then if r ≤ 8 then if r ≤ 4 then if r ≤ 2 then if r ≤ 1 then if r ≤ 0 then p.p0 else p.p1 else p.p2 else if
  r ≤ 3 then p.p3 else p.p4 else if r ≤ 6 then if r ≤ 5 then p.p5 else p.p6 else if r ≤ 7 then p.p7 else p.p8 else if r
  ≤ 12 then if r ≤ 10 then if r ≤ 9 then p.p9 else p.p10 else if r ≤ 11 then p.p11 else p.p12 else if r ≤ 14 then if r ≤
  13 then p.p13 else p.p14 else if r ≤ 15 then p.p15 else p.p16 else if r ≤ 24 then if r ≤ 20 then if r ≤ 18 then if r ≤
  17 then p.p17 else p.p18 else if r ≤ 19 then p.p19 else p.p20 else if r ≤ 22 then if r ≤ 21 then p.p21 else p.p22 else
  if r ≤ 23 then p.p23 else p.p24 else if r ≤ 28 then if r ≤ 26 then if r ≤ 25 then p.p25 else p.p26 else if r ≤ 27 then
  p.p27 else p.p28 else if r ≤ 30 then if r ≤ 29 then p.p29 else p.p30 else if r ≤ 31 then p.p31 else p.p32

structure Acc8 where
  p0 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat
  p5 : Nat
  p6 : Nat
  p7 : Nat
  n0 : Nat
  n1 : Nat
  n2 : Nat
  n3 : Nat
  n4 : Nat
  n5 : Nat
  n6 : Nat
  n7 : Nat
  deriving DecidableEq

def Acc8.zero : Acc8 := ⟨0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0⟩

def Acc8.add (a b : Acc8) : Acc8 :=
  ⟨a.p0 + b.p0, a.p1 + b.p1, a.p2 + b.p2, a.p3 + b.p3,
   a.p4 + b.p4, a.p5 + b.p5, a.p6 + b.p6, a.p7 + b.p7,
   a.n0 + b.n0, a.n1 + b.n1, a.n2 + b.n2, a.n3 + b.n3,
   a.n4 + b.n4, a.n5 + b.n5, a.n6 + b.n6, a.n7 + b.n7⟩

def Acc8.addPos (pow : Pow33) (a : Acc8) (ci x : Nat) : Acc8 :=
  let v := x * pow.get (ci % 33)
  let l := ci / 33
  if l ≤ 3 then
    if l ≤ 1 then
      if l ≤ 0 then
        { a with p0 := a.p0 + v }
      else
        { a with p1 := a.p1 + v }
    else
      if l ≤ 2 then
        { a with p2 := a.p2 + v }
      else
        { a with p3 := a.p3 + v }
  else
    if l ≤ 5 then
      if l ≤ 4 then
        { a with p4 := a.p4 + v }
      else
        { a with p5 := a.p5 + v }
    else
      if l ≤ 6 then
        { a with p6 := a.p6 + v }
      else
        { a with p7 := a.p7 + v }

def Acc8.addNeg (pow : Pow33) (a : Acc8) (ci x : Nat) : Acc8 :=
  let v := x * pow.get (ci % 33)
  let l := ci / 33
  if l ≤ 3 then
    if l ≤ 1 then
      if l ≤ 0 then
        { a with n0 := a.n0 + v }
      else
        { a with n1 := a.n1 + v }
    else
      if l ≤ 2 then
        { a with n2 := a.n2 + v }
      else
        { a with n3 := a.n3 + v }
  else
    if l ≤ 5 then
      if l ≤ 4 then
        { a with n4 := a.n4 + v }
      else
        { a with n5 := a.n5 + v }
    else
      if l ≤ 6 then
        { a with n6 := a.n6 + v }
      else
        { a with n7 := a.n7 + v }

def Acc8.getPos (pow : Pow33) (a : Acc8) (ci : Nat) : Nat :=
  let l := ci / 33
  let s := pow.get (ci % 33)
  let limb :=
    if l ≤ 3 then
      if l ≤ 1 then
        if l ≤ 0 then
          a.p0
        else
          a.p1
      else
        if l ≤ 2 then
          a.p2
        else
          a.p3
    else
      if l ≤ 5 then
        if l ≤ 4 then
          a.p4
        else
          a.p5
      else
        if l ≤ 6 then
          a.p6
        else
          a.p7
  (limb / s) % B416

def Acc8.getNeg (pow : Pow33) (a : Acc8) (ci : Nat) : Nat :=
  let l := ci / 33
  let s := pow.get (ci % 33)
  let limb :=
    if l ≤ 3 then
      if l ≤ 1 then
        if l ≤ 0 then
          a.n0
        else
          a.n1
      else
        if l ≤ 2 then
          a.n2
        else
          a.n3
    else
      if l ≤ 5 then
        if l ≤ 4 then
          a.n4
        else
          a.n5
      else
        if l ≤ 6 then
          a.n6
        else
          a.n7
  (limb / s) % B416

def Acc8.getSigned (pow : Pow33) (a : Acc8) (ci : Nat) : Int :=
  Int.ofNat (a.getPos pow ci) - Int.ofNat (a.getNeg pow ci)

structure ZCol where
  z0 : Int
  z1 : Int
  z2 : Int
  z3 : Int
  z4 : Int
  z5 : Int
  z6 : Int
  z7 : Int
  z8 : Int
  z9 : Int
  z10 : Int
  z11 : Int
  z12 : Int
  z13 : Int
  z14 : Int
  z15 : Int

def dot16 (a b : ZCol) : Int :=
  a.z0 * b.z0 + a.z1 * b.z1 + a.z2 * b.z2 + a.z3 * b.z3 + a.z4 * b.z4 + a.z5 * b.z5 + a.z6 * b.z6 + a.z7 * b.z7 + a.z8 * b.z8 + a.z9 * b.z9 + a.z10 * b.z10 + a.z11 * b.z11 + a.z12 * b.z12 + a.z13 * b.z13 + a.z14 * b.z14 + a.z15 * b.z15

def addPackedPos (pow : Pow33) (g : Nat) : Nat → Nat → Acc8 → Acc8
  | 0, _, acc => acc
  | fuel + 1, x, acc =>
    if x == 0 then acc
    else
      let e := x % P48
      addPackedPos pow g fuel (x / P48) (acc.addPos pow (e % 512) (g * (e / 512)))

def addPackedNeg (pow : Pow33) (g : Nat) : Nat → Nat → Acc8 → Acc8
  | 0, _, acc => acc
  | fuel + 1, x, acc =>
    if x == 0 then acc
    else
      let e := x % P48
      addPackedNeg pow g fuel (x / P48) (acc.addNeg pow (e % 512) (g * (e / 512)))

def evalRow (pow : Pow33) (za : ZCol) (isDiag : Bool) : List ZCol → List Nat → Acc8 → Acc8
  | zb :: zbs, p :: prest, acc =>
    let g0 := dot16 za zb
    let g := if isDiag then g0 else g0 + g0
    let acc' := match g with
      | Int.ofNat 0 => acc
      | Int.ofNat n => addPackedPos pow n 130 p acc
      | Int.negSucc n => addPackedNeg pow (n + 1) 130 p acc
    evalRow pow za false zbs prest acc'
  | _, _, acc => acc

def evalChunk (pow : Pow33) : List ZCol → List (List Nat) → Acc8 → Acc8
  | za :: zrest, row :: rrest, acc =>
    let rowAcc := evalRow pow za true (za :: zrest) row Acc8.zero
    evalChunk pow zrest rrest (acc.add rowAcc)
  | _, _, acc => acc

def adj8Nat (i : Nat) : Nat :=
  if i ≤ 130 then if i ≤ 65 then if i ≤ 32 then if i ≤ 16 then if i ≤ 8 then if i ≤ 4 then if i ≤ 2 then if i ≤ 1 then
  if i ≤ 0 then 0 else 4 else 11 else if i ≤ 3 then 18 else 1 else if i ≤ 6 then if i ≤ 5 then 5 else 12 else if i ≤ 7
  then 7 else 14 else if i ≤ 12 then if i ≤ 10 then if i ≤ 9 then 19 else 21 else if i ≤ 11 then 2 else 6 else if i ≤ 14
  then if i ≤ 13 then 13 else 8 else if i ≤ 15 then 15 else 20 else if i ≤ 24 then if i ≤ 20 then if i ≤ 18 then if i ≤
  17 then 22 else 3 else if i ≤ 19 then 9 else 16 else if i ≤ 22 then if i ≤ 21 then 10 else 17 else if i ≤ 23 then 23
  else 24 else if i ≤ 28 then if i ≤ 26 then if i ≤ 25 then 25 else 29 else if i ≤ 27 then 37 else 45 else if i ≤ 30
  then if i ≤ 29 then 26 else 30 else if i ≤ 31 then 38 else 32 else if i ≤ 49 then if i ≤ 41 then if i ≤ 37 then if i ≤
  35 then if i ≤ 34 then if i ≤ 33 then 40 else 46 else 48 else if i ≤ 36 then 50 else 27 else if i ≤ 39 then if i ≤ 38
  then 31 else 39 else if i ≤ 40 then 33 else 41 else if i ≤ 45 then if i ≤ 43 then if i ≤ 42 then 47 else 49 else if i
  ≤ 44 then 51 else 28 else if i ≤ 47 then if i ≤ 46 then 34 else 42 else if i ≤ 48 then 35 else 43 else if i ≤ 57 then
  if i ≤ 53 then if i ≤ 51 then if i ≤ 50 then 36 else 44 else if i ≤ 52 then 52 else 54 else if i ≤ 55 then if i ≤ 54
  then 53 else 55 else if i ≤ 56 then 56 else 57 else if i ≤ 61 then if i ≤ 59 then if i ≤ 58 then 58 else 62 else if i
  ≤ 60 then 70 else 78 else if i ≤ 63 then if i ≤ 62 then 59 else 63 else if i ≤ 64 then 71 else 65 else if i ≤ 98 then
  if i ≤ 82 then if i ≤ 74 then if i ≤ 70 then if i ≤ 68 then if i ≤ 67 then if i ≤ 66 then 73 else 79 else 81 else if i
  ≤ 69 then 83 else 60 else if i ≤ 72 then if i ≤ 71 then 64 else 72 else if i ≤ 73 then 66 else 74 else if i ≤ 78 then
  if i ≤ 76 then if i ≤ 75 then 80 else 82 else if i ≤ 77 then 84 else 61 else if i ≤ 80 then if i ≤ 79 then 67 else 75
  else if i ≤ 81 then 68 else 76 else if i ≤ 90 then if i ≤ 86 then if i ≤ 84 then if i ≤ 83 then 69 else 77 else if i ≤
  85 then 85 else 86 else if i ≤ 88 then if i ≤ 87 then 88 else 87 else if i ≤ 89 then 89 else 90 else if i ≤ 94 then if
  i ≤ 92 then if i ≤ 91 then 91 else 92 else if i ≤ 93 then 96 else 104 else if i ≤ 96 then if i ≤ 95 then 112 else 93
  else if i ≤ 97 then 97 else 105 else if i ≤ 114 then if i ≤ 106 then if i ≤ 102 then if i ≤ 100 then if i ≤ 99 then 99
  else 107 else if i ≤ 101 then 113 else 115 else if i ≤ 104 then if i ≤ 103 then 117 else 94 else if i ≤ 105 then 98
  else 106 else if i ≤ 110 then if i ≤ 108 then if i ≤ 107 then 100 else 108 else if i ≤ 109 then 114 else 116 else if i
  ≤ 112 then if i ≤ 111 then 118 else 95 else if i ≤ 113 then 101 else 109 else if i ≤ 122 then if i ≤ 118 then if i ≤
  116 then if i ≤ 115 then 102 else 110 else if i ≤ 117 then 103 else 111 else if i ≤ 120 then if i ≤ 119 then 119 else
  120 else if i ≤ 121 then 122 else 121 else if i ≤ 126 then if i ≤ 124 then if i ≤ 123 then 123 else 124 else if i ≤
  125 then 125 else 126 else if i ≤ 128 then if i ≤ 127 then 130 else 138 else if i ≤ 129 then 146 else 127 else if i ≤
  196 then if i ≤ 163 then if i ≤ 147 then if i ≤ 139 then if i ≤ 135 then if i ≤ 133 then if i ≤ 132 then if i ≤ 131
  then 131 else 139 else 133 else if i ≤ 134 then 141 else 147 else if i ≤ 137 then if i ≤ 136 then 149 else 151 else if
  i ≤ 138 then 128 else 132 else if i ≤ 143 then if i ≤ 141 then if i ≤ 140 then 140 else 134 else if i ≤ 142 then 142
  else 148 else if i ≤ 145 then if i ≤ 144 then 150 else 152 else if i ≤ 146 then 129 else 135 else if i ≤ 155 then if i
  ≤ 151 then if i ≤ 149 then if i ≤ 148 then 143 else 136 else if i ≤ 150 then 144 else 137 else if i ≤ 153 then if i ≤
  152 then 145 else 153 else if i ≤ 154 then 154 else 156 else if i ≤ 159 then if i ≤ 157 then if i ≤ 156 then 155 else
  157 else if i ≤ 158 then 158 else 159 else if i ≤ 161 then if i ≤ 160 then 160 else 164 else if i ≤ 162 then 172 else
  180 else if i ≤ 180 then if i ≤ 172 then if i ≤ 168 then if i ≤ 166 then if i ≤ 165 then if i ≤ 164 then 161 else 165
  else 173 else if i ≤ 167 then 167 else 175 else if i ≤ 170 then if i ≤ 169 then 181 else 183 else if i ≤ 171 then 185
  else 162 else if i ≤ 176 then if i ≤ 174 then if i ≤ 173 then 166 else 174 else if i ≤ 175 then 168 else 176 else if i
  ≤ 178 then if i ≤ 177 then 182 else 184 else if i ≤ 179 then 186 else 163 else if i ≤ 188 then if i ≤ 184 then if i ≤
  182 then if i ≤ 181 then 169 else 177 else if i ≤ 183 then 170 else 178 else if i ≤ 186 then if i ≤ 185 then 171 else
  179 else if i ≤ 187 then 187 else 188 else if i ≤ 192 then if i ≤ 190 then if i ≤ 189 then 190 else 189 else if i ≤
  191 then 191 else 192 else if i ≤ 194 then if i ≤ 193 then 193 else 194 else if i ≤ 195 then 198 else 206 else if i ≤
  229 then if i ≤ 213 then if i ≤ 205 then if i ≤ 201 then if i ≤ 199 then if i ≤ 198 then if i ≤ 197 then 214 else 195
  else 199 else if i ≤ 200 then 207 else 201 else if i ≤ 203 then if i ≤ 202 then 209 else 215 else if i ≤ 204 then 217
  else 219 else if i ≤ 209 then if i ≤ 207 then if i ≤ 206 then 196 else 200 else if i ≤ 208 then 208 else 202 else if i
  ≤ 211 then if i ≤ 210 then 210 else 216 else if i ≤ 212 then 218 else 220 else if i ≤ 221 then if i ≤ 217 then if i ≤
  215 then if i ≤ 214 then 197 else 203 else if i ≤ 216 then 211 else 204 else if i ≤ 219 then if i ≤ 218 then 212 else
  205 else if i ≤ 220 then 213 else 221 else if i ≤ 225 then if i ≤ 223 then if i ≤ 222 then 222 else 224 else if i ≤
  224 then 223 else 225 else if i ≤ 227 then if i ≤ 226 then 226 else 227 else if i ≤ 228 then 228 else 235 else if i ≤
  245 then if i ≤ 237 then if i ≤ 233 then if i ≤ 231 then if i ≤ 230 then 230 else 237 else if i ≤ 232 then 242 else
  244 else if i ≤ 235 then if i ≤ 234 then 246 else 229 else if i ≤ 236 then 236 else 231 else if i ≤ 241 then if i ≤
  239 then if i ≤ 238 then 238 else 243 else if i ≤ 240 then 245 else 247 else if i ≤ 243 then if i ≤ 242 then 232 else
  239 else if i ≤ 244 then 233 else 240 else if i ≤ 253 then if i ≤ 249 then if i ≤ 247 then if i ≤ 246 then 234 else
  241 else if i ≤ 248 then 248 else 249 else if i ≤ 251 then if i ≤ 250 then 251 else 250 else if i ≤ 252 then 252 else
  253 else if i ≤ 257 then if i ≤ 255 then if i ≤ 254 then 254 else 255 else if i ≤ 256 then 256 else 258 else if i ≤
  259 then if i ≤ 258 then 257 else 259 else if i ≤ 260 then 260 else 261

def ptSwap8Nat (i : Nat) : Nat :=
  if i ≤ 130 then if i ≤ 65 then if i ≤ 32 then if i ≤ 16 then if i ≤ 8 then if i ≤ 4 then if i ≤ 2 then if i ≤ 1 then
  if i ≤ 0 then 85 else 47 else 46 else if i ≤ 3 then 18 else 42 else if i ≤ 6 then if i ≤ 5 then 13 else 12 else if i ≤ 7
  then 52 else 53 else if i ≤ 12 then if i ≤ 10 then if i ≤ 9 then 19 else 20 else if i ≤ 11 then 34 else 6 else if i ≤ 14
  then if i ≤ 13 then 5 else 54 else if i ≤ 15 then 55 else 21 else if i ≤ 24 then if i ≤ 20 then if i ≤ 18 then if i ≤
  17 then 22 else 3 else if i ≤ 19 then 9 else 10 else if i ≤ 22 then if i ≤ 21 then 16 else 17 else if i ≤ 23 then 23
  else 24 else if i ≤ 28 then if i ≤ 26 then if i ≤ 25 then 119 else 80 else if i ≤ 27 then 79 else 45 else if i ≤ 30
  then if i ≤ 29 then 75 else 39 else if i ≤ 31 then 38 else 86 else if i ≤ 49 then if i ≤ 41 then if i ≤ 37 then if i ≤
  35 then if i ≤ 34 then if i ≤ 33 then 87 else 11 else 48 else if i ≤ 36 then 49 else 67 else if i ≤ 39 then if i ≤ 38
  then 31 else 30 else if i ≤ 40 then 88 else 89 else if i ≤ 45 then if i ≤ 43 then if i ≤ 42 then 4 else 50 else if i ≤
  44 then 51 else 28 else if i ≤ 47 then if i ≤ 46 then 2 else 1 else if i ≤ 48 then 35 else 36 else if i ≤ 57 then if i
  ≤ 53 then if i ≤ 51 then if i ≤ 50 then 43 else 44 else if i ≤ 52 then 7 else 8 else if i ≤ 55 then if i ≤ 54 then 14
  else 15 else if i ≤ 56 then 56 else 57 else if i ≤ 61 then if i ≤ 59 then if i ≤ 58 then 153 else 114 else if i ≤ 60
  then 113 else 78 else if i ≤ 63 then if i ≤ 62 then 109 else 72 else if i ≤ 64 then 71 else 120 else if i ≤ 98 then if
  i ≤ 82 then if i ≤ 74 then if i ≤ 70 then if i ≤ 68 then if i ≤ 67 then if i ≤ 66 then 121 else 37 else 81 else if i ≤
  69 then 82 else 101 else if i ≤ 72 then if i ≤ 71 then 64 else 63 else if i ≤ 73 then 122 else 123 else if i ≤ 78 then
  if i ≤ 76 then if i ≤ 75 then 29 else 83 else if i ≤ 77 then 84 else 61 else if i ≤ 80 then if i ≤ 79 then 27 else 26
  else if i ≤ 81 then 68 else 69 else if i ≤ 90 then if i ≤ 86 then if i ≤ 84 then if i ≤ 83 then 76 else 77 else if i ≤
  85 then 0 else 32 else if i ≤ 88 then if i ≤ 87 then 33 else 40 else if i ≤ 89 then 41 else 90 else if i ≤ 94 then if
  i ≤ 92 then if i ≤ 91 then 91 else 187 else if i ≤ 93 then 148 else 147 else if i ≤ 96 then if i ≤ 95 then 112 else
  143 else if i ≤ 97 then 106 else 105 else if i ≤ 114 then if i ≤ 106 then if i ≤ 102 then if i ≤ 100 then if i ≤ 99
  then 154 else 155 else if i ≤ 101 then 70 else 115 else if i ≤ 104 then if i ≤ 103 then 116 else 135 else if i ≤ 105
  then 98 else 97 else if i ≤ 110 then if i ≤ 108 then if i ≤ 107 then 156 else 157 else if i ≤ 109 then 62 else 117
  else if i ≤ 112 then if i ≤ 111 then 118 else 95 else if i ≤ 113 then 60 else 59 else if i ≤ 122 then if i ≤ 118 then
  if i ≤ 116 then if i ≤ 115 then 102 else 103 else if i ≤ 117 then 110 else 111 else if i ≤ 120 then if i ≤ 119 then 25
  else 65 else if i ≤ 121 then 66 else 73 else if i ≤ 126 then if i ≤ 124 then if i ≤ 123 then 74 else 124 else if i ≤
  125 then 125 else 221 else if i ≤ 128 then if i ≤ 127 then 182 else 181 else if i ≤ 129 then 146 else 177 else if i ≤
  196 then if i ≤ 163 then if i ≤ 147 then if i ≤ 139 then if i ≤ 135 then if i ≤ 133 then if i ≤ 132 then if i ≤ 131
  then 140 else 139 else 188 else if i ≤ 134 then 189 else 104 else if i ≤ 137 then if i ≤ 136 then 149 else 150 else if
  i ≤ 138 then 169 else 132 else if i ≤ 143 then if i ≤ 141 then if i ≤ 140 then 131 else 190 else if i ≤ 142 then 191
  else 96 else if i ≤ 145 then if i ≤ 144 then 151 else 152 else if i ≤ 146 then 129 else 94 else if i ≤ 155 then if i ≤
  151 then if i ≤ 149 then if i ≤ 148 then 93 else 136 else if i ≤ 150 then 137 else 144 else if i ≤ 153 then if i ≤ 152
  then 145 else 58 else if i ≤ 154 then 99 else 100 else if i ≤ 159 then if i ≤ 157 then if i ≤ 156 then 107 else 108
  else if i ≤ 158 then 158 else 159 else if i ≤ 161 then if i ≤ 160 then 248 else 216 else if i ≤ 162 then 215 else 180
  else if i ≤ 180 then if i ≤ 172 then if i ≤ 168 then if i ≤ 166 then if i ≤ 165 then if i ≤ 164 then 211 else 174 else
  173 else if i ≤ 167 then 222 else 223 else if i ≤ 170 then if i ≤ 169 then 138 else 183 else if i ≤ 171 then 184 else
  203 else if i ≤ 176 then if i ≤ 174 then if i ≤ 173 then 166 else 165 else if i ≤ 175 then 224 else 225 else if i ≤
  178 then if i ≤ 177 then 130 else 185 else if i ≤ 179 then 186 else 163 else if i ≤ 188 then if i ≤ 184 then if i ≤
  182 then if i ≤ 181 then 128 else 127 else if i ≤ 183 then 170 else 171 else if i ≤ 186 then if i ≤ 185 then 178 else
  179 else if i ≤ 187 then 92 else 133 else if i ≤ 192 then if i ≤ 190 then if i ≤ 189 then 134 else 141 else if i ≤ 191
  then 142 else 192 else if i ≤ 194 then if i ≤ 193 then 193 else 255 else if i ≤ 195 then 243 else 242 else if i ≤ 229
  then if i ≤ 213 then if i ≤ 205 then if i ≤ 201 then if i ≤ 199 then if i ≤ 198 then if i ≤ 197 then 214 else 239 else
  208 else if i ≤ 200 then 207 else 249 else if i ≤ 203 then if i ≤ 202 then 250 else 172 else if i ≤ 204 then 217 else
  218 else if i ≤ 209 then if i ≤ 207 then if i ≤ 206 then 232 else 200 else if i ≤ 208 then 199 else 251 else if i ≤
  211 then if i ≤ 210 then 252 else 164 else if i ≤ 212 then 219 else 220 else if i ≤ 221 then if i ≤ 217 then if i ≤
  215 then if i ≤ 214 then 197 else 162 else if i ≤ 216 then 161 else 204 else if i ≤ 219 then if i ≤ 218 then 205 else
  212 else if i ≤ 220 then 213 else 126 else if i ≤ 225 then if i ≤ 223 then if i ≤ 222 then 167 else 168 else if i ≤
  224 then 175 else 176 else if i ≤ 227 then if i ≤ 226 then 226 else 227 else if i ≤ 228 then 236 else 235 else if i ≤
  245 then if i ≤ 237 then if i ≤ 233 then if i ≤ 231 then if i ≤ 230 then 256 else 257 else if i ≤ 232 then 206 else
  244 else if i ≤ 235 then if i ≤ 234 then 245 else 229 else if i ≤ 236 then 228 else 258 else if i ≤ 241 then if i ≤
  239 then if i ≤ 238 then 259 else 198 else if i ≤ 240 then 246 else 247 else if i ≤ 243 then if i ≤ 242 then 196 else
  195 else if i ≤ 244 then 233 else 234 else if i ≤ 253 then if i ≤ 249 then if i ≤ 247 then if i ≤ 246 then 240 else
  241 else if i ≤ 248 then 160 else 201 else if i ≤ 251 then if i ≤ 250 then 202 else 209 else if i ≤ 252 then 210 else
  253 else if i ≤ 257 then if i ≤ 255 then if i ≤ 254 then 254 else 194 else if i ≤ 256 then 230 else 231 else if i ≤
  259 then if i ≤ 258 then 237 else 238 else if i ≤ 260 then 260 else 261

end Entanglement.LowDimK8
