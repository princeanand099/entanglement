/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK8MulSound
import Entanglement.LowDimK8MulData0
import Entanglement.LowDimK8MulData1
import Entanglement.LowDimK8MulData2
import Entanglement.LowDimK8MulData3
import Entanglement.LowDimK8MulCheck0
import Entanglement.LowDimK8MulCheck1
import Entanglement.LowDimK8MulCheck2
import Entanglement.LowDimK8MulCheck3
import Entanglement.LowDimK8MulCheck4
import Entanglement.LowDimK8MulCheck5
import Entanglement.LowDimK8MulCheck6
import Entanglement.LowDimK8MulCheck7
import Entanglement.LowDimK8MulCheck8
import Entanglement.LowDimK8MulCheck9
import Entanglement.LowDimK8MulCheck10
import Entanglement.LowDimK8MulCheck11
import Entanglement.LowDimK8MulCheck12
import Entanglement.LowDimK8MulCheck13
import Entanglement.LowDimK8MulCheck14
import Entanglement.LowDimK8MulCheck15
import Entanglement.LowDimK8MulSwapCheck
import Entanglement.LowDimK8Bounds0
import Entanglement.LowDimK8Bounds1
import Entanglement.LowDimK8Bounds2
import Entanglement.LowDimK8Bounds3

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

/-!
# Verified Multiplication Table Bridge (`d = 4, k = 8`)

Lifts all 16 kernel-checked multiplication shards (`LowDimK8MulCheck0..15`) and the
`swap01` column check (`LowDimK8MulSwapCheck`) through `T8_mul_of_vec8_eq` into:
1. `T8_mul_upper`: exact complex matrix multiplication law `T8 (adj8 a) * T8 b` for all `a ≤ b`.
2. `T8_mul_swap01`: exact complex matrix multiplication law `T8 a * T8 ⟨24, _⟩` for all `a`.
3. `allMulRows_length`, `allMulRows_row_length`, `allMulRows_valid`, `mulSwap01Col_valid`.
-/

open scoped Matrix BigOperators

namespace Entanglement.LowDimK8

def allMulRows : List (List ℕ) :=
  mulChunk0 ++ mulChunk1 ++ mulChunk2 ++ mulChunk3 ++ mulChunk4 ++ mulChunk5 ++ mulChunk6 ++ mulChunk7 ++ mulChunk8 ++ mulChunk9 ++ mulChunk10 ++ mulChunk11 ++ mulChunk12 ++ mulChunk13 ++ mulChunk14 ++ mulChunk15 ++ mulChunk16 ++ mulChunk17 ++ mulChunk18 ++ mulChunk19 ++ mulChunk20 ++ mulChunk21

def upperMulPacked (a b : Fin 262) : ℕ :=
  (allMulRows.getD a.1 []).getD (b.1 - a.1) 0

def upperMulCoeff (a b s : Fin 262) : ℕ :=
  decodePacked 130 (upperMulPacked a b) s

theorem allMulRows_length : allMulRows.length = 262 := by decide +kernel
theorem allMulRows_row_length (a : Fin 262) :
    (allMulRows[a.1]'(by rw [allMulRows_length]; exact a.2)).length = 262 - a.1 := by
  revert a; decide +kernel
theorem mulSwap01Col_length : mulSwap01Col.length = 262 := by decide +kernel

def chunkStrictIncB (ch : List (List ℕ)) : Bool :=
  ch.all (fun row => row.all (fun p => packedStrictIncB 130 p 0))

theorem mulShard0_strictInc_ok : mulShard0.all chunkStrictIncB = true := by decide +kernel
theorem mulShard1_strictInc_ok : mulShard1.all chunkStrictIncB = true := by decide +kernel
theorem mulShard2_strictInc_ok : mulShard2.all chunkStrictIncB = true := by decide +kernel
theorem mulShard3_strictInc_ok : mulShard3.all chunkStrictIncB = true := by decide +kernel
theorem mulSwap01Col_strictInc_ok :
    mulSwap01Col.all (fun p => packedStrictIncB 130 p 0) = true := by decide +kernel

private lemma chunk_strictInc_of_all {cs : List (List (List ℕ))} {ch : List (List ℕ)}
    (h : cs.all chunkStrictIncB = true) (hmem : ch ∈ cs) :
    ∀ row ∈ ch, ∀ p ∈ row, packedStrictIncB 130 p 0 = true := by
  have h1 : chunkStrictIncB ch = true := List.all_eq_true.mp h ch hmem
  intro row hrow p hp; exact List.all_eq_true.mp (List.all_eq_true.mp h1 row hrow) p hp

theorem allMulRows_strictInc :
    ∀ row ∈ allMulRows, ∀ p ∈ row, packedStrictIncB 130 p 0 = true := by
  intro row hrow p hp
  simp only [allMulRows, List.mem_append, or_assoc] at hrow
  rcases hrow with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact chunk_strictInc_of_all mulShard0_strictInc_ok (by simp [mulShard0]) row h p hp
  · exact chunk_strictInc_of_all mulShard0_strictInc_ok (by simp [mulShard0]) row h p hp
  · exact chunk_strictInc_of_all mulShard0_strictInc_ok (by simp [mulShard0]) row h p hp
  · exact chunk_strictInc_of_all mulShard0_strictInc_ok (by simp [mulShard0]) row h p hp
  · exact chunk_strictInc_of_all mulShard0_strictInc_ok (by simp [mulShard0]) row h p hp
  · exact chunk_strictInc_of_all mulShard0_strictInc_ok (by simp [mulShard0]) row h p hp
  · exact chunk_strictInc_of_all mulShard1_strictInc_ok (by simp [mulShard1]) row h p hp
  · exact chunk_strictInc_of_all mulShard1_strictInc_ok (by simp [mulShard1]) row h p hp
  · exact chunk_strictInc_of_all mulShard1_strictInc_ok (by simp [mulShard1]) row h p hp
  · exact chunk_strictInc_of_all mulShard1_strictInc_ok (by simp [mulShard1]) row h p hp
  · exact chunk_strictInc_of_all mulShard1_strictInc_ok (by simp [mulShard1]) row h p hp
  · exact chunk_strictInc_of_all mulShard1_strictInc_ok (by simp [mulShard1]) row h p hp
  · exact chunk_strictInc_of_all mulShard2_strictInc_ok (by simp [mulShard2]) row h p hp
  · exact chunk_strictInc_of_all mulShard2_strictInc_ok (by simp [mulShard2]) row h p hp
  · exact chunk_strictInc_of_all mulShard2_strictInc_ok (by simp [mulShard2]) row h p hp
  · exact chunk_strictInc_of_all mulShard2_strictInc_ok (by simp [mulShard2]) row h p hp
  · exact chunk_strictInc_of_all mulShard2_strictInc_ok (by simp [mulShard2]) row h p hp
  · exact chunk_strictInc_of_all mulShard3_strictInc_ok (by simp [mulShard3]) row h p hp
  · exact chunk_strictInc_of_all mulShard3_strictInc_ok (by simp [mulShard3]) row h p hp
  · exact chunk_strictInc_of_all mulShard3_strictInc_ok (by simp [mulShard3]) row h p hp
  · exact chunk_strictInc_of_all mulShard3_strictInc_ok (by simp [mulShard3]) row h p hp
  · exact chunk_strictInc_of_all mulShard3_strictInc_ok (by simp [mulShard3]) row h p hp

theorem allMulRows_valid : ∀ row ∈ allMulRows, ∀ p ∈ row, PackedValid 130 p :=
  fun row hrow p hp => packedValid_of_strictInc 130 p 0 (allMulRows_strictInc row hrow p hp)

theorem upperMulPacked_strictInc (a b : Fin 262) (hab : a.1 ≤ b.1) :
    packedStrictIncB 130 (upperMulPacked a b) 0 = true := by
  unfold upperMulPacked
  have ha : a.1 < allMulRows.length := by rw [allMulRows_length]; exact a.2
  have hrow_eq : allMulRows.getD a.1 [] = allMulRows[a.1]'ha := by simp [List.getD_eq_getElem?_getD, ha]
  rw [hrow_eq]
  have hb : b.1 - a.1 < (allMulRows[a.1]'ha).length := by rw [allMulRows_row_length a]; omega
  have hp_eq : (allMulRows[a.1]'ha).getD (b.1 - a.1) 0 = (allMulRows[a.1]'ha)[b.1 - a.1]'hb := by
    simp [List.getD_eq_getElem?_getD, hb]
  rw [hp_eq]
  exact allMulRows_strictInc _ (List.getElem_mem ha) _ (List.getElem_mem hb)

theorem mulSwap01Col_strictInc (p : ℕ) (hp : p ∈ mulSwap01Col) :
    packedStrictIncB 130 p 0 = true := List.all_eq_true.mp mulSwap01Col_strictInc_ok p hp

theorem mulSwap01Col_valid (p : ℕ) (hp : p ∈ mulSwap01Col) : PackedValid 130 p :=
  packedValid_of_strictInc 130 p 0 (mulSwap01Col_strictInc p hp)

private lemma checkRowVec_sound (pow : Pow33) (A : Mat4) :
    ∀ (bs : List Mat4) (ps : List ℕ), checkRowVec pow A bs ps = true →
      ∀ (i : ℕ) (h1 : i < bs.length) (h2 : i < ps.length),
        mulClosedFormVec pow A (bs[i]'h1) 4 = unpackToVec8 pow 130 (ps[i]'h2) Vec8.zero
  | [], _, _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _ :: _, [], h, _, _, h2 => absurd h2 (Nat.not_lt_zero _)
  | _ :: _, _ :: _, h, 0, _, _ => (Bool.and_eq_true _ _ |>.mp h |> And.left |> beq_iff_eq.mp)
  | _ :: bs, _ :: ps, h, i + 1, h1, h2 =>
    checkRowVec_sound pow A bs ps (Bool.and_eq_true _ _ |>.mp h).2 i (by simpa using h1) (by simpa using h2)

private lemma checkSwapCol_sound (pow : Pow33) :
    ∀ (as : List Mat4) (ps : List ℕ), checkSwapCol pow as ps = true →
      ∀ (i : ℕ) (h1 : i < as.length) (h2 : i < ps.length),
        mulClosedFormVec pow (as[i]'h1) B_swap01 4 = unpackToVec8 pow 130 (ps[i]'h2) Vec8.zero
  | [], _, _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _ :: _, [], h, _, _, h2 => absurd h2 (Nat.not_lt_zero _)
  | _ :: _, _ :: _, h, 0, _, _ => (Bool.and_eq_true _ _ |>.mp h |> And.left |> beq_iff_eq.mp)
  | _ :: as, _ :: ps, h, i + 1, h1, h2 =>
    checkSwapCol_sound pow as ps (Bool.and_eq_true _ _ |>.mp h).2 i (by simpa using h1) (by simpa using h2)

private lemma mat8_eq_getElem (c : Fin 262) :
    mat8 c = mats8[c.1]'(by rw [mats8_length]; exact c.2) := by unfold mat8; simp

private lemma slice_vec_eq (a b : Fin 262) (off len : ℕ) (row : List ℕ)
    (hrow : allMulRows.getD a.1 [] = row)
    (hcheck : checkRowVec (mkPow33 B40) (mat8 (adj8 a))
      ((mats8.drop (a.1 + off)).take len) ((row.drop off).take len) = true)
    (hb_lo : a.1 + off ≤ b.1) (hb_hi : b.1 < a.1 + off + len) :
    mulClosedFormVec (mkPow33 B40) (mat8 (adj8 a)) (mat8 b) 4 =
    unpackToVec8 (mkPow33 B40) 130 (upperMulPacked a b) Vec8.zero := by
  have ha : a.1 < allMulRows.length := by rw [allMulRows_length]; exact a.2
  have hrow_len : row.length = 262 - a.1 := by
    rw [← hrow]; simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
    exact allMulRows_row_length a
  let i := b.1 - (a.1 + off)
  have h1 : i < ((mats8.drop (a.1 + off)).take len).length := by simp [mats8_length]; omega
  have h2 : i < ((row.drop off).take len).length := by simp [hrow_len]; omega
  have h := checkRowVec_sound (mkPow33 B40) (mat8 (adj8 a)) _ _ hcheck i h1 h2
  have hB : ((mats8.drop (a.1 + off)).take len)[i]'h1 = mat8 b := by
    rw [mat8_eq_getElem b]; simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
  have hP : ((row.drop off).take len)[i]'h2 = upperMulPacked a b := by
    unfold upperMulPacked; rw [hrow]
    have hidx : b.1 - a.1 < row.length := by omega
    simp only [List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hidx, Option.getD_some]; congr 1; omega
  rw [hB, hP] at h; exact h

private lemma row1 (a : ℕ) (ha : a < 262) (row : List ℕ) (l0 : ℕ)
    (hrow : allMulRows.getD a [] = row)
    (h0 : checkRowVec (mkPow33 B40) (mat8 (adj8 ⟨a, ha⟩)) ((mats8.drop a).take l0) (row.take l0) = true)
    (hl0 : a + l0 = 262) (b : Fin 262) (hab : a ≤ b.1) :
    mulClosedFormVec (mkPow33 B40) (mat8 (adj8 ⟨a, ha⟩)) (mat8 b) 4 =
    unpackToVec8 (mkPow33 B40) 130 (upperMulPacked ⟨a, ha⟩ b) Vec8.zero :=
  slice_vec_eq ⟨a, ha⟩ b 0 l0 row hrow h0 (by dsimp; omega) (by dsimp; omega)

private lemma row2 (a : ℕ) (ha : a < 262) (row : List ℕ) (l1 : ℕ)
    (hrow : allMulRows.getD a [] = row)
    (h0 : checkRowVec (mkPow33 B40) (mat8 (adj8 ⟨a, ha⟩)) ((mats8.drop a).take 66) (row.take 66) = true)
    (h1 : checkRowVec (mkPow33 B40) (mat8 (adj8 ⟨a, ha⟩)) ((mats8.drop (a + 66)).take l1) ((row.drop 66).take l1) = true)
    (hl1 : a + 66 + l1 = 262) (b : Fin 262) (hab : a ≤ b.1) :
    mulClosedFormVec (mkPow33 B40) (mat8 (adj8 ⟨a, ha⟩)) (mat8 b) 4 =
    unpackToVec8 (mkPow33 B40) 130 (upperMulPacked ⟨a, ha⟩ b) Vec8.zero :=
  if hb0 : b.1 < a + 66 then slice_vec_eq ⟨a, ha⟩ b 0 66 row hrow h0 (by dsimp; omega) (by dsimp; omega)
  else slice_vec_eq ⟨a, ha⟩ b 66 l1 row hrow h1 (by dsimp; omega) (by dsimp; omega)

private lemma row3 (a : ℕ) (ha : a < 262) (row : List ℕ) (l2 : ℕ)
    (hrow : allMulRows.getD a [] = row)
    (h0 : checkRowVec (mkPow33 B40) (mat8 (adj8 ⟨a, ha⟩)) ((mats8.drop a).take 66) (row.take 66) = true)
    (h1 : checkRowVec (mkPow33 B40) (mat8 (adj8 ⟨a, ha⟩)) ((mats8.drop (a + 66)).take 66) ((row.drop 66).take 66) = true)
    (h2 : checkRowVec (mkPow33 B40) (mat8 (adj8 ⟨a, ha⟩)) ((mats8.drop (a + 132)).take l2) ((row.drop 132).take l2) = true)
    (hl2 : a + 132 + l2 = 262) (b : Fin 262) (hab : a ≤ b.1) :
    mulClosedFormVec (mkPow33 B40) (mat8 (adj8 ⟨a, ha⟩)) (mat8 b) 4 =
    unpackToVec8 (mkPow33 B40) 130 (upperMulPacked ⟨a, ha⟩ b) Vec8.zero :=
  if hb0 : b.1 < a + 66 then slice_vec_eq ⟨a, ha⟩ b 0 66 row hrow h0 (by dsimp; omega) (by dsimp; omega)
  else if hb1 : b.1 < a + 132 then slice_vec_eq ⟨a, ha⟩ b 66 66 row hrow h1 (by dsimp; omega) (by dsimp; omega)
  else slice_vec_eq ⟨a, ha⟩ b 132 l2 row hrow h2 (by dsimp; omega) (by dsimp; omega)

private lemma row4 (a : ℕ) (ha : a < 262) (row : List ℕ) (l3 : ℕ)
    (hrow : allMulRows.getD a [] = row)
    (h0 : checkRowVec (mkPow33 B40) (mat8 (adj8 ⟨a, ha⟩)) ((mats8.drop a).take 66) (row.take 66) = true)
    (h1 : checkRowVec (mkPow33 B40) (mat8 (adj8 ⟨a, ha⟩)) ((mats8.drop (a + 66)).take 66) ((row.drop 66).take 66) = true)
    (h2 : checkRowVec (mkPow33 B40) (mat8 (adj8 ⟨a, ha⟩)) ((mats8.drop (a + 132)).take 66) ((row.drop 132).take 66) = true)
    (h3 : checkRowVec (mkPow33 B40) (mat8 (adj8 ⟨a, ha⟩)) ((mats8.drop (a + 198)).take l3) ((row.drop 198).take l3) = true)
    (hl3 : a + 198 + l3 = 262) (b : Fin 262) (hab : a ≤ b.1) :
    mulClosedFormVec (mkPow33 B40) (mat8 (adj8 ⟨a, ha⟩)) (mat8 b) 4 =
    unpackToVec8 (mkPow33 B40) 130 (upperMulPacked ⟨a, ha⟩ b) Vec8.zero :=
  if hb0 : b.1 < a + 66 then slice_vec_eq ⟨a, ha⟩ b 0 66 row hrow h0 (by dsimp; omega) (by dsimp; omega)
  else if hb1 : b.1 < a + 132 then slice_vec_eq ⟨a, ha⟩ b 66 66 row hrow h1 (by dsimp; omega) (by dsimp; omega)
  else if hb2 : b.1 < a + 198 then slice_vec_eq ⟨a, ha⟩ b 132 66 row hrow h2 (by dsimp; omega) (by dsimp; omega)
  else slice_vec_eq ⟨a, ha⟩ b 198 l3 row hrow h3 (by dsimp; omega) (by dsimp; omega)

private lemma mulChunk0_length : mulChunk0.length = 9 := by decide
private lemma mulChunk1_length : mulChunk1.length = 17 := by decide
private lemma mulChunk2_length : mulChunk2.length = 3 := by decide
private lemma mulChunk3_length : mulChunk3.length = 7 := by decide
private lemma mulChunk4_length : mulChunk4.length = 8 := by decide
private lemma mulChunk5_length : mulChunk5.length = 15 := by decide
private lemma mulChunk6_length : mulChunk6.length = 3 := by decide
private lemma mulChunk7_length : mulChunk7.length = 6 := by decide
private lemma mulChunk8_length : mulChunk8.length = 6 := by decide
private lemma mulChunk9_length : mulChunk9.length = 8 := by decide
private lemma mulChunk10_length : mulChunk10.length = 11 := by decide
private lemma mulChunk11_length : mulChunk11.length = 3 := by decide
private lemma mulChunk12_length : mulChunk12.length = 6 := by decide
private lemma mulChunk13_length : mulChunk13.length = 6 := by decide
private lemma mulChunk14_length : mulChunk14.length = 9 := by decide
private lemma mulChunk15_length : mulChunk15.length = 11 := by decide
private lemma mulChunk16_length : mulChunk16.length = 6 := by decide
private lemma mulChunk17_length : mulChunk17.length = 9 := by decide
private lemma mulChunk18_length : mulChunk18.length = 16 := by decide
private lemma mulChunk19_length : mulChunk19.length = 12 := by decide
private lemma mulChunk20_length : mulChunk20.length = 26 := by decide
private lemma mulChunk21_length : mulChunk21.length = 65 := by decide

private lemma getD_append_left {α : Type} (l₁ l₂ : List α) (i : ℕ) (d : α) (h : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
private lemma getD_append_right {α : Type} (l₁ l₂ : List α) (i : ℕ) (d : α) (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private lemma allMulRows_getD_eq (a : ℕ) :
    allMulRows.getD a [] =
      if a < 9 then mulChunk0.getD (a - 0) [] else
      if a < 26 then mulChunk1.getD (a - 9) [] else
      if a < 29 then mulChunk2.getD (a - 26) [] else
      if a < 36 then mulChunk3.getD (a - 29) [] else
      if a < 44 then mulChunk4.getD (a - 36) [] else
      if a < 59 then mulChunk5.getD (a - 44) [] else
      if a < 62 then mulChunk6.getD (a - 59) [] else
      if a < 68 then mulChunk7.getD (a - 62) [] else
      if a < 74 then mulChunk8.getD (a - 68) [] else
      if a < 82 then mulChunk9.getD (a - 74) [] else
      if a < 93 then mulChunk10.getD (a - 82) [] else
      if a < 96 then mulChunk11.getD (a - 93) [] else
      if a < 102 then mulChunk12.getD (a - 96) [] else
      if a < 108 then mulChunk13.getD (a - 102) [] else
      if a < 117 then mulChunk14.getD (a - 108) [] else
      if a < 128 then mulChunk15.getD (a - 117) [] else
      if a < 134 then mulChunk16.getD (a - 128) [] else
      if a < 143 then mulChunk17.getD (a - 134) [] else
      if a < 159 then mulChunk18.getD (a - 143) [] else
      if a < 171 then mulChunk19.getD (a - 159) [] else
      if a < 197 then mulChunk20.getD (a - 171) [] else
      mulChunk21.getD (a - 197) [] := by
  unfold allMulRows; simp only [List.append_assoc]
  by_cases h0 : a < 9
  · simp only [h0, ↓reduceIte, Nat.sub_zero]; exact getD_append_left _ _ _ _ (by rw [mulChunk0_length]; omega)
  simp only [h0, ↓reduceIte]; rw [getD_append_right _ _ _ _ (by rw [mulChunk0_length]; omega), mulChunk0_length]
  by_cases h1 : a < 26
  · simp only [h1, ↓reduceIte]; exact getD_append_left _ _ _ _ (by rw [mulChunk1_length]; omega)
  simp only [h1, ↓reduceIte]; rw [getD_append_right _ _ _ _ (by rw [mulChunk1_length]; omega), mulChunk1_length, Nat.sub_sub]
  by_cases h2 : a < 29
  · simp only [h2, ↓reduceIte]; exact getD_append_left _ _ _ _ (by rw [mulChunk2_length]; omega)
  simp only [h2, ↓reduceIte]; rw [getD_append_right _ _ _ _ (by rw [mulChunk2_length]; omega), mulChunk2_length, Nat.sub_sub]
  by_cases h3 : a < 36
  · simp only [h3, ↓reduceIte]; exact getD_append_left _ _ _ _ (by rw [mulChunk3_length]; omega)
  simp only [h3, ↓reduceIte]; rw [getD_append_right _ _ _ _ (by rw [mulChunk3_length]; omega), mulChunk3_length, Nat.sub_sub]
  by_cases h4 : a < 44
  · simp only [h4, ↓reduceIte]; exact getD_append_left _ _ _ _ (by rw [mulChunk4_length]; omega)
  simp only [h4, ↓reduceIte]; rw [getD_append_right _ _ _ _ (by rw [mulChunk4_length]; omega), mulChunk4_length, Nat.sub_sub]
  by_cases h5 : a < 59
  · simp only [h5, ↓reduceIte]; exact getD_append_left _ _ _ _ (by rw [mulChunk5_length]; omega)
  simp only [h5, ↓reduceIte]; rw [getD_append_right _ _ _ _ (by rw [mulChunk5_length]; omega), mulChunk5_length, Nat.sub_sub]
  by_cases h6 : a < 62
  · simp only [h6, ↓reduceIte]; exact getD_append_left _ _ _ _ (by rw [mulChunk6_length]; omega)
  simp only [h6, ↓reduceIte]; rw [getD_append_right _ _ _ _ (by rw [mulChunk6_length]; omega), mulChunk6_length, Nat.sub_sub]
  by_cases h7 : a < 68
  · simp only [h7, ↓reduceIte]; exact getD_append_left _ _ _ _ (by rw [mulChunk7_length]; omega)
  simp only [h7, ↓reduceIte]; rw [getD_append_right _ _ _ _ (by rw [mulChunk7_length]; omega), mulChunk7_length, Nat.sub_sub]
  by_cases h8 : a < 74
  · simp only [h8, ↓reduceIte]; exact getD_append_left _ _ _ _ (by rw [mulChunk8_length]; omega)
  simp only [h8, ↓reduceIte]; rw [getD_append_right _ _ _ _ (by rw [mulChunk8_length]; omega), mulChunk8_length, Nat.sub_sub]
  by_cases h9 : a < 82
  · simp only [h9, ↓reduceIte]; exact getD_append_left _ _ _ _ (by rw [mulChunk9_length]; omega)
  simp only [h9, ↓reduceIte]; rw [getD_append_right _ _ _ _ (by rw [mulChunk9_length]; omega), mulChunk9_length, Nat.sub_sub]
  by_cases h10 : a < 93
  · simp only [h10, ↓reduceIte]; exact getD_append_left _ _ _ _ (by rw [mulChunk10_length]; omega)
  simp only [h10, ↓reduceIte]; rw [getD_append_right _ _ _ _ (by rw [mulChunk10_length]; omega), mulChunk10_length, Nat.sub_sub]
  by_cases h11 : a < 96
  · simp only [h11, ↓reduceIte]; exact getD_append_left _ _ _ _ (by rw [mulChunk11_length]; omega)
  simp only [h11, ↓reduceIte]; rw [getD_append_right _ _ _ _ (by rw [mulChunk11_length]; omega), mulChunk11_length, Nat.sub_sub]
  by_cases h12 : a < 102
  · simp only [h12, ↓reduceIte]; exact getD_append_left _ _ _ _ (by rw [mulChunk12_length]; omega)
  simp only [h12, ↓reduceIte]; rw [getD_append_right _ _ _ _ (by rw [mulChunk12_length]; omega), mulChunk12_length, Nat.sub_sub]
  by_cases h13 : a < 108
  · simp only [h13, ↓reduceIte]; exact getD_append_left _ _ _ _ (by rw [mulChunk13_length]; omega)
  simp only [h13, ↓reduceIte]; rw [getD_append_right _ _ _ _ (by rw [mulChunk13_length]; omega), mulChunk13_length, Nat.sub_sub]
  by_cases h14 : a < 117
  · simp only [h14, ↓reduceIte]; exact getD_append_left _ _ _ _ (by rw [mulChunk14_length]; omega)
  simp only [h14, ↓reduceIte]; rw [getD_append_right _ _ _ _ (by rw [mulChunk14_length]; omega), mulChunk14_length, Nat.sub_sub]
  by_cases h15 : a < 128
  · simp only [h15, ↓reduceIte]; exact getD_append_left _ _ _ _ (by rw [mulChunk15_length]; omega)
  simp only [h15, ↓reduceIte]; rw [getD_append_right _ _ _ _ (by rw [mulChunk15_length]; omega), mulChunk15_length, Nat.sub_sub]
  by_cases h16 : a < 134
  · simp only [h16, ↓reduceIte]; exact getD_append_left _ _ _ _ (by rw [mulChunk16_length]; omega)
  simp only [h16, ↓reduceIte]; rw [getD_append_right _ _ _ _ (by rw [mulChunk16_length]; omega), mulChunk16_length, Nat.sub_sub]
  by_cases h17 : a < 143
  · simp only [h17, ↓reduceIte]; exact getD_append_left _ _ _ _ (by rw [mulChunk17_length]; omega)
  simp only [h17, ↓reduceIte]; rw [getD_append_right _ _ _ _ (by rw [mulChunk17_length]; omega), mulChunk17_length, Nat.sub_sub]
  by_cases h18 : a < 159
  · simp only [h18, ↓reduceIte]; exact getD_append_left _ _ _ _ (by rw [mulChunk18_length]; omega)
  simp only [h18, ↓reduceIte]; rw [getD_append_right _ _ _ _ (by rw [mulChunk18_length]; omega), mulChunk18_length, Nat.sub_sub]
  by_cases h19 : a < 171
  · simp only [h19, ↓reduceIte]; exact getD_append_left _ _ _ _ (by rw [mulChunk19_length]; omega)
  simp only [h19, ↓reduceIte]; rw [getD_append_right _ _ _ _ (by rw [mulChunk19_length]; omega), mulChunk19_length, Nat.sub_sub]
  by_cases h20 : a < 197
  · simp only [h20, ↓reduceIte]; exact getD_append_left _ _ _ _ (by rw [mulChunk20_length]; omega)
  simp only [h20, ↓reduceIte]; rw [getD_append_right _ _ _ _ (by rw [mulChunk20_length]; omega), mulChunk20_length, Nat.sub_sub]

private theorem mulClosedFormVec_eq_upperMulPacked (a b : Fin 262) (hab : a.1 ≤ b.1) :
    mulClosedFormVec (mkPow33 B40) (mat8 (adj8 a)) (mat8 b) 4 =
    unpackToVec8 (mkPow33 B40) 130 (upperMulPacked a b) Vec8.zero := by
  rcases a with ⟨an, han⟩
  match an, han with
  | 0, _ => exact row4 0 (by omega) (mulChunk0.getD 0 []) 64 (by rw [allMulRows_getD_eq]; decide) mul_chk_0_0_0 mul_chk_0_0_66 mul_chk_0_0_132 mul_chk_0_0_198 rfl b hab
  | 1, _ => exact row4 1 (by omega) (mulChunk0.getD 1 []) 63 (by rw [allMulRows_getD_eq]; decide) mul_chk_0_1_0 mul_chk_0_1_66 mul_chk_0_1_132 mul_chk_0_1_198 rfl b hab
  | 2, _ => exact row4 2 (by omega) (mulChunk0.getD 2 []) 62 (by rw [allMulRows_getD_eq]; decide) mul_chk_0_2_0 mul_chk_0_2_66 mul_chk_0_2_132 mul_chk_0_2_198 rfl b hab
  | 3, _ => exact row4 3 (by omega) (mulChunk0.getD 3 []) 61 (by rw [allMulRows_getD_eq]; decide) mul_chk_0_3_0 mul_chk_0_3_66 mul_chk_0_3_132 mul_chk_0_3_198 rfl b hab
  | 4, _ => exact row4 4 (by omega) (mulChunk0.getD 4 []) 60 (by rw [allMulRows_getD_eq]; decide) mul_chk_0_4_0 mul_chk_0_4_66 mul_chk_0_4_132 mul_chk_0_4_198 rfl b hab
  | 5, _ => exact row4 5 (by omega) (mulChunk0.getD 5 []) 59 (by rw [allMulRows_getD_eq]; decide) mul_chk_0_5_0 mul_chk_0_5_66 mul_chk_0_5_132 mul_chk_0_5_198 rfl b hab
  | 6, _ => exact row4 6 (by omega) (mulChunk0.getD 6 []) 58 (by rw [allMulRows_getD_eq]; decide) mul_chk_0_6_0 mul_chk_0_6_66 mul_chk_0_6_132 mul_chk_0_6_198 rfl b hab
  | 7, _ => exact row4 7 (by omega) (mulChunk0.getD 7 []) 57 (by rw [allMulRows_getD_eq]; decide) mul_chk_0_7_0 mul_chk_0_7_66 mul_chk_0_7_132 mul_chk_0_7_198 rfl b hab
  | 8, _ => exact row4 8 (by omega) (mulChunk0.getD 8 []) 56 (by rw [allMulRows_getD_eq]; decide) mul_chk_0_8_0 mul_chk_0_8_66 mul_chk_0_8_132 mul_chk_0_8_198 rfl b hab
  | 9, _ => exact row4 9 (by omega) (mulChunk1.getD 0 []) 55 (by rw [allMulRows_getD_eq]; decide) mul_chk_1_9_0 mul_chk_1_9_66 mul_chk_1_9_132 mul_chk_1_9_198 rfl b hab
  | 10, _ => exact row4 10 (by omega) (mulChunk1.getD 1 []) 54 (by rw [allMulRows_getD_eq]; decide) mul_chk_1_10_0 mul_chk_1_10_66 mul_chk_1_10_132 mul_chk_1_10_198 rfl b hab
  | 11, _ => exact row4 11 (by omega) (mulChunk1.getD 2 []) 53 (by rw [allMulRows_getD_eq]; decide) mul_chk_1_11_0 mul_chk_1_11_66 mul_chk_1_11_132 mul_chk_1_11_198 rfl b hab
  | 12, _ => exact row4 12 (by omega) (mulChunk1.getD 3 []) 52 (by rw [allMulRows_getD_eq]; decide) mul_chk_1_12_0 mul_chk_1_12_66 mul_chk_1_12_132 mul_chk_1_12_198 rfl b hab
  | 13, _ => exact row4 13 (by omega) (mulChunk1.getD 4 []) 51 (by rw [allMulRows_getD_eq]; decide) mul_chk_1_13_0 mul_chk_1_13_66 mul_chk_1_13_132 mul_chk_1_13_198 rfl b hab
  | 14, _ => exact row4 14 (by omega) (mulChunk1.getD 5 []) 50 (by rw [allMulRows_getD_eq]; decide) mul_chk_1_14_0 mul_chk_1_14_66 mul_chk_1_14_132 mul_chk_1_14_198 rfl b hab
  | 15, _ => exact row4 15 (by omega) (mulChunk1.getD 6 []) 49 (by rw [allMulRows_getD_eq]; decide) mul_chk_1_15_0 mul_chk_1_15_66 mul_chk_1_15_132 mul_chk_1_15_198 rfl b hab
  | 16, _ => exact row4 16 (by omega) (mulChunk1.getD 7 []) 48 (by rw [allMulRows_getD_eq]; decide) mul_chk_1_16_0 mul_chk_1_16_66 mul_chk_1_16_132 mul_chk_1_16_198 rfl b hab
  | 17, _ => exact row4 17 (by omega) (mulChunk1.getD 8 []) 47 (by rw [allMulRows_getD_eq]; decide) mul_chk_1_17_0 mul_chk_1_17_66 mul_chk_1_17_132 mul_chk_1_17_198 rfl b hab
  | 18, _ => exact row4 18 (by omega) (mulChunk1.getD 9 []) 46 (by rw [allMulRows_getD_eq]; decide) mul_chk_1_18_0 mul_chk_1_18_66 mul_chk_1_18_132 mul_chk_1_18_198 rfl b hab
  | 19, _ => exact row4 19 (by omega) (mulChunk1.getD 10 []) 45 (by rw [allMulRows_getD_eq]; decide) mul_chk_1_19_0 mul_chk_1_19_66 mul_chk_1_19_132 mul_chk_1_19_198 rfl b hab
  | 20, _ => exact row4 20 (by omega) (mulChunk1.getD 11 []) 44 (by rw [allMulRows_getD_eq]; decide) mul_chk_1_20_0 mul_chk_1_20_66 mul_chk_1_20_132 mul_chk_1_20_198 rfl b hab
  | 21, _ => exact row4 21 (by omega) (mulChunk1.getD 12 []) 43 (by rw [allMulRows_getD_eq]; decide) mul_chk_1_21_0 mul_chk_1_21_66 mul_chk_1_21_132 mul_chk_1_21_198 rfl b hab
  | 22, _ => exact row4 22 (by omega) (mulChunk1.getD 13 []) 42 (by rw [allMulRows_getD_eq]; decide) mul_chk_1_22_0 mul_chk_1_22_66 mul_chk_1_22_132 mul_chk_1_22_198 rfl b hab
  | 23, _ => exact row4 23 (by omega) (mulChunk1.getD 14 []) 41 (by rw [allMulRows_getD_eq]; decide) mul_chk_1_23_0 mul_chk_1_23_66 mul_chk_1_23_132 mul_chk_1_23_198 rfl b hab
  | 24, _ => exact row4 24 (by omega) (mulChunk1.getD 15 []) 40 (by rw [allMulRows_getD_eq]; decide) mul_chk_1_24_0 mul_chk_1_24_66 mul_chk_1_24_132 mul_chk_1_24_198 rfl b hab
  | 25, _ => exact row4 25 (by omega) (mulChunk1.getD 16 []) 39 (by rw [allMulRows_getD_eq]; decide) mul_chk_1_25_0 mul_chk_1_25_66 mul_chk_1_25_132 mul_chk_1_25_198 rfl b hab
  | 26, _ => exact row4 26 (by omega) (mulChunk2.getD 0 []) 38 (by rw [allMulRows_getD_eq]; decide) mul_chk_2_26_0 mul_chk_2_26_66 mul_chk_2_26_132 mul_chk_2_26_198 rfl b hab
  | 27, _ => exact row4 27 (by omega) (mulChunk2.getD 1 []) 37 (by rw [allMulRows_getD_eq]; decide) mul_chk_2_27_0 mul_chk_2_27_66 mul_chk_2_27_132 mul_chk_2_27_198 rfl b hab
  | 28, _ => exact row4 28 (by omega) (mulChunk2.getD 2 []) 36 (by rw [allMulRows_getD_eq]; decide) mul_chk_2_28_0 mul_chk_2_28_66 mul_chk_2_28_132 mul_chk_2_28_198 rfl b hab
  | 29, _ => exact row4 29 (by omega) (mulChunk3.getD 0 []) 35 (by rw [allMulRows_getD_eq]; decide) mul_chk_3_29_0 mul_chk_3_29_66 mul_chk_3_29_132 mul_chk_3_29_198 rfl b hab
  | 30, _ => exact row4 30 (by omega) (mulChunk3.getD 1 []) 34 (by rw [allMulRows_getD_eq]; decide) mul_chk_3_30_0 mul_chk_3_30_66 mul_chk_3_30_132 mul_chk_3_30_198 rfl b hab
  | 31, _ => exact row4 31 (by omega) (mulChunk3.getD 2 []) 33 (by rw [allMulRows_getD_eq]; decide) mul_chk_3_31_0 mul_chk_3_31_66 mul_chk_3_31_132 mul_chk_3_31_198 rfl b hab
  | 32, _ => exact row4 32 (by omega) (mulChunk3.getD 3 []) 32 (by rw [allMulRows_getD_eq]; decide) mul_chk_3_32_0 mul_chk_3_32_66 mul_chk_3_32_132 mul_chk_3_32_198 rfl b hab
  | 33, _ => exact row4 33 (by omega) (mulChunk3.getD 4 []) 31 (by rw [allMulRows_getD_eq]; decide) mul_chk_3_33_0 mul_chk_3_33_66 mul_chk_3_33_132 mul_chk_3_33_198 rfl b hab
  | 34, _ => exact row4 34 (by omega) (mulChunk3.getD 5 []) 30 (by rw [allMulRows_getD_eq]; decide) mul_chk_3_34_0 mul_chk_3_34_66 mul_chk_3_34_132 mul_chk_3_34_198 rfl b hab
  | 35, _ => exact row4 35 (by omega) (mulChunk3.getD 6 []) 29 (by rw [allMulRows_getD_eq]; decide) mul_chk_3_35_0 mul_chk_3_35_66 mul_chk_3_35_132 mul_chk_3_35_198 rfl b hab
  | 36, _ => exact row4 36 (by omega) (mulChunk4.getD 0 []) 28 (by rw [allMulRows_getD_eq]; decide) mul_chk_4_36_0 mul_chk_4_36_66 mul_chk_4_36_132 mul_chk_4_36_198 rfl b hab
  | 37, _ => exact row4 37 (by omega) (mulChunk4.getD 1 []) 27 (by rw [allMulRows_getD_eq]; decide) mul_chk_4_37_0 mul_chk_4_37_66 mul_chk_4_37_132 mul_chk_4_37_198 rfl b hab
  | 38, _ => exact row4 38 (by omega) (mulChunk4.getD 2 []) 26 (by rw [allMulRows_getD_eq]; decide) mul_chk_4_38_0 mul_chk_4_38_66 mul_chk_4_38_132 mul_chk_4_38_198 rfl b hab
  | 39, _ => exact row4 39 (by omega) (mulChunk4.getD 3 []) 25 (by rw [allMulRows_getD_eq]; decide) mul_chk_4_39_0 mul_chk_4_39_66 mul_chk_4_39_132 mul_chk_4_39_198 rfl b hab
  | 40, _ => exact row4 40 (by omega) (mulChunk4.getD 4 []) 24 (by rw [allMulRows_getD_eq]; decide) mul_chk_4_40_0 mul_chk_4_40_66 mul_chk_4_40_132 mul_chk_4_40_198 rfl b hab
  | 41, _ => exact row4 41 (by omega) (mulChunk4.getD 5 []) 23 (by rw [allMulRows_getD_eq]; decide) mul_chk_4_41_0 mul_chk_4_41_66 mul_chk_4_41_132 mul_chk_4_41_198 rfl b hab
  | 42, _ => exact row4 42 (by omega) (mulChunk4.getD 6 []) 22 (by rw [allMulRows_getD_eq]; decide) mul_chk_4_42_0 mul_chk_4_42_66 mul_chk_4_42_132 mul_chk_4_42_198 rfl b hab
  | 43, _ => exact row4 43 (by omega) (mulChunk4.getD 7 []) 21 (by rw [allMulRows_getD_eq]; decide) mul_chk_4_43_0 mul_chk_4_43_66 mul_chk_4_43_132 mul_chk_4_43_198 rfl b hab
  | 44, _ => exact row4 44 (by omega) (mulChunk5.getD 0 []) 20 (by rw [allMulRows_getD_eq]; decide) mul_chk_5_44_0 mul_chk_5_44_66 mul_chk_5_44_132 mul_chk_5_44_198 rfl b hab
  | 45, _ => exact row4 45 (by omega) (mulChunk5.getD 1 []) 19 (by rw [allMulRows_getD_eq]; decide) mul_chk_5_45_0 mul_chk_5_45_66 mul_chk_5_45_132 mul_chk_5_45_198 rfl b hab
  | 46, _ => exact row4 46 (by omega) (mulChunk5.getD 2 []) 18 (by rw [allMulRows_getD_eq]; decide) mul_chk_5_46_0 mul_chk_5_46_66 mul_chk_5_46_132 mul_chk_5_46_198 rfl b hab
  | 47, _ => exact row4 47 (by omega) (mulChunk5.getD 3 []) 17 (by rw [allMulRows_getD_eq]; decide) mul_chk_5_47_0 mul_chk_5_47_66 mul_chk_5_47_132 mul_chk_5_47_198 rfl b hab
  | 48, _ => exact row4 48 (by omega) (mulChunk5.getD 4 []) 16 (by rw [allMulRows_getD_eq]; decide) mul_chk_5_48_0 mul_chk_5_48_66 mul_chk_5_48_132 mul_chk_5_48_198 rfl b hab
  | 49, _ => exact row4 49 (by omega) (mulChunk5.getD 5 []) 15 (by rw [allMulRows_getD_eq]; decide) mul_chk_5_49_0 mul_chk_5_49_66 mul_chk_5_49_132 mul_chk_5_49_198 rfl b hab
  | 50, _ => exact row4 50 (by omega) (mulChunk5.getD 6 []) 14 (by rw [allMulRows_getD_eq]; decide) mul_chk_5_50_0 mul_chk_5_50_66 mul_chk_5_50_132 mul_chk_5_50_198 rfl b hab
  | 51, _ => exact row4 51 (by omega) (mulChunk5.getD 7 []) 13 (by rw [allMulRows_getD_eq]; decide) mul_chk_5_51_0 mul_chk_5_51_66 mul_chk_5_51_132 mul_chk_5_51_198 rfl b hab
  | 52, _ => exact row4 52 (by omega) (mulChunk5.getD 8 []) 12 (by rw [allMulRows_getD_eq]; decide) mul_chk_5_52_0 mul_chk_5_52_66 mul_chk_5_52_132 mul_chk_5_52_198 rfl b hab
  | 53, _ => exact row4 53 (by omega) (mulChunk5.getD 9 []) 11 (by rw [allMulRows_getD_eq]; decide) mul_chk_5_53_0 mul_chk_5_53_66 mul_chk_5_53_132 mul_chk_5_53_198 rfl b hab
  | 54, _ => exact row4 54 (by omega) (mulChunk5.getD 10 []) 10 (by rw [allMulRows_getD_eq]; decide) mul_chk_5_54_0 mul_chk_5_54_66 mul_chk_5_54_132 mul_chk_5_54_198 rfl b hab
  | 55, _ => exact row4 55 (by omega) (mulChunk5.getD 11 []) 9 (by rw [allMulRows_getD_eq]; decide) mul_chk_5_55_0 mul_chk_5_55_66 mul_chk_5_55_132 mul_chk_5_55_198 rfl b hab
  | 56, _ => exact row4 56 (by omega) (mulChunk5.getD 12 []) 8 (by rw [allMulRows_getD_eq]; decide) mul_chk_5_56_0 mul_chk_5_56_66 mul_chk_5_56_132 mul_chk_5_56_198 rfl b hab
  | 57, _ => exact row4 57 (by omega) (mulChunk5.getD 13 []) 7 (by rw [allMulRows_getD_eq]; decide) mul_chk_5_57_0 mul_chk_5_57_66 mul_chk_5_57_132 mul_chk_5_57_198 rfl b hab
  | 58, _ => exact row4 58 (by omega) (mulChunk5.getD 14 []) 6 (by rw [allMulRows_getD_eq]; decide) mul_chk_5_58_0 mul_chk_5_58_66 mul_chk_5_58_132 mul_chk_5_58_198 rfl b hab
  | 59, _ => exact row4 59 (by omega) (mulChunk6.getD 0 []) 5 (by rw [allMulRows_getD_eq]; decide) mul_chk_6_59_0 mul_chk_6_59_66 mul_chk_6_59_132 mul_chk_6_59_198 rfl b hab
  | 60, _ => exact row4 60 (by omega) (mulChunk6.getD 1 []) 4 (by rw [allMulRows_getD_eq]; decide) mul_chk_6_60_0 mul_chk_6_60_66 mul_chk_6_60_132 mul_chk_6_60_198 rfl b hab
  | 61, _ => exact row4 61 (by omega) (mulChunk6.getD 2 []) 3 (by rw [allMulRows_getD_eq]; decide) mul_chk_6_61_0 mul_chk_6_61_66 mul_chk_6_61_132 mul_chk_6_61_198 rfl b hab
  | 62, _ => exact row4 62 (by omega) (mulChunk7.getD 0 []) 2 (by rw [allMulRows_getD_eq]; decide) mul_chk_7_62_0 mul_chk_7_62_66 mul_chk_7_62_132 mul_chk_7_62_198 rfl b hab
  | 63, _ => exact row4 63 (by omega) (mulChunk7.getD 1 []) 1 (by rw [allMulRows_getD_eq]; decide) mul_chk_7_63_0 mul_chk_7_63_66 mul_chk_7_63_132 mul_chk_7_63_198 rfl b hab
  | 64, _ => exact row3 64 (by omega) (mulChunk7.getD 2 []) 66 (by rw [allMulRows_getD_eq]; decide) mul_chk_7_64_0 mul_chk_7_64_66 mul_chk_7_64_132 rfl b hab
  | 65, _ => exact row3 65 (by omega) (mulChunk7.getD 3 []) 65 (by rw [allMulRows_getD_eq]; decide) mul_chk_7_65_0 mul_chk_7_65_66 mul_chk_7_65_132 rfl b hab
  | 66, _ => exact row3 66 (by omega) (mulChunk7.getD 4 []) 64 (by rw [allMulRows_getD_eq]; decide) mul_chk_7_66_0 mul_chk_7_66_66 mul_chk_7_66_132 rfl b hab
  | 67, _ => exact row3 67 (by omega) (mulChunk7.getD 5 []) 63 (by rw [allMulRows_getD_eq]; decide) mul_chk_7_67_0 mul_chk_7_67_66 mul_chk_7_67_132 rfl b hab
  | 68, _ => exact row3 68 (by omega) (mulChunk8.getD 0 []) 62 (by rw [allMulRows_getD_eq]; decide) mul_chk_8_68_0 mul_chk_8_68_66 mul_chk_8_68_132 rfl b hab
  | 69, _ => exact row3 69 (by omega) (mulChunk8.getD 1 []) 61 (by rw [allMulRows_getD_eq]; decide) mul_chk_8_69_0 mul_chk_8_69_66 mul_chk_8_69_132 rfl b hab
  | 70, _ => exact row3 70 (by omega) (mulChunk8.getD 2 []) 60 (by rw [allMulRows_getD_eq]; decide) mul_chk_8_70_0 mul_chk_8_70_66 mul_chk_8_70_132 rfl b hab
  | 71, _ => exact row3 71 (by omega) (mulChunk8.getD 3 []) 59 (by rw [allMulRows_getD_eq]; decide) mul_chk_8_71_0 mul_chk_8_71_66 mul_chk_8_71_132 rfl b hab
  | 72, _ => exact row3 72 (by omega) (mulChunk8.getD 4 []) 58 (by rw [allMulRows_getD_eq]; decide) mul_chk_8_72_0 mul_chk_8_72_66 mul_chk_8_72_132 rfl b hab
  | 73, _ => exact row3 73 (by omega) (mulChunk8.getD 5 []) 57 (by rw [allMulRows_getD_eq]; decide) mul_chk_8_73_0 mul_chk_8_73_66 mul_chk_8_73_132 rfl b hab
  | 74, _ => exact row3 74 (by omega) (mulChunk9.getD 0 []) 56 (by rw [allMulRows_getD_eq]; decide) mul_chk_9_74_0 mul_chk_9_74_66 mul_chk_9_74_132 rfl b hab
  | 75, _ => exact row3 75 (by omega) (mulChunk9.getD 1 []) 55 (by rw [allMulRows_getD_eq]; decide) mul_chk_9_75_0 mul_chk_9_75_66 mul_chk_9_75_132 rfl b hab
  | 76, _ => exact row3 76 (by omega) (mulChunk9.getD 2 []) 54 (by rw [allMulRows_getD_eq]; decide) mul_chk_9_76_0 mul_chk_9_76_66 mul_chk_9_76_132 rfl b hab
  | 77, _ => exact row3 77 (by omega) (mulChunk9.getD 3 []) 53 (by rw [allMulRows_getD_eq]; decide) mul_chk_9_77_0 mul_chk_9_77_66 mul_chk_9_77_132 rfl b hab
  | 78, _ => exact row3 78 (by omega) (mulChunk9.getD 4 []) 52 (by rw [allMulRows_getD_eq]; decide) mul_chk_9_78_0 mul_chk_9_78_66 mul_chk_9_78_132 rfl b hab
  | 79, _ => exact row3 79 (by omega) (mulChunk9.getD 5 []) 51 (by rw [allMulRows_getD_eq]; decide) mul_chk_9_79_0 mul_chk_9_79_66 mul_chk_9_79_132 rfl b hab
  | 80, _ => exact row3 80 (by omega) (mulChunk9.getD 6 []) 50 (by rw [allMulRows_getD_eq]; decide) mul_chk_9_80_0 mul_chk_9_80_66 mul_chk_9_80_132 rfl b hab
  | 81, _ => exact row3 81 (by omega) (mulChunk9.getD 7 []) 49 (by rw [allMulRows_getD_eq]; decide) mul_chk_9_81_0 mul_chk_9_81_66 mul_chk_9_81_132 rfl b hab
  | 82, _ => exact row3 82 (by omega) (mulChunk10.getD 0 []) 48 (by rw [allMulRows_getD_eq]; decide) mul_chk_10_82_0 mul_chk_10_82_66 mul_chk_10_82_132 rfl b hab
  | 83, _ => exact row3 83 (by omega) (mulChunk10.getD 1 []) 47 (by rw [allMulRows_getD_eq]; decide) mul_chk_10_83_0 mul_chk_10_83_66 mul_chk_10_83_132 rfl b hab
  | 84, _ => exact row3 84 (by omega) (mulChunk10.getD 2 []) 46 (by rw [allMulRows_getD_eq]; decide) mul_chk_10_84_0 mul_chk_10_84_66 mul_chk_10_84_132 rfl b hab
  | 85, _ => exact row3 85 (by omega) (mulChunk10.getD 3 []) 45 (by rw [allMulRows_getD_eq]; decide) mul_chk_10_85_0 mul_chk_10_85_66 mul_chk_10_85_132 rfl b hab
  | 86, _ => exact row3 86 (by omega) (mulChunk10.getD 4 []) 44 (by rw [allMulRows_getD_eq]; decide) mul_chk_10_86_0 mul_chk_10_86_66 mul_chk_10_86_132 rfl b hab
  | 87, _ => exact row3 87 (by omega) (mulChunk10.getD 5 []) 43 (by rw [allMulRows_getD_eq]; decide) mul_chk_10_87_0 mul_chk_10_87_66 mul_chk_10_87_132 rfl b hab
  | 88, _ => exact row3 88 (by omega) (mulChunk10.getD 6 []) 42 (by rw [allMulRows_getD_eq]; decide) mul_chk_10_88_0 mul_chk_10_88_66 mul_chk_10_88_132 rfl b hab
  | 89, _ => exact row3 89 (by omega) (mulChunk10.getD 7 []) 41 (by rw [allMulRows_getD_eq]; decide) mul_chk_10_89_0 mul_chk_10_89_66 mul_chk_10_89_132 rfl b hab
  | 90, _ => exact row3 90 (by omega) (mulChunk10.getD 8 []) 40 (by rw [allMulRows_getD_eq]; decide) mul_chk_10_90_0 mul_chk_10_90_66 mul_chk_10_90_132 rfl b hab
  | 91, _ => exact row3 91 (by omega) (mulChunk10.getD 9 []) 39 (by rw [allMulRows_getD_eq]; decide) mul_chk_10_91_0 mul_chk_10_91_66 mul_chk_10_91_132 rfl b hab
  | 92, _ => exact row3 92 (by omega) (mulChunk10.getD 10 []) 38 (by rw [allMulRows_getD_eq]; decide) mul_chk_10_92_0 mul_chk_10_92_66 mul_chk_10_92_132 rfl b hab
  | 93, _ => exact row3 93 (by omega) (mulChunk11.getD 0 []) 37 (by rw [allMulRows_getD_eq]; decide) mul_chk_11_93_0 mul_chk_11_93_66 mul_chk_11_93_132 rfl b hab
  | 94, _ => exact row3 94 (by omega) (mulChunk11.getD 1 []) 36 (by rw [allMulRows_getD_eq]; decide) mul_chk_11_94_0 mul_chk_11_94_66 mul_chk_11_94_132 rfl b hab
  | 95, _ => exact row3 95 (by omega) (mulChunk11.getD 2 []) 35 (by rw [allMulRows_getD_eq]; decide) mul_chk_11_95_0 mul_chk_11_95_66 mul_chk_11_95_132 rfl b hab
  | 96, _ => exact row3 96 (by omega) (mulChunk12.getD 0 []) 34 (by rw [allMulRows_getD_eq]; decide) mul_chk_12_96_0 mul_chk_12_96_66 mul_chk_12_96_132 rfl b hab
  | 97, _ => exact row3 97 (by omega) (mulChunk12.getD 1 []) 33 (by rw [allMulRows_getD_eq]; decide) mul_chk_12_97_0 mul_chk_12_97_66 mul_chk_12_97_132 rfl b hab
  | 98, _ => exact row3 98 (by omega) (mulChunk12.getD 2 []) 32 (by rw [allMulRows_getD_eq]; decide) mul_chk_12_98_0 mul_chk_12_98_66 mul_chk_12_98_132 rfl b hab
  | 99, _ => exact row3 99 (by omega) (mulChunk12.getD 3 []) 31 (by rw [allMulRows_getD_eq]; decide) mul_chk_12_99_0 mul_chk_12_99_66 mul_chk_12_99_132 rfl b hab
  | 100, _ => exact row3 100 (by omega) (mulChunk12.getD 4 []) 30 (by rw [allMulRows_getD_eq]; decide) mul_chk_12_100_0 mul_chk_12_100_66 mul_chk_12_100_132 rfl b hab
  | 101, _ => exact row3 101 (by omega) (mulChunk12.getD 5 []) 29 (by rw [allMulRows_getD_eq]; decide) mul_chk_12_101_0 mul_chk_12_101_66 mul_chk_12_101_132 rfl b hab
  | 102, _ => exact row3 102 (by omega) (mulChunk13.getD 0 []) 28 (by rw [allMulRows_getD_eq]; decide) mul_chk_13_102_0 mul_chk_13_102_66 mul_chk_13_102_132 rfl b hab
  | 103, _ => exact row3 103 (by omega) (mulChunk13.getD 1 []) 27 (by rw [allMulRows_getD_eq]; decide) mul_chk_13_103_0 mul_chk_13_103_66 mul_chk_13_103_132 rfl b hab
  | 104, _ => exact row3 104 (by omega) (mulChunk13.getD 2 []) 26 (by rw [allMulRows_getD_eq]; decide) mul_chk_13_104_0 mul_chk_13_104_66 mul_chk_13_104_132 rfl b hab
  | 105, _ => exact row3 105 (by omega) (mulChunk13.getD 3 []) 25 (by rw [allMulRows_getD_eq]; decide) mul_chk_13_105_0 mul_chk_13_105_66 mul_chk_13_105_132 rfl b hab
  | 106, _ => exact row3 106 (by omega) (mulChunk13.getD 4 []) 24 (by rw [allMulRows_getD_eq]; decide) mul_chk_13_106_0 mul_chk_13_106_66 mul_chk_13_106_132 rfl b hab
  | 107, _ => exact row3 107 (by omega) (mulChunk13.getD 5 []) 23 (by rw [allMulRows_getD_eq]; decide) mul_chk_13_107_0 mul_chk_13_107_66 mul_chk_13_107_132 rfl b hab
  | 108, _ => exact row3 108 (by omega) (mulChunk14.getD 0 []) 22 (by rw [allMulRows_getD_eq]; decide) mul_chk_14_108_0 mul_chk_14_108_66 mul_chk_14_108_132 rfl b hab
  | 109, _ => exact row3 109 (by omega) (mulChunk14.getD 1 []) 21 (by rw [allMulRows_getD_eq]; decide) mul_chk_14_109_0 mul_chk_14_109_66 mul_chk_14_109_132 rfl b hab
  | 110, _ => exact row3 110 (by omega) (mulChunk14.getD 2 []) 20 (by rw [allMulRows_getD_eq]; decide) mul_chk_14_110_0 mul_chk_14_110_66 mul_chk_14_110_132 rfl b hab
  | 111, _ => exact row3 111 (by omega) (mulChunk14.getD 3 []) 19 (by rw [allMulRows_getD_eq]; decide) mul_chk_14_111_0 mul_chk_14_111_66 mul_chk_14_111_132 rfl b hab
  | 112, _ => exact row3 112 (by omega) (mulChunk14.getD 4 []) 18 (by rw [allMulRows_getD_eq]; decide) mul_chk_14_112_0 mul_chk_14_112_66 mul_chk_14_112_132 rfl b hab
  | 113, _ => exact row3 113 (by omega) (mulChunk14.getD 5 []) 17 (by rw [allMulRows_getD_eq]; decide) mul_chk_14_113_0 mul_chk_14_113_66 mul_chk_14_113_132 rfl b hab
  | 114, _ => exact row3 114 (by omega) (mulChunk14.getD 6 []) 16 (by rw [allMulRows_getD_eq]; decide) mul_chk_14_114_0 mul_chk_14_114_66 mul_chk_14_114_132 rfl b hab
  | 115, _ => exact row3 115 (by omega) (mulChunk14.getD 7 []) 15 (by rw [allMulRows_getD_eq]; decide) mul_chk_14_115_0 mul_chk_14_115_66 mul_chk_14_115_132 rfl b hab
  | 116, _ => exact row3 116 (by omega) (mulChunk14.getD 8 []) 14 (by rw [allMulRows_getD_eq]; decide) mul_chk_14_116_0 mul_chk_14_116_66 mul_chk_14_116_132 rfl b hab
  | 117, _ => exact row3 117 (by omega) (mulChunk15.getD 0 []) 13 (by rw [allMulRows_getD_eq]; decide) mul_chk_15_117_0 mul_chk_15_117_66 mul_chk_15_117_132 rfl b hab
  | 118, _ => exact row3 118 (by omega) (mulChunk15.getD 1 []) 12 (by rw [allMulRows_getD_eq]; decide) mul_chk_15_118_0 mul_chk_15_118_66 mul_chk_15_118_132 rfl b hab
  | 119, _ => exact row3 119 (by omega) (mulChunk15.getD 2 []) 11 (by rw [allMulRows_getD_eq]; decide) mul_chk_15_119_0 mul_chk_15_119_66 mul_chk_15_119_132 rfl b hab
  | 120, _ => exact row3 120 (by omega) (mulChunk15.getD 3 []) 10 (by rw [allMulRows_getD_eq]; decide) mul_chk_15_120_0 mul_chk_15_120_66 mul_chk_15_120_132 rfl b hab
  | 121, _ => exact row3 121 (by omega) (mulChunk15.getD 4 []) 9 (by rw [allMulRows_getD_eq]; decide) mul_chk_15_121_0 mul_chk_15_121_66 mul_chk_15_121_132 rfl b hab
  | 122, _ => exact row3 122 (by omega) (mulChunk15.getD 5 []) 8 (by rw [allMulRows_getD_eq]; decide) mul_chk_15_122_0 mul_chk_15_122_66 mul_chk_15_122_132 rfl b hab
  | 123, _ => exact row3 123 (by omega) (mulChunk15.getD 6 []) 7 (by rw [allMulRows_getD_eq]; decide) mul_chk_15_123_0 mul_chk_15_123_66 mul_chk_15_123_132 rfl b hab
  | 124, _ => exact row3 124 (by omega) (mulChunk15.getD 7 []) 6 (by rw [allMulRows_getD_eq]; decide) mul_chk_15_124_0 mul_chk_15_124_66 mul_chk_15_124_132 rfl b hab
  | 125, _ => exact row3 125 (by omega) (mulChunk15.getD 8 []) 5 (by rw [allMulRows_getD_eq]; decide) mul_chk_15_125_0 mul_chk_15_125_66 mul_chk_15_125_132 rfl b hab
  | 126, _ => exact row3 126 (by omega) (mulChunk15.getD 9 []) 4 (by rw [allMulRows_getD_eq]; decide) mul_chk_15_126_0 mul_chk_15_126_66 mul_chk_15_126_132 rfl b hab
  | 127, _ => exact row3 127 (by omega) (mulChunk15.getD 10 []) 3 (by rw [allMulRows_getD_eq]; decide) mul_chk_15_127_0 mul_chk_15_127_66 mul_chk_15_127_132 rfl b hab
  | 128, _ => exact row3 128 (by omega) (mulChunk16.getD 0 []) 2 (by rw [allMulRows_getD_eq]; decide) mul_chk_16_128_0 mul_chk_16_128_66 mul_chk_16_128_132 rfl b hab
  | 129, _ => exact row3 129 (by omega) (mulChunk16.getD 1 []) 1 (by rw [allMulRows_getD_eq]; decide) mul_chk_16_129_0 mul_chk_16_129_66 mul_chk_16_129_132 rfl b hab
  | 130, _ => exact row2 130 (by omega) (mulChunk16.getD 2 []) 66 (by rw [allMulRows_getD_eq]; decide) mul_chk_16_130_0 mul_chk_16_130_66 rfl b hab
  | 131, _ => exact row2 131 (by omega) (mulChunk16.getD 3 []) 65 (by rw [allMulRows_getD_eq]; decide) mul_chk_16_131_0 mul_chk_16_131_66 rfl b hab
  | 132, _ => exact row2 132 (by omega) (mulChunk16.getD 4 []) 64 (by rw [allMulRows_getD_eq]; decide) mul_chk_16_132_0 mul_chk_16_132_66 rfl b hab
  | 133, _ => exact row2 133 (by omega) (mulChunk16.getD 5 []) 63 (by rw [allMulRows_getD_eq]; decide) mul_chk_16_133_0 mul_chk_16_133_66 rfl b hab
  | 134, _ => exact row2 134 (by omega) (mulChunk17.getD 0 []) 62 (by rw [allMulRows_getD_eq]; decide) mul_chk_17_134_0 mul_chk_17_134_66 rfl b hab
  | 135, _ => exact row2 135 (by omega) (mulChunk17.getD 1 []) 61 (by rw [allMulRows_getD_eq]; decide) mul_chk_17_135_0 mul_chk_17_135_66 rfl b hab
  | 136, _ => exact row2 136 (by omega) (mulChunk17.getD 2 []) 60 (by rw [allMulRows_getD_eq]; decide) mul_chk_17_136_0 mul_chk_17_136_66 rfl b hab
  | 137, _ => exact row2 137 (by omega) (mulChunk17.getD 3 []) 59 (by rw [allMulRows_getD_eq]; decide) mul_chk_17_137_0 mul_chk_17_137_66 rfl b hab
  | 138, _ => exact row2 138 (by omega) (mulChunk17.getD 4 []) 58 (by rw [allMulRows_getD_eq]; decide) mul_chk_17_138_0 mul_chk_17_138_66 rfl b hab
  | 139, _ => exact row2 139 (by omega) (mulChunk17.getD 5 []) 57 (by rw [allMulRows_getD_eq]; decide) mul_chk_17_139_0 mul_chk_17_139_66 rfl b hab
  | 140, _ => exact row2 140 (by omega) (mulChunk17.getD 6 []) 56 (by rw [allMulRows_getD_eq]; decide) mul_chk_17_140_0 mul_chk_17_140_66 rfl b hab
  | 141, _ => exact row2 141 (by omega) (mulChunk17.getD 7 []) 55 (by rw [allMulRows_getD_eq]; decide) mul_chk_17_141_0 mul_chk_17_141_66 rfl b hab
  | 142, _ => exact row2 142 (by omega) (mulChunk17.getD 8 []) 54 (by rw [allMulRows_getD_eq]; decide) mul_chk_17_142_0 mul_chk_17_142_66 rfl b hab
  | 143, _ => exact row2 143 (by omega) (mulChunk18.getD 0 []) 53 (by rw [allMulRows_getD_eq]; decide) mul_chk_18_143_0 mul_chk_18_143_66 rfl b hab
  | 144, _ => exact row2 144 (by omega) (mulChunk18.getD 1 []) 52 (by rw [allMulRows_getD_eq]; decide) mul_chk_18_144_0 mul_chk_18_144_66 rfl b hab
  | 145, _ => exact row2 145 (by omega) (mulChunk18.getD 2 []) 51 (by rw [allMulRows_getD_eq]; decide) mul_chk_18_145_0 mul_chk_18_145_66 rfl b hab
  | 146, _ => exact row2 146 (by omega) (mulChunk18.getD 3 []) 50 (by rw [allMulRows_getD_eq]; decide) mul_chk_18_146_0 mul_chk_18_146_66 rfl b hab
  | 147, _ => exact row2 147 (by omega) (mulChunk18.getD 4 []) 49 (by rw [allMulRows_getD_eq]; decide) mul_chk_18_147_0 mul_chk_18_147_66 rfl b hab
  | 148, _ => exact row2 148 (by omega) (mulChunk18.getD 5 []) 48 (by rw [allMulRows_getD_eq]; decide) mul_chk_18_148_0 mul_chk_18_148_66 rfl b hab
  | 149, _ => exact row2 149 (by omega) (mulChunk18.getD 6 []) 47 (by rw [allMulRows_getD_eq]; decide) mul_chk_18_149_0 mul_chk_18_149_66 rfl b hab
  | 150, _ => exact row2 150 (by omega) (mulChunk18.getD 7 []) 46 (by rw [allMulRows_getD_eq]; decide) mul_chk_18_150_0 mul_chk_18_150_66 rfl b hab
  | 151, _ => exact row2 151 (by omega) (mulChunk18.getD 8 []) 45 (by rw [allMulRows_getD_eq]; decide) mul_chk_18_151_0 mul_chk_18_151_66 rfl b hab
  | 152, _ => exact row2 152 (by omega) (mulChunk18.getD 9 []) 44 (by rw [allMulRows_getD_eq]; decide) mul_chk_18_152_0 mul_chk_18_152_66 rfl b hab
  | 153, _ => exact row2 153 (by omega) (mulChunk18.getD 10 []) 43 (by rw [allMulRows_getD_eq]; decide) mul_chk_18_153_0 mul_chk_18_153_66 rfl b hab
  | 154, _ => exact row2 154 (by omega) (mulChunk18.getD 11 []) 42 (by rw [allMulRows_getD_eq]; decide) mul_chk_18_154_0 mul_chk_18_154_66 rfl b hab
  | 155, _ => exact row2 155 (by omega) (mulChunk18.getD 12 []) 41 (by rw [allMulRows_getD_eq]; decide) mul_chk_18_155_0 mul_chk_18_155_66 rfl b hab
  | 156, _ => exact row2 156 (by omega) (mulChunk18.getD 13 []) 40 (by rw [allMulRows_getD_eq]; decide) mul_chk_18_156_0 mul_chk_18_156_66 rfl b hab
  | 157, _ => exact row2 157 (by omega) (mulChunk18.getD 14 []) 39 (by rw [allMulRows_getD_eq]; decide) mul_chk_18_157_0 mul_chk_18_157_66 rfl b hab
  | 158, _ => exact row2 158 (by omega) (mulChunk18.getD 15 []) 38 (by rw [allMulRows_getD_eq]; decide) mul_chk_18_158_0 mul_chk_18_158_66 rfl b hab
  | 159, _ => exact row2 159 (by omega) (mulChunk19.getD 0 []) 37 (by rw [allMulRows_getD_eq]; decide) mul_chk_19_159_0 mul_chk_19_159_66 rfl b hab
  | 160, _ => exact row2 160 (by omega) (mulChunk19.getD 1 []) 36 (by rw [allMulRows_getD_eq]; decide) mul_chk_19_160_0 mul_chk_19_160_66 rfl b hab
  | 161, _ => exact row2 161 (by omega) (mulChunk19.getD 2 []) 35 (by rw [allMulRows_getD_eq]; decide) mul_chk_19_161_0 mul_chk_19_161_66 rfl b hab
  | 162, _ => exact row2 162 (by omega) (mulChunk19.getD 3 []) 34 (by rw [allMulRows_getD_eq]; decide) mul_chk_19_162_0 mul_chk_19_162_66 rfl b hab
  | 163, _ => exact row2 163 (by omega) (mulChunk19.getD 4 []) 33 (by rw [allMulRows_getD_eq]; decide) mul_chk_19_163_0 mul_chk_19_163_66 rfl b hab
  | 164, _ => exact row2 164 (by omega) (mulChunk19.getD 5 []) 32 (by rw [allMulRows_getD_eq]; decide) mul_chk_19_164_0 mul_chk_19_164_66 rfl b hab
  | 165, _ => exact row2 165 (by omega) (mulChunk19.getD 6 []) 31 (by rw [allMulRows_getD_eq]; decide) mul_chk_19_165_0 mul_chk_19_165_66 rfl b hab
  | 166, _ => exact row2 166 (by omega) (mulChunk19.getD 7 []) 30 (by rw [allMulRows_getD_eq]; decide) mul_chk_19_166_0 mul_chk_19_166_66 rfl b hab
  | 167, _ => exact row2 167 (by omega) (mulChunk19.getD 8 []) 29 (by rw [allMulRows_getD_eq]; decide) mul_chk_19_167_0 mul_chk_19_167_66 rfl b hab
  | 168, _ => exact row2 168 (by omega) (mulChunk19.getD 9 []) 28 (by rw [allMulRows_getD_eq]; decide) mul_chk_19_168_0 mul_chk_19_168_66 rfl b hab
  | 169, _ => exact row2 169 (by omega) (mulChunk19.getD 10 []) 27 (by rw [allMulRows_getD_eq]; decide) mul_chk_19_169_0 mul_chk_19_169_66 rfl b hab
  | 170, _ => exact row2 170 (by omega) (mulChunk19.getD 11 []) 26 (by rw [allMulRows_getD_eq]; decide) mul_chk_19_170_0 mul_chk_19_170_66 rfl b hab
  | 171, _ => exact row2 171 (by omega) (mulChunk20.getD 0 []) 25 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_171_0 mul_chk_20_171_66 rfl b hab
  | 172, _ => exact row2 172 (by omega) (mulChunk20.getD 1 []) 24 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_172_0 mul_chk_20_172_66 rfl b hab
  | 173, _ => exact row2 173 (by omega) (mulChunk20.getD 2 []) 23 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_173_0 mul_chk_20_173_66 rfl b hab
  | 174, _ => exact row2 174 (by omega) (mulChunk20.getD 3 []) 22 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_174_0 mul_chk_20_174_66 rfl b hab
  | 175, _ => exact row2 175 (by omega) (mulChunk20.getD 4 []) 21 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_175_0 mul_chk_20_175_66 rfl b hab
  | 176, _ => exact row2 176 (by omega) (mulChunk20.getD 5 []) 20 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_176_0 mul_chk_20_176_66 rfl b hab
  | 177, _ => exact row2 177 (by omega) (mulChunk20.getD 6 []) 19 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_177_0 mul_chk_20_177_66 rfl b hab
  | 178, _ => exact row2 178 (by omega) (mulChunk20.getD 7 []) 18 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_178_0 mul_chk_20_178_66 rfl b hab
  | 179, _ => exact row2 179 (by omega) (mulChunk20.getD 8 []) 17 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_179_0 mul_chk_20_179_66 rfl b hab
  | 180, _ => exact row2 180 (by omega) (mulChunk20.getD 9 []) 16 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_180_0 mul_chk_20_180_66 rfl b hab
  | 181, _ => exact row2 181 (by omega) (mulChunk20.getD 10 []) 15 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_181_0 mul_chk_20_181_66 rfl b hab
  | 182, _ => exact row2 182 (by omega) (mulChunk20.getD 11 []) 14 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_182_0 mul_chk_20_182_66 rfl b hab
  | 183, _ => exact row2 183 (by omega) (mulChunk20.getD 12 []) 13 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_183_0 mul_chk_20_183_66 rfl b hab
  | 184, _ => exact row2 184 (by omega) (mulChunk20.getD 13 []) 12 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_184_0 mul_chk_20_184_66 rfl b hab
  | 185, _ => exact row2 185 (by omega) (mulChunk20.getD 14 []) 11 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_185_0 mul_chk_20_185_66 rfl b hab
  | 186, _ => exact row2 186 (by omega) (mulChunk20.getD 15 []) 10 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_186_0 mul_chk_20_186_66 rfl b hab
  | 187, _ => exact row2 187 (by omega) (mulChunk20.getD 16 []) 9 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_187_0 mul_chk_20_187_66 rfl b hab
  | 188, _ => exact row2 188 (by omega) (mulChunk20.getD 17 []) 8 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_188_0 mul_chk_20_188_66 rfl b hab
  | 189, _ => exact row2 189 (by omega) (mulChunk20.getD 18 []) 7 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_189_0 mul_chk_20_189_66 rfl b hab
  | 190, _ => exact row2 190 (by omega) (mulChunk20.getD 19 []) 6 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_190_0 mul_chk_20_190_66 rfl b hab
  | 191, _ => exact row2 191 (by omega) (mulChunk20.getD 20 []) 5 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_191_0 mul_chk_20_191_66 rfl b hab
  | 192, _ => exact row2 192 (by omega) (mulChunk20.getD 21 []) 4 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_192_0 mul_chk_20_192_66 rfl b hab
  | 193, _ => exact row2 193 (by omega) (mulChunk20.getD 22 []) 3 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_193_0 mul_chk_20_193_66 rfl b hab
  | 194, _ => exact row2 194 (by omega) (mulChunk20.getD 23 []) 2 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_194_0 mul_chk_20_194_66 rfl b hab
  | 195, _ => exact row2 195 (by omega) (mulChunk20.getD 24 []) 1 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_195_0 mul_chk_20_195_66 rfl b hab
  | 196, _ => exact row1 196 (by omega) (mulChunk20.getD 25 []) 66 (by rw [allMulRows_getD_eq]; decide) mul_chk_20_196_0 rfl b hab
  | 197, _ => exact row1 197 (by omega) (mulChunk21.getD 0 []) 65 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_197_0 rfl b hab
  | 198, _ => exact row1 198 (by omega) (mulChunk21.getD 1 []) 64 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_198_0 rfl b hab
  | 199, _ => exact row1 199 (by omega) (mulChunk21.getD 2 []) 63 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_199_0 rfl b hab
  | 200, _ => exact row1 200 (by omega) (mulChunk21.getD 3 []) 62 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_200_0 rfl b hab
  | 201, _ => exact row1 201 (by omega) (mulChunk21.getD 4 []) 61 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_201_0 rfl b hab
  | 202, _ => exact row1 202 (by omega) (mulChunk21.getD 5 []) 60 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_202_0 rfl b hab
  | 203, _ => exact row1 203 (by omega) (mulChunk21.getD 6 []) 59 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_203_0 rfl b hab
  | 204, _ => exact row1 204 (by omega) (mulChunk21.getD 7 []) 58 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_204_0 rfl b hab
  | 205, _ => exact row1 205 (by omega) (mulChunk21.getD 8 []) 57 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_205_0 rfl b hab
  | 206, _ => exact row1 206 (by omega) (mulChunk21.getD 9 []) 56 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_206_0 rfl b hab
  | 207, _ => exact row1 207 (by omega) (mulChunk21.getD 10 []) 55 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_207_0 rfl b hab
  | 208, _ => exact row1 208 (by omega) (mulChunk21.getD 11 []) 54 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_208_0 rfl b hab
  | 209, _ => exact row1 209 (by omega) (mulChunk21.getD 12 []) 53 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_209_0 rfl b hab
  | 210, _ => exact row1 210 (by omega) (mulChunk21.getD 13 []) 52 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_210_0 rfl b hab
  | 211, _ => exact row1 211 (by omega) (mulChunk21.getD 14 []) 51 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_211_0 rfl b hab
  | 212, _ => exact row1 212 (by omega) (mulChunk21.getD 15 []) 50 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_212_0 rfl b hab
  | 213, _ => exact row1 213 (by omega) (mulChunk21.getD 16 []) 49 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_213_0 rfl b hab
  | 214, _ => exact row1 214 (by omega) (mulChunk21.getD 17 []) 48 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_214_0 rfl b hab
  | 215, _ => exact row1 215 (by omega) (mulChunk21.getD 18 []) 47 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_215_0 rfl b hab
  | 216, _ => exact row1 216 (by omega) (mulChunk21.getD 19 []) 46 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_216_0 rfl b hab
  | 217, _ => exact row1 217 (by omega) (mulChunk21.getD 20 []) 45 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_217_0 rfl b hab
  | 218, _ => exact row1 218 (by omega) (mulChunk21.getD 21 []) 44 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_218_0 rfl b hab
  | 219, _ => exact row1 219 (by omega) (mulChunk21.getD 22 []) 43 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_219_0 rfl b hab
  | 220, _ => exact row1 220 (by omega) (mulChunk21.getD 23 []) 42 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_220_0 rfl b hab
  | 221, _ => exact row1 221 (by omega) (mulChunk21.getD 24 []) 41 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_221_0 rfl b hab
  | 222, _ => exact row1 222 (by omega) (mulChunk21.getD 25 []) 40 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_222_0 rfl b hab
  | 223, _ => exact row1 223 (by omega) (mulChunk21.getD 26 []) 39 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_223_0 rfl b hab
  | 224, _ => exact row1 224 (by omega) (mulChunk21.getD 27 []) 38 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_224_0 rfl b hab
  | 225, _ => exact row1 225 (by omega) (mulChunk21.getD 28 []) 37 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_225_0 rfl b hab
  | 226, _ => exact row1 226 (by omega) (mulChunk21.getD 29 []) 36 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_226_0 rfl b hab
  | 227, _ => exact row1 227 (by omega) (mulChunk21.getD 30 []) 35 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_227_0 rfl b hab
  | 228, _ => exact row1 228 (by omega) (mulChunk21.getD 31 []) 34 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_228_0 rfl b hab
  | 229, _ => exact row1 229 (by omega) (mulChunk21.getD 32 []) 33 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_229_0 rfl b hab
  | 230, _ => exact row1 230 (by omega) (mulChunk21.getD 33 []) 32 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_230_0 rfl b hab
  | 231, _ => exact row1 231 (by omega) (mulChunk21.getD 34 []) 31 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_231_0 rfl b hab
  | 232, _ => exact row1 232 (by omega) (mulChunk21.getD 35 []) 30 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_232_0 rfl b hab
  | 233, _ => exact row1 233 (by omega) (mulChunk21.getD 36 []) 29 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_233_0 rfl b hab
  | 234, _ => exact row1 234 (by omega) (mulChunk21.getD 37 []) 28 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_234_0 rfl b hab
  | 235, _ => exact row1 235 (by omega) (mulChunk21.getD 38 []) 27 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_235_0 rfl b hab
  | 236, _ => exact row1 236 (by omega) (mulChunk21.getD 39 []) 26 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_236_0 rfl b hab
  | 237, _ => exact row1 237 (by omega) (mulChunk21.getD 40 []) 25 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_237_0 rfl b hab
  | 238, _ => exact row1 238 (by omega) (mulChunk21.getD 41 []) 24 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_238_0 rfl b hab
  | 239, _ => exact row1 239 (by omega) (mulChunk21.getD 42 []) 23 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_239_0 rfl b hab
  | 240, _ => exact row1 240 (by omega) (mulChunk21.getD 43 []) 22 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_240_0 rfl b hab
  | 241, _ => exact row1 241 (by omega) (mulChunk21.getD 44 []) 21 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_241_0 rfl b hab
  | 242, _ => exact row1 242 (by omega) (mulChunk21.getD 45 []) 20 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_242_0 rfl b hab
  | 243, _ => exact row1 243 (by omega) (mulChunk21.getD 46 []) 19 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_243_0 rfl b hab
  | 244, _ => exact row1 244 (by omega) (mulChunk21.getD 47 []) 18 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_244_0 rfl b hab
  | 245, _ => exact row1 245 (by omega) (mulChunk21.getD 48 []) 17 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_245_0 rfl b hab
  | 246, _ => exact row1 246 (by omega) (mulChunk21.getD 49 []) 16 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_246_0 rfl b hab
  | 247, _ => exact row1 247 (by omega) (mulChunk21.getD 50 []) 15 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_247_0 rfl b hab
  | 248, _ => exact row1 248 (by omega) (mulChunk21.getD 51 []) 14 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_248_0 rfl b hab
  | 249, _ => exact row1 249 (by omega) (mulChunk21.getD 52 []) 13 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_249_0 rfl b hab
  | 250, _ => exact row1 250 (by omega) (mulChunk21.getD 53 []) 12 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_250_0 rfl b hab
  | 251, _ => exact row1 251 (by omega) (mulChunk21.getD 54 []) 11 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_251_0 rfl b hab
  | 252, _ => exact row1 252 (by omega) (mulChunk21.getD 55 []) 10 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_252_0 rfl b hab
  | 253, _ => exact row1 253 (by omega) (mulChunk21.getD 56 []) 9 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_253_0 rfl b hab
  | 254, _ => exact row1 254 (by omega) (mulChunk21.getD 57 []) 8 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_254_0 rfl b hab
  | 255, _ => exact row1 255 (by omega) (mulChunk21.getD 58 []) 7 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_255_0 rfl b hab
  | 256, _ => exact row1 256 (by omega) (mulChunk21.getD 59 []) 6 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_256_0 rfl b hab
  | 257, _ => exact row1 257 (by omega) (mulChunk21.getD 60 []) 5 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_257_0 rfl b hab
  | 258, _ => exact row1 258 (by omega) (mulChunk21.getD 61 []) 4 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_258_0 rfl b hab
  | 259, _ => exact row1 259 (by omega) (mulChunk21.getD 62 []) 3 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_259_0 rfl b hab
  | 260, _ => exact row1 260 (by omega) (mulChunk21.getD 63 []) 2 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_260_0 rfl b hab
  | 261, _ => exact row1 261 (by omega) (mulChunk21.getD 64 []) 1 (by rw [allMulRows_getD_eq]; decide) mul_chk_21_261_0 rfl b hab
  | _ + 262, han => omega

theorem T8_mul_upper (a b : Fin 262) (hab : a.1 ≤ b.1) :
    T8 (adj8 a) * T8 b =
    ((((1 : ℚ) / ((Nat.factorial 8 : ℚ) * (Nat.factorial 8 : ℚ))) : ℂ)) •
      ∑ s : Fin 262, ((upperMulCoeff a b s : ℕ) : ℂ) • T8 s := by
  have hinc := upperMulPacked_strictInc a b hab
  exact T8_mul_of_vec8_eq (adj8 a) b (upperMulPacked a b)
    (packedValid_of_strictInc 130 _ 0 hinc)
    (fun s => decodePacked_lt_B40_of_strictInc 130 _ 0 s hinc)
    (mulClosedFormVec_eq_upperMulPacked a b hab)

private lemma swap01_slice_eq (a : Fin 262) (off len : ℕ)
    (hcheck : checkSwapCol (mkPow33 B40) ((mats8.drop off).take len) ((mulSwap01Col.drop off).take len) = true)
    (ha_lo : off ≤ a.1) (ha_hi : a.1 < off + len) :
    mulClosedFormVec (mkPow33 B40) (mat8 a) (mat8 ⟨24, by omega⟩) 4 =
    unpackToVec8 (mkPow33 B40) 130 (mulSwap01Col[a.1]'(by rw [mulSwap01Col_length]; exact a.2)) Vec8.zero := by
  let i := a.1 - off
  have h1 : i < ((mats8.drop off).take len).length := by simp [mats8_length]; omega
  have h2 : i < ((mulSwap01Col.drop off).take len).length := by simp [mulSwap01Col_length]; omega
  have h := checkSwapCol_sound (mkPow33 B40) _ _ hcheck i h1 h2
  have hA : ((mats8.drop off).take len)[i]'h1 = mat8 a := by
    rw [mat8_eq_getElem a]; simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
  have hB : B_swap01 = mat8 ⟨24, by omega⟩ := rfl
  have hP : ((mulSwap01Col.drop off).take len)[i]'h2 =
      mulSwap01Col[a.1]'(by rw [mulSwap01Col_length]; exact a.2) := by
    simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
  rw [hA, hB, hP] at h; exact h

theorem T8_mul_swap01 (a : Fin 262) :
    T8 a * T8 ⟨24, by omega⟩ =
    ((((1 : ℚ) / ((Nat.factorial 8 : ℚ) * (Nat.factorial 8 : ℚ))) : ℂ)) •
      ∑ s : Fin 262, ((decodePacked 130 (mulSwap01Col[a.1]'(by rw [mulSwap01Col_length]; exact a.2)) s : ℕ) : ℂ) • T8 s := by
  have ha : a.1 < mulSwap01Col.length := by rw [mulSwap01Col_length]; exact a.2
  have hinc := mulSwap01Col_strictInc _ (List.getElem_mem ha)
  have heq : mulClosedFormVec (mkPow33 B40) (mat8 a) (mat8 ⟨24, by omega⟩) 4 =
      unpackToVec8 (mkPow33 B40) 130 (mulSwap01Col[a.1]'ha) Vec8.zero := by
    if h0 : a.1 < 66 then exact swap01_slice_eq a 0 66 swap01_col_p0_ok (by omega) h0
    else if h1 : a.1 < 132 then exact swap01_slice_eq a 66 66 swap01_col_p1_ok (by omega) h1
    else if h2 : a.1 < 198 then exact swap01_slice_eq a 132 66 swap01_col_p2_ok (by omega) h2
    else exact swap01_slice_eq a 198 64 swap01_col_p3_ok (by omega) (by omega)
  exact T8_mul_of_vec8_eq a ⟨24, by omega⟩ (mulSwap01Col[a.1]'ha)
    (packedValid_of_strictInc 130 _ 0 hinc)
    (fun s => decodePacked_lt_B40_of_strictInc 130 _ 0 s hinc)
    heq

end Entanglement.LowDimK8
