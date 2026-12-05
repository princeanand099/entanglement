/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK8BoundsBase
import Entanglement.LowDimK8SOSCert

/-!
# Non-Circular No-Overflow & Upper-Triangle Chunk Lifting (`d = 4, k = 8`)

Lifts the pure-Core `decide +kernel` checks in `LowDimK8BoundsBase` / `LowDimK8Bounds0..3` /
`LowDimK8Bounds` / `LowDimK8ZBounds` into exact Mathlib propositions consumed by
`LowDimK8SOSCert.posSemidef_of_acc8_cert`:
1. `packedValid_of_packedValidB`, `rowValid_of_rowValidB`, `chunkValid_of_chunkValidB`:
   Boolean validity implies `PackedValid 130 p` for every packed entry.
2. `decodePacked_le`: unconditional pure-arithmetic bound `decodePacked fuel x s ≤ fuel * 2 ^ 39`.
3. `addRowPack_models`, `addChunkPack_models`, `addChunksPack_models`:
   `addChunksPack (mkPow33 B64)` models exact `chunksPackSum` in base `B64 = 2 ^ 64`.
4. `getPosB64_eq_of_models`, `packSum_lt_of_checkPackBound`:
   Non-circular exact extraction of `chunksPackSum chs s < B44 = 2 ^ 44` from `checkPackBound`.
5. `no_overflow_B416`: `M ≤ 2 ^ 183` and `K < 2 ^ 44` imply `32 * (M * M) * K < B416 = 2 ^ 416`.
6. `chunkSigned_append`, `chunkPos_append`, `chunkNeg_append`, `chunkPackSum_append`:
   Exact additivity across the 22 chunk partitions.
7. `chunkSigned_eq_upperTriCoeff`:
   Exact equality between `chunkSigned zs rows c` and `upperTriCoeff` on `Fin 262`.
-/

open scoped BigOperators

namespace Entanglement.LowDimK8

/-! ### 1. Boolean Validity → `PackedValid` -/

theorem packedValid_of_packedValidB :
    ∀ (fuel x : ℕ), packedValidB fuel x = true → PackedValid fuel x
  | 0, _, _ => trivial
  | fuel + 1, x, h => by
    unfold PackedValid
    unfold packedValidB at h
    by_cases hx : (x == 0) = true
    · simp [hx]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨h.1, packedValid_of_packedValidB fuel (x / P48) h.2⟩

theorem rowValid_of_rowValidB :
    ∀ (ps : List ℕ), rowValidB ps = true → ∀ p ∈ ps, PackedValid 130 p
  | [], _, _, hp => absurd hp (by simp)
  | p :: ps, h, q, hq => by
    simp only [rowValidB, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact packedValid_of_packedValidB 130 q h.1
    · exact rowValid_of_rowValidB ps h.2 q hmem

theorem chunkValid_of_chunkValidB :
    ∀ (rows : List (List ℕ)), chunkValidB rows = true → ∀ r ∈ rows, ∀ p ∈ r, PackedValid 130 p
  | [], _, _, hr => absurd hr (by simp)
  | r :: rs, h, row, hrow => by
    simp only [chunkValidB, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hrow with rfl | hmem
    · exact rowValid_of_rowValidB row h.1
    · exact chunkValid_of_chunkValidB rs h.2 row hmem

/-! ### 2. Unconditional Pure-Arithmetic Bound `decodePacked fuel x s ≤ fuel * 2 ^ 39` -/

theorem decodePacked_le (s : Fin 262) :
    ∀ (fuel x : ℕ), decodePacked fuel x s ≤ fuel * 2 ^ 39
  | 0, _ => by simp [decodePacked]
  | fuel + 1, x => by
    unfold decodePacked
    by_cases hx : (x == 0) = true
    · simp [hx]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      have hterm : (if s.1 = x % P48 % 512 then x % P48 / 512 else 0) ≤ 2 ^ 39 := by
        split_ifs
        · have hmod : x % P48 < P48 := Nat.mod_lt x (by decide)
          have hP : P48 = 512 * 2 ^ 39 := by decide
          omega
        · exact Nat.zero_le _
      have ih := decodePacked_le s fuel (x / P48)
      have hadd : (fuel + 1) * 2 ^ 39 = 2 ^ 39 + fuel * 2 ^ 39 := by ring
      omega

theorem rowPackSum_le (s : Fin 262) :
    ∀ (ps : List ℕ), rowPackSum ps s ≤ ps.length * (130 * 2 ^ 39)
  | [] => by simp [rowPackSum]
  | p :: ps => by
    simp only [rowPackSum, List.length_cons]
    have h1 := decodePacked_le s 130 p
    have h2 := rowPackSum_le s ps
    have hadd : (ps.length + 1) * (130 * 2 ^ 39) = 130 * 2 ^ 39 + ps.length * (130 * 2 ^ 39) := by ring
    omega

/-- Total number of packed entries in a chunk of rows. -/
def chunkEntryCount : List (List ℕ) → ℕ
  | [] => 0
  | r :: rs => r.length + chunkEntryCount rs

theorem chunkPackSum_le (s : Fin 262) :
    ∀ (rows : List (List ℕ)), chunkPackSum rows s ≤ chunkEntryCount rows * (130 * 2 ^ 39)
  | [] => by simp [chunkPackSum, chunkEntryCount]
  | r :: rs => by
    simp only [chunkPackSum, chunkEntryCount]
    have h1 := rowPackSum_le s r
    have h2 := chunkPackSum_le s rs
    have hadd : (r.length + chunkEntryCount rs) * (130 * 2 ^ 39) =
        r.length * (130 * 2 ^ 39) + chunkEntryCount rs * (130 * 2 ^ 39) := by ring
    omega

/-- Sum of `chunkPackSum` across a list of chunks. -/
def chunksPackSum : List (List (List ℕ)) → Fin 262 → ℕ
  | [], _ => 0
  | ch :: chs, s => chunkPackSum ch s + chunksPackSum chs s

/-- Total entry count across a list of chunks. -/
def chunksEntryCount : List (List (List ℕ)) → ℕ
  | [] => 0
  | ch :: chs => chunkEntryCount ch + chunksEntryCount chs

theorem chunksPackSum_le (s : Fin 262) :
    ∀ (chs : List (List (List ℕ))),
      chunksPackSum chs s ≤ chunksEntryCount chs * (130 * 2 ^ 39)
  | [] => by simp [chunksPackSum, chunksEntryCount]
  | ch :: chs => by
    simp only [chunksPackSum, chunksEntryCount]
    have h1 := chunkPackSum_le s ch
    have h2 := chunksPackSum_le s chs
    have hadd : (chunkEntryCount ch + chunksEntryCount chs) * (130 * 2 ^ 39) =
        chunkEntryCount ch * (130 * 2 ^ 39) + chunksEntryCount chs * (130 * 2 ^ 39) := by ring
    omega

/-- Non-circular bound: 34,453 entries × 130 × 2^39 < 2^64 = B64. -/
theorem packSum_lt_B64_of_count {n : ℕ} (hn : n ≤ 34453) :
    n * (130 * 2 ^ 39) < B64 := by
  have hB : B64 = 2 ^ 64 := rfl
  have h1 : 34453 * (130 * 2 ^ 39) < 2 ^ 64 := by norm_num
  have h2 : n * (130 * 2 ^ 39) ≤ 34453 * (130 * 2 ^ 39) := Nat.mul_le_mul_right _ hn
  exact lt_of_le_of_lt h2 (hB.symm ▸ h1)

/-! ### 3. Base-`B64` Pack-Sum Modeling & Non-Circular Extraction -/

theorem addRowPack_models (B : ℕ) :
    ∀ (ps : List ℕ) (acc : Acc8) (pos neg : Fin 262 → ℕ),
      (∀ p ∈ ps, PackedValid 130 p) →
      Acc8.Models B acc pos neg →
      Acc8.Models B (addRowPack (mkPow33 B) ps acc) (fun s => pos s + rowPackSum ps s) neg
  | [], acc, pos, neg, _, hacc => by simpa [addRowPack, rowPackSum] using hacc
  | p :: ps, acc, pos, neg, hval, hacc => by
    have hp : PackedValid 130 p := hval p (by simp)
    have hps : ∀ q ∈ ps, PackedValid 130 q := fun q hq => hval q (by simp [hq])
    unfold addRowPack
    have hstep := addPackedPos_models B 1 130 p acc pos neg hp hacc
    have ih := addRowPack_models B ps _ _ _ hps hstep
    have heq : (fun s => (pos s + 1 * decodePacked 130 p s) + rowPackSum ps s) =
        (fun s => pos s + rowPackSum (p :: ps) s) := by
      funext s; simp only [rowPackSum, one_mul]; exact Nat.add_assoc _ _ _
    exact heq ▸ ih

theorem addChunkPack_models (B : ℕ) :
    ∀ (rows : List (List ℕ)) (acc : Acc8) (pos neg : Fin 262 → ℕ),
      (∀ r ∈ rows, ∀ p ∈ r, PackedValid 130 p) →
      Acc8.Models B acc pos neg →
      Acc8.Models B (addChunkPack (mkPow33 B) rows acc) (fun s => pos s + chunkPackSum rows s) neg
  | [], acc, pos, neg, _, hacc => by simpa [addChunkPack, chunkPackSum] using hacc
  | r :: rs, acc, pos, neg, hval, hacc => by
    have hr : ∀ p ∈ r, PackedValid 130 p := hval r (by simp)
    have hrs : ∀ r' ∈ rs, ∀ p ∈ r', PackedValid 130 p := fun r' hr' => hval r' (by simp [hr'])
    unfold addChunkPack
    have hstep := addRowPack_models B r acc pos neg hr hacc
    have ih := addChunkPack_models B rs _ _ _ hrs hstep
    have heq : (fun s => (pos s + rowPackSum r s) + chunkPackSum rs s) =
        (fun s => pos s + chunkPackSum (r :: rs) s) := by
      funext s; simp only [chunkPackSum]; exact Nat.add_assoc _ _ _
    exact heq ▸ ih

theorem addChunksPack_models (B : ℕ) :
    ∀ (chs : List (List (List ℕ))) (acc : Acc8) (pos neg : Fin 262 → ℕ),
      (∀ ch ∈ chs, ∀ r ∈ ch, ∀ p ∈ r, PackedValid 130 p) →
      Acc8.Models B acc pos neg →
      Acc8.Models B (addChunksPack (mkPow33 B) chs acc) (fun s => pos s + chunksPackSum chs s) neg
  | [], acc, pos, neg, _, hacc => by simpa [addChunksPack, chunksPackSum] using hacc
  | ch :: chs, acc, pos, neg, hval, hacc => by
    have hch : ∀ r ∈ ch, ∀ p ∈ r, PackedValid 130 p := hval ch (by simp)
    have hchs : ∀ c ∈ chs, ∀ r ∈ c, ∀ p ∈ r, PackedValid 130 p := fun c hc => hval c (by simp [hc])
    unfold addChunksPack
    have hstep := addChunkPack_models B ch acc pos neg hch hacc
    have ih := addChunksPack_models B chs _ _ _ hchs hstep
    have heq : (fun s => (pos s + chunkPackSum ch s) + chunksPackSum chs s) =
        (fun s => pos s + chunksPackSum (ch :: chs) s) := by
      funext s; simp only [chunksPackSum]; exact Nat.add_assoc _ _ _
    exact heq ▸ ih

private lemma getPosB64_eq_posLimb_aux (pow : Pow33) (a : Acc8) (ci : ℕ) (k : ℕ)
    (hk : ci / 33 = k) (hlt : k < 8) :
    getPosB64 pow a ci = (a.posLimb ⟨k, hlt⟩ / pow.get (ci % 33)) % B64 := by
  unfold getPosB64
  dsimp only
  rw [hk]
  interval_cases k <;> simp [Acc8.posLimb]

theorem getPosB64_eq_of_models {a : Acc8} {pos neg : Fin 262 → ℕ}
    (ha : Acc8.Models B64 a pos neg) (hpos : ∀ s : Fin 262, pos s < B64) (c : Fin 262) :
    getPosB64 (mkPow33 B64) a c.1 = pos c := by
  have hBpos : 0 < B64 := Nat.pow_pos (by omega)
  let l : Fin 8 := ⟨c.1 / 33, by omega⟩
  let r : Fin 33 := ⟨c.1 % 33, Nat.mod_lt _ (by omega)⟩
  have hslot : ∀ s : Fin 33, slotOf pos l s < B64 := fun s => by
    unfold slotOf; split_ifs with h; exact hpos _; exact hBpos
  have hcr : slotOf pos l r = pos c := by
    have hidx : l.1 * 33 + r.1 = c.1 := by dsimp only [l, r]; omega
    unfold slotOf; simp [hidx, c.2]
  rw [getPosB64_eq_posLimb_aux (mkPow33 B64) a c.1 (c.1 / 33) rfl (by omega)]
  have hpow : (mkPow33 B64).get (c.1 % 33) = B64 ^ r.1 := pow33_get_eq B64 r
  rw [hpow, ha.1 l, limb_extract_eq B64 (slotOf pos l) hslot r, hcr]

theorem checkPackBound_sound (pow : Pow33) (a : Acc8) (bound : ℕ) :
    ∀ (n : ℕ), checkPackBound pow a bound n = true →
      ∀ (i : ℕ), i < n → getPosB64 pow a i < bound
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    simp only [checkPackBound, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases heq : i = n
    · subst heq; exact h.1
    · exact checkPackBound_sound pow a bound n h.2 i (by omega)

/-- **Non-Circular No-Overflow Arithmetic**:
`M ≤ 2^183` and `K < 2^44` imply `32 * (M * M) * K < B416 = 2^416`. -/
theorem no_overflow_B416 {M K : ℕ} (hM : M ≤ 2 ^ 183) (hK : K < B44) :
    32 * (M * M) * K < B416 := by
  have hM2 : M * M ≤ 2 ^ 183 * 2 ^ 183 := Nat.mul_le_mul hM hM
  have h1 : 32 * (M * M) ≤ 32 * (2 ^ 183 * 2 ^ 183) := Nat.mul_le_mul_left 32 hM2
  have h2 : 32 * (M * M) * K ≤ 32 * (2 ^ 183 * 2 ^ 183) * K := Nat.mul_le_mul_right K h1
  have h3 : 32 * (2 ^ 183 * 2 ^ 183) * K < 32 * (2 ^ 183 * 2 ^ 183) * B44 :=
    Nat.mul_lt_mul_of_pos_left hK (by positivity)
  have h4 : 32 * (2 ^ 183 * 2 ^ 183) * B44 ≤ B416 := by
    have h44 : B44 = 2 ^ 44 := rfl
    have h416 : B416 = 2 ^ 416 := rfl
    rw [h44, h416]
    have hpow : 32 * (2 ^ 183 * 2 ^ 183) * 2 ^ 44 = 2 ^ 415 := by
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add, ← pow_add, ← pow_add]
    rw [hpow]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-! ### 4. Additivity Across Chunk Partitions & Exact `Fin 262` Equivalence -/

lemma chunkSigned_append (s : Fin 262) :
    ∀ (zs : List ZCol) (r₁ r₂ : List (List ℕ)),
      r₁.length ≤ zs.length →
      chunkSigned zs (r₁ ++ r₂) s =
      chunkSigned zs r₁ s + chunkSigned (zs.drop r₁.length) r₂ s
  | zs, [], r₂, _ => by simp [chunkSigned]
  | [], _ :: _, _, hlen => by simp at hlen
  | za :: zrest, row :: rrest, r₂, hlen => by
    simp only [List.cons_append, chunkSigned, List.length_cons, List.drop_succ_cons]
    have ih := chunkSigned_append s zrest rrest r₂ (by simpa using hlen)
    linarith

lemma chunkPackSum_append (s : Fin 262) :
    ∀ (r₁ r₂ : List (List ℕ)),
      chunkPackSum (r₁ ++ r₂) s = chunkPackSum r₁ s + chunkPackSum r₂ s
  | [], _ => by simp [chunkPackSum]
  | row :: rrest, r₂ => by
    simp only [List.cons_append, chunkPackSum, chunkPackSum_append s rrest r₂]
    exact (Nat.add_assoc _ _ _).symm

/-- `rowSigned` on a suffix of length `n` equals the exact `Finset.range` sum. -/
lemma rowSigned_eq_sum_range (za : ZCol) (s : Fin 262) :
    ∀ (isDiag : Bool) (zbs : List ZCol) (ps : List ℕ) (_hlen : zbs.length = ps.length),
      rowSigned za isDiag zbs ps s =
      ∑ j ∈ Finset.range zbs.length,
        (if isDiag ∧ j = 0 then dot16 za (zbs.getD j za)
         else 2 * dot16 za (zbs.getD j za)) *
        (decodePacked 130 (ps.getD j 0) s : ℤ)
  | _, [], [], _ => by simp [rowSigned]
  | isDiag, zb :: zbs, p :: ps, hlen => by
    have hlen' : zbs.length = ps.length := by simpa using hlen
    simp only [rowSigned, List.length_cons, Finset.sum_range_succ']
    rw [rowSigned_eq_sum_range za s false zbs ps hlen']
    have h0 : (if isDiag = true then dot16 za zb else dot16 za zb + dot16 za zb) =
        (if isDiag = true ∧ 0 = 0 then dot16 za ((zb :: zbs).getD 0 za)
         else 2 * dot16 za ((zb :: zbs).getD 0 za)) := by
      simp only [List.getD_cons_zero, and_true]; split_ifs <;> ring
    have htail :
        (∑ j ∈ Finset.range zbs.length,
          (if false = true ∧ j = 0 then dot16 za (zbs.getD j za) else 2 * dot16 za (zbs.getD j za)) *
          (decodePacked 130 (ps.getD j 0) s : ℤ)) =
        ∑ k ∈ Finset.range zbs.length,
          (if isDiag = true ∧ k + 1 = 0 then dot16 za ((zb :: zbs).getD (k + 1) za)
           else 2 * dot16 za ((zb :: zbs).getD (k + 1) za)) *
          (decodePacked 130 ((p :: ps).getD (k + 1) 0) s : ℤ) := by
      refine Finset.sum_congr rfl fun k _ => by simp
    rw [h0, htail]
    simp only [List.getD_cons_zero]
    ring

/-- **Full 262-Row Upper-Triangle Equivalence**:
When `zs` has length 262 and `rows` has 262 upper-triangle rows whose entry `(a, b - a)`
decodes to `mulCoeff a b`, `chunkSigned zs rows c` equals `upperTriCoeff` on `Fin 262`. -/
theorem chunkSigned_eq_upperTriCoeff
    (zs : List ZCol) (hzs : zs.length = 262)
    (rows : List (List ℕ)) (hrows : rows.length = 262)
    (mulCoeff : Fin 262 → Fin 262 → Fin 262 → ℕ)
    (hrowLen : ∀ a : Fin 262, (rows[a.1]'(by omega)).length = 262 - a.1)
    (hmatch : ∀ (a b : Fin 262) (_hab : a.1 ≤ b.1) (s : Fin 262),
      decodePacked 130 ((rows[a.1]'(by omega)).getD (b.1 - a.1) 0) s = mulCoeff a b s)
    (c : Fin 262) :
    chunkSigned zs rows c = upperTriCoeff (fun a => zs[a.1]'(by omega)) mulCoeff c := by
  have hdrop : ∀ (m : ℕ) (hm : m ≤ 262),
      chunkSigned (zs.drop (262 - m)) (rows.drop (262 - m)) c =
      ∑ a ∈ Finset.univ.filter (fun a : Fin 262 => 262 - m ≤ a.1),
        (dot16 (zs[a.1]'(by omega)) (zs[a.1]'(by omega)) * (mulCoeff a a c : ℤ) +
         ∑ b : Fin 262, if a.1 < b.1 then
           (2 * dot16 (zs[a.1]'(by omega)) (zs[b.1]'(by omega))) * (mulCoeff a b c : ℤ) else 0) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.sub_zero]
      have h1 : zs.drop 262 = [] := List.drop_eq_nil_iff.mpr (by omega)
      have h2 : rows.drop 262 = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [h1, h2]
      have hemp : Finset.univ.filter (fun a : Fin 262 => 262 ≤ a.1) = ∅ := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hemp]; simp [chunkSigned]
    | succ k ih =>
      have hk : k ≤ 262 := by omega
      let a0 : Fin 262 := ⟨262 - (k + 1), by omega⟩
      have ha0_val : a0.1 = 262 - (k + 1) := rfl
      have hstep_z : zs.drop (262 - (k + 1)) = (zs[a0.1]'(by omega)) :: zs.drop (262 - k) := by
        have hidx : 262 - k = a0.1 + 1 := by omega
        rw [hidx, ← List.cons_getElem_drop_succ (h := by omega)]
      have hstep_r : rows.drop (262 - (k + 1)) = (rows[a0.1]'(by omega)) :: rows.drop (262 - k) := by
        have hidx : 262 - k = a0.1 + 1 := by omega
        rw [hidx, ← List.cons_getElem_drop_succ (h := by omega)]
      rw [hstep_z, hstep_r, chunkSigned, ih hk]
      have hfilt : Finset.univ.filter (fun a : Fin 262 => 262 - (k + 1) ≤ a.1) =
          insert a0 (Finset.univ.filter (fun a : Fin 262 => 262 - k ≤ a.1)) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : a0 ∉ Finset.univ.filter (fun a : Fin 262 => 262 - k ≤ a.1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilt, Finset.sum_insert hnotmem]
      congr 1
      have hlen_eq : ((zs[a0.1]'(by omega)) :: zs.drop (262 - k)).length =
          (rows[a0.1]'(by omega)).length := by
        rw [hrowLen a0]; simp [hzs]; omega
      rw [rowSigned_eq_sum_range _ c true _ _ hlen_eq]
      have hlen_z : ((zs[a0.1]'(by omega)) :: zs.drop (262 - k)).length = k + 1 := by
        simp [hzs]; omega
      rw [hlen_z, Finset.sum_range_succ']
      have hdiag0 :
          (if true = true ∧ 0 = 0 then
            dot16 (zs[a0.1]'(by omega)) (((zs[a0.1]'(by omega)) :: zs.drop (262 - k)).getD 0 (zs[a0.1]'(by omega)))
           else 2 * dot16 (zs[a0.1]'(by omega)) (((zs[a0.1]'(by omega)) :: zs.drop (262 - k)).getD 0 (zs[a0.1]'(by omega)))) *
          (decodePacked 130 ((rows[a0.1]'(by omega)).getD 0 0) c : ℤ) =
          dot16 (zs[a0.1]'(by omega)) (zs[a0.1]'(by omega)) * (mulCoeff a0 a0 c : ℤ) := by
        simp only [and_self, ↓reduceIte, List.getD_cons_zero]
        have hm0 := hmatch a0 a0 (le_refl _) c
        simp only [Nat.sub_self] at hm0
        rw [hm0]
      rw [hdiag0, add_comm]
      congr 1
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (b : Fin 262) hb => b.1 - (a0.1 + 1)) ?_ ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        simp only [Finset.mem_range]; omega
      · intro b₁ hb₁ b₂ hb₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
        exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_range] at hj
        refine ⟨⟨a0.1 + 1 + j, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · dsimp only; omega
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, List.getD_cons_succ]
        have hgetZ : (zs.drop (262 - k)).getD (b.1 - (a0.1 + 1)) (zs[a0.1]'(by omega)) = zs[b.1]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_drop]
          have hidx : 262 - k + (b.1 - (a0.1 + 1)) = b.1 := by omega
          rw [hidx, List.getElem?_eq_getElem (by omega)]
          rfl
        have hsub : b.1 - (a0.1 + 1) + 1 = b.1 - a0.1 := by omega
        rw [hgetZ, hsub, hmatch a0 b (Nat.le_of_lt hb) c]
  have hfull := hdrop 262 (le_refl _)
  simp only [Nat.sub_self, List.drop_zero, Nat.zero_le, Finset.filter_true] at hfull
  rw [hfull, Finset.sum_add_distrib]
  rfl

end Entanglement.LowDimK8
