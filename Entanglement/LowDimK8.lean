/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.ChoiSandwich
import Entanglement.SymPowerBridge
import Entanglement.SymPowerChannel
import Entanglement.LowDimK8Reps
import Entanglement.LowDimK8MulBridge
import Entanglement.LowDimK8Bounds
import Entanglement.LowDimK8BoundsLift
import Entanglement.LowDimK8SOSCert
import Entanglement.LowDimK8SOSBridge
import Entanglement.LowDimK8QPT
import Entanglement.LowDimK8JP
import Entanglement.LowDimK8JM
import Entanglement.LowDimK8Haff
import Entanglement.LowDimK8HaffLift

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

/-!
# Extension of Proposition 6.1 to `d = 4` (`k = 8`, `α_*(4) = -14504/57661 < -1/4`)

Assembles the complete, zero-axiom-beyond-Lean-core formal proof of `proposition_6_1_d4`:
1. `allMulRows_packSum_lt_B44`: lifts the 4 pack-bound shards (`LowDimK8Bounds0..3`) and
   `totalPackAcc_lt_B44` to `∀ s : Fin 262, chunkPackSum allMulRows s < B44`.
2. `sos_posSemidef_of_22chunks`: uniform 22-chunk `Acc8.Models B416` lifter combining
   `evalChunk_models`, `no_overflow_B416`, `chunkSigned_eq_upperTriCoeff`, `T8_mul_upper`,
   and `posSemidef_of_acc8_cert`.
3. Instantiates the 3 rational SOS PSD certificates (`JP`, `JM`, `QPT`) and the exact
   Haffnian annihilation identity (`(J - Q) * symOp 8 4 1 (swap01Perm 8) = 0`).
4. Combines `bipartiteChoi_symJL_symJM_eq`, `wernerParam_d4_k8`, `choiApply_symJL_symJM_maxEnt`,
   and `proposition_3_4_choi_sandwich` to establish `proposition_6_1_d4`.
-/

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace Entanglement

namespace LowDimK8

open SymPower SymPowerComb

/-! ### 1. Exact Integer Denominators and Helper Bridges -/

private def D_JP : ℕ :=
  3087478480925813646915091623698050001894068694114685058593750000000000000000000000000000000000000000000000000000000

private def D_JM : ℕ :=
  301511570402911488956551916376762695497467645909637212753295898437500000000000000000000000000000000000000000000000000000

private def D_QPT : ℕ :=
  200923995270578251699493155436409959515180438756942749023437500000000000000000000000000000000000000000000000000000000000

private def D_Haff : ℕ :=
  326700000000000000

private lemma zcolBoundB_sound {M : ℕ} {z : ZCol} (h : zcolBoundB M z = true) :
    ∀ t : Fin 16, (z.get t).natAbs ≤ M := by
  cases z with
  | mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
    simp only [zcolBoundB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
    intro t
    fin_cases t <;> simpa [ZCol.get]

private lemma checkTotal_eq_checkTotalAcc_aux (acc : Acc8) (pow : Pow33) :
    ∀ (f : Pow33 → ℕ → List ℤ → Bool),
      (∀ c, f pow c [] = true) →
      (∀ c t rest, f pow c (t :: rest) =
        ((acc.getSigned pow c + acc.getSigned pow (adj8Nat c) == t) && f pow (c + 1) rest)) →
      ∀ c l, f pow c l = checkTotalAcc acc pow c l := by
  intro f hnil hcons c l
  induction l generalizing c with
  | nil => rw [hnil]; rfl
  | cons t rest ih =>
    rw [hcons, ih (c + 1)]
    rfl

private lemma evalHaff_eq_evalHaffAcc (pow : Pow33) :
    ∀ (vs : List ℤ) (ps : List ℕ) (acc : Acc8),
      evalHaff pow vs ps acc = evalHaffAcc pow vs ps acc
  | [], _, acc => rfl
  | _ :: _, [], acc => rfl
  | v :: vs, p :: ps, acc => by
    unfold evalHaff evalHaffAcc
    dsimp only
    exact evalHaff_eq_evalHaffAcc pow vs ps _

private lemma checkZeroAcc_eq_checkZeroAccB (pow : Pow33) :
    ∀ (n : ℕ) (acc : Acc8),
      checkZeroAcc pow n acc = checkZeroAccB pow n acc
  | 0, acc => rfl
  | n + 1, acc => by
    unfold checkZeroAcc checkZeroAccB
    rw [checkZeroAcc_eq_checkZeroAccB pow n acc]

/-! ### 2. Total Pack-Bound Proof (`chunkPackSum allMulRows s < B44`) -/

private lemma chunksEntryCount_all_le :
    chunksEntryCount (mulShard0 ++ mulShard1 ++ mulShard2 ++ mulShard3) ≤ 34453 := by
  decide +kernel

private lemma allMulRows_packSum_lt_B44 (s : Fin 262) :
    chunkPackSum allMulRows s < B44 := by
  have hval0 : ∀ ch ∈ mulShard0, ∀ r ∈ ch, ∀ p ∈ r, PackedValid 130 p := fun ch hch =>
    chunkValid_of_chunkValidB ch (List.all_eq_true.mp mulShard0_packedValid_ok ch hch)
  have hval1 : ∀ ch ∈ mulShard1, ∀ r ∈ ch, ∀ p ∈ r, PackedValid 130 p := fun ch hch =>
    chunkValid_of_chunkValidB ch (List.all_eq_true.mp mulShard1_packedValid_ok ch hch)
  have hval2 : ∀ ch ∈ mulShard2, ∀ r ∈ ch, ∀ p ∈ r, PackedValid 130 p := fun ch hch =>
    chunkValid_of_chunkValidB ch (List.all_eq_true.mp mulShard2_packedValid_ok ch hch)
  have hval3 : ∀ ch ∈ mulShard3, ∀ r ∈ ch, ∀ p ∈ r, PackedValid 130 p := fun ch hch =>
    chunkValid_of_chunkValidB ch (List.all_eq_true.mp mulShard3_packedValid_ok ch hch)
  have hm0 : Acc8.Models B64 exp_pack_0 (chunksPackSum mulShard0) (fun _ => 0) := by
    rw [← mulShard0_packSum_eq]
    simpa using addChunksPack_models B64 mulShard0 Acc8.zero (fun _ => 0) (fun _ => 0) hval0
      (Acc8.models_zero B64)
  have hm1 : Acc8.Models B64 exp_pack_1 (chunksPackSum mulShard1) (fun _ => 0) := by
    rw [← mulShard1_packSum_eq]
    simpa using addChunksPack_models B64 mulShard1 Acc8.zero (fun _ => 0) (fun _ => 0) hval1
      (Acc8.models_zero B64)
  have hm2 : Acc8.Models B64 exp_pack_2 (chunksPackSum mulShard2) (fun _ => 0) := by
    rw [← mulShard2_packSum_eq]
    simpa using addChunksPack_models B64 mulShard2 Acc8.zero (fun _ => 0) (fun _ => 0) hval2
      (Acc8.models_zero B64)
  have hm3 : Acc8.Models B64 exp_pack_3 (chunksPackSum mulShard3) (fun _ => 0) := by
    rw [← mulShard3_packSum_eq]
    simpa using addChunksPack_models B64 mulShard3 Acc8.zero (fun _ => 0) (fun _ => 0) hval3
      (Acc8.models_zero B64)
  have hmAll : Acc8.Models B64 totalPackAcc (chunkPackSum allMulRows) (fun _ => 0) := by
    have h0123 := Acc8.models_add (Acc8.models_add (Acc8.models_add hm0 hm1) hm2) hm3
    have hpos_eq :
        (fun x => chunksPackSum mulShard0 x + chunksPackSum mulShard1 x +
          chunksPackSum mulShard2 x + chunksPackSum mulShard3 x) = chunkPackSum allMulRows := by
      funext x
      simp only [chunksPackSum, mulShard0, mulShard1, mulShard2, mulShard3, allMulRows,
        chunkPackSum_append]
      omega
    have hneg_eq : (fun _ : Fin 262 => 0 + 0 + 0 + 0) = (fun _ => 0) := rfl
    rw [hpos_eq, hneg_eq] at h0123
    exact h0123
  have hlt64 : ∀ x : Fin 262, chunkPackSum allMulRows x < B64 := by
    intro x
    have heq_sum : chunkPackSum allMulRows x =
        chunksPackSum (mulShard0 ++ mulShard1 ++ mulShard2 ++ mulShard3) x := by
      simp only [mulShard0, mulShard1, mulShard2, mulShard3, List.cons_append, List.nil_append,
        chunksPackSum, allMulRows, chunkPackSum_append]
      omega
    rw [heq_sum]
    exact lt_of_le_of_lt (chunksPackSum_le x (mulShard0 ++ mulShard1 ++ mulShard2 ++ mulShard3))
      (packSum_lt_B64_of_count chunksEntryCount_all_le)
  have hget := getPosB64_eq_of_models hmAll hlt64 s
  have hchk := checkPackBound_sound (mkPow33 B64) totalPackAcc B44 262 totalPackAcc_lt_B44 s.1 s.2
  omega

/-! ### 3. Uniform 22-Chunk SOS Positivity Lifter -/

private lemma chunk_valid_of_allMulRows {ch : List (List ℕ)}
    (hsub : ∀ r ∈ ch, r ∈ allMulRows) :
    ∀ r ∈ ch, ∀ p ∈ r, PackedValid 130 p :=
  fun r hr => allMulRows_valid r (hsub r hr)

private lemma mulChunk_lengths :
    mulChunk0.length = 9 ∧ mulChunk1.length = 17 ∧ mulChunk2.length = 3 ∧
    mulChunk3.length = 7 ∧ mulChunk4.length = 8 ∧ mulChunk5.length = 15 ∧
    mulChunk6.length = 3 ∧ mulChunk7.length = 6 ∧ mulChunk8.length = 6 ∧
    mulChunk9.length = 8 ∧ mulChunk10.length = 11 ∧ mulChunk11.length = 3 ∧
    mulChunk12.length = 6 ∧ mulChunk13.length = 6 ∧ mulChunk14.length = 9 ∧
    mulChunk15.length = 11 ∧ mulChunk16.length = 6 ∧ mulChunk17.length = 9 ∧
    mulChunk18.length = 16 ∧ mulChunk19.length = 12 ∧ mulChunk20.length = 26 ∧
    mulChunk21.length = 65 := by
  decide +kernel

private theorem sos_posSemidef_of_22chunks
    (zs : List ZCol) (hzs_len : zs.length = 262) (hzs_bd : zs.all (zcolBoundB M183) = true)
    (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 : Acc8)
    (h0 : evalChunk (mkPow33 B416) zs mulChunk0 Acc8.zero = e0)
    (h1 : evalChunk (mkPow33 B416) (zs.drop 9) mulChunk1 Acc8.zero = e1)
    (h2 : evalChunk (mkPow33 B416) (zs.drop 26) mulChunk2 Acc8.zero = e2)
    (h3 : evalChunk (mkPow33 B416) (zs.drop 29) mulChunk3 Acc8.zero = e3)
    (h4 : evalChunk (mkPow33 B416) (zs.drop 36) mulChunk4 Acc8.zero = e4)
    (h5 : evalChunk (mkPow33 B416) (zs.drop 44) mulChunk5 Acc8.zero = e5)
    (h6 : evalChunk (mkPow33 B416) (zs.drop 59) mulChunk6 Acc8.zero = e6)
    (h7 : evalChunk (mkPow33 B416) (zs.drop 62) mulChunk7 Acc8.zero = e7)
    (h8 : evalChunk (mkPow33 B416) (zs.drop 68) mulChunk8 Acc8.zero = e8)
    (h9 : evalChunk (mkPow33 B416) (zs.drop 74) mulChunk9 Acc8.zero = e9)
    (h10 : evalChunk (mkPow33 B416) (zs.drop 82) mulChunk10 Acc8.zero = e10)
    (h11 : evalChunk (mkPow33 B416) (zs.drop 93) mulChunk11 Acc8.zero = e11)
    (h12 : evalChunk (mkPow33 B416) (zs.drop 96) mulChunk12 Acc8.zero = e12)
    (h13 : evalChunk (mkPow33 B416) (zs.drop 102) mulChunk13 Acc8.zero = e13)
    (h14 : evalChunk (mkPow33 B416) (zs.drop 108) mulChunk14 Acc8.zero = e14)
    (h15 : evalChunk (mkPow33 B416) (zs.drop 117) mulChunk15 Acc8.zero = e15)
    (h16 : evalChunk (mkPow33 B416) (zs.drop 128) mulChunk16 Acc8.zero = e16)
    (h17 : evalChunk (mkPow33 B416) (zs.drop 134) mulChunk17 Acc8.zero = e17)
    (h18 : evalChunk (mkPow33 B416) (zs.drop 143) mulChunk18 Acc8.zero = e18)
    (h19 : evalChunk (mkPow33 B416) (zs.drop 159) mulChunk19 Acc8.zero = e19)
    (h20 : evalChunk (mkPow33 B416) (zs.drop 171) mulChunk20 Acc8.zero = e20)
    (h21 : evalChunk (mkPow33 B416) (zs.drop 197) mulChunk21 Acc8.zero = e21)
    (target : List ℤ) (htarget_len : target.length = 262)
    (hok : checkTotalAcc
      (e0 |>.add e1 |>.add e2 |>.add e3 |>.add e4 |>.add e5 |>.add e6 |>.add e7 |>.add e8 |>.add e9 |>.add e10 |>.add e11 |>.add e12 |>.add e13 |>.add e14 |>.add e15 |>.add e16 |>.add e17 |>.add e18 |>.add e19 |>.add e20 |>.add e21)
      (mkPow33 B416) 0 target = true)
    (denom : ℝ) (hdenom : 0 < denom) :
    (∑ c : Fin 262, (((target[c.1]'(by omega) : ℤ) : ℝ) / denom : ℂ) • T8 c).PosSemidef := by
  have hz_all : ∀ z ∈ zs, ∀ t : Fin 16, (z.get t).natAbs ≤ M183 :=
    fun z hz => zcolBoundB_sound (List.all_eq_true.mp hzs_bd z hz)
  have hz_drop : ∀ (k : ℕ) (z : ZCol), z ∈ zs.drop k → ∀ t : Fin 16, (z.get t).natAbs ≤ M183 :=
    fun k z hz => hz_all z (List.mem_of_mem_drop hz)
  have mk_mod : ∀ (k : ℕ) (ch : List (List ℕ)) (e : Acc8),
      (∀ r ∈ ch, r ∈ allMulRows) →
      evalChunk (mkPow33 B416) (zs.drop k) ch Acc8.zero = e →
      Acc8.Models B416 e (chunkPos (zs.drop k) ch) (chunkNeg (zs.drop k) ch) := by
    intro k ch e hsub he
    rw [← he]
    simpa using evalChunk_models B416 (zs.drop k) ch Acc8.zero (fun _ => 0) (fun _ => 0)
      (chunk_valid_of_allMulRows hsub) (Acc8.models_zero B416)
  have m0 := mk_mod 0 mulChunk0 e0 (fun r hr => by simp [allMulRows, hr]) (by simpa using h0)
  have m1 := mk_mod 9 mulChunk1 e1 (fun r hr => by simp [allMulRows, hr]) h1
  have m2 := mk_mod 26 mulChunk2 e2 (fun r hr => by simp [allMulRows, hr]) h2
  have m3 := mk_mod 29 mulChunk3 e3 (fun r hr => by simp [allMulRows, hr]) h3
  have m4 := mk_mod 36 mulChunk4 e4 (fun r hr => by simp [allMulRows, hr]) h4
  have m5 := mk_mod 44 mulChunk5 e5 (fun r hr => by simp [allMulRows, hr]) h5
  have m6 := mk_mod 59 mulChunk6 e6 (fun r hr => by simp [allMulRows, hr]) h6
  have m7 := mk_mod 62 mulChunk7 e7 (fun r hr => by simp [allMulRows, hr]) h7
  have m8 := mk_mod 68 mulChunk8 e8 (fun r hr => by simp [allMulRows, hr]) h8
  have m9 := mk_mod 74 mulChunk9 e9 (fun r hr => by simp [allMulRows, hr]) h9
  have m10 := mk_mod 82 mulChunk10 e10 (fun r hr => by simp [allMulRows, hr]) h10
  have m11 := mk_mod 93 mulChunk11 e11 (fun r hr => by simp [allMulRows, hr]) h11
  have m12 := mk_mod 96 mulChunk12 e12 (fun r hr => by simp [allMulRows, hr]) h12
  have m13 := mk_mod 102 mulChunk13 e13 (fun r hr => by simp [allMulRows, hr]) h13
  have m14 := mk_mod 108 mulChunk14 e14 (fun r hr => by simp [allMulRows, hr]) h14
  have m15 := mk_mod 117 mulChunk15 e15 (fun r hr => by simp [allMulRows, hr]) h15
  have m16 := mk_mod 128 mulChunk16 e16 (fun r hr => by simp [allMulRows, hr]) h16
  have m17 := mk_mod 134 mulChunk17 e17 (fun r hr => by simp [allMulRows, hr]) h17
  have m18 := mk_mod 143 mulChunk18 e18 (fun r hr => by simp [allMulRows, hr]) h18
  have m19 := mk_mod 159 mulChunk19 e19 (fun r hr => by simp [allMulRows, hr]) h19
  have m20 := mk_mod 171 mulChunk20 e20 (fun r hr => by simp [allMulRows, hr]) h20
  have m21 := mk_mod 197 mulChunk21 e21 (fun r hr => by simp [allMulRows, hr]) h21
  have hmod :=
    Acc8.models_add (Acc8.models_add (Acc8.models_add (Acc8.models_add (Acc8.models_add
    (Acc8.models_add (Acc8.models_add (Acc8.models_add (Acc8.models_add (Acc8.models_add
    (Acc8.models_add (Acc8.models_add (Acc8.models_add (Acc8.models_add (Acc8.models_add
    (Acc8.models_add (Acc8.models_add (Acc8.models_add (Acc8.models_add (Acc8.models_add
    (Acc8.models_add m0 m1) m2) m3) m4) m5) m6) m7) m8) m9) m10)
    m11) m12) m13) m14) m15) m16) m17) m18) m19) m20) m21
  have hpack_split : ∀ s : Fin 262,
      chunkPackSum mulChunk0 s + chunkPackSum mulChunk1 s + chunkPackSum mulChunk2 s +
      chunkPackSum mulChunk3 s + chunkPackSum mulChunk4 s + chunkPackSum mulChunk5 s +
      chunkPackSum mulChunk6 s + chunkPackSum mulChunk7 s + chunkPackSum mulChunk8 s +
      chunkPackSum mulChunk9 s + chunkPackSum mulChunk10 s + chunkPackSum mulChunk11 s +
      chunkPackSum mulChunk12 s + chunkPackSum mulChunk13 s + chunkPackSum mulChunk14 s +
      chunkPackSum mulChunk15 s + chunkPackSum mulChunk16 s + chunkPackSum mulChunk17 s +
      chunkPackSum mulChunk18 s + chunkPackSum mulChunk19 s + chunkPackSum mulChunk20 s +
      chunkPackSum mulChunk21 s = chunkPackSum allMulRows s := by
    intro s
    simp only [allMulRows, chunkPackSum_append]
  have hpos_bd : ∀ s : Fin 262,
      chunkPos (zs.drop 0) mulChunk0 s + chunkPos (zs.drop 9) mulChunk1 s +
      chunkPos (zs.drop 26) mulChunk2 s + chunkPos (zs.drop 29) mulChunk3 s +
      chunkPos (zs.drop 36) mulChunk4 s + chunkPos (zs.drop 44) mulChunk5 s +
      chunkPos (zs.drop 59) mulChunk6 s + chunkPos (zs.drop 62) mulChunk7 s +
      chunkPos (zs.drop 68) mulChunk8 s + chunkPos (zs.drop 74) mulChunk9 s +
      chunkPos (zs.drop 82) mulChunk10 s + chunkPos (zs.drop 93) mulChunk11 s +
      chunkPos (zs.drop 96) mulChunk12 s + chunkPos (zs.drop 102) mulChunk13 s +
      chunkPos (zs.drop 108) mulChunk14 s + chunkPos (zs.drop 117) mulChunk15 s +
      chunkPos (zs.drop 128) mulChunk16 s + chunkPos (zs.drop 134) mulChunk17 s +
      chunkPos (zs.drop 143) mulChunk18 s + chunkPos (zs.drop 159) mulChunk19 s +
      chunkPos (zs.drop 171) mulChunk20 s + chunkPos (zs.drop 197) mulChunk21 s < B416 := by
    intro s
    have b0 := chunkPos_le_bound M183 (zs.drop 0) mulChunk0 s (hz_drop 0)
    have b1 := chunkPos_le_bound M183 (zs.drop 9) mulChunk1 s (hz_drop 9)
    have b2 := chunkPos_le_bound M183 (zs.drop 26) mulChunk2 s (hz_drop 26)
    have b3 := chunkPos_le_bound M183 (zs.drop 29) mulChunk3 s (hz_drop 29)
    have b4 := chunkPos_le_bound M183 (zs.drop 36) mulChunk4 s (hz_drop 36)
    have b5 := chunkPos_le_bound M183 (zs.drop 44) mulChunk5 s (hz_drop 44)
    have b6 := chunkPos_le_bound M183 (zs.drop 59) mulChunk6 s (hz_drop 59)
    have b7 := chunkPos_le_bound M183 (zs.drop 62) mulChunk7 s (hz_drop 62)
    have b8 := chunkPos_le_bound M183 (zs.drop 68) mulChunk8 s (hz_drop 68)
    have b9 := chunkPos_le_bound M183 (zs.drop 74) mulChunk9 s (hz_drop 74)
    have b10 := chunkPos_le_bound M183 (zs.drop 82) mulChunk10 s (hz_drop 82)
    have b11 := chunkPos_le_bound M183 (zs.drop 93) mulChunk11 s (hz_drop 93)
    have b12 := chunkPos_le_bound M183 (zs.drop 96) mulChunk12 s (hz_drop 96)
    have b13 := chunkPos_le_bound M183 (zs.drop 102) mulChunk13 s (hz_drop 102)
    have b14 := chunkPos_le_bound M183 (zs.drop 108) mulChunk14 s (hz_drop 108)
    have b15 := chunkPos_le_bound M183 (zs.drop 117) mulChunk15 s (hz_drop 117)
    have b16 := chunkPos_le_bound M183 (zs.drop 128) mulChunk16 s (hz_drop 128)
    have b17 := chunkPos_le_bound M183 (zs.drop 134) mulChunk17 s (hz_drop 134)
    have b18 := chunkPos_le_bound M183 (zs.drop 143) mulChunk18 s (hz_drop 143)
    have b19 := chunkPos_le_bound M183 (zs.drop 159) mulChunk19 s (hz_drop 159)
    have b20 := chunkPos_le_bound M183 (zs.drop 171) mulChunk20 s (hz_drop 171)
    have b21 := chunkPos_le_bound M183 (zs.drop 197) mulChunk21 s (hz_drop 197)
    have hno := no_overflow_B416 (show M183 ≤ 2 ^ 183 from le_refl _) (allMulRows_packSum_lt_B44 s)
    rw [← hpack_split s] at hno
    linarith
  have hneg_bd : ∀ s : Fin 262,
      chunkNeg (zs.drop 0) mulChunk0 s + chunkNeg (zs.drop 9) mulChunk1 s +
      chunkNeg (zs.drop 26) mulChunk2 s + chunkNeg (zs.drop 29) mulChunk3 s +
      chunkNeg (zs.drop 36) mulChunk4 s + chunkNeg (zs.drop 44) mulChunk5 s +
      chunkNeg (zs.drop 59) mulChunk6 s + chunkNeg (zs.drop 62) mulChunk7 s +
      chunkNeg (zs.drop 68) mulChunk8 s + chunkNeg (zs.drop 74) mulChunk9 s +
      chunkNeg (zs.drop 82) mulChunk10 s + chunkNeg (zs.drop 93) mulChunk11 s +
      chunkNeg (zs.drop 96) mulChunk12 s + chunkNeg (zs.drop 102) mulChunk13 s +
      chunkNeg (zs.drop 108) mulChunk14 s + chunkNeg (zs.drop 117) mulChunk15 s +
      chunkNeg (zs.drop 128) mulChunk16 s + chunkNeg (zs.drop 134) mulChunk17 s +
      chunkNeg (zs.drop 143) mulChunk18 s + chunkNeg (zs.drop 159) mulChunk19 s +
      chunkNeg (zs.drop 171) mulChunk20 s + chunkNeg (zs.drop 197) mulChunk21 s < B416 := by
    intro s
    have b0 := chunkNeg_le_bound M183 (zs.drop 0) mulChunk0 s (hz_drop 0)
    have b1 := chunkNeg_le_bound M183 (zs.drop 9) mulChunk1 s (hz_drop 9)
    have b2 := chunkNeg_le_bound M183 (zs.drop 26) mulChunk2 s (hz_drop 26)
    have b3 := chunkNeg_le_bound M183 (zs.drop 29) mulChunk3 s (hz_drop 29)
    have b4 := chunkNeg_le_bound M183 (zs.drop 36) mulChunk4 s (hz_drop 36)
    have b5 := chunkNeg_le_bound M183 (zs.drop 44) mulChunk5 s (hz_drop 44)
    have b6 := chunkNeg_le_bound M183 (zs.drop 59) mulChunk6 s (hz_drop 59)
    have b7 := chunkNeg_le_bound M183 (zs.drop 62) mulChunk7 s (hz_drop 62)
    have b8 := chunkNeg_le_bound M183 (zs.drop 68) mulChunk8 s (hz_drop 68)
    have b9 := chunkNeg_le_bound M183 (zs.drop 74) mulChunk9 s (hz_drop 74)
    have b10 := chunkNeg_le_bound M183 (zs.drop 82) mulChunk10 s (hz_drop 82)
    have b11 := chunkNeg_le_bound M183 (zs.drop 93) mulChunk11 s (hz_drop 93)
    have b12 := chunkNeg_le_bound M183 (zs.drop 96) mulChunk12 s (hz_drop 96)
    have b13 := chunkNeg_le_bound M183 (zs.drop 102) mulChunk13 s (hz_drop 102)
    have b14 := chunkNeg_le_bound M183 (zs.drop 108) mulChunk14 s (hz_drop 108)
    have b15 := chunkNeg_le_bound M183 (zs.drop 117) mulChunk15 s (hz_drop 117)
    have b16 := chunkNeg_le_bound M183 (zs.drop 128) mulChunk16 s (hz_drop 128)
    have b17 := chunkNeg_le_bound M183 (zs.drop 134) mulChunk17 s (hz_drop 134)
    have b18 := chunkNeg_le_bound M183 (zs.drop 143) mulChunk18 s (hz_drop 143)
    have b19 := chunkNeg_le_bound M183 (zs.drop 159) mulChunk19 s (hz_drop 159)
    have b20 := chunkNeg_le_bound M183 (zs.drop 171) mulChunk20 s (hz_drop 171)
    have b21 := chunkNeg_le_bound M183 (zs.drop 197) mulChunk21 s (hz_drop 197)
    have hno := no_overflow_B416 (show M183 ≤ 2 ^ 183 from le_refl _) (allMulRows_packSum_lt_B44 s)
    rw [← hpack_split s] at hno
    linarith
  have hdiff : ∀ s : Fin 262,
      ((chunkPos (zs.drop 0) mulChunk0 s + chunkPos (zs.drop 9) mulChunk1 s +
        chunkPos (zs.drop 26) mulChunk2 s + chunkPos (zs.drop 29) mulChunk3 s +
        chunkPos (zs.drop 36) mulChunk4 s + chunkPos (zs.drop 44) mulChunk5 s +
        chunkPos (zs.drop 59) mulChunk6 s + chunkPos (zs.drop 62) mulChunk7 s +
        chunkPos (zs.drop 68) mulChunk8 s + chunkPos (zs.drop 74) mulChunk9 s +
        chunkPos (zs.drop 82) mulChunk10 s + chunkPos (zs.drop 93) mulChunk11 s +
        chunkPos (zs.drop 96) mulChunk12 s + chunkPos (zs.drop 102) mulChunk13 s +
        chunkPos (zs.drop 108) mulChunk14 s + chunkPos (zs.drop 117) mulChunk15 s +
        chunkPos (zs.drop 128) mulChunk16 s + chunkPos (zs.drop 134) mulChunk17 s +
        chunkPos (zs.drop 143) mulChunk18 s + chunkPos (zs.drop 159) mulChunk19 s +
        chunkPos (zs.drop 171) mulChunk20 s + chunkPos (zs.drop 197) mulChunk21 s : ℕ) : ℤ) -
      ((chunkNeg (zs.drop 0) mulChunk0 s + chunkNeg (zs.drop 9) mulChunk1 s +
        chunkNeg (zs.drop 26) mulChunk2 s + chunkNeg (zs.drop 29) mulChunk3 s +
        chunkNeg (zs.drop 36) mulChunk4 s + chunkNeg (zs.drop 44) mulChunk5 s +
        chunkNeg (zs.drop 59) mulChunk6 s + chunkNeg (zs.drop 62) mulChunk7 s +
        chunkNeg (zs.drop 68) mulChunk8 s + chunkNeg (zs.drop 74) mulChunk9 s +
        chunkNeg (zs.drop 82) mulChunk10 s + chunkNeg (zs.drop 93) mulChunk11 s +
        chunkNeg (zs.drop 96) mulChunk12 s + chunkNeg (zs.drop 102) mulChunk13 s +
        chunkNeg (zs.drop 108) mulChunk14 s + chunkNeg (zs.drop 117) mulChunk15 s +
        chunkNeg (zs.drop 128) mulChunk16 s + chunkNeg (zs.drop 134) mulChunk17 s +
        chunkNeg (zs.drop 143) mulChunk18 s + chunkNeg (zs.drop 159) mulChunk19 s +
        chunkNeg (zs.drop 171) mulChunk20 s + chunkNeg (zs.drop 197) mulChunk21 s : ℕ) : ℤ) =
      upperTriCoeff (fun a => zs[a.1]'(by omega)) upperMulCoeff s := by
    intro s
    have hcs : chunkSigned zs allMulRows s =
        chunkSigned (zs.drop 0) mulChunk0 s + chunkSigned (zs.drop 9) mulChunk1 s +
        chunkSigned (zs.drop 26) mulChunk2 s + chunkSigned (zs.drop 29) mulChunk3 s +
        chunkSigned (zs.drop 36) mulChunk4 s + chunkSigned (zs.drop 44) mulChunk5 s +
        chunkSigned (zs.drop 59) mulChunk6 s + chunkSigned (zs.drop 62) mulChunk7 s +
        chunkSigned (zs.drop 68) mulChunk8 s + chunkSigned (zs.drop 74) mulChunk9 s +
        chunkSigned (zs.drop 82) mulChunk10 s + chunkSigned (zs.drop 93) mulChunk11 s +
        chunkSigned (zs.drop 96) mulChunk12 s + chunkSigned (zs.drop 102) mulChunk13 s +
        chunkSigned (zs.drop 108) mulChunk14 s + chunkSigned (zs.drop 117) mulChunk15 s +
        chunkSigned (zs.drop 128) mulChunk16 s + chunkSigned (zs.drop 134) mulChunk17 s +
        chunkSigned (zs.drop 143) mulChunk18 s + chunkSigned (zs.drop 159) mulChunk19 s +
        chunkSigned (zs.drop 171) mulChunk20 s + chunkSigned (zs.drop 197) mulChunk21 s := by
      rcases mulChunk_lengths with
        ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, _⟩
      have hpeel : ∀ (r₁ r₂ : List (List ℕ)) (k : ℕ), r₁.length = k → k ≤ zs.length →
          chunkSigned zs (r₁ ++ r₂) s = chunkSigned zs r₁ s + chunkSigned (zs.drop k) r₂ s := by
        intro r₁ r₂ k hk hle
        rw [chunkSigned_append s zs r₁ r₂ (by omega), hk]
      unfold allMulRows
      rw [hpeel _ mulChunk21 197 (by simp [List.length_append, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20]) (by omega)]
      rw [hpeel _ mulChunk20 171 (by simp [List.length_append, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19]) (by omega)]
      rw [hpeel _ mulChunk19 159 (by simp [List.length_append, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18]) (by omega)]
      rw [hpeel _ mulChunk18 143 (by simp [List.length_append, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17]) (by omega)]
      rw [hpeel _ mulChunk17 134 (by simp [List.length_append, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16]) (by omega)]
      rw [hpeel _ mulChunk16 128 (by simp [List.length_append, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15]) (by omega)]
      rw [hpeel _ mulChunk15 117 (by simp [List.length_append, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14]) (by omega)]
      rw [hpeel _ mulChunk14 108 (by simp [List.length_append, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13]) (by omega)]
      rw [hpeel _ mulChunk13 102 (by simp [List.length_append, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12]) (by omega)]
      rw [hpeel _ mulChunk12 96 (by simp [List.length_append, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11]) (by omega)]
      rw [hpeel _ mulChunk11 93 (by simp [List.length_append, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10]) (by omega)]
      rw [hpeel _ mulChunk10 82 (by simp [List.length_append, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9]) (by omega)]
      rw [hpeel _ mulChunk9 74 (by simp [List.length_append, l0, l1, l2, l3, l4, l5, l6, l7, l8]) (by omega)]
      rw [hpeel _ mulChunk8 68 (by simp [List.length_append, l0, l1, l2, l3, l4, l5, l6, l7]) (by omega)]
      rw [hpeel _ mulChunk7 62 (by simp [List.length_append, l0, l1, l2, l3, l4, l5, l6]) (by omega)]
      rw [hpeel _ mulChunk6 59 (by simp [List.length_append, l0, l1, l2, l3, l4, l5]) (by omega)]
      rw [hpeel _ mulChunk5 44 (by simp [List.length_append, l0, l1, l2, l3, l4]) (by omega)]
      rw [hpeel _ mulChunk4 36 (by simp [List.length_append, l0, l1, l2, l3]) (by omega)]
      rw [hpeel _ mulChunk3 29 (by simp [List.length_append, l0, l1, l2]) (by omega)]
      rw [hpeel _ mulChunk2 26 (by simp [List.length_append, l0, l1]) (by omega)]
      rw [hpeel _ mulChunk1 9 l0 (by omega)]
      simp only [List.drop_zero]
    have hut : chunkSigned zs allMulRows s =
        upperTriCoeff (fun a => zs[a.1]'(by omega)) upperMulCoeff s := by
      apply chunkSigned_eq_upperTriCoeff zs hzs_len allMulRows allMulRows_length upperMulCoeff
        allMulRows_row_length
      intro a b _ c
      simp only [upperMulCoeff, upperMulPacked, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show a.1 < allMulRows.length by rw [allMulRows_length]; exact a.2),
        Option.getD_some]
    rw [← hut, hcs]
    have d0 := chunkPos_sub_chunkNeg (zs.drop 0) mulChunk0 s
    have d1 := chunkPos_sub_chunkNeg (zs.drop 9) mulChunk1 s
    have d2 := chunkPos_sub_chunkNeg (zs.drop 26) mulChunk2 s
    have d3 := chunkPos_sub_chunkNeg (zs.drop 29) mulChunk3 s
    have d4 := chunkPos_sub_chunkNeg (zs.drop 36) mulChunk4 s
    have d5 := chunkPos_sub_chunkNeg (zs.drop 44) mulChunk5 s
    have d6 := chunkPos_sub_chunkNeg (zs.drop 59) mulChunk6 s
    have d7 := chunkPos_sub_chunkNeg (zs.drop 62) mulChunk7 s
    have d8 := chunkPos_sub_chunkNeg (zs.drop 68) mulChunk8 s
    have d9 := chunkPos_sub_chunkNeg (zs.drop 74) mulChunk9 s
    have d10 := chunkPos_sub_chunkNeg (zs.drop 82) mulChunk10 s
    have d11 := chunkPos_sub_chunkNeg (zs.drop 93) mulChunk11 s
    have d12 := chunkPos_sub_chunkNeg (zs.drop 96) mulChunk12 s
    have d13 := chunkPos_sub_chunkNeg (zs.drop 102) mulChunk13 s
    have d14 := chunkPos_sub_chunkNeg (zs.drop 108) mulChunk14 s
    have d15 := chunkPos_sub_chunkNeg (zs.drop 117) mulChunk15 s
    have d16 := chunkPos_sub_chunkNeg (zs.drop 128) mulChunk16 s
    have d17 := chunkPos_sub_chunkNeg (zs.drop 134) mulChunk17 s
    have d18 := chunkPos_sub_chunkNeg (zs.drop 143) mulChunk18 s
    have d19 := chunkPos_sub_chunkNeg (zs.drop 159) mulChunk19 s
    have d20 := chunkPos_sub_chunkNeg (zs.drop 171) mulChunk20 s
    have d21 := chunkPos_sub_chunkNeg (zs.drop 197) mulChunk21 s
    push_cast
    linarith
  have hscale : (0 : ℝ) < (1 : ℝ) / ((Nat.factorial 8 : ℝ) * (Nat.factorial 8 : ℝ)) := by
    positivity
  have hT_mul : ∀ a b : Fin 262, a.1 ≤ b.1 →
      T8 (adj8 a) * T8 b =
      (((1 : ℝ) / ((Nat.factorial 8 : ℝ) * (Nat.factorial 8 : ℝ)) : ℝ) : ℂ) •
        ∑ c : Fin 262, ((upperMulCoeff a b c : ℕ) : ℂ) • T8 c := by
    intro a b hab
    rw [T8_mul_upper a b hab]
    congr 1
    push_cast
    rfl
  exact posSemidef_of_acc8_cert T8 adj8 (fun _ => rfl) adj8_inv T8_adj upperMulCoeff
    ((1 : ℝ) / ((Nat.factorial 8 : ℝ) * (Nat.factorial 8 : ℝ))) hscale hT_mul
    (fun a => zs[a.1]'(by omega)) _ _ _ hmod hpos_bd hneg_bd hdiff target htarget_len hok
    denom hdenom

/-! ### 4. Instantiated PSD & Haffnian Certificates for `d = 4, k = 8` -/

private lemma target_JP_len : target_JP.length = 262 := by decide +kernel
private lemma target_JM_len : target_JM.length = 262 := by decide +kernel
private lemma target_QPT_len : target_QPT.length = 262 := by decide +kernel
private lemma Zcols_JP_len : Zcols_JP.length = 262 := by decide +kernel
private lemma Zcols_JM_len : Zcols_JM.length = 262 := by decide +kernel
private lemma Zcols_QPT_len : Zcols_QPT.length = 262 := by decide +kernel

private theorem hJP_psd :
    (∑ c : Fin 262, (((target_JP[c.1]'(by rw [target_JP_len]; exact c.2) : ℤ) : ℝ) / (D_JP : ℝ) : ℂ) • T8 c).PosSemidef := by
  have hok : checkTotalAcc totalAcc_JP (mkPow33 B416) 0 target_JP = true := by
    rw [← checkTotal_eq_checkTotalAcc_aux totalAcc_JP (mkPow33 B416) checkTotal_JP
      (fun _ => rfl) (fun _ _ _ => rfl) 0 target_JP]
    exact JP_total_ok
  exact sos_posSemidef_of_22chunks Zcols_JP Zcols_JP_len zcols_JP_bound_ok
    exp_JP_0 exp_JP_1 exp_JP_2 exp_JP_3 exp_JP_4 exp_JP_5 exp_JP_6 exp_JP_7 exp_JP_8 exp_JP_9
    exp_JP_10 exp_JP_11 exp_JP_12 exp_JP_13 exp_JP_14 exp_JP_15 exp_JP_16 exp_JP_17 exp_JP_18
    exp_JP_19 exp_JP_20 exp_JP_21
    JP_chunk0_ok JP_chunk1_ok JP_chunk2_ok JP_chunk3_ok JP_chunk4_ok JP_chunk5_ok JP_chunk6_ok
    JP_chunk7_ok JP_chunk8_ok JP_chunk9_ok JP_chunk10_ok JP_chunk11_ok JP_chunk12_ok JP_chunk13_ok
    JP_chunk14_ok JP_chunk15_ok JP_chunk16_ok JP_chunk17_ok JP_chunk18_ok JP_chunk19_ok
    JP_chunk20_ok JP_chunk21_ok
    target_JP target_JP_len hok (D_JP : ℝ) (Nat.cast_pos.mpr (by decide : 0 < D_JP))

private theorem hJM_psd :
    (∑ c : Fin 262, (((target_JM[c.1]'(by rw [target_JM_len]; exact c.2) : ℤ) : ℝ) / (D_JM : ℝ) : ℂ) • T8 c).PosSemidef := by
  have hok : checkTotalAcc totalAcc_JM (mkPow33 B416) 0 target_JM = true := by
    rw [← checkTotal_eq_checkTotalAcc_aux totalAcc_JM (mkPow33 B416) checkTotal_JM
      (fun _ => rfl) (fun _ _ _ => rfl) 0 target_JM]
    exact JM_total_ok
  exact sos_posSemidef_of_22chunks Zcols_JM Zcols_JM_len zcols_JM_bound_ok
    exp_JM_0 exp_JM_1 exp_JM_2 exp_JM_3 exp_JM_4 exp_JM_5 exp_JM_6 exp_JM_7 exp_JM_8 exp_JM_9
    exp_JM_10 exp_JM_11 exp_JM_12 exp_JM_13 exp_JM_14 exp_JM_15 exp_JM_16 exp_JM_17 exp_JM_18
    exp_JM_19 exp_JM_20 exp_JM_21
    JM_chunk0_ok JM_chunk1_ok JM_chunk2_ok JM_chunk3_ok JM_chunk4_ok JM_chunk5_ok JM_chunk6_ok
    JM_chunk7_ok JM_chunk8_ok JM_chunk9_ok JM_chunk10_ok JM_chunk11_ok JM_chunk12_ok JM_chunk13_ok
    JM_chunk14_ok JM_chunk15_ok JM_chunk16_ok JM_chunk17_ok JM_chunk18_ok JM_chunk19_ok
    JM_chunk20_ok JM_chunk21_ok
    target_JM target_JM_len hok (D_JM : ℝ) (Nat.cast_pos.mpr (by decide : 0 < D_JM))

private theorem hQPT_psd :
    (∑ c : Fin 262, (((target_QPT[c.1]'(by rw [target_QPT_len]; exact c.2) : ℤ) : ℝ) / (D_QPT : ℝ) : ℂ) • T8 c).PosSemidef := by
  have hok : checkTotalAcc totalAcc_QPT (mkPow33 B416) 0 target_QPT = true := by
    rw [← checkTotal_eq_checkTotalAcc_aux totalAcc_QPT (mkPow33 B416) checkTotal_QPT
      (fun _ => rfl) (fun _ _ _ => rfl) 0 target_QPT]
    exact QPT_total_ok
  exact sos_posSemidef_of_22chunks Zcols_QPT Zcols_QPT_len zcols_QPT_bound_ok
    exp_QPT_0 exp_QPT_1 exp_QPT_2 exp_QPT_3 exp_QPT_4 exp_QPT_5 exp_QPT_6 exp_QPT_7 exp_QPT_8
    exp_QPT_9 exp_QPT_10 exp_QPT_11 exp_QPT_12 exp_QPT_13 exp_QPT_14 exp_QPT_15 exp_QPT_16
    exp_QPT_17 exp_QPT_18 exp_QPT_19 exp_QPT_20 exp_QPT_21
    QPT_chunk0_ok QPT_chunk1_ok QPT_chunk2_ok QPT_chunk3_ok QPT_chunk4_ok QPT_chunk5_ok
    QPT_chunk6_ok QPT_chunk7_ok QPT_chunk8_ok QPT_chunk9_ok QPT_chunk10_ok QPT_chunk11_ok
    QPT_chunk12_ok QPT_chunk13_ok QPT_chunk14_ok QPT_chunk15_ok QPT_chunk16_ok QPT_chunk17_ok
    QPT_chunk18_ok QPT_chunk19_ok QPT_chunk20_ok QPT_chunk21_ok
    target_QPT target_QPT_len hok (D_QPT : ℝ) (Nat.cast_pos.mpr (by decide : 0 < D_QPT))

private lemma jmScaled_len : jmScaled.length = 262 := by decide +kernel
private lemma jmScaled_bd_ok : jmScaled.all (fun v => decide (v.natAbs ≤ 2 ^ 64)) = true := by
  decide +kernel

private theorem hJM_mul_swap01_zero :
    (∑ a : Fin 262, (((jmScaled[a.1]'(by rw [jmScaled_len]; exact a.2) : ℤ) : ℂ) / (D_Haff : ℂ)) • T8 a) *
      symOp 8 4 1 (swap01Perm 8) = 0 := by
  rw [T8_canonical_4.2.2.1]
  have hok : checkZeroAccB (mkPow33 B416) 262 (evalHaffAcc (mkPow33 B416) jmScaled mulSwap01Col Acc8.zero) = true := by
    rw [← evalHaff_eq_evalHaffAcc, ← checkZeroAcc_eq_checkZeroAccB]
    exact haff_d4_ok
  have hbd : ∀ v ∈ jmScaled, v.natAbs ≤ 2 ^ 64 := fun v hv =>
    of_decide_eq_true (List.all_eq_true.mp jmScaled_bd_ok v hv)
  exact mul_swap_eq_zero_of_haff T8 (T8 ⟨24, by omega⟩) jmScaled jmScaled_len hbd
    mulSwap01Col mulSwap01Col_length mulSwap01Col_valid
    (((1 : ℚ) / ((Nat.factorial 8 : ℚ) * (Nat.factorial 8 : ℚ))) : ℂ)
    T8_mul_swap01 hok (D_Haff : ℂ)

/-! ### 5. Four Canonical `symJL`/`symJM` Basis Terms & Haffnian Vector Reduction -/

private def fS8 : Fin 18 → Fin 18 := fun x =>
  if x.1 = 0 then ⟨16, by omega⟩ else if x.1 = 16 then ⟨0, by omega⟩ else x

private def fE8 : Fin 18 → Fin 18 := fun x =>
  if x.1 = 8 then ⟨17, by omega⟩ else if x.1 = 17 then ⟨8, by omega⟩ else x

private lemma chk_cmat_S8 : ∀ i j : Fin 4,
    (List.finRange 18).countP (fun x => (block4 8 x == j) && (block4 8 (fS8 x) == i)) =
    mat4ToFun (mat8 ⟨238, by omega⟩) j i := by decide +kernel

private lemma chk_cmat_E8 : ∀ i j : Fin 4,
    (List.finRange 18).countP (fun x => (block4 8 x == j) && (block4 8 (fE8 x) == i)) =
    mat4ToFun (mat8 ⟨256, by omega⟩) j i := by decide +kernel

private lemma chk_cmat_SE8 : ∀ i j : Fin 4,
    (List.finRange 18).countP (fun x => (block4 8 x == j) && (block4 8 (fS8 (fE8 x)) == i)) =
    mat4ToFun (mat8 ⟨236, by omega⟩) j i := by decide +kernel

private lemma cmat_eq_countP_k8 (π : Equiv.Perm (Fin 18)) (f : Fin 18 → Fin 18)
    (hf : ∀ x, π x = f x) (i j : Fin 4) :
    cmat (block4 8) (block4 8) π i j =
    (List.finRange 18).countP (fun x => (block4 8 x == j) && (block4 8 (f x) == i)) := by
  unfold cmat
  have hfilt : (Finset.univ.filter fun x : Fin 18 =>
        block4 8 x = j ∧ block4 8 (π x) = i) =
      ((List.finRange 18).filter fun x =>
        (block4 8 x == j) && (block4 8 (f x) == i)).toFinset := by
    ext x; simp [hf x]
  rw [hfilt, List.toFinset_card_of_nodup ((List.nodup_finRange 18).filter _), List.countP_eq_length_filter]

private theorem T8_symJL_symJM_4 :
    symOp 8 4 1 1 = T8 ⟨261, by omega⟩ ∧
    symOp 8 4 ((8 : ℕ) : ℚ) (Equiv.swap ⟨0, by omega⟩ ⟨2 * 8, by omega⟩) = (8 : ℂ) • T8 ⟨238, by omega⟩ ∧
    symOp 8 4 ((8 : ℕ) : ℚ) (Equiv.swap ⟨8, by omega⟩ ⟨2 * 8 + 1, by omega⟩) = (8 : ℂ) • T8 ⟨256, by omega⟩ ∧
    symOp 8 4 (((8 : ℕ) : ℚ) ^ 2)
      (Equiv.swap ⟨0, by omega⟩ ⟨2 * 8, by omega⟩ * Equiv.swap ⟨8, by omega⟩ ⟨2 * 8 + 1, by omega⟩) =
      (64 : ℂ) • T8 ⟨236, by omega⟩ := by
  have hfS : ∀ x : Fin 18, (Equiv.swap (⟨0, by omega⟩ : Fin 18) ⟨16, by omega⟩) x = fS8 x := fun x => by
    fin_cases x <;> decide
  have hfE : ∀ x : Fin 18, (Equiv.swap (⟨8, by omega⟩ : Fin 18) ⟨17, by omega⟩) x = fE8 x := fun x => by
    fin_cases x <;> decide
  have hfSE : ∀ x : Fin 18,
      (Equiv.swap (⟨0, by omega⟩ : Fin 18) ⟨16, by omega⟩ *
       Equiv.swap (⟨8, by omega⟩ : Fin 18) ⟨17, by omega⟩) x = fS8 (fE8 x) := fun x => by
    rw [Equiv.Perm.mul_apply, hfE x, hfS]
  have hscale : ∀ (s : ℚ) (π : Equiv.Perm (Fin 18)), symOp 8 4 s π = (s : ℂ) • symOp 8 4 1 π := by
    intro s π; simp only [symOp, Rat.cast_one, one_smul]
  refine ⟨T8_canonical_4.1, ?_, ?_, ?_⟩
  · rw [hscale, show (((8 : ℕ) : ℚ) : ℂ) = (8 : ℂ) by norm_num]
    refine congrArg _ ?_
    apply symOp_eq_of_cmat_eq; funext i j
    rw [cmat_rep8, cmat_eq_countP_k8 _ fS8 hfS i j, chk_cmat_S8 i j]
  · rw [hscale, show (((8 : ℕ) : ℚ) : ℂ) = (8 : ℂ) by norm_num]
    refine congrArg _ ?_
    apply symOp_eq_of_cmat_eq; funext i j
    rw [cmat_rep8, cmat_eq_countP_k8 _ fE8 hfE i j, chk_cmat_E8 i j]
  · rw [hscale, show ((((8 : ℕ) : ℚ) ^ 2 : ℚ) : ℂ) = (64 : ℂ) by norm_num]
    refine congrArg _ ?_
    apply symOp_eq_of_cmat_eq; funext i j
    rw [cmat_rep8, cmat_eq_countP_k8 _ (fun x => fS8 (fE8 x)) hfSE i j, chk_cmat_SE8 i j]

private lemma haff_of_mul_swap01Perm_k8
    (M : Matrix (Fin 18 → Fin 4) (Fin 18 → Fin 4) ℂ)
    (hproj : M * symProj 8 4 = M)
    (hzero : M * symOp 8 4 1 (swap01Perm 8) = 0) :
    ∀ (a : Fin (4 ^ 8) × Fin (4 ^ 8)) (i j : Fin 4 × Fin 4),
      ∑ b : Fin (4 ^ 8) × Fin (4 ^ 8),
        (M.submatrix (eKFin 8 4) (eKFin 8 4)) (a, i) (b, j) * maxEntVec (4 ^ 8) b = 0 := by
  intro a i j
  let z0 : Fin (4 ^ 8) := (finPowEquiv 8 4).symm (fun _ => 0)
  let r : Fin 18 → Fin 4 := eKFin 8 4 (a, i)
  let c : Fin 18 → Fin 4 := eKFin 8 4 ((z0, z0), j)
  have hc_const : ∀ m : Fin 18, m.1 < 16 → c m = 0 := by
    intro m hm
    have heq : (finPowEquiv 8 4 z0) = fun _ : Fin 8 => (0 : Fin 4) :=
      (finPowEquiv 8 4).apply_symm_apply _
    simp only [c, eKFin, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, heq,
      eK, Equiv.coe_fn_mk]
    split_ifs <;> rfl
  have hsym_c : ∀ x : Fin 18 → Fin 4, symProj 8 4 x c = if x = c then 1 else 0 := by
    intro x
    simp only [symProj, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have hwb : ∀ p : Equiv.Perm (Fin 8) × Equiv.Perm (Fin 8),
        wbOp (d := 4) (symDual 8) (embedH 8 p.1 p.2) x c = if x = c then 1 else 0 := by
      intro ⟨p0, p1⟩
      simp only [wbOp, Matrix.of_apply]
      have hiff :
          (∀ m : Fin (2 * 8 + 2),
            (if symDual 8 m then c m else x m) =
            (if symDual 8 (embedH 8 p0 p1 m) then x (embedH 8 p0 p1 m) else c (embedH 8 p0 p1 m))) ↔
          x = c := by
        constructor
        · intro h
          funext m
          by_cases h0 : m.1 < 8
          · have hm := h m
            have hd : symDual 8 m = false := by simp [symDual]; omega
            have hde : symDual 8 (embedH 8 p0 p1 m) = false := by rw [symDual_embedH, hd]
            simp only [hd, hde, Bool.false_eq_true, ↓reduceIte] at hm
            have hlt : (embedH 8 p0 p1 m).1 < 16 := by
              simp only [embedH, Equiv.coe_fn_mk, h0, ↓reduceDIte]
              have := (p0 ⟨m.1, h0⟩).2; omega
            rw [hm, hc_const _ hlt, hc_const m (by omega)]
          · by_cases h1 : m.1 < 16
            · have hm := h ((embedH 8 p0 p1)⁻¹ m)
              have happ : embedH 8 p0 p1 ((embedH 8 p0 p1)⁻¹ m) = m :=
                by rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
              have hd : symDual 8 m = true := by simp [symDual]; omega
              have hde : symDual 8 ((embedH 8 p0 p1)⁻¹ m) = true := by
                have := symDual_embedH 8 p0 p1 ((embedH 8 p0 p1)⁻¹ m)
                rw [happ, hd] at this; exact this.symm
              rw [happ] at hm
              simp only [hde, hd, ↓reduceIte] at hm
              have hlt : ((embedH 8 p0 p1)⁻¹ m).1 < 16 := by
                rw [embedH_inv]
                simp only [embedH, Equiv.coe_fn_mk, h0, h1, ↓reduceDIte]
                have := (p1⁻¹ ⟨m.1 - 8, by omega⟩).2; omega
              rw [← hm, hc_const _ hlt, hc_const m h1]
            · have hm := h m
              have hd : symDual 8 m = false := by simp [symDual]; omega
              have hfix : embedH 8 p0 p1 m = m := by simp [embedH, h0, h1]
              simpa [hd, hfix] using hm
        · rintro rfl m
          rw [symDual_embedH]
          by_cases h0 : m.1 < 8
          · have hd : symDual 8 m = false := by simp [symDual]; omega
            have hlt : (embedH 8 p0 p1 m).1 < 16 := by
              simp only [embedH, Equiv.coe_fn_mk, h0, ↓reduceDIte]
              have := (p0 ⟨m.1, h0⟩).2; omega
            simp [hd, hc_const m (by omega), hc_const _ hlt]
          · by_cases h1 : m.1 < 16
            · have hd : symDual 8 m = true := by simp [symDual]; omega
              have hlt : (embedH 8 p0 p1 m).1 < 16 := by
                simp only [embedH, Equiv.coe_fn_mk, h0, h1, ↓reduceDIte]
                have := (p1 ⟨m.1 - 8, by omega⟩).2; omega
              simp [hd, hc_const m h1, hc_const _ hlt]
            · have hd : symDual 8 m = false := by simp [symDual]; omega
              have hfix : embedH 8 p0 p1 m = m := by simp [embedH, h0, h1]
              simp [hd, hfix]
      simp only [hiff]
    simp_rw [hwb, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    have hfac : ((Nat.factorial 8 : ℂ)) ≠ 0 := by positivity
    split_ifs <;> (push_cast; field_simp [hfac])
  have hstep : (M * wbOp (d := 4) (symDual 8) (swap01Perm 8)) r c = 0 := by
    have h0 := congr_fun (congr_fun hzero r) c
    simp only [symOp, Matrix.zero_apply, Rat.cast_one, one_smul] at h0
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hproj] at h0
    rw [Matrix.mul_apply] at h0
    simp only [hsym_c, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    exact h0
  rw [Matrix.mul_apply] at hstep
  rw [← (eKFin 8 4).sum_comp] at hstep
  have hwb_swap : ∀ (b : Fin (4 ^ 8) × Fin (4 ^ 8)) (j' : Fin 4 × Fin 4),
      wbOp (d := 4) (symDual 8) (swap01Perm 8) (eKFin 8 4 (b, j')) c =
      if j' = j then maxEntVec (4 ^ 8) b else 0 := by
    intro ⟨b0, b1⟩ ⟨j0', j1'⟩
    simp only [wbOp, Matrix.of_apply, maxEntVec]
    have hcond :
        (∀ m : Fin (2 * 8 + 2),
          (if symDual 8 m then c m else eKFin 8 4 ((b0, b1), (j0', j1')) m) =
          (if symDual 8 (swap01Perm 8 m) then eKFin 8 4 ((b0, b1), (j0', j1')) (swap01Perm 8 m)
           else c (swap01Perm 8 m))) ↔
        ((j0', j1') = j ∧ b0 = b1) := by
      constructor
      · intro h
        have hj0 : j0' = j.1 := by
          have hm := h ⟨16, by omega⟩
          have hd : symDual 8 ⟨16, by omega⟩ = false := by simp [symDual]
          have hsw : swap01Perm 8 ⟨16, by omega⟩ = ⟨16, by omega⟩ := by simp [swap01Perm]
          simp only [hd, hsw, Bool.false_eq_true, ↓reduceIte] at hm
          simpa [c, eKFin, eK] using hm
        have hj1 : j1' = j.2 := by
          have hm := h ⟨17, by omega⟩
          have hd : symDual 8 ⟨17, by omega⟩ = false := by simp [symDual]
          have hsw : swap01Perm 8 ⟨17, by omega⟩ = ⟨17, by omega⟩ := by simp [swap01Perm]
          simp only [hd, hsw, Bool.false_eq_true, ↓reduceIte] at hm
          simpa [c, eKFin, eK] using hm
        have hb : b0 = b1 := by
          apply (finPowEquiv 8 4).injective
          funext u
          have hm := h ⟨u.1, by omega⟩
          have hd : symDual 8 ⟨u.1, by omega⟩ = false := by simp [symDual]
          have hsw : swap01Perm 8 ⟨u.1, by omega⟩ = ⟨8 + u.1, by omega⟩ := by
            simp [swap01Perm, u.2]
          have hd2 : symDual 8 ⟨8 + u.1, by omega⟩ = true := by simp [symDual]; omega
          simp only [hd, hsw, hd2, Bool.false_eq_true, ↓reduceIte] at hm
          have hlt1 : u.1 < 8 := u.2
          have hlt2 : ¬ (8 + u.1 < 8) := by omega
          have hlt3 : 8 + u.1 < 16 := by omega
          simp only [eKFin, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
            eK, Equiv.coe_fn_mk, hlt1, hlt2, hlt3, ↓reduceDIte] at hm
          simpa [show 8 + u.1 - 8 = u.1 by omega] using hm
        exact ⟨Prod.ext hj0 hj1, hb⟩
      · rintro ⟨hj, rfl⟩ m
        by_cases h0 : m.1 < 8
        · have hd : symDual 8 m = false := by simp [symDual]; omega
          have hsw : swap01Perm 8 m = ⟨8 + m.1, by omega⟩ := by simp [swap01Perm, h0]
          have hd2 : symDual 8 ⟨8 + m.1, by omega⟩ = true := by simp [symDual]; omega
          simp only [hd, hsw, hd2, Bool.false_eq_true, ↓reduceIte]
          have hlt2 : ¬ (8 + m.1 < 8) := by omega
          have hlt3 : 8 + m.1 < 16 := by omega
          simp [eKFin, eK, h0, hlt2, hlt3]
        · by_cases h1 : m.1 < 16
          · have hd : symDual 8 m = true := by simp [symDual]; omega
            have hsw : swap01Perm 8 m = ⟨m.1 - 8, by omega⟩ := by simp [swap01Perm, h0, h1]
            have hd2 : symDual 8 ⟨m.1 - 8, by omega⟩ = false := by simp [symDual]; omega
            simp only [hd, hsw, hd2, Bool.false_eq_true, ↓reduceIte]
            have hlt_sub : (⟨m.1 - 8, by omega⟩ : Fin 18).1 < 16 := by dsimp; omega
            rw [hc_const m h1, hc_const ⟨m.1 - 8, by omega⟩ hlt_sub]
          · have hd : symDual 8 m = false := by simp [symDual]; omega
            have hsw : swap01Perm 8 m = m := by simp [swap01Perm, h0, h1]
            simp only [hd, hsw, Bool.false_eq_true, ↓reduceIte, c, hj]
            have h16 : m.1 = 16 ∨ m.1 = 17 := by omega
            rcases h16 with h16 | h17
            · simp [eKFin, eK, h16]
            · simp [eKFin, eK, h0, h1, show m.1 ≠ 16 by omega]
    simp only [hcond]
    by_cases hjj : (j0', j1') = j <;> simp [hjj]
  rw [Fintype.sum_prod_type] at hstep
  have hstep2 : ∑ b : Fin (4 ^ 8) × Fin (4 ^ 8),
      M r (eKFin 8 4 (b, j)) * maxEntVec (4 ^ 8) b = 0 := by
    rw [← hstep]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hwb_swap b, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simpa [r, Matrix.submatrix_apply] using hstep2

/-! ### 6. Exact 262-Orbit Integer Consistency Checks -/

private lemma jp_add_jm_eq_J_ok :
    ∀ c : Fin 262,
      ((target_JP.getD c.1 0) * (D_JM : ℤ) + (target_JM.getD c.1 0) * (D_JP : ℤ)) * 198000 =
      2 * (D_JP : ℤ) * (D_JM : ℤ) *
        (if c.1 = 261 then 13233
         else if c.1 = 238 then -12936
         else if c.1 = 256 then 118696
         else if c.1 = 236 then -116032
         else 0) := by
  decide +kernel

private lemma jp_sub_jm_eq_qpt_ok :
    ∀ c : Fin 262,
      ((target_JP.getD c.1 0) * (D_JM : ℤ) - (target_JM.getD c.1 0) * (D_JP : ℤ)) * (D_QPT : ℤ) =
      2 * (D_JP : ℤ) * (D_JM : ℤ) * (target_QPT.getD (ptSwap8 c).1 0) := by
  decide +kernel

private lemma jm_eq_jmScaled_ok :
    ∀ c : Fin 262,
      (target_JM.getD c.1 0) * (D_Haff : ℤ) = (jmScaled.getD c.1 0) * (D_JM : ℤ) := by
  decide +kernel

/-! ### 7. Main Theorem: `proposition_6_1_d4` (`d = 4, k = 8, α_*(4) = -14504/57661`) -/

theorem proposition_6_1_d4 :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (E : SeparableOp 4 n),
        0 < (applySeparableOp E (tensorPower n (wernerState 4 (-(14504 : ℝ) / 57661)))).trace.re →
        ∀ (ψ : Fin 2 × Fin 2 → ℂ), IsMaxEntangledTwoQubit ψ →
          bellFidelity ψ
            (((applySeparableOp E (tensorPower n (wernerState 4 (-(14504 : ℝ) / 57661)))).trace)⁻¹ •
              applySeparableOp E (tensorPower n (wernerState 4 (-(14504 : ℝ) / 57661)))) ≤
            (1 + Real.sqrt 2) / 4 := by
  let l1 : ℚ := (1 / 50 : ℚ)
  let m1 : ℚ := (3 / 40 : ℚ)
  let JL := symJL 8 4 l1
  let JM := symJM 8 4 (by omega) m1
  let J := bipartiteChoi JL JM
  let cJP : Fin 262 → ℝ := fun c =>
    ((target_JP[c.1]'(by rw [target_JP_len]; exact c.2) : ℤ) : ℝ) / (D_JP : ℝ)
  let cJM : Fin 262 → ℝ := fun c =>
    ((target_JM[c.1]'(by rw [target_JM_len]; exact c.2) : ℤ) : ℝ) / (D_JM : ℝ)
  let cQPT : Fin 262 → ℝ := fun c =>
    ((target_QPT[c.1]'(by rw [target_QPT_len]; exact c.2) : ℤ) : ℝ) / (D_QPT : ℝ)
  let Qmat : Matrix (Fin 18 → Fin 4) (Fin 18 → Fin 4) ℂ :=
    ∑ c : Fin 262, (((cJP c - cJM c) / 2 : ℝ) : ℂ) • T8 c
  let Q := Qmat.submatrix (eKFin 8 4) (eKFin 8 4)
  have hDJP_ne : (D_JP : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by decide : 0 < D_JP))
  have hDJM_ne : (D_JM : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by decide : 0 < D_JM))
  have hDQPT_ne : (D_QPT : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by decide : 0 < D_QPT))
  have hDHaff_ne : (D_Haff : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by decide : 0 < D_Haff))
  have hJ_eq : J.submatrix (eKFin 8 4).symm (eKFin 8 4).symm =
      ∑ c : Fin 262, (((cJP c + cJM c) / 2 : ℝ) : ℂ) • T8 c := by
    rw [bipartiteChoi_symJL_symJM_eq 8 4 (by omega) l1 m1]
    rcases T8_symJL_symJM_4 with ⟨hI, hS, hE, hSE⟩
    rw [hI, hS, hE, hSE]
    have hcoeff_J : ∀ c : Fin 262,
        ((cJP c + cJM c) / 2 : ℝ) =
        (if c = ⟨261, by omega⟩ then (401 : ℝ) / 6000 else 0) +
        (if c = ⟨238, by omega⟩ then -(49 : ℝ) / 750 else 0) +
        (if c = ⟨256, by omega⟩ then (14837 : ℝ) / 24750 else 0) +
        (if c = ⟨236, by omega⟩ then -(7252 : ℝ) / 12375 else 0) := by
      intro c
      have hz := jp_add_jm_eq_J_ok c
      have hgetJP : target_JP.getD c.1 0 = target_JP[c.1]'(by rw [target_JP_len]; exact c.2) := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show c.1 < target_JP.length by rw [target_JP_len]; exact c.2)]
      have hgetJM : target_JM.getD c.1 0 = target_JM[c.1]'(by rw [target_JM_len]; exact c.2) := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show c.1 < target_JM.length by rw [target_JM_len]; exact c.2)]
      rw [hgetJP, hgetJM] at hz
      have hr : (((target_JP[c.1]'(by rw [target_JP_len]; exact c.2) : ℤ) : ℝ) * (D_JM : ℝ) +
          ((target_JM[c.1]'(by rw [target_JM_len]; exact c.2) : ℤ) : ℝ) * (D_JP : ℝ)) * 198000 =
          2 * (D_JP : ℝ) * (D_JM : ℝ) *
            ((if c.1 = 261 then (13233 : ℝ)
              else if c.1 = 238 then -12936
              else if c.1 = 256 then 118696
              else if c.1 = 236 then -116032
              else 0)) := by
        have hz' := congr_arg (fun z : ℤ => (z : ℝ)) hz
        push_cast at hz'
        convert hz' using 2
      have hfin : ∀ k (hk : k < 262), (c = ⟨k, hk⟩) ↔ (c.1 = k) := fun k hk =>
        ⟨fun h => congr_arg Fin.val h, fun h => Fin.ext h⟩
      simp only [cJP, cJM, hfin]
      by_cases h261 : c.1 = 261
      · simp only [h261, ↓reduceIte, show (261 : ℕ) ≠ 238 by omega, show (261 : ℕ) ≠ 256 by omega,
          show (261 : ℕ) ≠ 236 by omega] at hr ⊢
        field_simp [hDJP_ne, hDJM_ne]; linarith
      · by_cases h238 : c.1 = 238
        · simp only [h238, ↓reduceIte, show (238 : ℕ) ≠ 261 by omega, show (238 : ℕ) ≠ 256 by omega,
            show (238 : ℕ) ≠ 236 by omega] at hr ⊢
          field_simp [hDJP_ne, hDJM_ne]; linarith
        · by_cases h256 : c.1 = 256
          · simp only [h256, ↓reduceIte, show (256 : ℕ) ≠ 261 by omega, show (256 : ℕ) ≠ 238 by omega,
              show (256 : ℕ) ≠ 236 by omega] at hr ⊢
            field_simp [hDJP_ne, hDJM_ne]; linarith
          · by_cases h236 : c.1 = 236
            · simp only [h236, ↓reduceIte, show (236 : ℕ) ≠ 261 by omega, show (236 : ℕ) ≠ 238 by omega,
                show (236 : ℕ) ≠ 256 by omega] at hr ⊢
              field_simp [hDJP_ne, hDJM_ne]; linarith
            · simp only [h261, h238, h256, h236, ↓reduceIte] at hr ⊢
              field_simp [hDJP_ne, hDJM_ne]; linarith
    simp_rw [hcoeff_J]
    simp only [Complex.ofReal_add, add_smul, Finset.sum_add_distrib,
      apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_zero, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_smul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
      (congr 1; norm_num [l1, m1])
  have hJ_sub : J = (∑ c : Fin 262, (((cJP c + cJM c) / 2 : ℝ) : ℂ) • T8 c).submatrix
      (eKFin 8 4) (eKFin 8 4) := by
    rw [← hJ_eq]; ext i j; simp
  have hplus : (J + Q).PosSemidef := by
    rw [hJ_sub, show (∑ c : Fin 262, (((cJP c + cJM c) / 2 : ℝ) : ℂ) • T8 c).submatrix (eKFin 8 4) (eKFin 8 4) + Q = ((∑ c : Fin 262, (((cJP c + cJM c) / 2 : ℝ) : ℂ) • T8 c) + Qmat).submatrix (eKFin 8 4) (eKFin 8 4) from rfl]
    have hsum : (∑ c : Fin 262, (((cJP c + cJM c) / 2 : ℝ) : ℂ) • T8 c) + Qmat =
        ∑ c : Fin 262, ((cJP c : ℝ) : ℂ) • T8 c := by
      simp only [Qmat, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by rw [← add_smul]; congr 1; push_cast; ring
    rw [hsum]
    simpa only [cJP, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast] using hJP_psd.submatrix (eKFin 8 4)
  have hminus : (J - Q).PosSemidef := by
    rw [hJ_sub, show (∑ c : Fin 262, (((cJP c + cJM c) / 2 : ℝ) : ℂ) • T8 c).submatrix (eKFin 8 4) (eKFin 8 4) - Q = ((∑ c : Fin 262, (((cJP c + cJM c) / 2 : ℝ) : ℂ) • T8 c) - Qmat).submatrix (eKFin 8 4) (eKFin 8 4) from rfl]
    have hsub : (∑ c : Fin 262, (((cJP c + cJM c) / 2 : ℝ) : ℂ) • T8 c) - Qmat =
        ∑ c : Fin 262, ((cJM c : ℝ) : ℂ) • T8 c := by
      simp only [Qmat, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => by rw [← sub_smul]; congr 1; push_cast; ring
    rw [hsub]
    simpa only [cJM, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast] using hJM_psd.submatrix (eKFin 8 4)
  have hpt : (partialTransposeIn Q).PosSemidef := by
    apply partialTransposeIn_posSemidef_of_conj
    have hpt_eq : (partialTransposeIn Q).submatrix (swapInEquiv 8 4) (swapInEquiv 8 4) =
        (∑ c : Fin 262, ((cQPT c : ℝ) : ℂ) • T8 c).submatrix (eKFin 8 4) (eKFin 8 4) := by
      have hlin : (partialTransposeIn Q).submatrix (swapInEquiv 8 4) (swapInEquiv 8 4) =
          ∑ c : Fin 262, (((cJP c - cJM c) / 2 : ℝ) : ℂ) •
            ((T8 (ptSwap8 c)).submatrix (eKFin 8 4) (eKFin 8 4)) := by
        ext x y
        rcases x with ⟨⟨a0, a1⟩, ⟨i0, i1⟩⟩
        rcases y with ⟨⟨b0, b1⟩, ⟨j0, j1⟩⟩
        simp only [Q, Qmat, Matrix.submatrix_apply, partialTransposeIn, Matrix.of_apply,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, swapInEquiv, Equiv.coe_fn_mk]
        refine Finset.sum_congr rfl fun c _ => ?_
        refine congrArg ((((cJP c - cJM c) / 2 : ℝ) : ℂ) * ·) ?_
        have hc := congr_fun (congr_fun (T8_ptSwap c) ((a0, a1), (i0, i1))) ((b0, b1), (j0, j1))
        simpa [Matrix.submatrix_apply, partialTransposeIn, swapInEquiv] using hc
      have hsub_sum : ∀ (f : Fin 262 → Matrix (Fin 18 → Fin 4) (Fin 18 → Fin 4) ℂ),
          (∑ c : Fin 262, f c).submatrix (eKFin 8 4) (eKFin 8 4) =
          ∑ c : Fin 262, (f c).submatrix (eKFin 8 4) (eKFin 8 4) := fun f => by
        ext i j; simp [Matrix.sum_apply]
      rw [hlin, hsub_sum]
      let ePT : Fin 262 ≃ Fin 262 := ⟨ptSwap8, ptSwap8, ptSwap8_inv, ptSwap8_inv⟩
      rw [Fintype.sum_equiv ePT _ (fun c : Fin 262 =>
        ((cQPT c : ℝ) : ℂ) • (T8 c).submatrix (eKFin 8 4) (eKFin 8 4)) (fun c => by
          have hcm : (cJP c - cJM c) / 2 = cQPT (ptSwap8 c) := by
            have hz := jp_sub_jm_eq_qpt_ok c
            have hgetJP : target_JP.getD c.1 0 = target_JP[c.1]'(by rw [target_JP_len]; exact c.2) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (show c.1 < target_JP.length by rw [target_JP_len]; exact c.2)]
            have hgetJM : target_JM.getD c.1 0 = target_JM[c.1]'(by rw [target_JM_len]; exact c.2) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (show c.1 < target_JM.length by rw [target_JM_len]; exact c.2)]
            have hgetQPT : target_QPT.getD (ptSwap8 c).1 0 =
                target_QPT[(ptSwap8 c).1]'(by rw [target_QPT_len]; exact (ptSwap8 c).2) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (show (ptSwap8 c).1 < target_QPT.length by rw [target_QPT_len]; exact (ptSwap8 c).2)]
            rw [hgetJP, hgetJM, hgetQPT] at hz
            have hr := congr_arg (fun z : ℤ => (z : ℝ)) hz
            push_cast at hr
            simp only [cJP, cJM, cQPT]
            field_simp [hDJP_ne, hDJM_ne, hDQPT_ne]
            linarith
          simp only [ePT, Equiv.coe_fn_mk, hcm])]
      refine Finset.sum_congr rfl fun c _ => by ext i j; rfl
    rw [hpt_eq]
    simpa only [cQPT, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast] using hQPT_psd.submatrix (eKFin 8 4)
  have haff : ∀ (a : Fin (4 ^ 8) × Fin (4 ^ 8)) (i j : Fin 4 × Fin 4),
      ∑ b : Fin (4 ^ 8) × Fin (4 ^ 8), (J (a, i) (b, j) - Q (a, i) (b, j)) * maxEntVec (4 ^ 8) b = 0 := by
    let M : Matrix (Fin 18 → Fin 4) (Fin 18 → Fin 4) ℂ :=
      ∑ c : Fin 262, ((cJM c : ℝ) : ℂ) • T8 c
    have hJM_eq : J - Q = M.submatrix (eKFin 8 4) (eKFin 8 4) := by
      rw [hJ_sub, show (∑ c : Fin 262, (((cJP c + cJM c) / 2 : ℝ) : ℂ) • T8 c).submatrix (eKFin 8 4) (eKFin 8 4) - Q = ((∑ c : Fin 262, (((cJP c + cJM c) / 2 : ℝ) : ℂ) • T8 c) - Qmat).submatrix (eKFin 8 4) (eKFin 8 4) from rfl]; congr 1
      simp only [M, Qmat, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => by rw [← sub_smul]; congr 1; push_cast; ring
    have hM_proj : M * symProj 8 4 = M := by
      simp only [M, Finset.sum_mul, Matrix.smul_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [T8, symOp, Matrix.smul_mul, Matrix.mul_assoc, symProj_sq]
    have hM_eq_haff : M = ∑ a : Fin 262,
        (((jmScaled[a.1]'(by rw [jmScaled_len]; exact a.2) : ℤ) : ℂ) / (D_Haff : ℂ)) • T8 a := by
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      have hz := jm_eq_jmScaled_ok c
      have hgetJM : target_JM.getD c.1 0 = target_JM[c.1]'(by rw [target_JM_len]; exact c.2) := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show c.1 < target_JM.length by rw [target_JM_len]; exact c.2)]
      have hgetH : jmScaled.getD c.1 0 = jmScaled[c.1]'(by rw [jmScaled_len]; exact c.2) := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show c.1 < jmScaled.length by rw [jmScaled_len]; exact c.2)]
      rw [hgetJM, hgetH] at hz
      have hr := congr_arg (fun z : ℤ => (z : ℝ)) hz
      push_cast at hr
      have hreal : cJM c = ((jmScaled[c.1]'(by rw [jmScaled_len]; exact c.2) : ℤ) : ℝ) / (D_Haff : ℝ) := by
        simp only [cJM]
        field_simp [hDJM_ne, hDHaff_ne]
        linarith
      rw [hreal]
      push_cast
      rfl
    have hM_zero : M * symOp 8 4 1 (swap01Perm 8) = 0 := by
      rw [hM_eq_haff]
      exact hJM_mul_swap01_zero
    have h := haff_of_mul_swap01Perm_k8 M hM_proj hM_zero
    intro a i j
    have h1 := h a i j
    rw [← hJM_eq] at h1
    simpa [Matrix.sub_apply] using h1
  have hwp : wernerParam ((4 : ℕ) : ℝ) ((8 : ℕ) : ℝ) (l1 : ℝ) (m1 : ℝ) = -(14504 : ℝ) / 57661 := by
    unfold wernerParam wernerDenom; norm_num [l1, m1]
  have hdenom : 0 < wernerDenom ((4 : ℕ) : ℝ) ((8 : ℕ) : ℝ) (l1 : ℝ) (m1 : ℝ) := by
    unfold wernerDenom; norm_num [l1, m1]
  have hα_gt : -((4 : ℕ) : ℝ) < wernerParam ((4 : ℕ) : ℝ) ((8 : ℕ) : ℝ) (l1 : ℝ) (m1 : ℝ) := by
    rw [hwp]; norm_num
  obtain ⟨c, hc_pos, hρ⟩ := choiApply_symJL_symJM_maxEnt 8 4 (by omega) (by omega) l1 m1 hdenom hα_gt
  rw [hwp] at hρ
  exact proposition_3_4_choi_sandwich JL JM
    (symJL_posSemidef 8 4 l1 (by norm_num [l1]))
    (symJM_posSemidef 8 4 (by omega) m1 (by norm_num [m1]) (by norm_num [m1]))
    Q hplus hminus hpt haff (wernerState 4 (-(14504 : ℝ) / 57661)) c hc_pos hρ

end LowDimK8

end Entanglement
