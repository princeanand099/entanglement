/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK8Comb
import Entanglement.LowDimK8MulData0
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace Entanglement.LowDimK8

private def adjMat_0 : Mat4 := ⟨0, 6, 1, 1, 6, 2, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_1 : Mat4 := ⟨0, 7, 0, 1, 6, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_2 : Mat4 := ⟨0, 7, 1, 0, 6, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_3 : Mat4 := ⟨0, 8, 0, 0, 6, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_4 : Mat4 := ⟨0, 6, 1, 1, 7, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_5 : Mat4 := ⟨0, 7, 0, 1, 7, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_6 : Mat4 := ⟨0, 7, 1, 0, 7, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_7 : Mat4 := ⟨0, 7, 0, 1, 7, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0⟩
private def adjMat_8 : Mat4 := ⟨0, 7, 1, 0, 7, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩
private def adjMat_9 : Mat4 := ⟨0, 8, 0, 0, 7, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0⟩
private def adjMat_10 : Mat4 := ⟨0, 8, 0, 0, 7, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩

theorem mul_chk_0_0_0 : checkRowVec (mkPow33 B40) adjMat_0 ((mats8.drop 0).take 66) ((mulChunk0.getD 0 []).take 66) = true := by decide +kernel
theorem mul_chk_0_0_66 : checkRowVec (mkPow33 B40) adjMat_0 ((mats8.drop 66).take 66) (((mulChunk0.getD 0 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_0_0_132 : checkRowVec (mkPow33 B40) adjMat_0 ((mats8.drop 132).take 66) (((mulChunk0.getD 0 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_0_0_198 : checkRowVec (mkPow33 B40) adjMat_0 ((mats8.drop 198).take 64) (((mulChunk0.getD 0 []).drop 198).take 64) = true := by decide +kernel
theorem mul_chk_0_1_0 : checkRowVec (mkPow33 B40) adjMat_1 ((mats8.drop 1).take 66) ((mulChunk0.getD 1 []).take 66) = true := by decide +kernel
theorem mul_chk_0_1_66 : checkRowVec (mkPow33 B40) adjMat_1 ((mats8.drop 67).take 66) (((mulChunk0.getD 1 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_0_1_132 : checkRowVec (mkPow33 B40) adjMat_1 ((mats8.drop 133).take 66) (((mulChunk0.getD 1 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_0_1_198 : checkRowVec (mkPow33 B40) adjMat_1 ((mats8.drop 199).take 63) (((mulChunk0.getD 1 []).drop 198).take 63) = true := by decide +kernel
theorem mul_chk_0_2_0 : checkRowVec (mkPow33 B40) adjMat_2 ((mats8.drop 2).take 66) ((mulChunk0.getD 2 []).take 66) = true := by decide +kernel
theorem mul_chk_0_2_66 : checkRowVec (mkPow33 B40) adjMat_2 ((mats8.drop 68).take 66) (((mulChunk0.getD 2 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_0_2_132 : checkRowVec (mkPow33 B40) adjMat_2 ((mats8.drop 134).take 66) (((mulChunk0.getD 2 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_0_2_198 : checkRowVec (mkPow33 B40) adjMat_2 ((mats8.drop 200).take 62) (((mulChunk0.getD 2 []).drop 198).take 62) = true := by decide +kernel
theorem mul_chk_0_3_0 : checkRowVec (mkPow33 B40) adjMat_3 ((mats8.drop 3).take 66) ((mulChunk0.getD 3 []).take 66) = true := by decide +kernel
theorem mul_chk_0_3_66 : checkRowVec (mkPow33 B40) adjMat_3 ((mats8.drop 69).take 66) (((mulChunk0.getD 3 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_0_3_132 : checkRowVec (mkPow33 B40) adjMat_3 ((mats8.drop 135).take 66) (((mulChunk0.getD 3 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_0_3_198 : checkRowVec (mkPow33 B40) adjMat_3 ((mats8.drop 201).take 61) (((mulChunk0.getD 3 []).drop 198).take 61) = true := by decide +kernel
theorem mul_chk_0_4_0 : checkRowVec (mkPow33 B40) adjMat_4 ((mats8.drop 4).take 66) ((mulChunk0.getD 4 []).take 66) = true := by decide +kernel
theorem mul_chk_0_4_66 : checkRowVec (mkPow33 B40) adjMat_4 ((mats8.drop 70).take 66) (((mulChunk0.getD 4 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_0_4_132 : checkRowVec (mkPow33 B40) adjMat_4 ((mats8.drop 136).take 66) (((mulChunk0.getD 4 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_0_4_198 : checkRowVec (mkPow33 B40) adjMat_4 ((mats8.drop 202).take 60) (((mulChunk0.getD 4 []).drop 198).take 60) = true := by decide +kernel
theorem mul_chk_0_5_0 : checkRowVec (mkPow33 B40) adjMat_5 ((mats8.drop 5).take 66) ((mulChunk0.getD 5 []).take 66) = true := by decide +kernel
theorem mul_chk_0_5_66 : checkRowVec (mkPow33 B40) adjMat_5 ((mats8.drop 71).take 66) (((mulChunk0.getD 5 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_0_5_132 : checkRowVec (mkPow33 B40) adjMat_5 ((mats8.drop 137).take 66) (((mulChunk0.getD 5 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_0_5_198 : checkRowVec (mkPow33 B40) adjMat_5 ((mats8.drop 203).take 59) (((mulChunk0.getD 5 []).drop 198).take 59) = true := by decide +kernel
theorem mul_chk_0_6_0 : checkRowVec (mkPow33 B40) adjMat_6 ((mats8.drop 6).take 66) ((mulChunk0.getD 6 []).take 66) = true := by decide +kernel
theorem mul_chk_0_6_66 : checkRowVec (mkPow33 B40) adjMat_6 ((mats8.drop 72).take 66) (((mulChunk0.getD 6 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_0_6_132 : checkRowVec (mkPow33 B40) adjMat_6 ((mats8.drop 138).take 66) (((mulChunk0.getD 6 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_0_6_198 : checkRowVec (mkPow33 B40) adjMat_6 ((mats8.drop 204).take 58) (((mulChunk0.getD 6 []).drop 198).take 58) = true := by decide +kernel
theorem mul_chk_0_7_0 : checkRowVec (mkPow33 B40) adjMat_7 ((mats8.drop 7).take 66) ((mulChunk0.getD 7 []).take 66) = true := by decide +kernel
theorem mul_chk_0_7_66 : checkRowVec (mkPow33 B40) adjMat_7 ((mats8.drop 73).take 66) (((mulChunk0.getD 7 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_0_7_132 : checkRowVec (mkPow33 B40) adjMat_7 ((mats8.drop 139).take 66) (((mulChunk0.getD 7 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_0_7_198 : checkRowVec (mkPow33 B40) adjMat_7 ((mats8.drop 205).take 57) (((mulChunk0.getD 7 []).drop 198).take 57) = true := by decide +kernel
theorem mul_chk_0_8_0 : checkRowVec (mkPow33 B40) adjMat_8 ((mats8.drop 8).take 66) ((mulChunk0.getD 8 []).take 66) = true := by decide +kernel
theorem mul_chk_0_8_66 : checkRowVec (mkPow33 B40) adjMat_8 ((mats8.drop 74).take 66) (((mulChunk0.getD 8 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_0_8_132 : checkRowVec (mkPow33 B40) adjMat_8 ((mats8.drop 140).take 66) (((mulChunk0.getD 8 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_0_8_198 : checkRowVec (mkPow33 B40) adjMat_8 ((mats8.drop 206).take 56) (((mulChunk0.getD 8 []).drop 198).take 56) = true := by decide +kernel
theorem mul_chk_1_9_0 : checkRowVec (mkPow33 B40) adjMat_9 ((mats8.drop 9).take 66) ((mulChunk1.getD 0 []).take 66) = true := by decide +kernel
theorem mul_chk_1_9_66 : checkRowVec (mkPow33 B40) adjMat_9 ((mats8.drop 75).take 66) (((mulChunk1.getD 0 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_1_9_132 : checkRowVec (mkPow33 B40) adjMat_9 ((mats8.drop 141).take 66) (((mulChunk1.getD 0 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_1_9_198 : checkRowVec (mkPow33 B40) adjMat_9 ((mats8.drop 207).take 55) (((mulChunk1.getD 0 []).drop 198).take 55) = true := by decide +kernel
theorem mul_chk_1_10_0 : checkRowVec (mkPow33 B40) adjMat_10 ((mats8.drop 10).take 66) ((mulChunk1.getD 1 []).take 66) = true := by decide +kernel

end Entanglement.LowDimK8
