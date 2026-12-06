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

private def adjMat_20 : Mat4 := ⟨0, 7, 1, 0, 8, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩
private def adjMat_21 : Mat4 := ⟨0, 7, 0, 1, 8, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0⟩
private def adjMat_22 : Mat4 := ⟨0, 7, 1, 0, 8, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩
private def adjMat_23 : Mat4 := ⟨0, 8, 0, 0, 8, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0⟩
private def adjMat_24 : Mat4 := ⟨0, 8, 0, 0, 8, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩
private def adjMat_25 : Mat4 := ⟨1, 5, 1, 1, 5, 3, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_26 : Mat4 := ⟨1, 6, 0, 1, 5, 2, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_27 : Mat4 := ⟨1, 6, 1, 0, 5, 2, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_28 : Mat4 := ⟨1, 7, 0, 0, 5, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_29 : Mat4 := ⟨1, 5, 1, 1, 6, 2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_30 : Mat4 := ⟨1, 6, 0, 1, 6, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩

theorem mul_chk_1_20_132 : checkRowVec (mkPow33 B40) adjMat_20 ((mats8.drop 152).take 66) (((mulChunk1.getD 11 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_1_20_198 : checkRowVec (mkPow33 B40) adjMat_20 ((mats8.drop 218).take 44) (((mulChunk1.getD 11 []).drop 198).take 44) = true := by decide +kernel
theorem mul_chk_1_21_0 : checkRowVec (mkPow33 B40) adjMat_21 ((mats8.drop 21).take 66) ((mulChunk1.getD 12 []).take 66) = true := by decide +kernel
theorem mul_chk_1_21_66 : checkRowVec (mkPow33 B40) adjMat_21 ((mats8.drop 87).take 66) (((mulChunk1.getD 12 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_1_21_132 : checkRowVec (mkPow33 B40) adjMat_21 ((mats8.drop 153).take 66) (((mulChunk1.getD 12 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_1_21_198 : checkRowVec (mkPow33 B40) adjMat_21 ((mats8.drop 219).take 43) (((mulChunk1.getD 12 []).drop 198).take 43) = true := by decide +kernel
theorem mul_chk_1_22_0 : checkRowVec (mkPow33 B40) adjMat_22 ((mats8.drop 22).take 66) ((mulChunk1.getD 13 []).take 66) = true := by decide +kernel
theorem mul_chk_1_22_66 : checkRowVec (mkPow33 B40) adjMat_22 ((mats8.drop 88).take 66) (((mulChunk1.getD 13 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_1_22_132 : checkRowVec (mkPow33 B40) adjMat_22 ((mats8.drop 154).take 66) (((mulChunk1.getD 13 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_1_22_198 : checkRowVec (mkPow33 B40) adjMat_22 ((mats8.drop 220).take 42) (((mulChunk1.getD 13 []).drop 198).take 42) = true := by decide +kernel
theorem mul_chk_1_23_0 : checkRowVec (mkPow33 B40) adjMat_23 ((mats8.drop 23).take 66) ((mulChunk1.getD 14 []).take 66) = true := by decide +kernel
theorem mul_chk_1_23_66 : checkRowVec (mkPow33 B40) adjMat_23 ((mats8.drop 89).take 66) (((mulChunk1.getD 14 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_1_23_132 : checkRowVec (mkPow33 B40) adjMat_23 ((mats8.drop 155).take 66) (((mulChunk1.getD 14 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_1_23_198 : checkRowVec (mkPow33 B40) adjMat_23 ((mats8.drop 221).take 41) (((mulChunk1.getD 14 []).drop 198).take 41) = true := by decide +kernel
theorem mul_chk_1_24_0 : checkRowVec (mkPow33 B40) adjMat_24 ((mats8.drop 24).take 66) ((mulChunk1.getD 15 []).take 66) = true := by decide +kernel
theorem mul_chk_1_24_66 : checkRowVec (mkPow33 B40) adjMat_24 ((mats8.drop 90).take 66) (((mulChunk1.getD 15 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_1_24_132 : checkRowVec (mkPow33 B40) adjMat_24 ((mats8.drop 156).take 66) (((mulChunk1.getD 15 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_1_24_198 : checkRowVec (mkPow33 B40) adjMat_24 ((mats8.drop 222).take 40) (((mulChunk1.getD 15 []).drop 198).take 40) = true := by decide +kernel
theorem mul_chk_1_25_0 : checkRowVec (mkPow33 B40) adjMat_25 ((mats8.drop 25).take 66) ((mulChunk1.getD 16 []).take 66) = true := by decide +kernel
theorem mul_chk_1_25_66 : checkRowVec (mkPow33 B40) adjMat_25 ((mats8.drop 91).take 66) (((mulChunk1.getD 16 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_1_25_132 : checkRowVec (mkPow33 B40) adjMat_25 ((mats8.drop 157).take 66) (((mulChunk1.getD 16 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_1_25_198 : checkRowVec (mkPow33 B40) adjMat_25 ((mats8.drop 223).take 39) (((mulChunk1.getD 16 []).drop 198).take 39) = true := by decide +kernel
theorem mul_chk_2_26_0 : checkRowVec (mkPow33 B40) adjMat_26 ((mats8.drop 26).take 66) ((mulChunk2.getD 0 []).take 66) = true := by decide +kernel
theorem mul_chk_2_26_66 : checkRowVec (mkPow33 B40) adjMat_26 ((mats8.drop 92).take 66) (((mulChunk2.getD 0 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_2_26_132 : checkRowVec (mkPow33 B40) adjMat_26 ((mats8.drop 158).take 66) (((mulChunk2.getD 0 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_2_26_198 : checkRowVec (mkPow33 B40) adjMat_26 ((mats8.drop 224).take 38) (((mulChunk2.getD 0 []).drop 198).take 38) = true := by decide +kernel
theorem mul_chk_2_27_0 : checkRowVec (mkPow33 B40) adjMat_27 ((mats8.drop 27).take 66) ((mulChunk2.getD 1 []).take 66) = true := by decide +kernel
theorem mul_chk_2_27_66 : checkRowVec (mkPow33 B40) adjMat_27 ((mats8.drop 93).take 66) (((mulChunk2.getD 1 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_2_27_132 : checkRowVec (mkPow33 B40) adjMat_27 ((mats8.drop 159).take 66) (((mulChunk2.getD 1 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_2_27_198 : checkRowVec (mkPow33 B40) adjMat_27 ((mats8.drop 225).take 37) (((mulChunk2.getD 1 []).drop 198).take 37) = true := by decide +kernel
theorem mul_chk_2_28_0 : checkRowVec (mkPow33 B40) adjMat_28 ((mats8.drop 28).take 66) ((mulChunk2.getD 2 []).take 66) = true := by decide +kernel
theorem mul_chk_2_28_66 : checkRowVec (mkPow33 B40) adjMat_28 ((mats8.drop 94).take 66) (((mulChunk2.getD 2 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_2_28_132 : checkRowVec (mkPow33 B40) adjMat_28 ((mats8.drop 160).take 66) (((mulChunk2.getD 2 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_2_28_198 : checkRowVec (mkPow33 B40) adjMat_28 ((mats8.drop 226).take 36) (((mulChunk2.getD 2 []).drop 198).take 36) = true := by decide +kernel
theorem mul_chk_3_29_0 : checkRowVec (mkPow33 B40) adjMat_29 ((mats8.drop 29).take 66) ((mulChunk3.getD 0 []).take 66) = true := by decide +kernel
theorem mul_chk_3_29_66 : checkRowVec (mkPow33 B40) adjMat_29 ((mats8.drop 95).take 66) (((mulChunk3.getD 0 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_3_29_132 : checkRowVec (mkPow33 B40) adjMat_29 ((mats8.drop 161).take 66) (((mulChunk3.getD 0 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_3_29_198 : checkRowVec (mkPow33 B40) adjMat_29 ((mats8.drop 227).take 35) (((mulChunk3.getD 0 []).drop 198).take 35) = true := by decide +kernel
theorem mul_chk_3_30_0 : checkRowVec (mkPow33 B40) adjMat_30 ((mats8.drop 30).take 66) ((mulChunk3.getD 1 []).take 66) = true := by decide +kernel
theorem mul_chk_3_30_66 : checkRowVec (mkPow33 B40) adjMat_30 ((mats8.drop 96).take 66) (((mulChunk3.getD 1 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_3_30_132 : checkRowVec (mkPow33 B40) adjMat_30 ((mats8.drop 162).take 66) (((mulChunk3.getD 1 []).drop 132).take 66) = true := by decide +kernel

end Entanglement.LowDimK8
