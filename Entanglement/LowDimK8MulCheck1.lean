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

private def adjMat_10 : Mat4 := ⟨0, 8, 0, 0, 7, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩
private def adjMat_11 : Mat4 := ⟨0, 6, 1, 1, 7, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_12 : Mat4 := ⟨0, 7, 0, 1, 7, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_13 : Mat4 := ⟨0, 7, 1, 0, 7, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_14 : Mat4 := ⟨0, 7, 0, 1, 7, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0⟩
private def adjMat_15 : Mat4 := ⟨0, 7, 1, 0, 7, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩
private def adjMat_16 : Mat4 := ⟨0, 8, 0, 0, 7, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0⟩
private def adjMat_17 : Mat4 := ⟨0, 8, 0, 0, 7, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩
private def adjMat_18 : Mat4 := ⟨0, 6, 1, 1, 8, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_19 : Mat4 := ⟨0, 7, 0, 1, 8, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0⟩
private def adjMat_20 : Mat4 := ⟨0, 7, 1, 0, 8, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩

theorem mul_chk_1_10_66 : checkRowVec (mkPow33 B40) adjMat_10 ((mats8.drop 76).take 66) (((mulChunk1.getD 1 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_1_10_132 : checkRowVec (mkPow33 B40) adjMat_10 ((mats8.drop 142).take 66) (((mulChunk1.getD 1 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_1_10_198 : checkRowVec (mkPow33 B40) adjMat_10 ((mats8.drop 208).take 54) (((mulChunk1.getD 1 []).drop 198).take 54) = true := by decide +kernel
theorem mul_chk_1_11_0 : checkRowVec (mkPow33 B40) adjMat_11 ((mats8.drop 11).take 66) ((mulChunk1.getD 2 []).take 66) = true := by decide +kernel
theorem mul_chk_1_11_66 : checkRowVec (mkPow33 B40) adjMat_11 ((mats8.drop 77).take 66) (((mulChunk1.getD 2 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_1_11_132 : checkRowVec (mkPow33 B40) adjMat_11 ((mats8.drop 143).take 66) (((mulChunk1.getD 2 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_1_11_198 : checkRowVec (mkPow33 B40) adjMat_11 ((mats8.drop 209).take 53) (((mulChunk1.getD 2 []).drop 198).take 53) = true := by decide +kernel
theorem mul_chk_1_12_0 : checkRowVec (mkPow33 B40) adjMat_12 ((mats8.drop 12).take 66) ((mulChunk1.getD 3 []).take 66) = true := by decide +kernel
theorem mul_chk_1_12_66 : checkRowVec (mkPow33 B40) adjMat_12 ((mats8.drop 78).take 66) (((mulChunk1.getD 3 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_1_12_132 : checkRowVec (mkPow33 B40) adjMat_12 ((mats8.drop 144).take 66) (((mulChunk1.getD 3 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_1_12_198 : checkRowVec (mkPow33 B40) adjMat_12 ((mats8.drop 210).take 52) (((mulChunk1.getD 3 []).drop 198).take 52) = true := by decide +kernel
theorem mul_chk_1_13_0 : checkRowVec (mkPow33 B40) adjMat_13 ((mats8.drop 13).take 66) ((mulChunk1.getD 4 []).take 66) = true := by decide +kernel
theorem mul_chk_1_13_66 : checkRowVec (mkPow33 B40) adjMat_13 ((mats8.drop 79).take 66) (((mulChunk1.getD 4 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_1_13_132 : checkRowVec (mkPow33 B40) adjMat_13 ((mats8.drop 145).take 66) (((mulChunk1.getD 4 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_1_13_198 : checkRowVec (mkPow33 B40) adjMat_13 ((mats8.drop 211).take 51) (((mulChunk1.getD 4 []).drop 198).take 51) = true := by decide +kernel
theorem mul_chk_1_14_0 : checkRowVec (mkPow33 B40) adjMat_14 ((mats8.drop 14).take 66) ((mulChunk1.getD 5 []).take 66) = true := by decide +kernel
theorem mul_chk_1_14_66 : checkRowVec (mkPow33 B40) adjMat_14 ((mats8.drop 80).take 66) (((mulChunk1.getD 5 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_1_14_132 : checkRowVec (mkPow33 B40) adjMat_14 ((mats8.drop 146).take 66) (((mulChunk1.getD 5 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_1_14_198 : checkRowVec (mkPow33 B40) adjMat_14 ((mats8.drop 212).take 50) (((mulChunk1.getD 5 []).drop 198).take 50) = true := by decide +kernel
theorem mul_chk_1_15_0 : checkRowVec (mkPow33 B40) adjMat_15 ((mats8.drop 15).take 66) ((mulChunk1.getD 6 []).take 66) = true := by decide +kernel
theorem mul_chk_1_15_66 : checkRowVec (mkPow33 B40) adjMat_15 ((mats8.drop 81).take 66) (((mulChunk1.getD 6 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_1_15_132 : checkRowVec (mkPow33 B40) adjMat_15 ((mats8.drop 147).take 66) (((mulChunk1.getD 6 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_1_15_198 : checkRowVec (mkPow33 B40) adjMat_15 ((mats8.drop 213).take 49) (((mulChunk1.getD 6 []).drop 198).take 49) = true := by decide +kernel
theorem mul_chk_1_16_0 : checkRowVec (mkPow33 B40) adjMat_16 ((mats8.drop 16).take 66) ((mulChunk1.getD 7 []).take 66) = true := by decide +kernel
theorem mul_chk_1_16_66 : checkRowVec (mkPow33 B40) adjMat_16 ((mats8.drop 82).take 66) (((mulChunk1.getD 7 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_1_16_132 : checkRowVec (mkPow33 B40) adjMat_16 ((mats8.drop 148).take 66) (((mulChunk1.getD 7 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_1_16_198 : checkRowVec (mkPow33 B40) adjMat_16 ((mats8.drop 214).take 48) (((mulChunk1.getD 7 []).drop 198).take 48) = true := by decide +kernel
theorem mul_chk_1_17_0 : checkRowVec (mkPow33 B40) adjMat_17 ((mats8.drop 17).take 66) ((mulChunk1.getD 8 []).take 66) = true := by decide +kernel
theorem mul_chk_1_17_66 : checkRowVec (mkPow33 B40) adjMat_17 ((mats8.drop 83).take 66) (((mulChunk1.getD 8 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_1_17_132 : checkRowVec (mkPow33 B40) adjMat_17 ((mats8.drop 149).take 66) (((mulChunk1.getD 8 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_1_17_198 : checkRowVec (mkPow33 B40) adjMat_17 ((mats8.drop 215).take 47) (((mulChunk1.getD 8 []).drop 198).take 47) = true := by decide +kernel
theorem mul_chk_1_18_0 : checkRowVec (mkPow33 B40) adjMat_18 ((mats8.drop 18).take 66) ((mulChunk1.getD 9 []).take 66) = true := by decide +kernel
theorem mul_chk_1_18_66 : checkRowVec (mkPow33 B40) adjMat_18 ((mats8.drop 84).take 66) (((mulChunk1.getD 9 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_1_18_132 : checkRowVec (mkPow33 B40) adjMat_18 ((mats8.drop 150).take 66) (((mulChunk1.getD 9 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_1_18_198 : checkRowVec (mkPow33 B40) adjMat_18 ((mats8.drop 216).take 46) (((mulChunk1.getD 9 []).drop 198).take 46) = true := by decide +kernel
theorem mul_chk_1_19_0 : checkRowVec (mkPow33 B40) adjMat_19 ((mats8.drop 19).take 66) ((mulChunk1.getD 10 []).take 66) = true := by decide +kernel
theorem mul_chk_1_19_66 : checkRowVec (mkPow33 B40) adjMat_19 ((mats8.drop 85).take 66) (((mulChunk1.getD 10 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_1_19_132 : checkRowVec (mkPow33 B40) adjMat_19 ((mats8.drop 151).take 66) (((mulChunk1.getD 10 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_1_19_198 : checkRowVec (mkPow33 B40) adjMat_19 ((mats8.drop 217).take 45) (((mulChunk1.getD 10 []).drop 198).take 45) = true := by decide +kernel
theorem mul_chk_1_20_0 : checkRowVec (mkPow33 B40) adjMat_20 ((mats8.drop 20).take 66) ((mulChunk1.getD 11 []).take 66) = true := by decide +kernel
theorem mul_chk_1_20_66 : checkRowVec (mkPow33 B40) adjMat_20 ((mats8.drop 86).take 66) (((mulChunk1.getD 11 []).drop 66).take 66) = true := by decide +kernel

end Entanglement.LowDimK8
