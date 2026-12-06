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

private def adjMat_30 : Mat4 := ⟨1, 6, 0, 1, 6, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_31 : Mat4 := ⟨1, 6, 1, 0, 6, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_32 : Mat4 := ⟨1, 6, 0, 1, 6, 2, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0⟩
private def adjMat_33 : Mat4 := ⟨1, 6, 1, 0, 6, 2, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩
private def adjMat_34 : Mat4 := ⟨1, 7, 0, 0, 6, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_35 : Mat4 := ⟨1, 7, 0, 0, 6, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0⟩
private def adjMat_36 : Mat4 := ⟨1, 7, 0, 0, 6, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩
private def adjMat_37 : Mat4 := ⟨1, 5, 1, 1, 6, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_38 : Mat4 := ⟨1, 6, 0, 1, 6, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_39 : Mat4 := ⟨1, 6, 1, 0, 6, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_40 : Mat4 := ⟨1, 6, 0, 1, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0⟩

theorem mul_chk_3_30_198 : checkRowVec (mkPow33 B40) adjMat_30 ((mats8.drop 228).take 34) (((mulChunk3.getD 1 []).drop 198).take 34) = true := by decide +kernel
theorem mul_chk_3_31_0 : checkRowVec (mkPow33 B40) adjMat_31 ((mats8.drop 31).take 66) ((mulChunk3.getD 2 []).take 66) = true := by decide +kernel
theorem mul_chk_3_31_66 : checkRowVec (mkPow33 B40) adjMat_31 ((mats8.drop 97).take 66) (((mulChunk3.getD 2 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_3_31_132 : checkRowVec (mkPow33 B40) adjMat_31 ((mats8.drop 163).take 66) (((mulChunk3.getD 2 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_3_31_198 : checkRowVec (mkPow33 B40) adjMat_31 ((mats8.drop 229).take 33) (((mulChunk3.getD 2 []).drop 198).take 33) = true := by decide +kernel
theorem mul_chk_3_32_0 : checkRowVec (mkPow33 B40) adjMat_32 ((mats8.drop 32).take 66) ((mulChunk3.getD 3 []).take 66) = true := by decide +kernel
theorem mul_chk_3_32_66 : checkRowVec (mkPow33 B40) adjMat_32 ((mats8.drop 98).take 66) (((mulChunk3.getD 3 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_3_32_132 : checkRowVec (mkPow33 B40) adjMat_32 ((mats8.drop 164).take 66) (((mulChunk3.getD 3 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_3_32_198 : checkRowVec (mkPow33 B40) adjMat_32 ((mats8.drop 230).take 32) (((mulChunk3.getD 3 []).drop 198).take 32) = true := by decide +kernel
theorem mul_chk_3_33_0 : checkRowVec (mkPow33 B40) adjMat_33 ((mats8.drop 33).take 66) ((mulChunk3.getD 4 []).take 66) = true := by decide +kernel
theorem mul_chk_3_33_66 : checkRowVec (mkPow33 B40) adjMat_33 ((mats8.drop 99).take 66) (((mulChunk3.getD 4 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_3_33_132 : checkRowVec (mkPow33 B40) adjMat_33 ((mats8.drop 165).take 66) (((mulChunk3.getD 4 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_3_33_198 : checkRowVec (mkPow33 B40) adjMat_33 ((mats8.drop 231).take 31) (((mulChunk3.getD 4 []).drop 198).take 31) = true := by decide +kernel
theorem mul_chk_3_34_0 : checkRowVec (mkPow33 B40) adjMat_34 ((mats8.drop 34).take 66) ((mulChunk3.getD 5 []).take 66) = true := by decide +kernel
theorem mul_chk_3_34_66 : checkRowVec (mkPow33 B40) adjMat_34 ((mats8.drop 100).take 66) (((mulChunk3.getD 5 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_3_34_132 : checkRowVec (mkPow33 B40) adjMat_34 ((mats8.drop 166).take 66) (((mulChunk3.getD 5 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_3_34_198 : checkRowVec (mkPow33 B40) adjMat_34 ((mats8.drop 232).take 30) (((mulChunk3.getD 5 []).drop 198).take 30) = true := by decide +kernel
theorem mul_chk_3_35_0 : checkRowVec (mkPow33 B40) adjMat_35 ((mats8.drop 35).take 66) ((mulChunk3.getD 6 []).take 66) = true := by decide +kernel
theorem mul_chk_3_35_66 : checkRowVec (mkPow33 B40) adjMat_35 ((mats8.drop 101).take 66) (((mulChunk3.getD 6 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_3_35_132 : checkRowVec (mkPow33 B40) adjMat_35 ((mats8.drop 167).take 66) (((mulChunk3.getD 6 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_3_35_198 : checkRowVec (mkPow33 B40) adjMat_35 ((mats8.drop 233).take 29) (((mulChunk3.getD 6 []).drop 198).take 29) = true := by decide +kernel
theorem mul_chk_4_36_0 : checkRowVec (mkPow33 B40) adjMat_36 ((mats8.drop 36).take 66) ((mulChunk4.getD 0 []).take 66) = true := by decide +kernel
theorem mul_chk_4_36_66 : checkRowVec (mkPow33 B40) adjMat_36 ((mats8.drop 102).take 66) (((mulChunk4.getD 0 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_4_36_132 : checkRowVec (mkPow33 B40) adjMat_36 ((mats8.drop 168).take 66) (((mulChunk4.getD 0 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_4_36_198 : checkRowVec (mkPow33 B40) adjMat_36 ((mats8.drop 234).take 28) (((mulChunk4.getD 0 []).drop 198).take 28) = true := by decide +kernel
theorem mul_chk_4_37_0 : checkRowVec (mkPow33 B40) adjMat_37 ((mats8.drop 37).take 66) ((mulChunk4.getD 1 []).take 66) = true := by decide +kernel
theorem mul_chk_4_37_66 : checkRowVec (mkPow33 B40) adjMat_37 ((mats8.drop 103).take 66) (((mulChunk4.getD 1 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_4_37_132 : checkRowVec (mkPow33 B40) adjMat_37 ((mats8.drop 169).take 66) (((mulChunk4.getD 1 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_4_37_198 : checkRowVec (mkPow33 B40) adjMat_37 ((mats8.drop 235).take 27) (((mulChunk4.getD 1 []).drop 198).take 27) = true := by decide +kernel
theorem mul_chk_4_38_0 : checkRowVec (mkPow33 B40) adjMat_38 ((mats8.drop 38).take 66) ((mulChunk4.getD 2 []).take 66) = true := by decide +kernel
theorem mul_chk_4_38_66 : checkRowVec (mkPow33 B40) adjMat_38 ((mats8.drop 104).take 66) (((mulChunk4.getD 2 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_4_38_132 : checkRowVec (mkPow33 B40) adjMat_38 ((mats8.drop 170).take 66) (((mulChunk4.getD 2 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_4_38_198 : checkRowVec (mkPow33 B40) adjMat_38 ((mats8.drop 236).take 26) (((mulChunk4.getD 2 []).drop 198).take 26) = true := by decide +kernel
theorem mul_chk_4_39_0 : checkRowVec (mkPow33 B40) adjMat_39 ((mats8.drop 39).take 66) ((mulChunk4.getD 3 []).take 66) = true := by decide +kernel
theorem mul_chk_4_39_66 : checkRowVec (mkPow33 B40) adjMat_39 ((mats8.drop 105).take 66) (((mulChunk4.getD 3 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_4_39_132 : checkRowVec (mkPow33 B40) adjMat_39 ((mats8.drop 171).take 66) (((mulChunk4.getD 3 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_4_39_198 : checkRowVec (mkPow33 B40) adjMat_39 ((mats8.drop 237).take 25) (((mulChunk4.getD 3 []).drop 198).take 25) = true := by decide +kernel
theorem mul_chk_4_40_0 : checkRowVec (mkPow33 B40) adjMat_40 ((mats8.drop 40).take 66) ((mulChunk4.getD 4 []).take 66) = true := by decide +kernel
theorem mul_chk_4_40_66 : checkRowVec (mkPow33 B40) adjMat_40 ((mats8.drop 106).take 66) (((mulChunk4.getD 4 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_4_40_132 : checkRowVec (mkPow33 B40) adjMat_40 ((mats8.drop 172).take 66) (((mulChunk4.getD 4 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_4_40_198 : checkRowVec (mkPow33 B40) adjMat_40 ((mats8.drop 238).take 24) (((mulChunk4.getD 4 []).drop 198).take 24) = true := by decide +kernel

end Entanglement.LowDimK8
