/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK8Comb
import Entanglement.LowDimK8MulData1
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace Entanglement.LowDimK8

private def adjMat_61 : Mat4 := ⟨2, 6, 0, 0, 4, 2, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_62 : Mat4 := ⟨2, 4, 1, 1, 5, 3, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_63 : Mat4 := ⟨2, 5, 0, 1, 5, 2, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_64 : Mat4 := ⟨2, 5, 1, 0, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_65 : Mat4 := ⟨2, 5, 0, 1, 5, 3, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0⟩
private def adjMat_66 : Mat4 := ⟨2, 5, 1, 0, 5, 3, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩
private def adjMat_67 : Mat4 := ⟨2, 6, 0, 0, 5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_68 : Mat4 := ⟨2, 6, 0, 0, 5, 2, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0⟩
private def adjMat_69 : Mat4 := ⟨2, 6, 0, 0, 5, 2, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩
private def adjMat_70 : Mat4 := ⟨2, 4, 1, 1, 5, 3, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_71 : Mat4 := ⟨2, 5, 0, 1, 5, 2, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_72 : Mat4 := ⟨2, 5, 1, 0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_73 : Mat4 := ⟨2, 5, 0, 1, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0⟩
private def adjMat_74 : Mat4 := ⟨2, 5, 1, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩

theorem mul_chk_6_61_132 : checkRowVec (mkPow33 B40) adjMat_61 ((mats8.drop 193).take 66) (((mulChunk6.getD 2 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_6_61_198 : checkRowVec (mkPow33 B40) adjMat_61 ((mats8.drop 259).take 3) (((mulChunk6.getD 2 []).drop 198).take 3) = true := by decide +kernel
theorem mul_chk_7_62_0 : checkRowVec (mkPow33 B40) adjMat_62 ((mats8.drop 62).take 66) ((mulChunk7.getD 0 []).take 66) = true := by decide +kernel
theorem mul_chk_7_62_66 : checkRowVec (mkPow33 B40) adjMat_62 ((mats8.drop 128).take 66) (((mulChunk7.getD 0 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_7_62_132 : checkRowVec (mkPow33 B40) adjMat_62 ((mats8.drop 194).take 66) (((mulChunk7.getD 0 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_7_62_198 : checkRowVec (mkPow33 B40) adjMat_62 ((mats8.drop 260).take 2) (((mulChunk7.getD 0 []).drop 198).take 2) = true := by decide +kernel
theorem mul_chk_7_63_0 : checkRowVec (mkPow33 B40) adjMat_63 ((mats8.drop 63).take 66) ((mulChunk7.getD 1 []).take 66) = true := by decide +kernel
theorem mul_chk_7_63_66 : checkRowVec (mkPow33 B40) adjMat_63 ((mats8.drop 129).take 66) (((mulChunk7.getD 1 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_7_63_132 : checkRowVec (mkPow33 B40) adjMat_63 ((mats8.drop 195).take 66) (((mulChunk7.getD 1 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_7_63_198 : checkRowVec (mkPow33 B40) adjMat_63 ((mats8.drop 261).take 1) (((mulChunk7.getD 1 []).drop 198).take 1) = true := by decide +kernel
theorem mul_chk_7_64_0 : checkRowVec (mkPow33 B40) adjMat_64 ((mats8.drop 64).take 66) ((mulChunk7.getD 2 []).take 66) = true := by decide +kernel
theorem mul_chk_7_64_66 : checkRowVec (mkPow33 B40) adjMat_64 ((mats8.drop 130).take 66) (((mulChunk7.getD 2 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_7_64_132 : checkRowVec (mkPow33 B40) adjMat_64 ((mats8.drop 196).take 66) (((mulChunk7.getD 2 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_7_65_0 : checkRowVec (mkPow33 B40) adjMat_65 ((mats8.drop 65).take 66) ((mulChunk7.getD 3 []).take 66) = true := by decide +kernel
theorem mul_chk_7_65_66 : checkRowVec (mkPow33 B40) adjMat_65 ((mats8.drop 131).take 66) (((mulChunk7.getD 3 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_7_65_132 : checkRowVec (mkPow33 B40) adjMat_65 ((mats8.drop 197).take 65) (((mulChunk7.getD 3 []).drop 132).take 65) = true := by decide +kernel
theorem mul_chk_7_66_0 : checkRowVec (mkPow33 B40) adjMat_66 ((mats8.drop 66).take 66) ((mulChunk7.getD 4 []).take 66) = true := by decide +kernel
theorem mul_chk_7_66_66 : checkRowVec (mkPow33 B40) adjMat_66 ((mats8.drop 132).take 66) (((mulChunk7.getD 4 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_7_66_132 : checkRowVec (mkPow33 B40) adjMat_66 ((mats8.drop 198).take 64) (((mulChunk7.getD 4 []).drop 132).take 64) = true := by decide +kernel
theorem mul_chk_7_67_0 : checkRowVec (mkPow33 B40) adjMat_67 ((mats8.drop 67).take 66) ((mulChunk7.getD 5 []).take 66) = true := by decide +kernel
theorem mul_chk_7_67_66 : checkRowVec (mkPow33 B40) adjMat_67 ((mats8.drop 133).take 66) (((mulChunk7.getD 5 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_7_67_132 : checkRowVec (mkPow33 B40) adjMat_67 ((mats8.drop 199).take 63) (((mulChunk7.getD 5 []).drop 132).take 63) = true := by decide +kernel
theorem mul_chk_8_68_0 : checkRowVec (mkPow33 B40) adjMat_68 ((mats8.drop 68).take 66) ((mulChunk8.getD 0 []).take 66) = true := by decide +kernel
theorem mul_chk_8_68_66 : checkRowVec (mkPow33 B40) adjMat_68 ((mats8.drop 134).take 66) (((mulChunk8.getD 0 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_8_68_132 : checkRowVec (mkPow33 B40) adjMat_68 ((mats8.drop 200).take 62) (((mulChunk8.getD 0 []).drop 132).take 62) = true := by decide +kernel
theorem mul_chk_8_69_0 : checkRowVec (mkPow33 B40) adjMat_69 ((mats8.drop 69).take 66) ((mulChunk8.getD 1 []).take 66) = true := by decide +kernel
theorem mul_chk_8_69_66 : checkRowVec (mkPow33 B40) adjMat_69 ((mats8.drop 135).take 66) (((mulChunk8.getD 1 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_8_69_132 : checkRowVec (mkPow33 B40) adjMat_69 ((mats8.drop 201).take 61) (((mulChunk8.getD 1 []).drop 132).take 61) = true := by decide +kernel
theorem mul_chk_8_70_0 : checkRowVec (mkPow33 B40) adjMat_70 ((mats8.drop 70).take 66) ((mulChunk8.getD 2 []).take 66) = true := by decide +kernel
theorem mul_chk_8_70_66 : checkRowVec (mkPow33 B40) adjMat_70 ((mats8.drop 136).take 66) (((mulChunk8.getD 2 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_8_70_132 : checkRowVec (mkPow33 B40) adjMat_70 ((mats8.drop 202).take 60) (((mulChunk8.getD 2 []).drop 132).take 60) = true := by decide +kernel
theorem mul_chk_8_71_0 : checkRowVec (mkPow33 B40) adjMat_71 ((mats8.drop 71).take 66) ((mulChunk8.getD 3 []).take 66) = true := by decide +kernel
theorem mul_chk_8_71_66 : checkRowVec (mkPow33 B40) adjMat_71 ((mats8.drop 137).take 66) (((mulChunk8.getD 3 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_8_71_132 : checkRowVec (mkPow33 B40) adjMat_71 ((mats8.drop 203).take 59) (((mulChunk8.getD 3 []).drop 132).take 59) = true := by decide +kernel
theorem mul_chk_8_72_0 : checkRowVec (mkPow33 B40) adjMat_72 ((mats8.drop 72).take 66) ((mulChunk8.getD 4 []).take 66) = true := by decide +kernel
theorem mul_chk_8_72_66 : checkRowVec (mkPow33 B40) adjMat_72 ((mats8.drop 138).take 66) (((mulChunk8.getD 4 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_8_72_132 : checkRowVec (mkPow33 B40) adjMat_72 ((mats8.drop 204).take 58) (((mulChunk8.getD 4 []).drop 132).take 58) = true := by decide +kernel
theorem mul_chk_8_73_0 : checkRowVec (mkPow33 B40) adjMat_73 ((mats8.drop 73).take 66) ((mulChunk8.getD 5 []).take 66) = true := by decide +kernel
theorem mul_chk_8_73_66 : checkRowVec (mkPow33 B40) adjMat_73 ((mats8.drop 139).take 66) (((mulChunk8.getD 5 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_8_73_132 : checkRowVec (mkPow33 B40) adjMat_73 ((mats8.drop 205).take 57) (((mulChunk8.getD 5 []).drop 132).take 57) = true := by decide +kernel
theorem mul_chk_9_74_0 : checkRowVec (mkPow33 B40) adjMat_74 ((mats8.drop 74).take 66) ((mulChunk9.getD 0 []).take 66) = true := by decide +kernel

end Entanglement.LowDimK8
