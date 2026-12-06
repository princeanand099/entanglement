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

private def adjMat_41 : Mat4 := ⟨1, 6, 1, 0, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩
private def adjMat_42 : Mat4 := ⟨1, 7, 0, 0, 6, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_43 : Mat4 := ⟨1, 7, 0, 0, 6, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0⟩
private def adjMat_44 : Mat4 := ⟨1, 7, 0, 0, 6, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩
private def adjMat_45 : Mat4 := ⟨1, 5, 1, 1, 7, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_46 : Mat4 := ⟨1, 6, 0, 1, 7, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_47 : Mat4 := ⟨1, 6, 1, 0, 7, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_48 : Mat4 := ⟨1, 6, 0, 1, 7, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0⟩
private def adjMat_49 : Mat4 := ⟨1, 6, 1, 0, 7, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩
private def adjMat_50 : Mat4 := ⟨1, 6, 0, 1, 7, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0⟩
private def adjMat_51 : Mat4 := ⟨1, 6, 1, 0, 7, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩

theorem mul_chk_4_41_0 : checkRowVec (mkPow33 B40) adjMat_41 ((mats8.drop 41).take 66) ((mulChunk4.getD 5 []).take 66) = true := by decide +kernel
theorem mul_chk_4_41_66 : checkRowVec (mkPow33 B40) adjMat_41 ((mats8.drop 107).take 66) (((mulChunk4.getD 5 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_4_41_132 : checkRowVec (mkPow33 B40) adjMat_41 ((mats8.drop 173).take 66) (((mulChunk4.getD 5 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_4_41_198 : checkRowVec (mkPow33 B40) adjMat_41 ((mats8.drop 239).take 23) (((mulChunk4.getD 5 []).drop 198).take 23) = true := by decide +kernel
theorem mul_chk_4_42_0 : checkRowVec (mkPow33 B40) adjMat_42 ((mats8.drop 42).take 66) ((mulChunk4.getD 6 []).take 66) = true := by decide +kernel
theorem mul_chk_4_42_66 : checkRowVec (mkPow33 B40) adjMat_42 ((mats8.drop 108).take 66) (((mulChunk4.getD 6 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_4_42_132 : checkRowVec (mkPow33 B40) adjMat_42 ((mats8.drop 174).take 66) (((mulChunk4.getD 6 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_4_42_198 : checkRowVec (mkPow33 B40) adjMat_42 ((mats8.drop 240).take 22) (((mulChunk4.getD 6 []).drop 198).take 22) = true := by decide +kernel
theorem mul_chk_4_43_0 : checkRowVec (mkPow33 B40) adjMat_43 ((mats8.drop 43).take 66) ((mulChunk4.getD 7 []).take 66) = true := by decide +kernel
theorem mul_chk_4_43_66 : checkRowVec (mkPow33 B40) adjMat_43 ((mats8.drop 109).take 66) (((mulChunk4.getD 7 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_4_43_132 : checkRowVec (mkPow33 B40) adjMat_43 ((mats8.drop 175).take 66) (((mulChunk4.getD 7 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_4_43_198 : checkRowVec (mkPow33 B40) adjMat_43 ((mats8.drop 241).take 21) (((mulChunk4.getD 7 []).drop 198).take 21) = true := by decide +kernel
theorem mul_chk_5_44_0 : checkRowVec (mkPow33 B40) adjMat_44 ((mats8.drop 44).take 66) ((mulChunk5.getD 0 []).take 66) = true := by decide +kernel
theorem mul_chk_5_44_66 : checkRowVec (mkPow33 B40) adjMat_44 ((mats8.drop 110).take 66) (((mulChunk5.getD 0 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_5_44_132 : checkRowVec (mkPow33 B40) adjMat_44 ((mats8.drop 176).take 66) (((mulChunk5.getD 0 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_5_44_198 : checkRowVec (mkPow33 B40) adjMat_44 ((mats8.drop 242).take 20) (((mulChunk5.getD 0 []).drop 198).take 20) = true := by decide +kernel
theorem mul_chk_5_45_0 : checkRowVec (mkPow33 B40) adjMat_45 ((mats8.drop 45).take 66) ((mulChunk5.getD 1 []).take 66) = true := by decide +kernel
theorem mul_chk_5_45_66 : checkRowVec (mkPow33 B40) adjMat_45 ((mats8.drop 111).take 66) (((mulChunk5.getD 1 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_5_45_132 : checkRowVec (mkPow33 B40) adjMat_45 ((mats8.drop 177).take 66) (((mulChunk5.getD 1 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_5_45_198 : checkRowVec (mkPow33 B40) adjMat_45 ((mats8.drop 243).take 19) (((mulChunk5.getD 1 []).drop 198).take 19) = true := by decide +kernel
theorem mul_chk_5_46_0 : checkRowVec (mkPow33 B40) adjMat_46 ((mats8.drop 46).take 66) ((mulChunk5.getD 2 []).take 66) = true := by decide +kernel
theorem mul_chk_5_46_66 : checkRowVec (mkPow33 B40) adjMat_46 ((mats8.drop 112).take 66) (((mulChunk5.getD 2 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_5_46_132 : checkRowVec (mkPow33 B40) adjMat_46 ((mats8.drop 178).take 66) (((mulChunk5.getD 2 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_5_46_198 : checkRowVec (mkPow33 B40) adjMat_46 ((mats8.drop 244).take 18) (((mulChunk5.getD 2 []).drop 198).take 18) = true := by decide +kernel
theorem mul_chk_5_47_0 : checkRowVec (mkPow33 B40) adjMat_47 ((mats8.drop 47).take 66) ((mulChunk5.getD 3 []).take 66) = true := by decide +kernel
theorem mul_chk_5_47_66 : checkRowVec (mkPow33 B40) adjMat_47 ((mats8.drop 113).take 66) (((mulChunk5.getD 3 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_5_47_132 : checkRowVec (mkPow33 B40) adjMat_47 ((mats8.drop 179).take 66) (((mulChunk5.getD 3 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_5_47_198 : checkRowVec (mkPow33 B40) adjMat_47 ((mats8.drop 245).take 17) (((mulChunk5.getD 3 []).drop 198).take 17) = true := by decide +kernel
theorem mul_chk_5_48_0 : checkRowVec (mkPow33 B40) adjMat_48 ((mats8.drop 48).take 66) ((mulChunk5.getD 4 []).take 66) = true := by decide +kernel
theorem mul_chk_5_48_66 : checkRowVec (mkPow33 B40) adjMat_48 ((mats8.drop 114).take 66) (((mulChunk5.getD 4 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_5_48_132 : checkRowVec (mkPow33 B40) adjMat_48 ((mats8.drop 180).take 66) (((mulChunk5.getD 4 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_5_48_198 : checkRowVec (mkPow33 B40) adjMat_48 ((mats8.drop 246).take 16) (((mulChunk5.getD 4 []).drop 198).take 16) = true := by decide +kernel
theorem mul_chk_5_49_0 : checkRowVec (mkPow33 B40) adjMat_49 ((mats8.drop 49).take 66) ((mulChunk5.getD 5 []).take 66) = true := by decide +kernel
theorem mul_chk_5_49_66 : checkRowVec (mkPow33 B40) adjMat_49 ((mats8.drop 115).take 66) (((mulChunk5.getD 5 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_5_49_132 : checkRowVec (mkPow33 B40) adjMat_49 ((mats8.drop 181).take 66) (((mulChunk5.getD 5 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_5_49_198 : checkRowVec (mkPow33 B40) adjMat_49 ((mats8.drop 247).take 15) (((mulChunk5.getD 5 []).drop 198).take 15) = true := by decide +kernel
theorem mul_chk_5_50_0 : checkRowVec (mkPow33 B40) adjMat_50 ((mats8.drop 50).take 66) ((mulChunk5.getD 6 []).take 66) = true := by decide +kernel
theorem mul_chk_5_50_66 : checkRowVec (mkPow33 B40) adjMat_50 ((mats8.drop 116).take 66) (((mulChunk5.getD 6 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_5_50_132 : checkRowVec (mkPow33 B40) adjMat_50 ((mats8.drop 182).take 66) (((mulChunk5.getD 6 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_5_50_198 : checkRowVec (mkPow33 B40) adjMat_50 ((mats8.drop 248).take 14) (((mulChunk5.getD 6 []).drop 198).take 14) = true := by decide +kernel
theorem mul_chk_5_51_0 : checkRowVec (mkPow33 B40) adjMat_51 ((mats8.drop 51).take 66) ((mulChunk5.getD 7 []).take 66) = true := by decide +kernel

end Entanglement.LowDimK8
