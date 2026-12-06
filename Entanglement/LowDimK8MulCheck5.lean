/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK8Comb
import Entanglement.LowDimK8MulData0
import Entanglement.LowDimK8MulData1
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace Entanglement.LowDimK8

private def adjMat_51 : Mat4 := ⟨1, 6, 1, 0, 7, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩
private def adjMat_52 : Mat4 := ⟨1, 7, 0, 0, 7, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0⟩
private def adjMat_53 : Mat4 := ⟨1, 7, 0, 0, 7, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩
private def adjMat_54 : Mat4 := ⟨1, 7, 0, 0, 7, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0⟩
private def adjMat_55 : Mat4 := ⟨1, 7, 0, 0, 7, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩
private def adjMat_56 : Mat4 := ⟨1, 7, 0, 0, 7, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0⟩
private def adjMat_57 : Mat4 := ⟨1, 7, 0, 0, 7, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩
private def adjMat_58 : Mat4 := ⟨2, 4, 1, 1, 4, 4, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_59 : Mat4 := ⟨2, 5, 0, 1, 4, 3, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_60 : Mat4 := ⟨2, 5, 1, 0, 4, 3, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_61 : Mat4 := ⟨2, 6, 0, 0, 4, 2, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩

theorem mul_chk_5_51_66 : checkRowVec (mkPow33 B40) adjMat_51 ((mats8.drop 117).take 66) (((mulChunk5.getD 7 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_5_51_132 : checkRowVec (mkPow33 B40) adjMat_51 ((mats8.drop 183).take 66) (((mulChunk5.getD 7 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_5_51_198 : checkRowVec (mkPow33 B40) adjMat_51 ((mats8.drop 249).take 13) (((mulChunk5.getD 7 []).drop 198).take 13) = true := by decide +kernel
theorem mul_chk_5_52_0 : checkRowVec (mkPow33 B40) adjMat_52 ((mats8.drop 52).take 66) ((mulChunk5.getD 8 []).take 66) = true := by decide +kernel
theorem mul_chk_5_52_66 : checkRowVec (mkPow33 B40) adjMat_52 ((mats8.drop 118).take 66) (((mulChunk5.getD 8 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_5_52_132 : checkRowVec (mkPow33 B40) adjMat_52 ((mats8.drop 184).take 66) (((mulChunk5.getD 8 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_5_52_198 : checkRowVec (mkPow33 B40) adjMat_52 ((mats8.drop 250).take 12) (((mulChunk5.getD 8 []).drop 198).take 12) = true := by decide +kernel
theorem mul_chk_5_53_0 : checkRowVec (mkPow33 B40) adjMat_53 ((mats8.drop 53).take 66) ((mulChunk5.getD 9 []).take 66) = true := by decide +kernel
theorem mul_chk_5_53_66 : checkRowVec (mkPow33 B40) adjMat_53 ((mats8.drop 119).take 66) (((mulChunk5.getD 9 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_5_53_132 : checkRowVec (mkPow33 B40) adjMat_53 ((mats8.drop 185).take 66) (((mulChunk5.getD 9 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_5_53_198 : checkRowVec (mkPow33 B40) adjMat_53 ((mats8.drop 251).take 11) (((mulChunk5.getD 9 []).drop 198).take 11) = true := by decide +kernel
theorem mul_chk_5_54_0 : checkRowVec (mkPow33 B40) adjMat_54 ((mats8.drop 54).take 66) ((mulChunk5.getD 10 []).take 66) = true := by decide +kernel
theorem mul_chk_5_54_66 : checkRowVec (mkPow33 B40) adjMat_54 ((mats8.drop 120).take 66) (((mulChunk5.getD 10 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_5_54_132 : checkRowVec (mkPow33 B40) adjMat_54 ((mats8.drop 186).take 66) (((mulChunk5.getD 10 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_5_54_198 : checkRowVec (mkPow33 B40) adjMat_54 ((mats8.drop 252).take 10) (((mulChunk5.getD 10 []).drop 198).take 10) = true := by decide +kernel
theorem mul_chk_5_55_0 : checkRowVec (mkPow33 B40) adjMat_55 ((mats8.drop 55).take 66) ((mulChunk5.getD 11 []).take 66) = true := by decide +kernel
theorem mul_chk_5_55_66 : checkRowVec (mkPow33 B40) adjMat_55 ((mats8.drop 121).take 66) (((mulChunk5.getD 11 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_5_55_132 : checkRowVec (mkPow33 B40) adjMat_55 ((mats8.drop 187).take 66) (((mulChunk5.getD 11 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_5_55_198 : checkRowVec (mkPow33 B40) adjMat_55 ((mats8.drop 253).take 9) (((mulChunk5.getD 11 []).drop 198).take 9) = true := by decide +kernel
theorem mul_chk_5_56_0 : checkRowVec (mkPow33 B40) adjMat_56 ((mats8.drop 56).take 66) ((mulChunk5.getD 12 []).take 66) = true := by decide +kernel
theorem mul_chk_5_56_66 : checkRowVec (mkPow33 B40) adjMat_56 ((mats8.drop 122).take 66) (((mulChunk5.getD 12 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_5_56_132 : checkRowVec (mkPow33 B40) adjMat_56 ((mats8.drop 188).take 66) (((mulChunk5.getD 12 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_5_56_198 : checkRowVec (mkPow33 B40) adjMat_56 ((mats8.drop 254).take 8) (((mulChunk5.getD 12 []).drop 198).take 8) = true := by decide +kernel
theorem mul_chk_5_57_0 : checkRowVec (mkPow33 B40) adjMat_57 ((mats8.drop 57).take 66) ((mulChunk5.getD 13 []).take 66) = true := by decide +kernel
theorem mul_chk_5_57_66 : checkRowVec (mkPow33 B40) adjMat_57 ((mats8.drop 123).take 66) (((mulChunk5.getD 13 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_5_57_132 : checkRowVec (mkPow33 B40) adjMat_57 ((mats8.drop 189).take 66) (((mulChunk5.getD 13 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_5_57_198 : checkRowVec (mkPow33 B40) adjMat_57 ((mats8.drop 255).take 7) (((mulChunk5.getD 13 []).drop 198).take 7) = true := by decide +kernel
theorem mul_chk_5_58_0 : checkRowVec (mkPow33 B40) adjMat_58 ((mats8.drop 58).take 66) ((mulChunk5.getD 14 []).take 66) = true := by decide +kernel
theorem mul_chk_5_58_66 : checkRowVec (mkPow33 B40) adjMat_58 ((mats8.drop 124).take 66) (((mulChunk5.getD 14 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_5_58_132 : checkRowVec (mkPow33 B40) adjMat_58 ((mats8.drop 190).take 66) (((mulChunk5.getD 14 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_5_58_198 : checkRowVec (mkPow33 B40) adjMat_58 ((mats8.drop 256).take 6) (((mulChunk5.getD 14 []).drop 198).take 6) = true := by decide +kernel
theorem mul_chk_6_59_0 : checkRowVec (mkPow33 B40) adjMat_59 ((mats8.drop 59).take 66) ((mulChunk6.getD 0 []).take 66) = true := by decide +kernel
theorem mul_chk_6_59_66 : checkRowVec (mkPow33 B40) adjMat_59 ((mats8.drop 125).take 66) (((mulChunk6.getD 0 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_6_59_132 : checkRowVec (mkPow33 B40) adjMat_59 ((mats8.drop 191).take 66) (((mulChunk6.getD 0 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_6_59_198 : checkRowVec (mkPow33 B40) adjMat_59 ((mats8.drop 257).take 5) (((mulChunk6.getD 0 []).drop 198).take 5) = true := by decide +kernel
theorem mul_chk_6_60_0 : checkRowVec (mkPow33 B40) adjMat_60 ((mats8.drop 60).take 66) ((mulChunk6.getD 1 []).take 66) = true := by decide +kernel
theorem mul_chk_6_60_66 : checkRowVec (mkPow33 B40) adjMat_60 ((mats8.drop 126).take 66) (((mulChunk6.getD 1 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_6_60_132 : checkRowVec (mkPow33 B40) adjMat_60 ((mats8.drop 192).take 66) (((mulChunk6.getD 1 []).drop 132).take 66) = true := by decide +kernel
theorem mul_chk_6_60_198 : checkRowVec (mkPow33 B40) adjMat_60 ((mats8.drop 258).take 4) (((mulChunk6.getD 1 []).drop 198).take 4) = true := by decide +kernel
theorem mul_chk_6_61_0 : checkRowVec (mkPow33 B40) adjMat_61 ((mats8.drop 61).take 66) ((mulChunk6.getD 2 []).take 66) = true := by decide +kernel
theorem mul_chk_6_61_66 : checkRowVec (mkPow33 B40) adjMat_61 ((mats8.drop 127).take 66) (((mulChunk6.getD 2 []).drop 66).take 66) = true := by decide +kernel

end Entanglement.LowDimK8
