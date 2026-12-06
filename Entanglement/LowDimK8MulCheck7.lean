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

private def adjMat_74 : Mat4 := ⟨2, 5, 1, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩
private def adjMat_75 : Mat4 := ⟨2, 6, 0, 0, 5, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_76 : Mat4 := ⟨2, 6, 0, 0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0⟩
private def adjMat_77 : Mat4 := ⟨2, 6, 0, 0, 5, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩
private def adjMat_78 : Mat4 := ⟨2, 4, 1, 1, 6, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_79 : Mat4 := ⟨2, 5, 0, 1, 6, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_80 : Mat4 := ⟨2, 5, 1, 0, 6, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_81 : Mat4 := ⟨2, 5, 0, 1, 6, 2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0⟩
private def adjMat_82 : Mat4 := ⟨2, 5, 1, 0, 6, 2, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩
private def adjMat_83 : Mat4 := ⟨2, 5, 0, 1, 6, 2, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0⟩
private def adjMat_84 : Mat4 := ⟨2, 5, 1, 0, 6, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩
private def adjMat_85 : Mat4 := ⟨2, 6, 0, 0, 6, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_86 : Mat4 := ⟨2, 6, 0, 0, 6, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0⟩
private def adjMat_87 : Mat4 := ⟨2, 6, 0, 0, 6, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩

theorem mul_chk_9_74_66 : checkRowVec (mkPow33 B40) adjMat_74 ((mats8.drop 140).take 66) (((mulChunk9.getD 0 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_9_74_132 : checkRowVec (mkPow33 B40) adjMat_74 ((mats8.drop 206).take 56) (((mulChunk9.getD 0 []).drop 132).take 56) = true := by decide +kernel
theorem mul_chk_9_75_0 : checkRowVec (mkPow33 B40) adjMat_75 ((mats8.drop 75).take 66) ((mulChunk9.getD 1 []).take 66) = true := by decide +kernel
theorem mul_chk_9_75_66 : checkRowVec (mkPow33 B40) adjMat_75 ((mats8.drop 141).take 66) (((mulChunk9.getD 1 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_9_75_132 : checkRowVec (mkPow33 B40) adjMat_75 ((mats8.drop 207).take 55) (((mulChunk9.getD 1 []).drop 132).take 55) = true := by decide +kernel
theorem mul_chk_9_76_0 : checkRowVec (mkPow33 B40) adjMat_76 ((mats8.drop 76).take 66) ((mulChunk9.getD 2 []).take 66) = true := by decide +kernel
theorem mul_chk_9_76_66 : checkRowVec (mkPow33 B40) adjMat_76 ((mats8.drop 142).take 66) (((mulChunk9.getD 2 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_9_76_132 : checkRowVec (mkPow33 B40) adjMat_76 ((mats8.drop 208).take 54) (((mulChunk9.getD 2 []).drop 132).take 54) = true := by decide +kernel
theorem mul_chk_9_77_0 : checkRowVec (mkPow33 B40) adjMat_77 ((mats8.drop 77).take 66) ((mulChunk9.getD 3 []).take 66) = true := by decide +kernel
theorem mul_chk_9_77_66 : checkRowVec (mkPow33 B40) adjMat_77 ((mats8.drop 143).take 66) (((mulChunk9.getD 3 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_9_77_132 : checkRowVec (mkPow33 B40) adjMat_77 ((mats8.drop 209).take 53) (((mulChunk9.getD 3 []).drop 132).take 53) = true := by decide +kernel
theorem mul_chk_9_78_0 : checkRowVec (mkPow33 B40) adjMat_78 ((mats8.drop 78).take 66) ((mulChunk9.getD 4 []).take 66) = true := by decide +kernel
theorem mul_chk_9_78_66 : checkRowVec (mkPow33 B40) adjMat_78 ((mats8.drop 144).take 66) (((mulChunk9.getD 4 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_9_78_132 : checkRowVec (mkPow33 B40) adjMat_78 ((mats8.drop 210).take 52) (((mulChunk9.getD 4 []).drop 132).take 52) = true := by decide +kernel
theorem mul_chk_9_79_0 : checkRowVec (mkPow33 B40) adjMat_79 ((mats8.drop 79).take 66) ((mulChunk9.getD 5 []).take 66) = true := by decide +kernel
theorem mul_chk_9_79_66 : checkRowVec (mkPow33 B40) adjMat_79 ((mats8.drop 145).take 66) (((mulChunk9.getD 5 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_9_79_132 : checkRowVec (mkPow33 B40) adjMat_79 ((mats8.drop 211).take 51) (((mulChunk9.getD 5 []).drop 132).take 51) = true := by decide +kernel
theorem mul_chk_9_80_0 : checkRowVec (mkPow33 B40) adjMat_80 ((mats8.drop 80).take 66) ((mulChunk9.getD 6 []).take 66) = true := by decide +kernel
theorem mul_chk_9_80_66 : checkRowVec (mkPow33 B40) adjMat_80 ((mats8.drop 146).take 66) (((mulChunk9.getD 6 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_9_80_132 : checkRowVec (mkPow33 B40) adjMat_80 ((mats8.drop 212).take 50) (((mulChunk9.getD 6 []).drop 132).take 50) = true := by decide +kernel
theorem mul_chk_9_81_0 : checkRowVec (mkPow33 B40) adjMat_81 ((mats8.drop 81).take 66) ((mulChunk9.getD 7 []).take 66) = true := by decide +kernel
theorem mul_chk_9_81_66 : checkRowVec (mkPow33 B40) adjMat_81 ((mats8.drop 147).take 66) (((mulChunk9.getD 7 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_9_81_132 : checkRowVec (mkPow33 B40) adjMat_81 ((mats8.drop 213).take 49) (((mulChunk9.getD 7 []).drop 132).take 49) = true := by decide +kernel
theorem mul_chk_10_82_0 : checkRowVec (mkPow33 B40) adjMat_82 ((mats8.drop 82).take 66) ((mulChunk10.getD 0 []).take 66) = true := by decide +kernel
theorem mul_chk_10_82_66 : checkRowVec (mkPow33 B40) adjMat_82 ((mats8.drop 148).take 66) (((mulChunk10.getD 0 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_10_82_132 : checkRowVec (mkPow33 B40) adjMat_82 ((mats8.drop 214).take 48) (((mulChunk10.getD 0 []).drop 132).take 48) = true := by decide +kernel
theorem mul_chk_10_83_0 : checkRowVec (mkPow33 B40) adjMat_83 ((mats8.drop 83).take 66) ((mulChunk10.getD 1 []).take 66) = true := by decide +kernel
theorem mul_chk_10_83_66 : checkRowVec (mkPow33 B40) adjMat_83 ((mats8.drop 149).take 66) (((mulChunk10.getD 1 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_10_83_132 : checkRowVec (mkPow33 B40) adjMat_83 ((mats8.drop 215).take 47) (((mulChunk10.getD 1 []).drop 132).take 47) = true := by decide +kernel
theorem mul_chk_10_84_0 : checkRowVec (mkPow33 B40) adjMat_84 ((mats8.drop 84).take 66) ((mulChunk10.getD 2 []).take 66) = true := by decide +kernel
theorem mul_chk_10_84_66 : checkRowVec (mkPow33 B40) adjMat_84 ((mats8.drop 150).take 66) (((mulChunk10.getD 2 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_10_84_132 : checkRowVec (mkPow33 B40) adjMat_84 ((mats8.drop 216).take 46) (((mulChunk10.getD 2 []).drop 132).take 46) = true := by decide +kernel
theorem mul_chk_10_85_0 : checkRowVec (mkPow33 B40) adjMat_85 ((mats8.drop 85).take 66) ((mulChunk10.getD 3 []).take 66) = true := by decide +kernel
theorem mul_chk_10_85_66 : checkRowVec (mkPow33 B40) adjMat_85 ((mats8.drop 151).take 66) (((mulChunk10.getD 3 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_10_85_132 : checkRowVec (mkPow33 B40) adjMat_85 ((mats8.drop 217).take 45) (((mulChunk10.getD 3 []).drop 132).take 45) = true := by decide +kernel
theorem mul_chk_10_86_0 : checkRowVec (mkPow33 B40) adjMat_86 ((mats8.drop 86).take 66) ((mulChunk10.getD 4 []).take 66) = true := by decide +kernel
theorem mul_chk_10_86_66 : checkRowVec (mkPow33 B40) adjMat_86 ((mats8.drop 152).take 66) (((mulChunk10.getD 4 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_10_86_132 : checkRowVec (mkPow33 B40) adjMat_86 ((mats8.drop 218).take 44) (((mulChunk10.getD 4 []).drop 132).take 44) = true := by decide +kernel
theorem mul_chk_10_87_0 : checkRowVec (mkPow33 B40) adjMat_87 ((mats8.drop 87).take 66) ((mulChunk10.getD 5 []).take 66) = true := by decide +kernel
theorem mul_chk_10_87_66 : checkRowVec (mkPow33 B40) adjMat_87 ((mats8.drop 153).take 66) (((mulChunk10.getD 5 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_10_87_132 : checkRowVec (mkPow33 B40) adjMat_87 ((mats8.drop 219).take 43) (((mulChunk10.getD 5 []).drop 132).take 43) = true := by decide +kernel

end Entanglement.LowDimK8
