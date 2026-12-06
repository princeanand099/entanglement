/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK8Comb
import Entanglement.LowDimK8MulData2
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace Entanglement.LowDimK8

private def adjMat_101 : Mat4 := ⟨3, 5, 0, 0, 4, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_102 : Mat4 := ⟨3, 5, 0, 0, 4, 3, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0⟩
private def adjMat_103 : Mat4 := ⟨3, 5, 0, 0, 4, 3, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩
private def adjMat_104 : Mat4 := ⟨3, 3, 1, 1, 4, 4, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_105 : Mat4 := ⟨3, 4, 0, 1, 4, 3, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_106 : Mat4 := ⟨3, 4, 1, 0, 4, 3, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_107 : Mat4 := ⟨3, 4, 0, 1, 4, 4, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0⟩
private def adjMat_108 : Mat4 := ⟨3, 4, 1, 0, 4, 4, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩
private def adjMat_109 : Mat4 := ⟨3, 5, 0, 0, 4, 2, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_110 : Mat4 := ⟨3, 5, 0, 0, 4, 3, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0⟩
private def adjMat_111 : Mat4 := ⟨3, 5, 0, 0, 4, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩
private def adjMat_112 : Mat4 := ⟨3, 3, 1, 1, 5, 3, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_113 : Mat4 := ⟨3, 4, 0, 1, 5, 2, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_114 : Mat4 := ⟨3, 4, 1, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_115 : Mat4 := ⟨3, 4, 0, 1, 5, 3, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0⟩

theorem mul_chk_12_101_132 : checkRowVec (mkPow33 B40) adjMat_101 ((mats8.drop 233).take 29) (((mulChunk12.getD 5 []).drop 132).take 29) = true := by decide +kernel
theorem mul_chk_13_102_0 : checkRowVec (mkPow33 B40) adjMat_102 ((mats8.drop 102).take 66) ((mulChunk13.getD 0 []).take 66) = true := by decide +kernel
theorem mul_chk_13_102_66 : checkRowVec (mkPow33 B40) adjMat_102 ((mats8.drop 168).take 66) (((mulChunk13.getD 0 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_13_102_132 : checkRowVec (mkPow33 B40) adjMat_102 ((mats8.drop 234).take 28) (((mulChunk13.getD 0 []).drop 132).take 28) = true := by decide +kernel
theorem mul_chk_13_103_0 : checkRowVec (mkPow33 B40) adjMat_103 ((mats8.drop 103).take 66) ((mulChunk13.getD 1 []).take 66) = true := by decide +kernel
theorem mul_chk_13_103_66 : checkRowVec (mkPow33 B40) adjMat_103 ((mats8.drop 169).take 66) (((mulChunk13.getD 1 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_13_103_132 : checkRowVec (mkPow33 B40) adjMat_103 ((mats8.drop 235).take 27) (((mulChunk13.getD 1 []).drop 132).take 27) = true := by decide +kernel
theorem mul_chk_13_104_0 : checkRowVec (mkPow33 B40) adjMat_104 ((mats8.drop 104).take 66) ((mulChunk13.getD 2 []).take 66) = true := by decide +kernel
theorem mul_chk_13_104_66 : checkRowVec (mkPow33 B40) adjMat_104 ((mats8.drop 170).take 66) (((mulChunk13.getD 2 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_13_104_132 : checkRowVec (mkPow33 B40) adjMat_104 ((mats8.drop 236).take 26) (((mulChunk13.getD 2 []).drop 132).take 26) = true := by decide +kernel
theorem mul_chk_13_105_0 : checkRowVec (mkPow33 B40) adjMat_105 ((mats8.drop 105).take 66) ((mulChunk13.getD 3 []).take 66) = true := by decide +kernel
theorem mul_chk_13_105_66 : checkRowVec (mkPow33 B40) adjMat_105 ((mats8.drop 171).take 66) (((mulChunk13.getD 3 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_13_105_132 : checkRowVec (mkPow33 B40) adjMat_105 ((mats8.drop 237).take 25) (((mulChunk13.getD 3 []).drop 132).take 25) = true := by decide +kernel
theorem mul_chk_13_106_0 : checkRowVec (mkPow33 B40) adjMat_106 ((mats8.drop 106).take 66) ((mulChunk13.getD 4 []).take 66) = true := by decide +kernel
theorem mul_chk_13_106_66 : checkRowVec (mkPow33 B40) adjMat_106 ((mats8.drop 172).take 66) (((mulChunk13.getD 4 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_13_106_132 : checkRowVec (mkPow33 B40) adjMat_106 ((mats8.drop 238).take 24) (((mulChunk13.getD 4 []).drop 132).take 24) = true := by decide +kernel
theorem mul_chk_13_107_0 : checkRowVec (mkPow33 B40) adjMat_107 ((mats8.drop 107).take 66) ((mulChunk13.getD 5 []).take 66) = true := by decide +kernel
theorem mul_chk_13_107_66 : checkRowVec (mkPow33 B40) adjMat_107 ((mats8.drop 173).take 66) (((mulChunk13.getD 5 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_13_107_132 : checkRowVec (mkPow33 B40) adjMat_107 ((mats8.drop 239).take 23) (((mulChunk13.getD 5 []).drop 132).take 23) = true := by decide +kernel
theorem mul_chk_14_108_0 : checkRowVec (mkPow33 B40) adjMat_108 ((mats8.drop 108).take 66) ((mulChunk14.getD 0 []).take 66) = true := by decide +kernel
theorem mul_chk_14_108_66 : checkRowVec (mkPow33 B40) adjMat_108 ((mats8.drop 174).take 66) (((mulChunk14.getD 0 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_14_108_132 : checkRowVec (mkPow33 B40) adjMat_108 ((mats8.drop 240).take 22) (((mulChunk14.getD 0 []).drop 132).take 22) = true := by decide +kernel
theorem mul_chk_14_109_0 : checkRowVec (mkPow33 B40) adjMat_109 ((mats8.drop 109).take 66) ((mulChunk14.getD 1 []).take 66) = true := by decide +kernel
theorem mul_chk_14_109_66 : checkRowVec (mkPow33 B40) adjMat_109 ((mats8.drop 175).take 66) (((mulChunk14.getD 1 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_14_109_132 : checkRowVec (mkPow33 B40) adjMat_109 ((mats8.drop 241).take 21) (((mulChunk14.getD 1 []).drop 132).take 21) = true := by decide +kernel
theorem mul_chk_14_110_0 : checkRowVec (mkPow33 B40) adjMat_110 ((mats8.drop 110).take 66) ((mulChunk14.getD 2 []).take 66) = true := by decide +kernel
theorem mul_chk_14_110_66 : checkRowVec (mkPow33 B40) adjMat_110 ((mats8.drop 176).take 66) (((mulChunk14.getD 2 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_14_110_132 : checkRowVec (mkPow33 B40) adjMat_110 ((mats8.drop 242).take 20) (((mulChunk14.getD 2 []).drop 132).take 20) = true := by decide +kernel
theorem mul_chk_14_111_0 : checkRowVec (mkPow33 B40) adjMat_111 ((mats8.drop 111).take 66) ((mulChunk14.getD 3 []).take 66) = true := by decide +kernel
theorem mul_chk_14_111_66 : checkRowVec (mkPow33 B40) adjMat_111 ((mats8.drop 177).take 66) (((mulChunk14.getD 3 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_14_111_132 : checkRowVec (mkPow33 B40) adjMat_111 ((mats8.drop 243).take 19) (((mulChunk14.getD 3 []).drop 132).take 19) = true := by decide +kernel
theorem mul_chk_14_112_0 : checkRowVec (mkPow33 B40) adjMat_112 ((mats8.drop 112).take 66) ((mulChunk14.getD 4 []).take 66) = true := by decide +kernel
theorem mul_chk_14_112_66 : checkRowVec (mkPow33 B40) adjMat_112 ((mats8.drop 178).take 66) (((mulChunk14.getD 4 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_14_112_132 : checkRowVec (mkPow33 B40) adjMat_112 ((mats8.drop 244).take 18) (((mulChunk14.getD 4 []).drop 132).take 18) = true := by decide +kernel
theorem mul_chk_14_113_0 : checkRowVec (mkPow33 B40) adjMat_113 ((mats8.drop 113).take 66) ((mulChunk14.getD 5 []).take 66) = true := by decide +kernel
theorem mul_chk_14_113_66 : checkRowVec (mkPow33 B40) adjMat_113 ((mats8.drop 179).take 66) (((mulChunk14.getD 5 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_14_113_132 : checkRowVec (mkPow33 B40) adjMat_113 ((mats8.drop 245).take 17) (((mulChunk14.getD 5 []).drop 132).take 17) = true := by decide +kernel
theorem mul_chk_14_114_0 : checkRowVec (mkPow33 B40) adjMat_114 ((mats8.drop 114).take 66) ((mulChunk14.getD 6 []).take 66) = true := by decide +kernel
theorem mul_chk_14_114_66 : checkRowVec (mkPow33 B40) adjMat_114 ((mats8.drop 180).take 66) (((mulChunk14.getD 6 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_14_114_132 : checkRowVec (mkPow33 B40) adjMat_114 ((mats8.drop 246).take 16) (((mulChunk14.getD 6 []).drop 132).take 16) = true := by decide +kernel
theorem mul_chk_14_115_0 : checkRowVec (mkPow33 B40) adjMat_115 ((mats8.drop 115).take 66) ((mulChunk14.getD 7 []).take 66) = true := by decide +kernel

end Entanglement.LowDimK8
