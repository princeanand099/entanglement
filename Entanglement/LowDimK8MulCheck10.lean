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

private def adjMat_115 : Mat4 := ⟨3, 4, 0, 1, 5, 3, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0⟩
private def adjMat_116 : Mat4 := ⟨3, 4, 1, 0, 5, 3, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩
private def adjMat_117 : Mat4 := ⟨3, 4, 0, 1, 5, 3, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0⟩
private def adjMat_118 : Mat4 := ⟨3, 4, 1, 0, 5, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩
private def adjMat_119 : Mat4 := ⟨3, 5, 0, 0, 5, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_120 : Mat4 := ⟨3, 5, 0, 0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0⟩
private def adjMat_121 : Mat4 := ⟨3, 5, 0, 0, 5, 2, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩
private def adjMat_122 : Mat4 := ⟨3, 5, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0⟩
private def adjMat_123 : Mat4 := ⟨3, 5, 0, 0, 5, 2, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩
private def adjMat_124 : Mat4 := ⟨3, 5, 0, 0, 5, 3, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0⟩
private def adjMat_125 : Mat4 := ⟨3, 5, 0, 0, 5, 3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩
private def adjMat_126 : Mat4 := ⟨4, 2, 1, 1, 2, 6, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_127 : Mat4 := ⟨4, 3, 0, 1, 2, 5, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_128 : Mat4 := ⟨4, 3, 1, 0, 2, 5, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩

theorem mul_chk_14_115_66 : checkRowVec (mkPow33 B40) adjMat_115 ((mats8.drop 181).take 66) (((mulChunk14.getD 7 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_14_115_132 : checkRowVec (mkPow33 B40) adjMat_115 ((mats8.drop 247).take 15) (((mulChunk14.getD 7 []).drop 132).take 15) = true := by decide +kernel
theorem mul_chk_14_116_0 : checkRowVec (mkPow33 B40) adjMat_116 ((mats8.drop 116).take 66) ((mulChunk14.getD 8 []).take 66) = true := by decide +kernel
theorem mul_chk_14_116_66 : checkRowVec (mkPow33 B40) adjMat_116 ((mats8.drop 182).take 66) (((mulChunk14.getD 8 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_14_116_132 : checkRowVec (mkPow33 B40) adjMat_116 ((mats8.drop 248).take 14) (((mulChunk14.getD 8 []).drop 132).take 14) = true := by decide +kernel
theorem mul_chk_15_117_0 : checkRowVec (mkPow33 B40) adjMat_117 ((mats8.drop 117).take 66) ((mulChunk15.getD 0 []).take 66) = true := by decide +kernel
theorem mul_chk_15_117_66 : checkRowVec (mkPow33 B40) adjMat_117 ((mats8.drop 183).take 66) (((mulChunk15.getD 0 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_15_117_132 : checkRowVec (mkPow33 B40) adjMat_117 ((mats8.drop 249).take 13) (((mulChunk15.getD 0 []).drop 132).take 13) = true := by decide +kernel
theorem mul_chk_15_118_0 : checkRowVec (mkPow33 B40) adjMat_118 ((mats8.drop 118).take 66) ((mulChunk15.getD 1 []).take 66) = true := by decide +kernel
theorem mul_chk_15_118_66 : checkRowVec (mkPow33 B40) adjMat_118 ((mats8.drop 184).take 66) (((mulChunk15.getD 1 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_15_118_132 : checkRowVec (mkPow33 B40) adjMat_118 ((mats8.drop 250).take 12) (((mulChunk15.getD 1 []).drop 132).take 12) = true := by decide +kernel
theorem mul_chk_15_119_0 : checkRowVec (mkPow33 B40) adjMat_119 ((mats8.drop 119).take 66) ((mulChunk15.getD 2 []).take 66) = true := by decide +kernel
theorem mul_chk_15_119_66 : checkRowVec (mkPow33 B40) adjMat_119 ((mats8.drop 185).take 66) (((mulChunk15.getD 2 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_15_119_132 : checkRowVec (mkPow33 B40) adjMat_119 ((mats8.drop 251).take 11) (((mulChunk15.getD 2 []).drop 132).take 11) = true := by decide +kernel
theorem mul_chk_15_120_0 : checkRowVec (mkPow33 B40) adjMat_120 ((mats8.drop 120).take 66) ((mulChunk15.getD 3 []).take 66) = true := by decide +kernel
theorem mul_chk_15_120_66 : checkRowVec (mkPow33 B40) adjMat_120 ((mats8.drop 186).take 66) (((mulChunk15.getD 3 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_15_120_132 : checkRowVec (mkPow33 B40) adjMat_120 ((mats8.drop 252).take 10) (((mulChunk15.getD 3 []).drop 132).take 10) = true := by decide +kernel
theorem mul_chk_15_121_0 : checkRowVec (mkPow33 B40) adjMat_121 ((mats8.drop 121).take 66) ((mulChunk15.getD 4 []).take 66) = true := by decide +kernel
theorem mul_chk_15_121_66 : checkRowVec (mkPow33 B40) adjMat_121 ((mats8.drop 187).take 66) (((mulChunk15.getD 4 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_15_121_132 : checkRowVec (mkPow33 B40) adjMat_121 ((mats8.drop 253).take 9) (((mulChunk15.getD 4 []).drop 132).take 9) = true := by decide +kernel
theorem mul_chk_15_122_0 : checkRowVec (mkPow33 B40) adjMat_122 ((mats8.drop 122).take 66) ((mulChunk15.getD 5 []).take 66) = true := by decide +kernel
theorem mul_chk_15_122_66 : checkRowVec (mkPow33 B40) adjMat_122 ((mats8.drop 188).take 66) (((mulChunk15.getD 5 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_15_122_132 : checkRowVec (mkPow33 B40) adjMat_122 ((mats8.drop 254).take 8) (((mulChunk15.getD 5 []).drop 132).take 8) = true := by decide +kernel
theorem mul_chk_15_123_0 : checkRowVec (mkPow33 B40) adjMat_123 ((mats8.drop 123).take 66) ((mulChunk15.getD 6 []).take 66) = true := by decide +kernel
theorem mul_chk_15_123_66 : checkRowVec (mkPow33 B40) adjMat_123 ((mats8.drop 189).take 66) (((mulChunk15.getD 6 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_15_123_132 : checkRowVec (mkPow33 B40) adjMat_123 ((mats8.drop 255).take 7) (((mulChunk15.getD 6 []).drop 132).take 7) = true := by decide +kernel
theorem mul_chk_15_124_0 : checkRowVec (mkPow33 B40) adjMat_124 ((mats8.drop 124).take 66) ((mulChunk15.getD 7 []).take 66) = true := by decide +kernel
theorem mul_chk_15_124_66 : checkRowVec (mkPow33 B40) adjMat_124 ((mats8.drop 190).take 66) (((mulChunk15.getD 7 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_15_124_132 : checkRowVec (mkPow33 B40) adjMat_124 ((mats8.drop 256).take 6) (((mulChunk15.getD 7 []).drop 132).take 6) = true := by decide +kernel
theorem mul_chk_15_125_0 : checkRowVec (mkPow33 B40) adjMat_125 ((mats8.drop 125).take 66) ((mulChunk15.getD 8 []).take 66) = true := by decide +kernel
theorem mul_chk_15_125_66 : checkRowVec (mkPow33 B40) adjMat_125 ((mats8.drop 191).take 66) (((mulChunk15.getD 8 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_15_125_132 : checkRowVec (mkPow33 B40) adjMat_125 ((mats8.drop 257).take 5) (((mulChunk15.getD 8 []).drop 132).take 5) = true := by decide +kernel
theorem mul_chk_15_126_0 : checkRowVec (mkPow33 B40) adjMat_126 ((mats8.drop 126).take 66) ((mulChunk15.getD 9 []).take 66) = true := by decide +kernel
theorem mul_chk_15_126_66 : checkRowVec (mkPow33 B40) adjMat_126 ((mats8.drop 192).take 66) (((mulChunk15.getD 9 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_15_126_132 : checkRowVec (mkPow33 B40) adjMat_126 ((mats8.drop 258).take 4) (((mulChunk15.getD 9 []).drop 132).take 4) = true := by decide +kernel
theorem mul_chk_15_127_0 : checkRowVec (mkPow33 B40) adjMat_127 ((mats8.drop 127).take 66) ((mulChunk15.getD 10 []).take 66) = true := by decide +kernel
theorem mul_chk_15_127_66 : checkRowVec (mkPow33 B40) adjMat_127 ((mats8.drop 193).take 66) (((mulChunk15.getD 10 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_15_127_132 : checkRowVec (mkPow33 B40) adjMat_127 ((mats8.drop 259).take 3) (((mulChunk15.getD 10 []).drop 132).take 3) = true := by decide +kernel
theorem mul_chk_16_128_0 : checkRowVec (mkPow33 B40) adjMat_128 ((mats8.drop 128).take 66) ((mulChunk16.getD 0 []).take 66) = true := by decide +kernel
theorem mul_chk_16_128_66 : checkRowVec (mkPow33 B40) adjMat_128 ((mats8.drop 194).take 66) (((mulChunk16.getD 0 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_16_128_132 : checkRowVec (mkPow33 B40) adjMat_128 ((mats8.drop 260).take 2) (((mulChunk16.getD 0 []).drop 132).take 2) = true := by decide +kernel

end Entanglement.LowDimK8
