/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK8Comb
import Entanglement.LowDimK8MulData1
import Entanglement.LowDimK8MulData2
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace Entanglement.LowDimK8

private def adjMat_88 : Mat4 := ⟨2, 6, 0, 0, 6, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0⟩
private def adjMat_89 : Mat4 := ⟨2, 6, 0, 0, 6, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩
private def adjMat_90 : Mat4 := ⟨2, 6, 0, 0, 6, 2, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0⟩
private def adjMat_91 : Mat4 := ⟨2, 6, 0, 0, 6, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩
private def adjMat_92 : Mat4 := ⟨3, 3, 1, 1, 3, 5, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_93 : Mat4 := ⟨3, 4, 0, 1, 3, 4, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_94 : Mat4 := ⟨3, 4, 1, 0, 3, 4, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_95 : Mat4 := ⟨3, 5, 0, 0, 3, 3, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_96 : Mat4 := ⟨3, 3, 1, 1, 4, 4, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_97 : Mat4 := ⟨3, 4, 0, 1, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_98 : Mat4 := ⟨3, 4, 1, 0, 4, 3, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_99 : Mat4 := ⟨3, 4, 0, 1, 4, 4, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0⟩
private def adjMat_100 : Mat4 := ⟨3, 4, 1, 0, 4, 4, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩
private def adjMat_101 : Mat4 := ⟨3, 5, 0, 0, 4, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩

theorem mul_chk_10_88_0 : checkRowVec (mkPow33 B40) adjMat_88 ((mats8.drop 88).take 66) ((mulChunk10.getD 6 []).take 66) = true := by decide +kernel
theorem mul_chk_10_88_66 : checkRowVec (mkPow33 B40) adjMat_88 ((mats8.drop 154).take 66) (((mulChunk10.getD 6 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_10_88_132 : checkRowVec (mkPow33 B40) adjMat_88 ((mats8.drop 220).take 42) (((mulChunk10.getD 6 []).drop 132).take 42) = true := by decide +kernel
theorem mul_chk_10_89_0 : checkRowVec (mkPow33 B40) adjMat_89 ((mats8.drop 89).take 66) ((mulChunk10.getD 7 []).take 66) = true := by decide +kernel
theorem mul_chk_10_89_66 : checkRowVec (mkPow33 B40) adjMat_89 ((mats8.drop 155).take 66) (((mulChunk10.getD 7 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_10_89_132 : checkRowVec (mkPow33 B40) adjMat_89 ((mats8.drop 221).take 41) (((mulChunk10.getD 7 []).drop 132).take 41) = true := by decide +kernel
theorem mul_chk_10_90_0 : checkRowVec (mkPow33 B40) adjMat_90 ((mats8.drop 90).take 66) ((mulChunk10.getD 8 []).take 66) = true := by decide +kernel
theorem mul_chk_10_90_66 : checkRowVec (mkPow33 B40) adjMat_90 ((mats8.drop 156).take 66) (((mulChunk10.getD 8 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_10_90_132 : checkRowVec (mkPow33 B40) adjMat_90 ((mats8.drop 222).take 40) (((mulChunk10.getD 8 []).drop 132).take 40) = true := by decide +kernel
theorem mul_chk_10_91_0 : checkRowVec (mkPow33 B40) adjMat_91 ((mats8.drop 91).take 66) ((mulChunk10.getD 9 []).take 66) = true := by decide +kernel
theorem mul_chk_10_91_66 : checkRowVec (mkPow33 B40) adjMat_91 ((mats8.drop 157).take 66) (((mulChunk10.getD 9 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_10_91_132 : checkRowVec (mkPow33 B40) adjMat_91 ((mats8.drop 223).take 39) (((mulChunk10.getD 9 []).drop 132).take 39) = true := by decide +kernel
theorem mul_chk_10_92_0 : checkRowVec (mkPow33 B40) adjMat_92 ((mats8.drop 92).take 66) ((mulChunk10.getD 10 []).take 66) = true := by decide +kernel
theorem mul_chk_10_92_66 : checkRowVec (mkPow33 B40) adjMat_92 ((mats8.drop 158).take 66) (((mulChunk10.getD 10 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_10_92_132 : checkRowVec (mkPow33 B40) adjMat_92 ((mats8.drop 224).take 38) (((mulChunk10.getD 10 []).drop 132).take 38) = true := by decide +kernel
theorem mul_chk_11_93_0 : checkRowVec (mkPow33 B40) adjMat_93 ((mats8.drop 93).take 66) ((mulChunk11.getD 0 []).take 66) = true := by decide +kernel
theorem mul_chk_11_93_66 : checkRowVec (mkPow33 B40) adjMat_93 ((mats8.drop 159).take 66) (((mulChunk11.getD 0 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_11_93_132 : checkRowVec (mkPow33 B40) adjMat_93 ((mats8.drop 225).take 37) (((mulChunk11.getD 0 []).drop 132).take 37) = true := by decide +kernel
theorem mul_chk_11_94_0 : checkRowVec (mkPow33 B40) adjMat_94 ((mats8.drop 94).take 66) ((mulChunk11.getD 1 []).take 66) = true := by decide +kernel
theorem mul_chk_11_94_66 : checkRowVec (mkPow33 B40) adjMat_94 ((mats8.drop 160).take 66) (((mulChunk11.getD 1 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_11_94_132 : checkRowVec (mkPow33 B40) adjMat_94 ((mats8.drop 226).take 36) (((mulChunk11.getD 1 []).drop 132).take 36) = true := by decide +kernel
theorem mul_chk_11_95_0 : checkRowVec (mkPow33 B40) adjMat_95 ((mats8.drop 95).take 66) ((mulChunk11.getD 2 []).take 66) = true := by decide +kernel
theorem mul_chk_11_95_66 : checkRowVec (mkPow33 B40) adjMat_95 ((mats8.drop 161).take 66) (((mulChunk11.getD 2 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_11_95_132 : checkRowVec (mkPow33 B40) adjMat_95 ((mats8.drop 227).take 35) (((mulChunk11.getD 2 []).drop 132).take 35) = true := by decide +kernel
theorem mul_chk_12_96_0 : checkRowVec (mkPow33 B40) adjMat_96 ((mats8.drop 96).take 66) ((mulChunk12.getD 0 []).take 66) = true := by decide +kernel
theorem mul_chk_12_96_66 : checkRowVec (mkPow33 B40) adjMat_96 ((mats8.drop 162).take 66) (((mulChunk12.getD 0 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_12_96_132 : checkRowVec (mkPow33 B40) adjMat_96 ((mats8.drop 228).take 34) (((mulChunk12.getD 0 []).drop 132).take 34) = true := by decide +kernel
theorem mul_chk_12_97_0 : checkRowVec (mkPow33 B40) adjMat_97 ((mats8.drop 97).take 66) ((mulChunk12.getD 1 []).take 66) = true := by decide +kernel
theorem mul_chk_12_97_66 : checkRowVec (mkPow33 B40) adjMat_97 ((mats8.drop 163).take 66) (((mulChunk12.getD 1 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_12_97_132 : checkRowVec (mkPow33 B40) adjMat_97 ((mats8.drop 229).take 33) (((mulChunk12.getD 1 []).drop 132).take 33) = true := by decide +kernel
theorem mul_chk_12_98_0 : checkRowVec (mkPow33 B40) adjMat_98 ((mats8.drop 98).take 66) ((mulChunk12.getD 2 []).take 66) = true := by decide +kernel
theorem mul_chk_12_98_66 : checkRowVec (mkPow33 B40) adjMat_98 ((mats8.drop 164).take 66) (((mulChunk12.getD 2 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_12_98_132 : checkRowVec (mkPow33 B40) adjMat_98 ((mats8.drop 230).take 32) (((mulChunk12.getD 2 []).drop 132).take 32) = true := by decide +kernel
theorem mul_chk_12_99_0 : checkRowVec (mkPow33 B40) adjMat_99 ((mats8.drop 99).take 66) ((mulChunk12.getD 3 []).take 66) = true := by decide +kernel
theorem mul_chk_12_99_66 : checkRowVec (mkPow33 B40) adjMat_99 ((mats8.drop 165).take 66) (((mulChunk12.getD 3 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_12_99_132 : checkRowVec (mkPow33 B40) adjMat_99 ((mats8.drop 231).take 31) (((mulChunk12.getD 3 []).drop 132).take 31) = true := by decide +kernel
theorem mul_chk_12_100_0 : checkRowVec (mkPow33 B40) adjMat_100 ((mats8.drop 100).take 66) ((mulChunk12.getD 4 []).take 66) = true := by decide +kernel
theorem mul_chk_12_100_66 : checkRowVec (mkPow33 B40) adjMat_100 ((mats8.drop 166).take 66) (((mulChunk12.getD 4 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_12_100_132 : checkRowVec (mkPow33 B40) adjMat_100 ((mats8.drop 232).take 30) (((mulChunk12.getD 4 []).drop 132).take 30) = true := by decide +kernel
theorem mul_chk_12_101_0 : checkRowVec (mkPow33 B40) adjMat_101 ((mats8.drop 101).take 66) ((mulChunk12.getD 5 []).take 66) = true := by decide +kernel
theorem mul_chk_12_101_66 : checkRowVec (mkPow33 B40) adjMat_101 ((mats8.drop 167).take 66) (((mulChunk12.getD 5 []).drop 66).take 66) = true := by decide +kernel

end Entanglement.LowDimK8
