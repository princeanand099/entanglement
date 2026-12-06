/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK8Comb
import Entanglement.LowDimK8MulData3
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace Entanglement.LowDimK8

private def adjMat_149 : Mat4 := ⟨4, 3, 0, 1, 4, 4, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0⟩
private def adjMat_150 : Mat4 := ⟨4, 3, 1, 0, 4, 4, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩
private def adjMat_151 : Mat4 := ⟨4, 3, 0, 1, 4, 4, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0⟩
private def adjMat_152 : Mat4 := ⟨4, 3, 1, 0, 4, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩
private def adjMat_153 : Mat4 := ⟨4, 4, 0, 0, 4, 2, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_154 : Mat4 := ⟨4, 4, 0, 0, 4, 3, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0⟩
private def adjMat_155 : Mat4 := ⟨4, 4, 0, 0, 4, 3, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩
private def adjMat_156 : Mat4 := ⟨4, 4, 0, 0, 4, 3, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0⟩
private def adjMat_157 : Mat4 := ⟨4, 4, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩
private def adjMat_158 : Mat4 := ⟨4, 4, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0⟩
private def adjMat_159 : Mat4 := ⟨4, 4, 0, 0, 4, 4, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩
private def adjMat_160 : Mat4 := ⟨5, 1, 1, 1, 1, 7, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_161 : Mat4 := ⟨5, 2, 0, 1, 1, 6, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_162 : Mat4 := ⟨5, 2, 1, 0, 1, 6, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_163 : Mat4 := ⟨5, 3, 0, 0, 1, 5, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_164 : Mat4 := ⟨5, 1, 1, 1, 2, 6, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_165 : Mat4 := ⟨5, 2, 0, 1, 2, 5, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_166 : Mat4 := ⟨5, 2, 1, 0, 2, 5, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_167 : Mat4 := ⟨5, 2, 0, 1, 2, 6, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0⟩
private def adjMat_168 : Mat4 := ⟨5, 2, 1, 0, 2, 6, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩
private def adjMat_169 : Mat4 := ⟨5, 3, 0, 0, 2, 4, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩

theorem mul_chk_18_149_0 : checkRowVec (mkPow33 B40) adjMat_149 ((mats8.drop 149).take 66) ((mulChunk18.getD 6 []).take 66) = true := by decide +kernel
theorem mul_chk_18_149_66 : checkRowVec (mkPow33 B40) adjMat_149 ((mats8.drop 215).take 47) (((mulChunk18.getD 6 []).drop 66).take 47) = true := by decide +kernel
theorem mul_chk_18_150_0 : checkRowVec (mkPow33 B40) adjMat_150 ((mats8.drop 150).take 66) ((mulChunk18.getD 7 []).take 66) = true := by decide +kernel
theorem mul_chk_18_150_66 : checkRowVec (mkPow33 B40) adjMat_150 ((mats8.drop 216).take 46) (((mulChunk18.getD 7 []).drop 66).take 46) = true := by decide +kernel
theorem mul_chk_18_151_0 : checkRowVec (mkPow33 B40) adjMat_151 ((mats8.drop 151).take 66) ((mulChunk18.getD 8 []).take 66) = true := by decide +kernel
theorem mul_chk_18_151_66 : checkRowVec (mkPow33 B40) adjMat_151 ((mats8.drop 217).take 45) (((mulChunk18.getD 8 []).drop 66).take 45) = true := by decide +kernel
theorem mul_chk_18_152_0 : checkRowVec (mkPow33 B40) adjMat_152 ((mats8.drop 152).take 66) ((mulChunk18.getD 9 []).take 66) = true := by decide +kernel
theorem mul_chk_18_152_66 : checkRowVec (mkPow33 B40) adjMat_152 ((mats8.drop 218).take 44) (((mulChunk18.getD 9 []).drop 66).take 44) = true := by decide +kernel
theorem mul_chk_18_153_0 : checkRowVec (mkPow33 B40) adjMat_153 ((mats8.drop 153).take 66) ((mulChunk18.getD 10 []).take 66) = true := by decide +kernel
theorem mul_chk_18_153_66 : checkRowVec (mkPow33 B40) adjMat_153 ((mats8.drop 219).take 43) (((mulChunk18.getD 10 []).drop 66).take 43) = true := by decide +kernel
theorem mul_chk_18_154_0 : checkRowVec (mkPow33 B40) adjMat_154 ((mats8.drop 154).take 66) ((mulChunk18.getD 11 []).take 66) = true := by decide +kernel
theorem mul_chk_18_154_66 : checkRowVec (mkPow33 B40) adjMat_154 ((mats8.drop 220).take 42) (((mulChunk18.getD 11 []).drop 66).take 42) = true := by decide +kernel
theorem mul_chk_18_155_0 : checkRowVec (mkPow33 B40) adjMat_155 ((mats8.drop 155).take 66) ((mulChunk18.getD 12 []).take 66) = true := by decide +kernel
theorem mul_chk_18_155_66 : checkRowVec (mkPow33 B40) adjMat_155 ((mats8.drop 221).take 41) (((mulChunk18.getD 12 []).drop 66).take 41) = true := by decide +kernel
theorem mul_chk_18_156_0 : checkRowVec (mkPow33 B40) adjMat_156 ((mats8.drop 156).take 66) ((mulChunk18.getD 13 []).take 66) = true := by decide +kernel
theorem mul_chk_18_156_66 : checkRowVec (mkPow33 B40) adjMat_156 ((mats8.drop 222).take 40) (((mulChunk18.getD 13 []).drop 66).take 40) = true := by decide +kernel
theorem mul_chk_18_157_0 : checkRowVec (mkPow33 B40) adjMat_157 ((mats8.drop 157).take 66) ((mulChunk18.getD 14 []).take 66) = true := by decide +kernel
theorem mul_chk_18_157_66 : checkRowVec (mkPow33 B40) adjMat_157 ((mats8.drop 223).take 39) (((mulChunk18.getD 14 []).drop 66).take 39) = true := by decide +kernel
theorem mul_chk_18_158_0 : checkRowVec (mkPow33 B40) adjMat_158 ((mats8.drop 158).take 66) ((mulChunk18.getD 15 []).take 66) = true := by decide +kernel
theorem mul_chk_18_158_66 : checkRowVec (mkPow33 B40) adjMat_158 ((mats8.drop 224).take 38) (((mulChunk18.getD 15 []).drop 66).take 38) = true := by decide +kernel
theorem mul_chk_19_159_0 : checkRowVec (mkPow33 B40) adjMat_159 ((mats8.drop 159).take 66) ((mulChunk19.getD 0 []).take 66) = true := by decide +kernel
theorem mul_chk_19_159_66 : checkRowVec (mkPow33 B40) adjMat_159 ((mats8.drop 225).take 37) (((mulChunk19.getD 0 []).drop 66).take 37) = true := by decide +kernel
theorem mul_chk_19_160_0 : checkRowVec (mkPow33 B40) adjMat_160 ((mats8.drop 160).take 66) ((mulChunk19.getD 1 []).take 66) = true := by decide +kernel
theorem mul_chk_19_160_66 : checkRowVec (mkPow33 B40) adjMat_160 ((mats8.drop 226).take 36) (((mulChunk19.getD 1 []).drop 66).take 36) = true := by decide +kernel
theorem mul_chk_19_161_0 : checkRowVec (mkPow33 B40) adjMat_161 ((mats8.drop 161).take 66) ((mulChunk19.getD 2 []).take 66) = true := by decide +kernel
theorem mul_chk_19_161_66 : checkRowVec (mkPow33 B40) adjMat_161 ((mats8.drop 227).take 35) (((mulChunk19.getD 2 []).drop 66).take 35) = true := by decide +kernel
theorem mul_chk_19_162_0 : checkRowVec (mkPow33 B40) adjMat_162 ((mats8.drop 162).take 66) ((mulChunk19.getD 3 []).take 66) = true := by decide +kernel
theorem mul_chk_19_162_66 : checkRowVec (mkPow33 B40) adjMat_162 ((mats8.drop 228).take 34) (((mulChunk19.getD 3 []).drop 66).take 34) = true := by decide +kernel
theorem mul_chk_19_163_0 : checkRowVec (mkPow33 B40) adjMat_163 ((mats8.drop 163).take 66) ((mulChunk19.getD 4 []).take 66) = true := by decide +kernel
theorem mul_chk_19_163_66 : checkRowVec (mkPow33 B40) adjMat_163 ((mats8.drop 229).take 33) (((mulChunk19.getD 4 []).drop 66).take 33) = true := by decide +kernel
theorem mul_chk_19_164_0 : checkRowVec (mkPow33 B40) adjMat_164 ((mats8.drop 164).take 66) ((mulChunk19.getD 5 []).take 66) = true := by decide +kernel
theorem mul_chk_19_164_66 : checkRowVec (mkPow33 B40) adjMat_164 ((mats8.drop 230).take 32) (((mulChunk19.getD 5 []).drop 66).take 32) = true := by decide +kernel
theorem mul_chk_19_165_0 : checkRowVec (mkPow33 B40) adjMat_165 ((mats8.drop 165).take 66) ((mulChunk19.getD 6 []).take 66) = true := by decide +kernel
theorem mul_chk_19_165_66 : checkRowVec (mkPow33 B40) adjMat_165 ((mats8.drop 231).take 31) (((mulChunk19.getD 6 []).drop 66).take 31) = true := by decide +kernel
theorem mul_chk_19_166_0 : checkRowVec (mkPow33 B40) adjMat_166 ((mats8.drop 166).take 66) ((mulChunk19.getD 7 []).take 66) = true := by decide +kernel
theorem mul_chk_19_166_66 : checkRowVec (mkPow33 B40) adjMat_166 ((mats8.drop 232).take 30) (((mulChunk19.getD 7 []).drop 66).take 30) = true := by decide +kernel
theorem mul_chk_19_167_0 : checkRowVec (mkPow33 B40) adjMat_167 ((mats8.drop 167).take 66) ((mulChunk19.getD 8 []).take 66) = true := by decide +kernel
theorem mul_chk_19_167_66 : checkRowVec (mkPow33 B40) adjMat_167 ((mats8.drop 233).take 29) (((mulChunk19.getD 8 []).drop 66).take 29) = true := by decide +kernel
theorem mul_chk_19_168_0 : checkRowVec (mkPow33 B40) adjMat_168 ((mats8.drop 168).take 66) ((mulChunk19.getD 9 []).take 66) = true := by decide +kernel
theorem mul_chk_19_168_66 : checkRowVec (mkPow33 B40) adjMat_168 ((mats8.drop 234).take 28) (((mulChunk19.getD 9 []).drop 66).take 28) = true := by decide +kernel
theorem mul_chk_19_169_0 : checkRowVec (mkPow33 B40) adjMat_169 ((mats8.drop 169).take 66) ((mulChunk19.getD 10 []).take 66) = true := by decide +kernel

end Entanglement.LowDimK8
