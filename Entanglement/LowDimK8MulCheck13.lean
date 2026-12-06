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

private def adjMat_169 : Mat4 := ⟨5, 3, 0, 0, 2, 4, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_170 : Mat4 := ⟨5, 3, 0, 0, 2, 5, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0⟩
private def adjMat_171 : Mat4 := ⟨5, 3, 0, 0, 2, 5, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩
private def adjMat_172 : Mat4 := ⟨5, 1, 1, 1, 2, 6, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_173 : Mat4 := ⟨5, 2, 0, 1, 2, 5, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_174 : Mat4 := ⟨5, 2, 1, 0, 2, 5, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_175 : Mat4 := ⟨5, 2, 0, 1, 2, 6, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0⟩
private def adjMat_176 : Mat4 := ⟨5, 2, 1, 0, 2, 6, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩
private def adjMat_177 : Mat4 := ⟨5, 3, 0, 0, 2, 4, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_178 : Mat4 := ⟨5, 3, 0, 0, 2, 5, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0⟩
private def adjMat_179 : Mat4 := ⟨5, 3, 0, 0, 2, 5, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩
private def adjMat_180 : Mat4 := ⟨5, 1, 1, 1, 3, 5, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_181 : Mat4 := ⟨5, 2, 0, 1, 3, 4, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_182 : Mat4 := ⟨5, 2, 1, 0, 3, 4, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_183 : Mat4 := ⟨5, 2, 0, 1, 3, 5, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0⟩
private def adjMat_184 : Mat4 := ⟨5, 2, 1, 0, 3, 5, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩
private def adjMat_185 : Mat4 := ⟨5, 2, 0, 1, 3, 5, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0⟩
private def adjMat_186 : Mat4 := ⟨5, 2, 1, 0, 3, 5, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩
private def adjMat_187 : Mat4 := ⟨5, 3, 0, 0, 3, 3, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_188 : Mat4 := ⟨5, 3, 0, 0, 3, 4, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0⟩
private def adjMat_189 : Mat4 := ⟨5, 3, 0, 0, 3, 4, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩

theorem mul_chk_19_169_66 : checkRowVec (mkPow33 B40) adjMat_169 ((mats8.drop 235).take 27) (((mulChunk19.getD 10 []).drop 66).take 27) = true := by decide +kernel
theorem mul_chk_19_170_0 : checkRowVec (mkPow33 B40) adjMat_170 ((mats8.drop 170).take 66) ((mulChunk19.getD 11 []).take 66) = true := by decide +kernel
theorem mul_chk_19_170_66 : checkRowVec (mkPow33 B40) adjMat_170 ((mats8.drop 236).take 26) (((mulChunk19.getD 11 []).drop 66).take 26) = true := by decide +kernel
theorem mul_chk_20_171_0 : checkRowVec (mkPow33 B40) adjMat_171 ((mats8.drop 171).take 66) ((mulChunk20.getD 0 []).take 66) = true := by decide +kernel
theorem mul_chk_20_171_66 : checkRowVec (mkPow33 B40) adjMat_171 ((mats8.drop 237).take 25) (((mulChunk20.getD 0 []).drop 66).take 25) = true := by decide +kernel
theorem mul_chk_20_172_0 : checkRowVec (mkPow33 B40) adjMat_172 ((mats8.drop 172).take 66) ((mulChunk20.getD 1 []).take 66) = true := by decide +kernel
theorem mul_chk_20_172_66 : checkRowVec (mkPow33 B40) adjMat_172 ((mats8.drop 238).take 24) (((mulChunk20.getD 1 []).drop 66).take 24) = true := by decide +kernel
theorem mul_chk_20_173_0 : checkRowVec (mkPow33 B40) adjMat_173 ((mats8.drop 173).take 66) ((mulChunk20.getD 2 []).take 66) = true := by decide +kernel
theorem mul_chk_20_173_66 : checkRowVec (mkPow33 B40) adjMat_173 ((mats8.drop 239).take 23) (((mulChunk20.getD 2 []).drop 66).take 23) = true := by decide +kernel
theorem mul_chk_20_174_0 : checkRowVec (mkPow33 B40) adjMat_174 ((mats8.drop 174).take 66) ((mulChunk20.getD 3 []).take 66) = true := by decide +kernel
theorem mul_chk_20_174_66 : checkRowVec (mkPow33 B40) adjMat_174 ((mats8.drop 240).take 22) (((mulChunk20.getD 3 []).drop 66).take 22) = true := by decide +kernel
theorem mul_chk_20_175_0 : checkRowVec (mkPow33 B40) adjMat_175 ((mats8.drop 175).take 66) ((mulChunk20.getD 4 []).take 66) = true := by decide +kernel
theorem mul_chk_20_175_66 : checkRowVec (mkPow33 B40) adjMat_175 ((mats8.drop 241).take 21) (((mulChunk20.getD 4 []).drop 66).take 21) = true := by decide +kernel
theorem mul_chk_20_176_0 : checkRowVec (mkPow33 B40) adjMat_176 ((mats8.drop 176).take 66) ((mulChunk20.getD 5 []).take 66) = true := by decide +kernel
theorem mul_chk_20_176_66 : checkRowVec (mkPow33 B40) adjMat_176 ((mats8.drop 242).take 20) (((mulChunk20.getD 5 []).drop 66).take 20) = true := by decide +kernel
theorem mul_chk_20_177_0 : checkRowVec (mkPow33 B40) adjMat_177 ((mats8.drop 177).take 66) ((mulChunk20.getD 6 []).take 66) = true := by decide +kernel
theorem mul_chk_20_177_66 : checkRowVec (mkPow33 B40) adjMat_177 ((mats8.drop 243).take 19) (((mulChunk20.getD 6 []).drop 66).take 19) = true := by decide +kernel
theorem mul_chk_20_178_0 : checkRowVec (mkPow33 B40) adjMat_178 ((mats8.drop 178).take 66) ((mulChunk20.getD 7 []).take 66) = true := by decide +kernel
theorem mul_chk_20_178_66 : checkRowVec (mkPow33 B40) adjMat_178 ((mats8.drop 244).take 18) (((mulChunk20.getD 7 []).drop 66).take 18) = true := by decide +kernel
theorem mul_chk_20_179_0 : checkRowVec (mkPow33 B40) adjMat_179 ((mats8.drop 179).take 66) ((mulChunk20.getD 8 []).take 66) = true := by decide +kernel
theorem mul_chk_20_179_66 : checkRowVec (mkPow33 B40) adjMat_179 ((mats8.drop 245).take 17) (((mulChunk20.getD 8 []).drop 66).take 17) = true := by decide +kernel
theorem mul_chk_20_180_0 : checkRowVec (mkPow33 B40) adjMat_180 ((mats8.drop 180).take 66) ((mulChunk20.getD 9 []).take 66) = true := by decide +kernel
theorem mul_chk_20_180_66 : checkRowVec (mkPow33 B40) adjMat_180 ((mats8.drop 246).take 16) (((mulChunk20.getD 9 []).drop 66).take 16) = true := by decide +kernel
theorem mul_chk_20_181_0 : checkRowVec (mkPow33 B40) adjMat_181 ((mats8.drop 181).take 66) ((mulChunk20.getD 10 []).take 66) = true := by decide +kernel
theorem mul_chk_20_181_66 : checkRowVec (mkPow33 B40) adjMat_181 ((mats8.drop 247).take 15) (((mulChunk20.getD 10 []).drop 66).take 15) = true := by decide +kernel
theorem mul_chk_20_182_0 : checkRowVec (mkPow33 B40) adjMat_182 ((mats8.drop 182).take 66) ((mulChunk20.getD 11 []).take 66) = true := by decide +kernel
theorem mul_chk_20_182_66 : checkRowVec (mkPow33 B40) adjMat_182 ((mats8.drop 248).take 14) (((mulChunk20.getD 11 []).drop 66).take 14) = true := by decide +kernel
theorem mul_chk_20_183_0 : checkRowVec (mkPow33 B40) adjMat_183 ((mats8.drop 183).take 66) ((mulChunk20.getD 12 []).take 66) = true := by decide +kernel
theorem mul_chk_20_183_66 : checkRowVec (mkPow33 B40) adjMat_183 ((mats8.drop 249).take 13) (((mulChunk20.getD 12 []).drop 66).take 13) = true := by decide +kernel
theorem mul_chk_20_184_0 : checkRowVec (mkPow33 B40) adjMat_184 ((mats8.drop 184).take 66) ((mulChunk20.getD 13 []).take 66) = true := by decide +kernel
theorem mul_chk_20_184_66 : checkRowVec (mkPow33 B40) adjMat_184 ((mats8.drop 250).take 12) (((mulChunk20.getD 13 []).drop 66).take 12) = true := by decide +kernel
theorem mul_chk_20_185_0 : checkRowVec (mkPow33 B40) adjMat_185 ((mats8.drop 185).take 66) ((mulChunk20.getD 14 []).take 66) = true := by decide +kernel
theorem mul_chk_20_185_66 : checkRowVec (mkPow33 B40) adjMat_185 ((mats8.drop 251).take 11) (((mulChunk20.getD 14 []).drop 66).take 11) = true := by decide +kernel
theorem mul_chk_20_186_0 : checkRowVec (mkPow33 B40) adjMat_186 ((mats8.drop 186).take 66) ((mulChunk20.getD 15 []).take 66) = true := by decide +kernel
theorem mul_chk_20_186_66 : checkRowVec (mkPow33 B40) adjMat_186 ((mats8.drop 252).take 10) (((mulChunk20.getD 15 []).drop 66).take 10) = true := by decide +kernel
theorem mul_chk_20_187_0 : checkRowVec (mkPow33 B40) adjMat_187 ((mats8.drop 187).take 66) ((mulChunk20.getD 16 []).take 66) = true := by decide +kernel
theorem mul_chk_20_187_66 : checkRowVec (mkPow33 B40) adjMat_187 ((mats8.drop 253).take 9) (((mulChunk20.getD 16 []).drop 66).take 9) = true := by decide +kernel
theorem mul_chk_20_188_0 : checkRowVec (mkPow33 B40) adjMat_188 ((mats8.drop 188).take 66) ((mulChunk20.getD 17 []).take 66) = true := by decide +kernel
theorem mul_chk_20_188_66 : checkRowVec (mkPow33 B40) adjMat_188 ((mats8.drop 254).take 8) (((mulChunk20.getD 17 []).drop 66).take 8) = true := by decide +kernel
theorem mul_chk_20_189_0 : checkRowVec (mkPow33 B40) adjMat_189 ((mats8.drop 189).take 66) ((mulChunk20.getD 18 []).take 66) = true := by decide +kernel
theorem mul_chk_20_189_66 : checkRowVec (mkPow33 B40) adjMat_189 ((mats8.drop 255).take 7) (((mulChunk20.getD 18 []).drop 66).take 7) = true := by decide +kernel

end Entanglement.LowDimK8
