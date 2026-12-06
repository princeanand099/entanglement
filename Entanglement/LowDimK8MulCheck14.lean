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

private def adjMat_190 : Mat4 := ⟨5, 3, 0, 0, 3, 4, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0⟩
private def adjMat_191 : Mat4 := ⟨5, 3, 0, 0, 3, 4, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩
private def adjMat_192 : Mat4 := ⟨5, 3, 0, 0, 3, 5, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0⟩
private def adjMat_193 : Mat4 := ⟨5, 3, 0, 0, 3, 5, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩
private def adjMat_194 : Mat4 := ⟨6, 0, 1, 1, 0, 8, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_195 : Mat4 := ⟨6, 1, 0, 1, 0, 7, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_196 : Mat4 := ⟨6, 1, 1, 0, 0, 7, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_197 : Mat4 := ⟨6, 2, 0, 0, 0, 6, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_198 : Mat4 := ⟨6, 0, 1, 1, 1, 7, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_199 : Mat4 := ⟨6, 1, 0, 1, 1, 6, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_200 : Mat4 := ⟨6, 1, 1, 0, 1, 6, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_201 : Mat4 := ⟨6, 1, 0, 1, 1, 7, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0⟩
private def adjMat_202 : Mat4 := ⟨6, 1, 1, 0, 1, 7, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩
private def adjMat_203 : Mat4 := ⟨6, 2, 0, 0, 1, 5, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_204 : Mat4 := ⟨6, 2, 0, 0, 1, 6, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0⟩
private def adjMat_205 : Mat4 := ⟨6, 2, 0, 0, 1, 6, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩
private def adjMat_206 : Mat4 := ⟨6, 0, 1, 1, 1, 7, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_207 : Mat4 := ⟨6, 1, 0, 1, 1, 6, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_208 : Mat4 := ⟨6, 1, 1, 0, 1, 6, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_209 : Mat4 := ⟨6, 1, 0, 1, 1, 7, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0⟩
private def adjMat_210 : Mat4 := ⟨6, 1, 1, 0, 1, 7, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩
private def adjMat_211 : Mat4 := ⟨6, 2, 0, 0, 1, 5, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_212 : Mat4 := ⟨6, 2, 0, 0, 1, 6, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0⟩
private def adjMat_213 : Mat4 := ⟨6, 2, 0, 0, 1, 6, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩
private def adjMat_214 : Mat4 := ⟨6, 0, 1, 1, 2, 6, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_215 : Mat4 := ⟨6, 1, 0, 1, 2, 5, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_216 : Mat4 := ⟨6, 1, 1, 0, 2, 5, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_217 : Mat4 := ⟨6, 1, 0, 1, 2, 6, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0⟩
private def adjMat_218 : Mat4 := ⟨6, 1, 1, 0, 2, 6, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩
private def adjMat_219 : Mat4 := ⟨6, 1, 0, 1, 2, 6, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0⟩
private def adjMat_220 : Mat4 := ⟨6, 1, 1, 0, 2, 6, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩
private def adjMat_221 : Mat4 := ⟨6, 2, 0, 0, 2, 4, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_222 : Mat4 := ⟨6, 2, 0, 0, 2, 5, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0⟩
private def adjMat_223 : Mat4 := ⟨6, 2, 0, 0, 2, 5, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩
private def adjMat_224 : Mat4 := ⟨6, 2, 0, 0, 2, 5, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0⟩

theorem mul_chk_20_190_0 : checkRowVec (mkPow33 B40) adjMat_190 ((mats8.drop 190).take 66) ((mulChunk20.getD 19 []).take 66) = true := by decide +kernel
theorem mul_chk_20_190_66 : checkRowVec (mkPow33 B40) adjMat_190 ((mats8.drop 256).take 6) (((mulChunk20.getD 19 []).drop 66).take 6) = true := by decide +kernel
theorem mul_chk_20_191_0 : checkRowVec (mkPow33 B40) adjMat_191 ((mats8.drop 191).take 66) ((mulChunk20.getD 20 []).take 66) = true := by decide +kernel
theorem mul_chk_20_191_66 : checkRowVec (mkPow33 B40) adjMat_191 ((mats8.drop 257).take 5) (((mulChunk20.getD 20 []).drop 66).take 5) = true := by decide +kernel
theorem mul_chk_20_192_0 : checkRowVec (mkPow33 B40) adjMat_192 ((mats8.drop 192).take 66) ((mulChunk20.getD 21 []).take 66) = true := by decide +kernel
theorem mul_chk_20_192_66 : checkRowVec (mkPow33 B40) adjMat_192 ((mats8.drop 258).take 4) (((mulChunk20.getD 21 []).drop 66).take 4) = true := by decide +kernel
theorem mul_chk_20_193_0 : checkRowVec (mkPow33 B40) adjMat_193 ((mats8.drop 193).take 66) ((mulChunk20.getD 22 []).take 66) = true := by decide +kernel
theorem mul_chk_20_193_66 : checkRowVec (mkPow33 B40) adjMat_193 ((mats8.drop 259).take 3) (((mulChunk20.getD 22 []).drop 66).take 3) = true := by decide +kernel
theorem mul_chk_20_194_0 : checkRowVec (mkPow33 B40) adjMat_194 ((mats8.drop 194).take 66) ((mulChunk20.getD 23 []).take 66) = true := by decide +kernel
theorem mul_chk_20_194_66 : checkRowVec (mkPow33 B40) adjMat_194 ((mats8.drop 260).take 2) (((mulChunk20.getD 23 []).drop 66).take 2) = true := by decide +kernel
theorem mul_chk_20_195_0 : checkRowVec (mkPow33 B40) adjMat_195 ((mats8.drop 195).take 66) ((mulChunk20.getD 24 []).take 66) = true := by decide +kernel
theorem mul_chk_20_195_66 : checkRowVec (mkPow33 B40) adjMat_195 ((mats8.drop 261).take 1) (((mulChunk20.getD 24 []).drop 66).take 1) = true := by decide +kernel
theorem mul_chk_20_196_0 : checkRowVec (mkPow33 B40) adjMat_196 ((mats8.drop 196).take 66) ((mulChunk20.getD 25 []).take 66) = true := by decide +kernel
theorem mul_chk_21_197_0 : checkRowVec (mkPow33 B40) adjMat_197 ((mats8.drop 197).take 65) ((mulChunk21.getD 0 []).take 65) = true := by decide +kernel
theorem mul_chk_21_198_0 : checkRowVec (mkPow33 B40) adjMat_198 ((mats8.drop 198).take 64) ((mulChunk21.getD 1 []).take 64) = true := by decide +kernel
theorem mul_chk_21_199_0 : checkRowVec (mkPow33 B40) adjMat_199 ((mats8.drop 199).take 63) ((mulChunk21.getD 2 []).take 63) = true := by decide +kernel
theorem mul_chk_21_200_0 : checkRowVec (mkPow33 B40) adjMat_200 ((mats8.drop 200).take 62) ((mulChunk21.getD 3 []).take 62) = true := by decide +kernel
theorem mul_chk_21_201_0 : checkRowVec (mkPow33 B40) adjMat_201 ((mats8.drop 201).take 61) ((mulChunk21.getD 4 []).take 61) = true := by decide +kernel
theorem mul_chk_21_202_0 : checkRowVec (mkPow33 B40) adjMat_202 ((mats8.drop 202).take 60) ((mulChunk21.getD 5 []).take 60) = true := by decide +kernel
theorem mul_chk_21_203_0 : checkRowVec (mkPow33 B40) adjMat_203 ((mats8.drop 203).take 59) ((mulChunk21.getD 6 []).take 59) = true := by decide +kernel
theorem mul_chk_21_204_0 : checkRowVec (mkPow33 B40) adjMat_204 ((mats8.drop 204).take 58) ((mulChunk21.getD 7 []).take 58) = true := by decide +kernel
theorem mul_chk_21_205_0 : checkRowVec (mkPow33 B40) adjMat_205 ((mats8.drop 205).take 57) ((mulChunk21.getD 8 []).take 57) = true := by decide +kernel
theorem mul_chk_21_206_0 : checkRowVec (mkPow33 B40) adjMat_206 ((mats8.drop 206).take 56) ((mulChunk21.getD 9 []).take 56) = true := by decide +kernel
theorem mul_chk_21_207_0 : checkRowVec (mkPow33 B40) adjMat_207 ((mats8.drop 207).take 55) ((mulChunk21.getD 10 []).take 55) = true := by decide +kernel
theorem mul_chk_21_208_0 : checkRowVec (mkPow33 B40) adjMat_208 ((mats8.drop 208).take 54) ((mulChunk21.getD 11 []).take 54) = true := by decide +kernel
theorem mul_chk_21_209_0 : checkRowVec (mkPow33 B40) adjMat_209 ((mats8.drop 209).take 53) ((mulChunk21.getD 12 []).take 53) = true := by decide +kernel
theorem mul_chk_21_210_0 : checkRowVec (mkPow33 B40) adjMat_210 ((mats8.drop 210).take 52) ((mulChunk21.getD 13 []).take 52) = true := by decide +kernel
theorem mul_chk_21_211_0 : checkRowVec (mkPow33 B40) adjMat_211 ((mats8.drop 211).take 51) ((mulChunk21.getD 14 []).take 51) = true := by decide +kernel
theorem mul_chk_21_212_0 : checkRowVec (mkPow33 B40) adjMat_212 ((mats8.drop 212).take 50) ((mulChunk21.getD 15 []).take 50) = true := by decide +kernel
theorem mul_chk_21_213_0 : checkRowVec (mkPow33 B40) adjMat_213 ((mats8.drop 213).take 49) ((mulChunk21.getD 16 []).take 49) = true := by decide +kernel
theorem mul_chk_21_214_0 : checkRowVec (mkPow33 B40) adjMat_214 ((mats8.drop 214).take 48) ((mulChunk21.getD 17 []).take 48) = true := by decide +kernel
theorem mul_chk_21_215_0 : checkRowVec (mkPow33 B40) adjMat_215 ((mats8.drop 215).take 47) ((mulChunk21.getD 18 []).take 47) = true := by decide +kernel
theorem mul_chk_21_216_0 : checkRowVec (mkPow33 B40) adjMat_216 ((mats8.drop 216).take 46) ((mulChunk21.getD 19 []).take 46) = true := by decide +kernel
theorem mul_chk_21_217_0 : checkRowVec (mkPow33 B40) adjMat_217 ((mats8.drop 217).take 45) ((mulChunk21.getD 20 []).take 45) = true := by decide +kernel
theorem mul_chk_21_218_0 : checkRowVec (mkPow33 B40) adjMat_218 ((mats8.drop 218).take 44) ((mulChunk21.getD 21 []).take 44) = true := by decide +kernel
theorem mul_chk_21_219_0 : checkRowVec (mkPow33 B40) adjMat_219 ((mats8.drop 219).take 43) ((mulChunk21.getD 22 []).take 43) = true := by decide +kernel
theorem mul_chk_21_220_0 : checkRowVec (mkPow33 B40) adjMat_220 ((mats8.drop 220).take 42) ((mulChunk21.getD 23 []).take 42) = true := by decide +kernel
theorem mul_chk_21_221_0 : checkRowVec (mkPow33 B40) adjMat_221 ((mats8.drop 221).take 41) ((mulChunk21.getD 24 []).take 41) = true := by decide +kernel
theorem mul_chk_21_222_0 : checkRowVec (mkPow33 B40) adjMat_222 ((mats8.drop 222).take 40) ((mulChunk21.getD 25 []).take 40) = true := by decide +kernel
theorem mul_chk_21_223_0 : checkRowVec (mkPow33 B40) adjMat_223 ((mats8.drop 223).take 39) ((mulChunk21.getD 26 []).take 39) = true := by decide +kernel
theorem mul_chk_21_224_0 : checkRowVec (mkPow33 B40) adjMat_224 ((mats8.drop 224).take 38) ((mulChunk21.getD 27 []).take 38) = true := by decide +kernel

end Entanglement.LowDimK8
