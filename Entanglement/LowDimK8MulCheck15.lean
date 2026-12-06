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

private def adjMat_225 : Mat4 := ⟨6, 2, 0, 0, 2, 5, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩
private def adjMat_226 : Mat4 := ⟨6, 2, 0, 0, 2, 6, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0⟩
private def adjMat_227 : Mat4 := ⟨6, 2, 0, 0, 2, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩
private def adjMat_228 : Mat4 := ⟨7, 0, 0, 1, 0, 7, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_229 : Mat4 := ⟨7, 0, 1, 0, 0, 7, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_230 : Mat4 := ⟨7, 0, 0, 1, 0, 8, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0⟩
private def adjMat_231 : Mat4 := ⟨7, 0, 1, 0, 0, 8, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩
private def adjMat_232 : Mat4 := ⟨7, 1, 0, 0, 0, 6, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_233 : Mat4 := ⟨7, 1, 0, 0, 0, 7, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0⟩
private def adjMat_234 : Mat4 := ⟨7, 1, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩
private def adjMat_235 : Mat4 := ⟨7, 0, 0, 1, 0, 7, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_236 : Mat4 := ⟨7, 0, 1, 0, 0, 7, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_237 : Mat4 := ⟨7, 0, 0, 1, 0, 8, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0⟩
private def adjMat_238 : Mat4 := ⟨7, 0, 1, 0, 0, 8, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩
private def adjMat_239 : Mat4 := ⟨7, 1, 0, 0, 0, 6, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_240 : Mat4 := ⟨7, 1, 0, 0, 0, 7, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0⟩
private def adjMat_241 : Mat4 := ⟨7, 1, 0, 0, 0, 7, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩
private def adjMat_242 : Mat4 := ⟨7, 0, 0, 1, 1, 6, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_243 : Mat4 := ⟨7, 0, 1, 0, 1, 6, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_244 : Mat4 := ⟨7, 0, 0, 1, 1, 7, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0⟩
private def adjMat_245 : Mat4 := ⟨7, 0, 1, 0, 1, 7, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩
private def adjMat_246 : Mat4 := ⟨7, 0, 0, 1, 1, 7, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0⟩
private def adjMat_247 : Mat4 := ⟨7, 0, 1, 0, 1, 7, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩
private def adjMat_248 : Mat4 := ⟨7, 1, 0, 0, 1, 5, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_249 : Mat4 := ⟨7, 1, 0, 0, 1, 6, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0⟩
private def adjMat_250 : Mat4 := ⟨7, 1, 0, 0, 1, 6, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩
private def adjMat_251 : Mat4 := ⟨7, 1, 0, 0, 1, 6, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0⟩
private def adjMat_252 : Mat4 := ⟨7, 1, 0, 0, 1, 6, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩
private def adjMat_253 : Mat4 := ⟨7, 1, 0, 0, 1, 7, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0⟩
private def adjMat_254 : Mat4 := ⟨7, 1, 0, 0, 1, 7, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩
private def adjMat_255 : Mat4 := ⟨8, 0, 0, 0, 0, 6, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_256 : Mat4 := ⟨8, 0, 0, 0, 0, 7, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0⟩
private def adjMat_257 : Mat4 := ⟨8, 0, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩
private def adjMat_258 : Mat4 := ⟨8, 0, 0, 0, 0, 7, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0⟩
private def adjMat_259 : Mat4 := ⟨8, 0, 0, 0, 0, 7, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩
private def adjMat_260 : Mat4 := ⟨8, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0⟩
private def adjMat_261 : Mat4 := ⟨8, 0, 0, 0, 0, 8, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩

theorem mul_chk_21_225_0 : checkRowVec (mkPow33 B40) adjMat_225 ((mats8.drop 225).take 37) ((mulChunk21.getD 28 []).take 37) = true := by decide +kernel
theorem mul_chk_21_226_0 : checkRowVec (mkPow33 B40) adjMat_226 ((mats8.drop 226).take 36) ((mulChunk21.getD 29 []).take 36) = true := by decide +kernel
theorem mul_chk_21_227_0 : checkRowVec (mkPow33 B40) adjMat_227 ((mats8.drop 227).take 35) ((mulChunk21.getD 30 []).take 35) = true := by decide +kernel
theorem mul_chk_21_228_0 : checkRowVec (mkPow33 B40) adjMat_228 ((mats8.drop 228).take 34) ((mulChunk21.getD 31 []).take 34) = true := by decide +kernel
theorem mul_chk_21_229_0 : checkRowVec (mkPow33 B40) adjMat_229 ((mats8.drop 229).take 33) ((mulChunk21.getD 32 []).take 33) = true := by decide +kernel
theorem mul_chk_21_230_0 : checkRowVec (mkPow33 B40) adjMat_230 ((mats8.drop 230).take 32) ((mulChunk21.getD 33 []).take 32) = true := by decide +kernel
theorem mul_chk_21_231_0 : checkRowVec (mkPow33 B40) adjMat_231 ((mats8.drop 231).take 31) ((mulChunk21.getD 34 []).take 31) = true := by decide +kernel
theorem mul_chk_21_232_0 : checkRowVec (mkPow33 B40) adjMat_232 ((mats8.drop 232).take 30) ((mulChunk21.getD 35 []).take 30) = true := by decide +kernel
theorem mul_chk_21_233_0 : checkRowVec (mkPow33 B40) adjMat_233 ((mats8.drop 233).take 29) ((mulChunk21.getD 36 []).take 29) = true := by decide +kernel
theorem mul_chk_21_234_0 : checkRowVec (mkPow33 B40) adjMat_234 ((mats8.drop 234).take 28) ((mulChunk21.getD 37 []).take 28) = true := by decide +kernel
theorem mul_chk_21_235_0 : checkRowVec (mkPow33 B40) adjMat_235 ((mats8.drop 235).take 27) ((mulChunk21.getD 38 []).take 27) = true := by decide +kernel
theorem mul_chk_21_236_0 : checkRowVec (mkPow33 B40) adjMat_236 ((mats8.drop 236).take 26) ((mulChunk21.getD 39 []).take 26) = true := by decide +kernel
theorem mul_chk_21_237_0 : checkRowVec (mkPow33 B40) adjMat_237 ((mats8.drop 237).take 25) ((mulChunk21.getD 40 []).take 25) = true := by decide +kernel
theorem mul_chk_21_238_0 : checkRowVec (mkPow33 B40) adjMat_238 ((mats8.drop 238).take 24) ((mulChunk21.getD 41 []).take 24) = true := by decide +kernel
theorem mul_chk_21_239_0 : checkRowVec (mkPow33 B40) adjMat_239 ((mats8.drop 239).take 23) ((mulChunk21.getD 42 []).take 23) = true := by decide +kernel
theorem mul_chk_21_240_0 : checkRowVec (mkPow33 B40) adjMat_240 ((mats8.drop 240).take 22) ((mulChunk21.getD 43 []).take 22) = true := by decide +kernel
theorem mul_chk_21_241_0 : checkRowVec (mkPow33 B40) adjMat_241 ((mats8.drop 241).take 21) ((mulChunk21.getD 44 []).take 21) = true := by decide +kernel
theorem mul_chk_21_242_0 : checkRowVec (mkPow33 B40) adjMat_242 ((mats8.drop 242).take 20) ((mulChunk21.getD 45 []).take 20) = true := by decide +kernel
theorem mul_chk_21_243_0 : checkRowVec (mkPow33 B40) adjMat_243 ((mats8.drop 243).take 19) ((mulChunk21.getD 46 []).take 19) = true := by decide +kernel
theorem mul_chk_21_244_0 : checkRowVec (mkPow33 B40) adjMat_244 ((mats8.drop 244).take 18) ((mulChunk21.getD 47 []).take 18) = true := by decide +kernel
theorem mul_chk_21_245_0 : checkRowVec (mkPow33 B40) adjMat_245 ((mats8.drop 245).take 17) ((mulChunk21.getD 48 []).take 17) = true := by decide +kernel
theorem mul_chk_21_246_0 : checkRowVec (mkPow33 B40) adjMat_246 ((mats8.drop 246).take 16) ((mulChunk21.getD 49 []).take 16) = true := by decide +kernel
theorem mul_chk_21_247_0 : checkRowVec (mkPow33 B40) adjMat_247 ((mats8.drop 247).take 15) ((mulChunk21.getD 50 []).take 15) = true := by decide +kernel
theorem mul_chk_21_248_0 : checkRowVec (mkPow33 B40) adjMat_248 ((mats8.drop 248).take 14) ((mulChunk21.getD 51 []).take 14) = true := by decide +kernel
theorem mul_chk_21_249_0 : checkRowVec (mkPow33 B40) adjMat_249 ((mats8.drop 249).take 13) ((mulChunk21.getD 52 []).take 13) = true := by decide +kernel
theorem mul_chk_21_250_0 : checkRowVec (mkPow33 B40) adjMat_250 ((mats8.drop 250).take 12) ((mulChunk21.getD 53 []).take 12) = true := by decide +kernel
theorem mul_chk_21_251_0 : checkRowVec (mkPow33 B40) adjMat_251 ((mats8.drop 251).take 11) ((mulChunk21.getD 54 []).take 11) = true := by decide +kernel
theorem mul_chk_21_252_0 : checkRowVec (mkPow33 B40) adjMat_252 ((mats8.drop 252).take 10) ((mulChunk21.getD 55 []).take 10) = true := by decide +kernel
theorem mul_chk_21_253_0 : checkRowVec (mkPow33 B40) adjMat_253 ((mats8.drop 253).take 9) ((mulChunk21.getD 56 []).take 9) = true := by decide +kernel
theorem mul_chk_21_254_0 : checkRowVec (mkPow33 B40) adjMat_254 ((mats8.drop 254).take 8) ((mulChunk21.getD 57 []).take 8) = true := by decide +kernel
theorem mul_chk_21_255_0 : checkRowVec (mkPow33 B40) adjMat_255 ((mats8.drop 255).take 7) ((mulChunk21.getD 58 []).take 7) = true := by decide +kernel
theorem mul_chk_21_256_0 : checkRowVec (mkPow33 B40) adjMat_256 ((mats8.drop 256).take 6) ((mulChunk21.getD 59 []).take 6) = true := by decide +kernel
theorem mul_chk_21_257_0 : checkRowVec (mkPow33 B40) adjMat_257 ((mats8.drop 257).take 5) ((mulChunk21.getD 60 []).take 5) = true := by decide +kernel
theorem mul_chk_21_258_0 : checkRowVec (mkPow33 B40) adjMat_258 ((mats8.drop 258).take 4) ((mulChunk21.getD 61 []).take 4) = true := by decide +kernel
theorem mul_chk_21_259_0 : checkRowVec (mkPow33 B40) adjMat_259 ((mats8.drop 259).take 3) ((mulChunk21.getD 62 []).take 3) = true := by decide +kernel
theorem mul_chk_21_260_0 : checkRowVec (mkPow33 B40) adjMat_260 ((mats8.drop 260).take 2) ((mulChunk21.getD 63 []).take 2) = true := by decide +kernel
theorem mul_chk_21_261_0 : checkRowVec (mkPow33 B40) adjMat_261 ((mats8.drop 261).take 1) ((mulChunk21.getD 64 []).take 1) = true := by decide +kernel

end Entanglement.LowDimK8
