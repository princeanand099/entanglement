/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK8Comb
import Entanglement.LowDimK8MulData2
import Entanglement.LowDimK8MulData3
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace Entanglement.LowDimK8

private def adjMat_129 : Mat4 := ⟨4, 4, 0, 0, 2, 4, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩
private def adjMat_130 : Mat4 := ⟨4, 2, 1, 1, 3, 5, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_131 : Mat4 := ⟨4, 3, 0, 1, 3, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_132 : Mat4 := ⟨4, 3, 1, 0, 3, 4, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_133 : Mat4 := ⟨4, 3, 0, 1, 3, 5, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0⟩
private def adjMat_134 : Mat4 := ⟨4, 3, 1, 0, 3, 5, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩
private def adjMat_135 : Mat4 := ⟨4, 4, 0, 0, 3, 3, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩
private def adjMat_136 : Mat4 := ⟨4, 4, 0, 0, 3, 4, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0⟩
private def adjMat_137 : Mat4 := ⟨4, 4, 0, 0, 3, 4, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩
private def adjMat_138 : Mat4 := ⟨4, 2, 1, 1, 3, 5, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_139 : Mat4 := ⟨4, 3, 0, 1, 3, 4, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_140 : Mat4 := ⟨4, 3, 1, 0, 3, 4, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_141 : Mat4 := ⟨4, 3, 0, 1, 3, 5, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0⟩
private def adjMat_142 : Mat4 := ⟨4, 3, 1, 0, 3, 5, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩
private def adjMat_143 : Mat4 := ⟨4, 4, 0, 0, 3, 3, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩
private def adjMat_144 : Mat4 := ⟨4, 4, 0, 0, 3, 4, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0⟩
private def adjMat_145 : Mat4 := ⟨4, 4, 0, 0, 3, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩
private def adjMat_146 : Mat4 := ⟨4, 2, 1, 1, 4, 4, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_147 : Mat4 := ⟨4, 3, 0, 1, 4, 3, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩
private def adjMat_148 : Mat4 := ⟨4, 3, 1, 0, 4, 3, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩

theorem mul_chk_16_129_0 : checkRowVec (mkPow33 B40) adjMat_129 ((mats8.drop 129).take 66) ((mulChunk16.getD 1 []).take 66) = true := by decide +kernel
theorem mul_chk_16_129_66 : checkRowVec (mkPow33 B40) adjMat_129 ((mats8.drop 195).take 66) (((mulChunk16.getD 1 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_16_129_132 : checkRowVec (mkPow33 B40) adjMat_129 ((mats8.drop 261).take 1) (((mulChunk16.getD 1 []).drop 132).take 1) = true := by decide +kernel
theorem mul_chk_16_130_0 : checkRowVec (mkPow33 B40) adjMat_130 ((mats8.drop 130).take 66) ((mulChunk16.getD 2 []).take 66) = true := by decide +kernel
theorem mul_chk_16_130_66 : checkRowVec (mkPow33 B40) adjMat_130 ((mats8.drop 196).take 66) (((mulChunk16.getD 2 []).drop 66).take 66) = true := by decide +kernel
theorem mul_chk_16_131_0 : checkRowVec (mkPow33 B40) adjMat_131 ((mats8.drop 131).take 66) ((mulChunk16.getD 3 []).take 66) = true := by decide +kernel
theorem mul_chk_16_131_66 : checkRowVec (mkPow33 B40) adjMat_131 ((mats8.drop 197).take 65) (((mulChunk16.getD 3 []).drop 66).take 65) = true := by decide +kernel
theorem mul_chk_16_132_0 : checkRowVec (mkPow33 B40) adjMat_132 ((mats8.drop 132).take 66) ((mulChunk16.getD 4 []).take 66) = true := by decide +kernel
theorem mul_chk_16_132_66 : checkRowVec (mkPow33 B40) adjMat_132 ((mats8.drop 198).take 64) (((mulChunk16.getD 4 []).drop 66).take 64) = true := by decide +kernel
theorem mul_chk_16_133_0 : checkRowVec (mkPow33 B40) adjMat_133 ((mats8.drop 133).take 66) ((mulChunk16.getD 5 []).take 66) = true := by decide +kernel
theorem mul_chk_16_133_66 : checkRowVec (mkPow33 B40) adjMat_133 ((mats8.drop 199).take 63) (((mulChunk16.getD 5 []).drop 66).take 63) = true := by decide +kernel
theorem mul_chk_17_134_0 : checkRowVec (mkPow33 B40) adjMat_134 ((mats8.drop 134).take 66) ((mulChunk17.getD 0 []).take 66) = true := by decide +kernel
theorem mul_chk_17_134_66 : checkRowVec (mkPow33 B40) adjMat_134 ((mats8.drop 200).take 62) (((mulChunk17.getD 0 []).drop 66).take 62) = true := by decide +kernel
theorem mul_chk_17_135_0 : checkRowVec (mkPow33 B40) adjMat_135 ((mats8.drop 135).take 66) ((mulChunk17.getD 1 []).take 66) = true := by decide +kernel
theorem mul_chk_17_135_66 : checkRowVec (mkPow33 B40) adjMat_135 ((mats8.drop 201).take 61) (((mulChunk17.getD 1 []).drop 66).take 61) = true := by decide +kernel
theorem mul_chk_17_136_0 : checkRowVec (mkPow33 B40) adjMat_136 ((mats8.drop 136).take 66) ((mulChunk17.getD 2 []).take 66) = true := by decide +kernel
theorem mul_chk_17_136_66 : checkRowVec (mkPow33 B40) adjMat_136 ((mats8.drop 202).take 60) (((mulChunk17.getD 2 []).drop 66).take 60) = true := by decide +kernel
theorem mul_chk_17_137_0 : checkRowVec (mkPow33 B40) adjMat_137 ((mats8.drop 137).take 66) ((mulChunk17.getD 3 []).take 66) = true := by decide +kernel
theorem mul_chk_17_137_66 : checkRowVec (mkPow33 B40) adjMat_137 ((mats8.drop 203).take 59) (((mulChunk17.getD 3 []).drop 66).take 59) = true := by decide +kernel
theorem mul_chk_17_138_0 : checkRowVec (mkPow33 B40) adjMat_138 ((mats8.drop 138).take 66) ((mulChunk17.getD 4 []).take 66) = true := by decide +kernel
theorem mul_chk_17_138_66 : checkRowVec (mkPow33 B40) adjMat_138 ((mats8.drop 204).take 58) (((mulChunk17.getD 4 []).drop 66).take 58) = true := by decide +kernel
theorem mul_chk_17_139_0 : checkRowVec (mkPow33 B40) adjMat_139 ((mats8.drop 139).take 66) ((mulChunk17.getD 5 []).take 66) = true := by decide +kernel
theorem mul_chk_17_139_66 : checkRowVec (mkPow33 B40) adjMat_139 ((mats8.drop 205).take 57) (((mulChunk17.getD 5 []).drop 66).take 57) = true := by decide +kernel
theorem mul_chk_17_140_0 : checkRowVec (mkPow33 B40) adjMat_140 ((mats8.drop 140).take 66) ((mulChunk17.getD 6 []).take 66) = true := by decide +kernel
theorem mul_chk_17_140_66 : checkRowVec (mkPow33 B40) adjMat_140 ((mats8.drop 206).take 56) (((mulChunk17.getD 6 []).drop 66).take 56) = true := by decide +kernel
theorem mul_chk_17_141_0 : checkRowVec (mkPow33 B40) adjMat_141 ((mats8.drop 141).take 66) ((mulChunk17.getD 7 []).take 66) = true := by decide +kernel
theorem mul_chk_17_141_66 : checkRowVec (mkPow33 B40) adjMat_141 ((mats8.drop 207).take 55) (((mulChunk17.getD 7 []).drop 66).take 55) = true := by decide +kernel
theorem mul_chk_17_142_0 : checkRowVec (mkPow33 B40) adjMat_142 ((mats8.drop 142).take 66) ((mulChunk17.getD 8 []).take 66) = true := by decide +kernel
theorem mul_chk_17_142_66 : checkRowVec (mkPow33 B40) adjMat_142 ((mats8.drop 208).take 54) (((mulChunk17.getD 8 []).drop 66).take 54) = true := by decide +kernel
theorem mul_chk_18_143_0 : checkRowVec (mkPow33 B40) adjMat_143 ((mats8.drop 143).take 66) ((mulChunk18.getD 0 []).take 66) = true := by decide +kernel
theorem mul_chk_18_143_66 : checkRowVec (mkPow33 B40) adjMat_143 ((mats8.drop 209).take 53) (((mulChunk18.getD 0 []).drop 66).take 53) = true := by decide +kernel
theorem mul_chk_18_144_0 : checkRowVec (mkPow33 B40) adjMat_144 ((mats8.drop 144).take 66) ((mulChunk18.getD 1 []).take 66) = true := by decide +kernel
theorem mul_chk_18_144_66 : checkRowVec (mkPow33 B40) adjMat_144 ((mats8.drop 210).take 52) (((mulChunk18.getD 1 []).drop 66).take 52) = true := by decide +kernel
theorem mul_chk_18_145_0 : checkRowVec (mkPow33 B40) adjMat_145 ((mats8.drop 145).take 66) ((mulChunk18.getD 2 []).take 66) = true := by decide +kernel
theorem mul_chk_18_145_66 : checkRowVec (mkPow33 B40) adjMat_145 ((mats8.drop 211).take 51) (((mulChunk18.getD 2 []).drop 66).take 51) = true := by decide +kernel
theorem mul_chk_18_146_0 : checkRowVec (mkPow33 B40) adjMat_146 ((mats8.drop 146).take 66) ((mulChunk18.getD 3 []).take 66) = true := by decide +kernel
theorem mul_chk_18_146_66 : checkRowVec (mkPow33 B40) adjMat_146 ((mats8.drop 212).take 50) (((mulChunk18.getD 3 []).drop 66).take 50) = true := by decide +kernel
theorem mul_chk_18_147_0 : checkRowVec (mkPow33 B40) adjMat_147 ((mats8.drop 147).take 66) ((mulChunk18.getD 4 []).take 66) = true := by decide +kernel
theorem mul_chk_18_147_66 : checkRowVec (mkPow33 B40) adjMat_147 ((mats8.drop 213).take 49) (((mulChunk18.getD 4 []).drop 66).take 49) = true := by decide +kernel
theorem mul_chk_18_148_0 : checkRowVec (mkPow33 B40) adjMat_148 ((mats8.drop 148).take 66) ((mulChunk18.getD 5 []).take 66) = true := by decide +kernel
theorem mul_chk_18_148_66 : checkRowVec (mkPow33 B40) adjMat_148 ((mats8.drop 214).take 48) (((mulChunk18.getD 5 []).drop 66).take 48) = true := by decide +kernel

end Entanglement.LowDimK8
