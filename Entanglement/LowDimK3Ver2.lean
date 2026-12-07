/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK3Core

namespace Entanglement

namespace LowDimK3

set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_0 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 28, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_1 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 29, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_2 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 30, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_3 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 31, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_4 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 32, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_5 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 33, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_6 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 34, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_7 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 35, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_8 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 36, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_9 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 37, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_10 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 38, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_11 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 39, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_12 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 40, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_13 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 41, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_14 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 42, by omega⟩ = true := by decide

lemma verifyCanonRow3_part2 (a : Fin 15) : verifyCanonRow3 ⟨a.1 + 28, by omega⟩ = true := by
  if h0 : a.1 < 1 then
    have h := verifyCanonRow3_p2_0 ⟨a.1 - 0, by omega⟩
    have heq : (⟨(a.1 - 0) + 28, by omega⟩ : Fin 92) = ⟨a.1 + 28, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h1 : a.1 < 2 then
    have h := verifyCanonRow3_p2_1 ⟨a.1 - 1, by omega⟩
    have heq : (⟨(a.1 - 1) + 29, by omega⟩ : Fin 92) = ⟨a.1 + 28, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h2 : a.1 < 3 then
    have h := verifyCanonRow3_p2_2 ⟨a.1 - 2, by omega⟩
    have heq : (⟨(a.1 - 2) + 30, by omega⟩ : Fin 92) = ⟨a.1 + 28, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h3 : a.1 < 4 then
    have h := verifyCanonRow3_p2_3 ⟨a.1 - 3, by omega⟩
    have heq : (⟨(a.1 - 3) + 31, by omega⟩ : Fin 92) = ⟨a.1 + 28, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h4 : a.1 < 5 then
    have h := verifyCanonRow3_p2_4 ⟨a.1 - 4, by omega⟩
    have heq : (⟨(a.1 - 4) + 32, by omega⟩ : Fin 92) = ⟨a.1 + 28, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h5 : a.1 < 6 then
    have h := verifyCanonRow3_p2_5 ⟨a.1 - 5, by omega⟩
    have heq : (⟨(a.1 - 5) + 33, by omega⟩ : Fin 92) = ⟨a.1 + 28, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h6 : a.1 < 7 then
    have h := verifyCanonRow3_p2_6 ⟨a.1 - 6, by omega⟩
    have heq : (⟨(a.1 - 6) + 34, by omega⟩ : Fin 92) = ⟨a.1 + 28, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h7 : a.1 < 8 then
    have h := verifyCanonRow3_p2_7 ⟨a.1 - 7, by omega⟩
    have heq : (⟨(a.1 - 7) + 35, by omega⟩ : Fin 92) = ⟨a.1 + 28, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h8 : a.1 < 9 then
    have h := verifyCanonRow3_p2_8 ⟨a.1 - 8, by omega⟩
    have heq : (⟨(a.1 - 8) + 36, by omega⟩ : Fin 92) = ⟨a.1 + 28, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h9 : a.1 < 10 then
    have h := verifyCanonRow3_p2_9 ⟨a.1 - 9, by omega⟩
    have heq : (⟨(a.1 - 9) + 37, by omega⟩ : Fin 92) = ⟨a.1 + 28, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h10 : a.1 < 11 then
    have h := verifyCanonRow3_p2_10 ⟨a.1 - 10, by omega⟩
    have heq : (⟨(a.1 - 10) + 38, by omega⟩ : Fin 92) = ⟨a.1 + 28, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h11 : a.1 < 12 then
    have h := verifyCanonRow3_p2_11 ⟨a.1 - 11, by omega⟩
    have heq : (⟨(a.1 - 11) + 39, by omega⟩ : Fin 92) = ⟨a.1 + 28, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h12 : a.1 < 13 then
    have h := verifyCanonRow3_p2_12 ⟨a.1 - 12, by omega⟩
    have heq : (⟨(a.1 - 12) + 40, by omega⟩ : Fin 92) = ⟨a.1 + 28, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h13 : a.1 < 14 then
    have h := verifyCanonRow3_p2_13 ⟨a.1 - 13, by omega⟩
    have heq : (⟨(a.1 - 13) + 41, by omega⟩ : Fin 92) = ⟨a.1 + 28, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else
    have h := verifyCanonRow3_p2_14 ⟨a.1 - 14, by omega⟩
    have heq : (⟨(a.1 - 14) + 42, by omega⟩ : Fin 92) = ⟨a.1 + 28, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h

end LowDimK3

end Entanglement
