/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK3Core

namespace Entanglement

namespace LowDimK3

set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_0 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 43, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_1 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 46, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_2 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 49, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_3 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 52, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_4 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 55, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_5 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 58, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_6 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 61, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_7 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 64, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_8 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 67, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_9 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 70, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_10 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 73, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_11 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 76, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_12 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 79, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_13 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 82, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_14 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 85, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_15 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 88, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_16 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 91, by omega⟩ = true := by decide

lemma verifyCanonRow3_part3 (a : Fin 49) : verifyCanonRow3 ⟨a.1 + 43, by omega⟩ = true := by
  if h0 : a.1 < 3 then
    have h := verifyCanonRow3_p3_0 ⟨a.1 - 0, by omega⟩
    have heq : (⟨(a.1 - 0) + 43, by omega⟩ : Fin 92) = ⟨a.1 + 43, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h1 : a.1 < 6 then
    have h := verifyCanonRow3_p3_1 ⟨a.1 - 3, by omega⟩
    have heq : (⟨(a.1 - 3) + 46, by omega⟩ : Fin 92) = ⟨a.1 + 43, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h2 : a.1 < 9 then
    have h := verifyCanonRow3_p3_2 ⟨a.1 - 6, by omega⟩
    have heq : (⟨(a.1 - 6) + 49, by omega⟩ : Fin 92) = ⟨a.1 + 43, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h3 : a.1 < 12 then
    have h := verifyCanonRow3_p3_3 ⟨a.1 - 9, by omega⟩
    have heq : (⟨(a.1 - 9) + 52, by omega⟩ : Fin 92) = ⟨a.1 + 43, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h4 : a.1 < 15 then
    have h := verifyCanonRow3_p3_4 ⟨a.1 - 12, by omega⟩
    have heq : (⟨(a.1 - 12) + 55, by omega⟩ : Fin 92) = ⟨a.1 + 43, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h5 : a.1 < 18 then
    have h := verifyCanonRow3_p3_5 ⟨a.1 - 15, by omega⟩
    have heq : (⟨(a.1 - 15) + 58, by omega⟩ : Fin 92) = ⟨a.1 + 43, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h6 : a.1 < 21 then
    have h := verifyCanonRow3_p3_6 ⟨a.1 - 18, by omega⟩
    have heq : (⟨(a.1 - 18) + 61, by omega⟩ : Fin 92) = ⟨a.1 + 43, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h7 : a.1 < 24 then
    have h := verifyCanonRow3_p3_7 ⟨a.1 - 21, by omega⟩
    have heq : (⟨(a.1 - 21) + 64, by omega⟩ : Fin 92) = ⟨a.1 + 43, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h8 : a.1 < 27 then
    have h := verifyCanonRow3_p3_8 ⟨a.1 - 24, by omega⟩
    have heq : (⟨(a.1 - 24) + 67, by omega⟩ : Fin 92) = ⟨a.1 + 43, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h9 : a.1 < 30 then
    have h := verifyCanonRow3_p3_9 ⟨a.1 - 27, by omega⟩
    have heq : (⟨(a.1 - 27) + 70, by omega⟩ : Fin 92) = ⟨a.1 + 43, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h10 : a.1 < 33 then
    have h := verifyCanonRow3_p3_10 ⟨a.1 - 30, by omega⟩
    have heq : (⟨(a.1 - 30) + 73, by omega⟩ : Fin 92) = ⟨a.1 + 43, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h11 : a.1 < 36 then
    have h := verifyCanonRow3_p3_11 ⟨a.1 - 33, by omega⟩
    have heq : (⟨(a.1 - 33) + 76, by omega⟩ : Fin 92) = ⟨a.1 + 43, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h12 : a.1 < 39 then
    have h := verifyCanonRow3_p3_12 ⟨a.1 - 36, by omega⟩
    have heq : (⟨(a.1 - 36) + 79, by omega⟩ : Fin 92) = ⟨a.1 + 43, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h13 : a.1 < 42 then
    have h := verifyCanonRow3_p3_13 ⟨a.1 - 39, by omega⟩
    have heq : (⟨(a.1 - 39) + 82, by omega⟩ : Fin 92) = ⟨a.1 + 43, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h14 : a.1 < 45 then
    have h := verifyCanonRow3_p3_14 ⟨a.1 - 42, by omega⟩
    have heq : (⟨(a.1 - 42) + 85, by omega⟩ : Fin 92) = ⟨a.1 + 43, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h15 : a.1 < 48 then
    have h := verifyCanonRow3_p3_15 ⟨a.1 - 45, by omega⟩
    have heq : (⟨(a.1 - 45) + 88, by omega⟩ : Fin 92) = ⟨a.1 + 43, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else
    have h := verifyCanonRow3_p3_16 ⟨a.1 - 48, by omega⟩
    have heq : (⟨(a.1 - 48) + 91, by omega⟩ : Fin 92) = ⟨a.1 + 43, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h

end LowDimK3

end Entanglement
