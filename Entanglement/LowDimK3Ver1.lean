/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK3Core

namespace Entanglement

namespace LowDimK3

set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p1_0 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 12, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p1_1 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 13, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p1_2 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 14, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p1_3 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 15, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p1_4 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 16, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p1_5 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 17, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p1_6 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 18, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p1_7 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 19, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p1_8 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 20, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p1_9 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 21, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p1_10 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 22, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p1_11 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 23, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p1_12 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 24, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p1_13 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 25, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p1_14 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 26, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p1_15 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 27, by omega⟩ = true := by decide

lemma verifyCanonRow3_part1 (a : Fin 16) : verifyCanonRow3 ⟨a.1 + 12, by omega⟩ = true := by
  if h0 : a.1 < 1 then
    have h := verifyCanonRow3_p1_0 ⟨a.1 - 0, by omega⟩
    have heq : (⟨(a.1 - 0) + 12, by omega⟩ : Fin 92) = ⟨a.1 + 12, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h1 : a.1 < 2 then
    have h := verifyCanonRow3_p1_1 ⟨a.1 - 1, by omega⟩
    have heq : (⟨(a.1 - 1) + 13, by omega⟩ : Fin 92) = ⟨a.1 + 12, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h2 : a.1 < 3 then
    have h := verifyCanonRow3_p1_2 ⟨a.1 - 2, by omega⟩
    have heq : (⟨(a.1 - 2) + 14, by omega⟩ : Fin 92) = ⟨a.1 + 12, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h3 : a.1 < 4 then
    have h := verifyCanonRow3_p1_3 ⟨a.1 - 3, by omega⟩
    have heq : (⟨(a.1 - 3) + 15, by omega⟩ : Fin 92) = ⟨a.1 + 12, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h4 : a.1 < 5 then
    have h := verifyCanonRow3_p1_4 ⟨a.1 - 4, by omega⟩
    have heq : (⟨(a.1 - 4) + 16, by omega⟩ : Fin 92) = ⟨a.1 + 12, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h5 : a.1 < 6 then
    have h := verifyCanonRow3_p1_5 ⟨a.1 - 5, by omega⟩
    have heq : (⟨(a.1 - 5) + 17, by omega⟩ : Fin 92) = ⟨a.1 + 12, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h6 : a.1 < 7 then
    have h := verifyCanonRow3_p1_6 ⟨a.1 - 6, by omega⟩
    have heq : (⟨(a.1 - 6) + 18, by omega⟩ : Fin 92) = ⟨a.1 + 12, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h7 : a.1 < 8 then
    have h := verifyCanonRow3_p1_7 ⟨a.1 - 7, by omega⟩
    have heq : (⟨(a.1 - 7) + 19, by omega⟩ : Fin 92) = ⟨a.1 + 12, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h8 : a.1 < 9 then
    have h := verifyCanonRow3_p1_8 ⟨a.1 - 8, by omega⟩
    have heq : (⟨(a.1 - 8) + 20, by omega⟩ : Fin 92) = ⟨a.1 + 12, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h9 : a.1 < 10 then
    have h := verifyCanonRow3_p1_9 ⟨a.1 - 9, by omega⟩
    have heq : (⟨(a.1 - 9) + 21, by omega⟩ : Fin 92) = ⟨a.1 + 12, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h10 : a.1 < 11 then
    have h := verifyCanonRow3_p1_10 ⟨a.1 - 10, by omega⟩
    have heq : (⟨(a.1 - 10) + 22, by omega⟩ : Fin 92) = ⟨a.1 + 12, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h11 : a.1 < 12 then
    have h := verifyCanonRow3_p1_11 ⟨a.1 - 11, by omega⟩
    have heq : (⟨(a.1 - 11) + 23, by omega⟩ : Fin 92) = ⟨a.1 + 12, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h12 : a.1 < 13 then
    have h := verifyCanonRow3_p1_12 ⟨a.1 - 12, by omega⟩
    have heq : (⟨(a.1 - 12) + 24, by omega⟩ : Fin 92) = ⟨a.1 + 12, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h13 : a.1 < 14 then
    have h := verifyCanonRow3_p1_13 ⟨a.1 - 13, by omega⟩
    have heq : (⟨(a.1 - 13) + 25, by omega⟩ : Fin 92) = ⟨a.1 + 12, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h14 : a.1 < 15 then
    have h := verifyCanonRow3_p1_14 ⟨a.1 - 14, by omega⟩
    have heq : (⟨(a.1 - 14) + 26, by omega⟩ : Fin 92) = ⟨a.1 + 12, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else
    have h := verifyCanonRow3_p1_15 ⟨a.1 - 15, by omega⟩
    have heq : (⟨(a.1 - 15) + 27, by omega⟩ : Fin 92) = ⟨a.1 + 12, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h

end LowDimK3

end Entanglement
