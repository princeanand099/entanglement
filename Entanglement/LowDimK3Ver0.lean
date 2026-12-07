/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK3Core

namespace Entanglement

namespace LowDimK3

set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p0_0 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 0, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p0_1 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 1, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p0_2 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 2, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p0_3 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 3, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p0_4 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 4, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p0_5 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 5, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p0_6 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 6, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p0_7 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 7, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p0_8 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 8, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p0_9 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 9, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p0_10 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 10, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p0_11 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 11, by omega⟩ = true := by decide

lemma verifyCanonRow3_part0 (a : Fin 12) : verifyCanonRow3 ⟨a.1 + 0, by omega⟩ = true := by
  if h0 : a.1 < 1 then
    have h := verifyCanonRow3_p0_0 ⟨a.1 - 0, by omega⟩
    have heq : (⟨(a.1 - 0) + 0, by omega⟩ : Fin 92) = ⟨a.1 + 0, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h1 : a.1 < 2 then
    have h := verifyCanonRow3_p0_1 ⟨a.1 - 1, by omega⟩
    have heq : (⟨(a.1 - 1) + 1, by omega⟩ : Fin 92) = ⟨a.1 + 0, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h2 : a.1 < 3 then
    have h := verifyCanonRow3_p0_2 ⟨a.1 - 2, by omega⟩
    have heq : (⟨(a.1 - 2) + 2, by omega⟩ : Fin 92) = ⟨a.1 + 0, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h3 : a.1 < 4 then
    have h := verifyCanonRow3_p0_3 ⟨a.1 - 3, by omega⟩
    have heq : (⟨(a.1 - 3) + 3, by omega⟩ : Fin 92) = ⟨a.1 + 0, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h4 : a.1 < 5 then
    have h := verifyCanonRow3_p0_4 ⟨a.1 - 4, by omega⟩
    have heq : (⟨(a.1 - 4) + 4, by omega⟩ : Fin 92) = ⟨a.1 + 0, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h5 : a.1 < 6 then
    have h := verifyCanonRow3_p0_5 ⟨a.1 - 5, by omega⟩
    have heq : (⟨(a.1 - 5) + 5, by omega⟩ : Fin 92) = ⟨a.1 + 0, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h6 : a.1 < 7 then
    have h := verifyCanonRow3_p0_6 ⟨a.1 - 6, by omega⟩
    have heq : (⟨(a.1 - 6) + 6, by omega⟩ : Fin 92) = ⟨a.1 + 0, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h7 : a.1 < 8 then
    have h := verifyCanonRow3_p0_7 ⟨a.1 - 7, by omega⟩
    have heq : (⟨(a.1 - 7) + 7, by omega⟩ : Fin 92) = ⟨a.1 + 0, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h8 : a.1 < 9 then
    have h := verifyCanonRow3_p0_8 ⟨a.1 - 8, by omega⟩
    have heq : (⟨(a.1 - 8) + 8, by omega⟩ : Fin 92) = ⟨a.1 + 0, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h9 : a.1 < 10 then
    have h := verifyCanonRow3_p0_9 ⟨a.1 - 9, by omega⟩
    have heq : (⟨(a.1 - 9) + 9, by omega⟩ : Fin 92) = ⟨a.1 + 0, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h10 : a.1 < 11 then
    have h := verifyCanonRow3_p0_10 ⟨a.1 - 10, by omega⟩
    have heq : (⟨(a.1 - 10) + 10, by omega⟩ : Fin 92) = ⟨a.1 + 0, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else
    have h := verifyCanonRow3_p0_11 ⟨a.1 - 11, by omega⟩
    have heq : (⟨(a.1 - 11) + 11, by omega⟩ : Fin 92) = ⟨a.1 + 0, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h

end LowDimK3

end Entanglement
