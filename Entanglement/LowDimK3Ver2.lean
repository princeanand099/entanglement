/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK3Core

namespace Entanglement

namespace LowDimK3

set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_0 : ∀ a : Fin 2, verifyCanonRow3 ⟨a.1 + 46, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_1 : ∀ a : Fin 2, verifyCanonRow3 ⟨a.1 + 48, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_2 : ∀ a : Fin 2, verifyCanonRow3 ⟨a.1 + 50, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_3 : ∀ a : Fin 2, verifyCanonRow3 ⟨a.1 + 52, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_4 : ∀ a : Fin 2, verifyCanonRow3 ⟨a.1 + 54, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_5 : ∀ a : Fin 2, verifyCanonRow3 ⟨a.1 + 56, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_6 : ∀ a : Fin 2, verifyCanonRow3 ⟨a.1 + 58, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_7 : ∀ a : Fin 2, verifyCanonRow3 ⟨a.1 + 60, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_8 : ∀ a : Fin 2, verifyCanonRow3 ⟨a.1 + 62, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_9 : ∀ a : Fin 2, verifyCanonRow3 ⟨a.1 + 64, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_10 : ∀ a : Fin 2, verifyCanonRow3 ⟨a.1 + 66, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p2_11 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 68, by omega⟩ = true := by decide

lemma verifyCanonRow3_part2 (a : Fin 23) : verifyCanonRow3 ⟨a.1 + 46, by omega⟩ = true := by
  if h0 : a.1 < 2 then
    have h := verifyCanonRow3_p2_0 ⟨a.1 - 0, by omega⟩
    have heq : (⟨(a.1 - 0) + 46, by omega⟩ : Fin 92) = ⟨a.1 + 46, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h1 : a.1 < 4 then
    have h := verifyCanonRow3_p2_1 ⟨a.1 - 2, by omega⟩
    have heq : (⟨(a.1 - 2) + 48, by omega⟩ : Fin 92) = ⟨a.1 + 46, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h2 : a.1 < 6 then
    have h := verifyCanonRow3_p2_2 ⟨a.1 - 4, by omega⟩
    have heq : (⟨(a.1 - 4) + 50, by omega⟩ : Fin 92) = ⟨a.1 + 46, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h3 : a.1 < 8 then
    have h := verifyCanonRow3_p2_3 ⟨a.1 - 6, by omega⟩
    have heq : (⟨(a.1 - 6) + 52, by omega⟩ : Fin 92) = ⟨a.1 + 46, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h4 : a.1 < 10 then
    have h := verifyCanonRow3_p2_4 ⟨a.1 - 8, by omega⟩
    have heq : (⟨(a.1 - 8) + 54, by omega⟩ : Fin 92) = ⟨a.1 + 46, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h5 : a.1 < 12 then
    have h := verifyCanonRow3_p2_5 ⟨a.1 - 10, by omega⟩
    have heq : (⟨(a.1 - 10) + 56, by omega⟩ : Fin 92) = ⟨a.1 + 46, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h6 : a.1 < 14 then
    have h := verifyCanonRow3_p2_6 ⟨a.1 - 12, by omega⟩
    have heq : (⟨(a.1 - 12) + 58, by omega⟩ : Fin 92) = ⟨a.1 + 46, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h7 : a.1 < 16 then
    have h := verifyCanonRow3_p2_7 ⟨a.1 - 14, by omega⟩
    have heq : (⟨(a.1 - 14) + 60, by omega⟩ : Fin 92) = ⟨a.1 + 46, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h8 : a.1 < 18 then
    have h := verifyCanonRow3_p2_8 ⟨a.1 - 16, by omega⟩
    have heq : (⟨(a.1 - 16) + 62, by omega⟩ : Fin 92) = ⟨a.1 + 46, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h9 : a.1 < 20 then
    have h := verifyCanonRow3_p2_9 ⟨a.1 - 18, by omega⟩
    have heq : (⟨(a.1 - 18) + 64, by omega⟩ : Fin 92) = ⟨a.1 + 46, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h10 : a.1 < 22 then
    have h := verifyCanonRow3_p2_10 ⟨a.1 - 20, by omega⟩
    have heq : (⟨(a.1 - 20) + 66, by omega⟩ : Fin 92) = ⟨a.1 + 46, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h
  else
    have h := verifyCanonRow3_p2_11 ⟨a.1 - 22, by omega⟩
    have heq : (⟨(a.1 - 22) + 68, by omega⟩ : Fin 92) = ⟨a.1 + 46, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h

end LowDimK3

end Entanglement
