/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK3Core

namespace Entanglement

namespace LowDimK3

set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_0 : ∀ a : Fin 2, verifyCanonRow3 ⟨a.1 + 69, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_1 : ∀ a : Fin 2, verifyCanonRow3 ⟨a.1 + 71, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_2 : ∀ a : Fin 2, verifyCanonRow3 ⟨a.1 + 73, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_3 : ∀ a : Fin 2, verifyCanonRow3 ⟨a.1 + 75, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_4 : ∀ a : Fin 2, verifyCanonRow3 ⟨a.1 + 77, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_5 : ∀ a : Fin 2, verifyCanonRow3 ⟨a.1 + 79, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_6 : ∀ a : Fin 2, verifyCanonRow3 ⟨a.1 + 81, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_7 : ∀ a : Fin 2, verifyCanonRow3 ⟨a.1 + 83, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_8 : ∀ a : Fin 2, verifyCanonRow3 ⟨a.1 + 85, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_9 : ∀ a : Fin 2, verifyCanonRow3 ⟨a.1 + 87, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_10 : ∀ a : Fin 2, verifyCanonRow3 ⟨a.1 + 89, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
private lemma verifyCanonRow3_p3_11 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 91, by omega⟩ = true := by decide

lemma verifyCanonRow3_part3 (a : Fin 23) : verifyCanonRow3 ⟨a.1 + 69, by omega⟩ = true := by
  if h0 : a.1 < 2 then
    have h := verifyCanonRow3_p3_0 ⟨a.1 - 0, by omega⟩
    have heq : (⟨(a.1 - 0) + 69, by omega⟩ : Fin 92) = ⟨a.1 + 69, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h1 : a.1 < 4 then
    have h := verifyCanonRow3_p3_1 ⟨a.1 - 2, by omega⟩
    have heq : (⟨(a.1 - 2) + 71, by omega⟩ : Fin 92) = ⟨a.1 + 69, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h2 : a.1 < 6 then
    have h := verifyCanonRow3_p3_2 ⟨a.1 - 4, by omega⟩
    have heq : (⟨(a.1 - 4) + 73, by omega⟩ : Fin 92) = ⟨a.1 + 69, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h3 : a.1 < 8 then
    have h := verifyCanonRow3_p3_3 ⟨a.1 - 6, by omega⟩
    have heq : (⟨(a.1 - 6) + 75, by omega⟩ : Fin 92) = ⟨a.1 + 69, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h4 : a.1 < 10 then
    have h := verifyCanonRow3_p3_4 ⟨a.1 - 8, by omega⟩
    have heq : (⟨(a.1 - 8) + 77, by omega⟩ : Fin 92) = ⟨a.1 + 69, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h5 : a.1 < 12 then
    have h := verifyCanonRow3_p3_5 ⟨a.1 - 10, by omega⟩
    have heq : (⟨(a.1 - 10) + 79, by omega⟩ : Fin 92) = ⟨a.1 + 69, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h6 : a.1 < 14 then
    have h := verifyCanonRow3_p3_6 ⟨a.1 - 12, by omega⟩
    have heq : (⟨(a.1 - 12) + 81, by omega⟩ : Fin 92) = ⟨a.1 + 69, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h7 : a.1 < 16 then
    have h := verifyCanonRow3_p3_7 ⟨a.1 - 14, by omega⟩
    have heq : (⟨(a.1 - 14) + 83, by omega⟩ : Fin 92) = ⟨a.1 + 69, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h8 : a.1 < 18 then
    have h := verifyCanonRow3_p3_8 ⟨a.1 - 16, by omega⟩
    have heq : (⟨(a.1 - 16) + 85, by omega⟩ : Fin 92) = ⟨a.1 + 69, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h9 : a.1 < 20 then
    have h := verifyCanonRow3_p3_9 ⟨a.1 - 18, by omega⟩
    have heq : (⟨(a.1 - 18) + 87, by omega⟩ : Fin 92) = ⟨a.1 + 69, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h10 : a.1 < 22 then
    have h := verifyCanonRow3_p3_10 ⟨a.1 - 20, by omega⟩
    have heq : (⟨(a.1 - 20) + 89, by omega⟩ : Fin 92) = ⟨a.1 + 69, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h
  else
    have h := verifyCanonRow3_p3_11 ⟨a.1 - 22, by omega⟩
    have heq : (⟨(a.1 - 22) + 91, by omega⟩ : Fin 92) = ⟨a.1 + 69, by omega⟩ := Fin.ext (by omega)
    rw [heq] at h; exact h

end LowDimK3

end Entanglement
