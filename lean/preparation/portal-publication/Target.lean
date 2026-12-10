import Mathlib

open scoped BigOperators

/-- Single-qubit Pauli letters with scalar phase omitted. -/
inductive LogicalZSupport.Pauli where
  | I | X | Y | Z
  deriving DecidableEq, BEq

def LogicalZSupport.Pauli.mul : LogicalZSupport.Pauli → LogicalZSupport.Pauli →
    LogicalZSupport.Pauli
  | .I, q => q
  | p, .I => p
  | .X, .X => .I
  | .Y, .Y => .I
  | .Z, .Z => .I
  | .X, .Y => .Z
  | .Y, .X => .Z
  | .X, .Z => .Y
  | .Z, .X => .Y
  | .Y, .Z => .X
  | .Z, .Y => .X

def LogicalZSupport.Pauli.anticommutes : LogicalZSupport.Pauli → LogicalZSupport.Pauli → Bool
  | .I, _ => false
  | _, .I => false
  | p, q => p != q

abbrev LogicalZSupport.Word (n : ℕ) := Fin n → LogicalZSupport.Pauli

def LogicalZSupport.wordMul {n : ℕ} (u v : LogicalZSupport.Word n) : LogicalZSupport.Word n :=
  fun i => (u i).mul (v i)

/-- Commutation is determined by the parity of the anticommuting positions. -/
def LogicalZSupport.Commutes {n : ℕ} (u v : LogicalZSupport.Word n) : Prop :=
  (∑ i, ((u i).anticommutes (v i)).toNat) % 2 = 0

def LogicalZSupport.subsetProduct {n r : ℕ} (g : Fin r → LogicalZSupport.Word n)
    (b : Fin r → Bool) : LogicalZSupport.Word n :=
  (List.finRange r).foldr (fun j w => if b j then LogicalZSupport.wordMul (g j) w else w)
    (fun _ => .I)

def LogicalZSupport.InStabilizer {n r : ℕ} (g : Fin r → LogicalZSupport.Word n)
    (w : LogicalZSupport.Word n) : Prop :=
  ∃ b : Fin r → Bool, LogicalZSupport.subsetProduct g b = w

def LogicalZSupport.IsStabilizerCode {n r : ℕ} (g : Fin r → LogicalZSupport.Word n) : Prop :=
  (∀ a b, LogicalZSupport.Commutes (g a) (g b)) ∧
  (∀ b : Fin r → Bool, LogicalZSupport.subsetProduct g b = (fun _ => .I) →
    ∀ a, b a = false) ∧ r < n

/-- A family of logical Z operators in a Pauli basis of the encoded qubits. -/
def LogicalZSupport.IsLogicalZFamily {n r : ℕ} (g : Fin r → LogicalZSupport.Word n)
    (z : Fin (n - r) → LogicalZSupport.Word n) : Prop :=
  (∀ j, (∀ a, LogicalZSupport.Commutes (z j) (g a)) ∧
    ¬ LogicalZSupport.InStabilizer g (z j)) ∧
  (∀ i j, LogicalZSupport.Commutes (z i) (z j)) ∧
  ∃ x : Fin (n - r) → LogicalZSupport.Word n,
    (∀ j a, LogicalZSupport.Commutes (x j) (g a)) ∧
    (∀ i j, LogicalZSupport.Commutes (x i) (x j)) ∧
    ∀ i j, LogicalZSupport.Commutes (x i) (z j) ↔ i ≠ j

/-- Zheng and Liu, Proposition 3 and the conjecture after Eq. (23), arXiv:2412.04402v2, p. 7. -/
def wishpool_target_prop : Prop :=
  ∀ (n r : ℕ) (g : Fin r → LogicalZSupport.Word n), LogicalZSupport.IsStabilizerCode g →
    ∃ z : Fin (n - r) → LogicalZSupport.Word n,
      LogicalZSupport.IsLogicalZFamily g z ∧
      ∀ j s, LogicalZSupport.InStabilizer g s →
        ∃ i, LogicalZSupport.wordMul s (z j) i = .Z
