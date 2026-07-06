module LeftPad where

open import Data.Nat
open import Data.Nat.Properties
open import Data.Vec
open import Relation.Nullary.Decidable

private variable
  n : ℕ
  T : Set

leftPad : (m : ℕ) → T → Vec T n → Vec T (m ⊔ n)
leftPad {n = n} m x xs with n ≤? m
... | yes n≤m = {!!}
... | no ¬n≤m = {!!}
