{-# OPTIONS --safe #-}

module LeftPad where

open import Data.Nat
open import Data.Nat.Properties
open import Data.Vec
open import Data.Vec.Extensions
open import Data.Product
open import Relation.Nullary.Decidable
open import Relation.Binary.PropositionalEquality

private variable
  T : Set

diff : ∀ {m n} → m ≤ n → Σ[ x ∈ ℕ ](x + m ≡ n)
diff {m = zero} {n = n} z≤n = n , +-identityʳ n
diff {m = suc m} {n = suc n} (s≤s m≤n)
  with x , x+m≡n ← diff m≤n = x , sucʳ x+m≡n
  where
    sucʳ : ∀ {x y z} → x + y ≡ z → x + suc y ≡ suc z
    sucʳ {x} {y} {z} eq = trans (+-suc x y) (cong suc eq)

leftPad : ∀ {m} n → (x : T) → (xs : Vec T m) →
  Σ[ ys ∈ Vec T (m ⊔ n) ] ∃[ d ](ys ≅ replicate d x ++ xs)
leftPad {m = m} n x xs with m ≤? n
... | no ¬m≤n rewrite m≥n⇒m⊔n≡m (≰⇒≥ ¬m≤n) = xs , zero , ≅-refl
... | yes m≤n
        with d , refl ← diff m≤n
        rewrite m≤n⇒m⊔n≡n m≤n = replicate d x ++ xs , d , ≅-refl
