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

leftPad' : ∀ {m} n → T → Vec T m → m ≤ n → Vec T n
leftPad' n x xs m≤n with d , refl ← diff m≤n = replicate d x ++ xs

leftPad : ∀ {m} n → T → Vec T m → Vec T (m ⊔ n)
leftPad {m = m} n x xs with m ≤? n
... | yes m≤n rewrite m≤n⇒m⊔n≡n m≤n = leftPad' n x xs m≤n
... | no ¬m≤n rewrite m≥n⇒m⊔n≡m (≰⇒≥ ¬m≤n) = xs

-----------------------------------------------

infix 4 _ends-with_

data _ends-with_ {T} : ∀ {m n} → Vec T m → Vec T n → Set where
  ends-with-id : ∀ {n} → (xs : Vec T n) → xs ends-with xs
  ends-with-cons : ∀ {n m} {xs : Vec T n} {ys : Vec T m} →
    (x : T) → xs ends-with ys → x ∷ xs ends-with ys

++-ends-with : ∀ {m n} → (xs : Vec T m) → (ys : Vec T n) → xs ++ ys ends-with ys
++-ends-with [] ys = ends-with-id ys
++-ends-with (x ∷ xs) ys = ends-with-cons x (++-ends-with xs ys)

leftPad-spec : ∀ {m} n → (x : T) → (xs : Vec T m) → leftPad n x xs ends-with xs
leftPad-spec {m = m} n x xs with m ≤? n
... | no ¬m≤n rewrite m≥n⇒m⊔n≡m (≰⇒≥ ¬m≤n) = ends-with-id xs
... | yes m≤n
  rewrite m≤n⇒m⊔n≡n m≤n
  with d , refl ← diff m≤n = ++-ends-with _ xs
