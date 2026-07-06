{-# OPTIONS --safe #-}

module Fulcrum where

open import Data.Nat as Nat renaming (_+_ to _+ℕ_) hiding (∣_-_∣)
open import Data.Nat.Properties using (≤-reflexive; ≤-trans; ≰⇒≥)
open import Data.Fin as Fin using (Fin; toℕ)
open import Data.Product
open import Data.Integer using (ℤ; 0ℤ; _+_; _-_; ∣_∣)
open import Data.Integer.Properties using (+-identityˡ; +-assoc)
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Vec hiding (take; drop; sum)
open import Data.Vec.Extensions
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality

variable
  A : Set
  n m : ℕ

sum : Vec ℤ n → ℤ
sum [] = 0ℤ
sum (x ∷ xs) = x + sum xs

computeDiffsImpl : ℤ → ℤ → Vec ℤ n → Vec ℕ n
computeDiffsImpl left right [] = []
computeDiffsImpl left right (x ∷ xs) =
  ∣ left - right ∣ ∷ computeDiffsImpl (left + x) (right - x) xs

computeDiffs : Vec ℤ n → Vec ℕ n
computeDiffs xs = computeDiffsImpl 0ℤ (sum xs) xs

record MinIdx (xs : Vec ℕ (suc n)) : Set where
  constructor M
  field
    idx : Fin (suc n)
    value : ℕ
    xs[idx]≡value : lookup xs idx ≡ value
    ∀i:xs[i]≤value : ∀ i → value ≤ lookup xs i

minIdxImpl : (xs : Vec ℕ (suc n)) → MinIdx xs
minIdxImpl {zero} (x ∷ []) =
  M Fin.zero x refl λ { Fin.zero → ≤-reflexive refl }
minIdxImpl {suc i} (x ∷ xs)
  with M idx value xs[idx]≡value ∀i:xs[i]≤value ← minIdxImpl xs
  with x ≤? value
... | yes x≤value =
        M Fin.zero x refl λ
          { Fin.zero → ≤-reflexive refl
          ; (Fin.suc i) → ≤-trans x≤value (∀i:xs[i]≤value i)
          }
... | no x≰value =
        M (Fin.suc idx) value (cong _ xs[idx]≡value) λ
          { Fin.zero → ≰⇒≥ x≰value
          ; (Fin.suc i) → ∀i:xs[i]≤value i
          }

minIdx : Vec ℕ (suc n) → Fin (suc n)
minIdx xs = MinIdx.idx (minIdxImpl xs)

fulcrum : Vec ℤ (suc n) → Fin (suc n)
fulcrum xs = minIdx (computeDiffs xs)

-----------------------------------------------

take : (i : Fin n) → Vec A n → Vec A (toℕ i)
take Fin.zero xs = []
take (Fin.suc i) (x ∷ xs) = x ∷ take i xs

flip : Fin n → ℕ
flip {suc n} Fin.zero = n
flip {suc n} (Fin.suc i) = flip i

drop : (i : Fin n) → Vec A n → Vec A (suc (flip i))
drop Fin.zero xs = xs
drop (Fin.suc i) (_ ∷ xs) = drop i xs

take-drop-spec : (i : Fin n) → (xs : Vec A n) → take i xs ++ drop i xs ≅ xs
take-drop-spec Fin.zero xs = ≅-reflexive refl
take-drop-spec (Fin.suc i) (_ ∷ xs) = ≅-cons (take-drop-spec i xs)

diff : Vec ℤ n → Fin n → ℕ
diff xs i = ∣ sum (take i xs) - sum (drop i xs) ∣

acc-step : ∀ (left right x : ℤ) (xs : Vec ℤ n) (i : Fin n) →
  ((left + x) + sum (take i xs)) - ((right - x) - sum (take i xs))
    ≡
  (left + sum (take (Fin.suc i) (x ∷ xs))) -
  (right - sum (take (Fin.suc i) (x ∷ xs)))
acc-step left right x xs i =
  solve 4
    (λ left right x t →
      ((left :+ x) :+ t) :- ((right :- x) :- t)
        :=
      (left :+ (x :+ t)) :- (right :- (x :+ t)))
    refl
    left right x (sum (take i xs))
  where
    open +-*-Solver

computeDiffsImpl-spec : ∀ (left right : ℤ) (xs : Vec ℤ n) (i : Fin n) →
  lookup (computeDiffsImpl left right xs) i
    ≡ ∣ (left + sum (take i xs)) - (right - sum (take i xs)) ∣
computeDiffsImpl-spec left right (x ∷ xs) Fin.zero =
  cong ∣_∣
    (solve 2 (λ l r → l :- r := l :+ con 0ℤ :- (r :- con 0ℤ))
      refl
      left right)
  where
    open +-*-Solver
computeDiffsImpl-spec left right (x ∷ xs) (Fin.suc i) =
  trans
    (computeDiffsImpl-spec (left + x) (right - x) xs i)
    (cong ∣_∣ (acc-step left right x xs i))

sum-++ : (xs : Vec ℤ n) → (ys : Vec ℤ m) → sum (xs ++ ys) ≡ sum xs + sum ys
sum-++ [] ys = sym (+-identityˡ (sum ys))
sum-++ (x ∷ xs) ys = begin
  sum ((x ∷ xs) ++ ys) ≡⟨⟩
  sum (x ∷ (xs ++ ys)) ≡⟨⟩
  x + sum (xs ++ ys) ≡⟨ cong (x +_) (sum-++ xs ys) ⟩
  x + (sum xs + sum ys) ≡⟨ sym (+-assoc x (sum xs) (sum ys)) ⟩
  x + sum xs + sum ys ≡⟨⟩
  sum (x ∷ xs) + sum ys ∎
  where
    open ≡-Reasoning

sum-≅ : ∀ {xs : Vec ℤ n} {ys : Vec ℤ m} → xs ≅ ys → sum xs ≡ sum ys
sum-≅ {n} {m} xs≅ys
  with n ≟ m
... | yes refl with refl ← ≅⇒≡ xs≅ys = refl
... | no n≢m with n≢m (≅-len xs≅ys)
...   | ()

shuffle-cancel : ∀ x y → x + y - x ≡ y
shuffle-cancel = solve 2 (λ x y → x :+ y :- x := y) refl
  where
    open +-*-Solver

sum-drop : (xs : Vec ℤ n) → (i : Fin n) →
  sum xs - sum (take i xs) ≡ sum (drop i xs)
sum-drop xs i = begin
  sum xs - sum (take i xs)
    ≡⟨ cong (_- sum (take i xs)) (sum-≅ (≅-symmetric (take-drop-spec i xs))) ⟩
  sum (take i xs ++ drop i xs) - sum (take i xs)
    ≡⟨ cong (_- sum (take i xs)) (sum-++ (take i xs) (drop i xs)) ⟩
  sum (take i xs) + sum (drop i xs) - sum (take i xs)
    ≡⟨ shuffle-cancel (sum (take i xs)) (sum (drop i xs)) ⟩
  sum (drop i xs)
    ∎
  where
    open ≡-Reasoning

computeDiffs-spec : (xs : Vec ℤ n) →
  ∀ i → lookup (computeDiffs xs) i ≡ diff xs i
computeDiffs-spec xs i = begin
  lookup (computeDiffs xs) i
    ≡⟨ computeDiffsImpl-spec 0ℤ (sum xs) xs i ⟩
  ∣ (0ℤ + sum (take i xs)) - (sum xs - sum (take i xs)) ∣
    ≡⟨ cong (λ ϕ → ∣ ϕ - (sum xs - sum (take i xs)) ∣) (+-identityˡ left) ⟩
  ∣ sum (take i xs) - (sum xs - sum (take i xs)) ∣
    ≡⟨ cong (λ ϕ → ∣ left - ϕ ∣) (sum-drop xs i) ⟩
  ∣ sum (take i xs) - sum (drop i xs) ∣
    ≡⟨⟩
  diff xs i
    ∎
  where
    left = sum (take i xs)
    open ≡-Reasoning

minIdx-spec : (xs : Vec ℕ (suc n)) → ∀ i → lookup xs (minIdx xs) ≤ lookup xs i
minIdx-spec xs
  with M idx value xs[idx]≡value ∀i:xs[i]≤value ← minIdxImpl xs
  with refl ← xs[idx]≡value =
  ∀i:xs[i]≤value

fulcrum-spec : (xs : Vec ℤ (suc n)) → ∀ i → diff xs (fulcrum xs) ≤ diff xs i
fulcrum-spec xs i =
    -- goal: lookup (computeDiffs xs) (fulcrum xs) ≤ diff xs i
    ≤-left (computeDiffs-spec xs (fulcrum xs)) (
    -- goal: lookup (computeDiffs xs) (fulcrum xs) ≤ lookup (computeDiffs xs) i
    ≤-right (computeDiffs-spec xs i) (
    -- fulcrum xs == minIdx (computeDiffs xs)
    minIdx-spec (computeDiffs xs) i))
  where
    ≤-left : ∀{x y x'} → x ≡ x' → x ≤ y → x' ≤ y
    ≤-left refl x≤y = x≤y

    ≤-right : ∀{x y y'} → y ≡ y' → x ≤ y → x ≤ y'
    ≤-right refl x≤y = x≤y
