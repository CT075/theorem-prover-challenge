open import Relation.Binary.Bundles using (DecSetoid)

module Unique {c ℓ} (S : DecSetoid c ℓ) where

open import Data.Nat hiding (_≟_)
open import Data.Empty using (⊥-elim)
open import Data.List
open import Data.List.Membership.DecSetoid S
open import Data.List.Relation.Unary.Any
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality

open DecSetoid S renaming (Carrier to T; refl to reflex; trans to chain; sym to flip)

unique : List T → List T
unique [] = []
unique (x ∷ xs) = unique' (x ∈? xs)
  where
    unique' : Dec (x ∈ xs) → List T
    unique' (yes _) = unique xs
    unique' (no _) = x ∷ unique xs

-----------------------------------------------

-- We have so many of these fiddly lemmas because of the way Setoid equality
-- works. It is not necessarily the case that all proofs of `x ≈ y` are the
-- same (nor proofs of `x ∈ xs`), so we need to write proofs showing that these
-- results propagate as we'd expect.

y∉x∷xs⇒y∉xs : ∀{x y xs} → y ∉ x ∷ xs → y ∉ xs
y∉x∷xs⇒y∉xs y∉x∷xs y∈xs = y∉x∷xs (there y∈xs)

x=y⇒x∈xs⇒y∈xs : ∀ {y z xs} → y ≈ z → y ∈ xs → z ∈ xs
x=y⇒x∈xs⇒y∈xs y=z (here y=x) = here (chain (flip y=z) y=x)
x=y⇒x∈xs⇒y∈xs y=z (there y∈xs) = there (x=y⇒x∈xs⇒y∈xs y=z y∈xs)

x=y⇒x∉xs⇒y∉xs : ∀ {y z xs} → y ≈ z → y ∉ xs → z ∉ xs
x=y⇒x∉xs⇒y∉xs y=z y∉xs z∈xs = ⊥-elim (y∉xs (x=y⇒x∈xs⇒y∈xs (flip y=z) z∈xs))

x≠y⇒y∈x∷xs⇒y∈xs : ∀ {x y xs} → x ≉ y → y ∈ x ∷ xs → y ∈ xs
x≠y⇒y∈x∷xs⇒y∈xs x≠y (here y=x) = ⊥-elim (x≠y (flip y=x))
x≠y⇒y∈x∷xs⇒y∈xs x≠y (there y∈xs) = y∈xs

count : T → List T → ℕ
count y [] = 0
count y (x ∷ xs) = count' (x ≟ y)
  where
    count' : Dec (x ≈ y) → ℕ
    count' (yes _) = suc (count y xs)
    count' (no _) = count y xs

count-= : ∀ {x y} xs → x ≈ y → count y (x ∷ xs) ≡ suc (count y xs)
count-= {x = x} {y} xs x=y with x ≟ y
... | yes _ = refl
... | no x≠y = ⊥-elim (x≠y x=y)

count-≠ : ∀ {x y} xs → x ≉ y → count y (x ∷ xs) ≡ count y xs
count-≠ {x = x} {y} xs x≠y with x ≟ y
... | yes x=y = ⊥-elim (x≠y x=y)
... | no x≠y = refl

count-∈ : ∀ {y xs i} → count y xs ≡ suc i → y ∈ xs
count-∈ {xs = []} ()
count-∈ {y = y} {x ∷ xs} count[y,xs]≡1+i with x ≟ y
... | yes x=y = here (flip x=y)
... | no x≠y = there (count-∈ count[y,xs]≡1+i)

∉-count : ∀ {y xs} → y ∉ xs → count y xs ≡ 0
∉-count {xs = []} _ = refl
∉-count {y = y} {x ∷ xs} y∉x∷xs with x ≟ y
... | yes x=y = ⊥-elim (y∉x∷xs (here (flip x=y)))
... | no x≠y = ∉-count (y∉x∷xs⇒y∉xs y∉x∷xs)

-- We technically get this from parametricity, but that can't be stated
-- internally, so we prove it just for completion.
unique-source : ∀ {y xs} → y ∈ unique xs → y ∈ xs
unique-source {xs = []} ()
unique-source {y = y} {x ∷ xs} y∈unique[x∷xs] with x ∈? xs
... | yes x∈xs = there (unique-source y∈unique[x∷xs])
... | no x∉xs with y∈unique[x∷xs]
...   | here y=x = here y=x
...   | there y∈unique[xs] = there (unique-source y∈unique[xs])

unique-spec-count : ∀ {y xs} → y ∈ xs → count y (unique xs) ≡ 1
unique-spec-absent : ∀ {y xs} → y ∉ xs → y ∉ unique xs

unique-spec-count {xs = []} ()
unique-spec-count {y = y} {x ∷ xs} y∈x∷xs
  with x ∈? xs | x ≟ y
... | yes x∈xs | yes x=y = unique-spec-count (x=y⇒x∈xs⇒y∈xs x=y x∈xs)
... | yes x∈xs | no x≠y = unique-spec-count (x≠y⇒y∈x∷xs⇒y∈xs x≠y y∈x∷xs)
... | no x∉xs | yes x=y =
        trans
          (count-= _ x=y)
          (cong suc (∉-count (unique-spec-absent (x=y⇒x∉xs⇒y∉xs x=y x∉xs))))
... | no x∉xs | no x≠y with y∈x∷xs
...   | here y=x = ⊥-elim (x≠y (flip y=x))
...   | there y∈xs = trans (count-≠ _ x≠y) (unique-spec-count y∈xs)

unique-spec-present : ∀ {y xs} → y ∈ xs → y ∈ unique xs
unique-spec-present y∈xs = count-∈ (unique-spec-count y∈xs)

unique-spec-absent y∉xs y∈unique[xs] = y∉xs (unique-source y∈unique[xs])
