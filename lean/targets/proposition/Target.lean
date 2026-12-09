import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Factorization.Basic

open Finset
open scoped BigOperators Sym2

/-- The translates indexed by T partition the integers. -/
def bktTiles (S : Finset ℤ) : Prop :=
  ∃ T : Set ℤ, ∀ x : ℤ, ∃ s : ℤ, (s ∈ S ∧ x - s ∈ T) ∧
    ∀ u : ℤ, (u ∈ S ∧ x - u ∈ T) → u = s

def bktPowers (E : Finset ℕ) : Finset ℤ :=
  E.image fun i => (2 : ℤ) ^ i

noncomputable def bktTileCount (n : ℕ) : ℤ := by
  classical
  exact (((bktPowers (range (n + 1))).powerset.filter
    (fun S => S.Nonempty ∧ bktTiles S)).card : ℤ)

abbrev BKTPrimes (k : ℕ) := k.primeFactors

/-- The valuations of 2^t - 1 at primes dividing k. -/
def bktPowerDepth (k t : ℕ) (p : BKTPrimes k) : ℕ :=
  ((2 : ℕ) ^ t - 1).factorization p

def bktPairLabel {σ : Type*} (labels : ℕ → σ) : Sym2 ℕ → σ :=
  Sym2.lift ⟨fun a b => labels (Nat.dist a b),
    fun a b => congrArg labels (Nat.dist_comm a b)⟩

private def bktPrefixStops {L : Type*} {n : ℕ} (x y : Fin n → L) (d : ℕ) : Prop :=
  n ≤ d ∨ ∃ i : Fin n, i.val = d ∧ x i ≠ y i

/-- The first unequal digit index, or the word length when the words agree. -/
noncomputable def bktCommonPrefixLength {L : Type*} {n : ℕ} (x y : Fin n → L) : ℕ := by
  classical
  exact Nat.find (show ∃ d, bktPrefixStops x y d from ⟨n, Or.inl le_rfl⟩)

private theorem bktCommonPrefixLength_comm {L : Type*} {n : ℕ} (x y : Fin n → L) :
    bktCommonPrefixLength x y = bktCommonPrefixLength y x := by
  classical
  have stop (a b : Fin n → L) : ∃ d, bktPrefixStops a b d := ⟨n, Or.inl le_rfl⟩
  have swap (a b : Fin n → L) {d : ℕ} :
      bktPrefixStops a b d → bktPrefixStops b a d := by
    rintro (h | ⟨i, hi, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, h.symm⟩
  change Nat.find (stop x y) = Nat.find (stop y x)
  exact le_antisymm (Nat.find_min' _ (swap y x (Nat.find_spec (stop y x))))
    (Nat.find_min' _ (swap x y (Nat.find_spec (stop x y))))

abbrev BKTWords {I : Type} (base height : I → ℕ) :=
  (i : I) → Fin (height i) → Fin (base i)

noncomputable def bktPrefixLengths {I : Type} {base height : I → ℕ}
    (x y : BKTWords base height) : I → ℕ :=
  fun i => bktCommonPrefixLength (x i) (y i)

noncomputable def bktSignatureGraph {I : Type} (base height : I → ℕ)
    (F : Finset (I → ℕ)) : SimpleGraph (BKTWords base height) where
  Adj x y := x ≠ y ∧ bktPrefixLengths x y ∈ F
  symm.symm x y := by
    rintro ⟨hne, edge⟩
    have he : bktPrefixLengths x y = bktPrefixLengths y x :=
      funext fun i => bktCommonPrefixLength_comm (x i) (y i)
    exact ⟨hne.symm, he ▸ edge⟩
  loopless.irrefl _ := fun h => h.1 rfl

def bktDepths {I : Type} [DecidableEq (I → ℕ)] (F : Finset (I → ℕ)) (i : I) : Finset ℕ :=
  F.image fun f => f i

def bktDepthRank (D : Finset ℕ) (d : ℕ) : ℕ :=
  (D.filter (· < d)).card

def bktRanks {I : Type} [DecidableEq (I → ℕ)] (F : Finset (I → ℕ)) : Finset (I → ℕ) :=
  F.image fun f i => bktDepthRank (bktDepths F i) (f i)

def bktGraphOrder {I : Type} [Fintype I] (base height : I → ℕ) : ℕ :=
  ∏ i, base i ^ height i

/-- Test a signature using the independence number of the prefix graph. -/
noncomputable def bktAccepted (k : ℕ) (F : Finset (BKTPrimes k → ℕ)) : Prop :=
  let base (p : BKTPrimes k) : ℕ := p
  let height p := (bktDepths F p).card
  k * (bktSignatureGraph base height (bktRanks F)).indepNum = bktGraphOrder base height

def bktAllowedGraph {α σ : Type*} [DecidableEq σ] (label : Sym2 α → σ)
    (U : Finset σ) : SimpleGraph α where
  Adj a b := a ≠ b ∧ label s(a, b) ∈ U
  symm := ⟨fun a b ⟨hne, hlabel⟩ => ⟨hne.symm, by rwa [← Sym2.eq_swap (a := a)]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {α σ : Type*} [DecidableEq α] [DecidableEq σ] (label : Sym2 α → σ) (U : Finset σ) :
    DecidableRel (bktAllowedGraph label U).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ label s(a, b) ∈ U))

def bktCliqueCount {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (V : Finset α) (k : ℕ) : ℕ :=
  ((V.powersetCard k).filter (fun E : Finset α => G.IsClique E)).card

/-- Number of k-element subsets whose pair labels form exactly F. -/
def bktMultiplicity {α σ : Type*} [DecidableEq α] [DecidableEq σ] (label : Sym2 α → σ)
    (V : Finset α) (k : ℕ) (F : Finset σ) : ℤ :=
  ∑ U ∈ F.powerset, (-1 : ℤ) ^ (F.card - U.card) * bktCliqueCount (bktAllowedGraph label U) V k

def bktOddSizes (n : ℕ) : Finset ℕ :=
  (range (n + 2)).filter fun k => 3 ≤ k ∧ k % 2 = 1

open Classical in
/-- Exact count of translational tiles among the powers 2^0 through 2^n. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, bktTileCount n =
    (n + 1 : ℤ) + ((n + 1).choose 2 : ℤ) +
      ∑ k ∈ bktOddSizes n,
        ∑ F ∈ (((range (n + 1)).erase 0).image (bktPowerDepth k)).powerset.filter
          (fun F => F.Nonempty ∧ bktAccepted k F),
          bktMultiplicity (bktPairLabel (bktPowerDepth k)) (range (n + 1)) k F
