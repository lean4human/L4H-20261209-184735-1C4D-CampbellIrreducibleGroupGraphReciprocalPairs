import Mathlib

open Polynomial
open scoped BigOperators

def campbellIsAut {V : Type*} (Γ : SimpleGraph V) (g : Equiv.Perm V) : Prop :=
  ∀ u v, Γ.Adj (g u) (g v) ↔ Γ.Adj u v

noncomputable def campbellCyclePoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : Subgroup (Equiv.Perm V)) [Fintype G] : Polynomial ℤ := by
  classical
  exact ∑ g : G, X ^ Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (g : Equiv.Perm V)))

noncomputable def campbellFixedColourings {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) (g : Equiv.Perm V) (c : ℕ) : Finset (V → Fin c) := by
  classical
  exact Finset.univ.filter fun f =>
    (∀ u v, Γ.Adj u v → f u ≠ f v) ∧ (∀ v, f (g v) = f v)

def campbellIsReciprocal {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) (G : Subgroup (Equiv.Perm V)) [Fintype G] : Prop :=
  ∀ c : ℕ, 0 < c →
    ((∑ g : G, (campbellFixedColourings Γ g c).card : ℕ) : ℤ) =
      (-1) ^ Fintype.card V * (campbellCyclePoly G).eval (-(c : ℤ))

/-- The action of a supported factor on its part, with the reciprocity condition. -/
def campbellReciprocalFactor {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) {m : ℕ} (part : V → Fin m) (i : Fin m)
    (Gi : Subgroup (Equiv.Perm V)) : Prop := by
  classical
  exact ∃ K : Subgroup (Equiv.Perm {v : V // part v = i}),
    (letI : Fintype K := Fintype.ofFinite K
     campbellIsReciprocal (Γ.induce {v | part v = i}) K) ∧
    (∀ g : Gi, ∃ k : K, ∀ v : {v : V // part v = i}, g.val v.val = (k.val v).val) ∧
    (∀ k : K, ∃ g : Gi, ∀ v : {v : V // part v = i}, g.val v.val = (k.val v).val)

/-- The imprimitive wreath product in the vertex action of the pair. -/
def campbellWreathDecomposition {V : Type*} (Γ : SimpleGraph V)
    (G : Subgroup (Equiv.Perm V)) {m : ℕ} (part : V → Fin m) : Prop :=
  ∃ (W : Type) (Δ : SimpleGraph W)
    (e : ∀ i : Fin m, (Γ.induce {v | part v = i}) ≃g Δ)
    (B : Subgroup (Equiv.Perm W)) (H : Subgroup (Equiv.Perm (Fin m))),
    (∀ b ∈ B, campbellIsAut Δ b) ∧
    ∀ g : Equiv.Perm V, g ∈ G ↔
      ∃ h : H, ∃ f : Fin m → B, ∀ v : V,
        g v = ((e (h.val (part v))).symm ((f (part v)).val (e (part v) ⟨v, rfl⟩))).val

def campbellReducible {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) (G : Subgroup (Equiv.Perm V)) : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ ∃ part : V → Fin m,
    Function.Surjective part ∧
    (∀ u v, Γ.Adj u v → part u = part v) ∧
    ((∃ Gi : Fin m → Subgroup (Equiv.Perm V),
      (∀ i, Gi i ≤ G) ∧
      (∀ i g, g ∈ Gi i → ∀ v, part v ≠ i → g v = v) ∧
      Subgroup.closure (⋃ i, (Gi i : Set (Equiv.Perm V))) = G ∧
      (∀ i, campbellReciprocalFactor Γ part i (Gi i))) ∨
    campbellWreathDecomposition Γ G part)

/-- The k-star and the permutation groups in Theorem 1. -/
def campbellListedStar {V : Type*} [Fintype V]
    (Γ : SimpleGraph V) (G : Subgroup (Equiv.Perm V)) : Prop :=
  ∃ (k r : ℕ) (K : Finset V) (e : V ≃ (Fin k ⊕ (Fin r × Fin (k + 1))))
    (H : Subgroup (Equiv.Perm (Fin r))),
    1 ≤ k ∧ k < Fintype.card V ∧ K.card = k ∧
    (∀ v, v ∈ K ↔ ∃ a : Fin k, e v = Sum.inl a) ∧
    (∀ u v, Γ.Adj u v ↔ u ≠ v ∧ (u ∈ K ∨ v ∈ K)) ∧
    (Even k → ∀ h ∈ H, Equiv.Perm.sign h = 1) ∧
    (∀ g : Equiv.Perm V, g ∈ G ↔
      ∃ s : Equiv.Perm (Fin k), ∃ h : H, ∃ f : Fin r → Equiv.Perm (Fin (k + 1)),
        (∀ a : Fin k, e (g (e.symm (Sum.inl a))) = Sum.inl (s a)) ∧
        (∀ (i : Fin r) (a : Fin (k + 1)),
          e (g (e.symm (Sum.inr (i, a)))) = Sum.inr (h.val i, f i a)))

def campbellListed {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) (G : Subgroup (Equiv.Perm V)) : Prop :=
  ((∀ u v, ¬ Γ.Adj u v) ∧ (∀ g ∈ G, Equiv.Perm.sign g = 1)) ∨
  ((∀ u v, u ≠ v → Γ.Adj u v) ∧ G = ⊤) ∨
  (Nonempty (Γ ≃g SimpleGraph.cycleGraph 4) ∧ (∀ g, campbellIsAut Γ g → g ∈ G)) ∨
  campbellListedStar Γ G

/-- Campbell's conjecture in Group-Graph Reciprocal Pairs, §1, p. 3. -/
def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : Subgroup (Equiv.Perm V)) [Fintype G],
    (∀ g ∈ G, campbellIsAut Γ g) →
    campbellIsReciprocal Γ G → (¬ campbellReducible Γ G) → campbellListed Γ G
