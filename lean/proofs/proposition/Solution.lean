-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.ReciprocalPairs.GroupGraphReciprocalRefutation

open D5.S3.Combinatorics.ReciprocalPairs.GroupGraphReciprocalRefutation (Reducible Listed claim result)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro conjecture
  unfold wishpool_target_prop at conjecture
  apply result
  unfold claim
  intro V instV instEq Γ instAdj G instG hAut hReciprocal hIrreducible
  change ¬ Reducible Γ G at hIrreducible
  change Listed Γ G
  have sourceIrreducible : ¬ campbellReducible Γ G := by
    intro decomposition
    apply hIrreducible
    unfold Reducible
    unfold campbellReducible at decomposition
    obtain ⟨m, hm, part, surjective, noCrossEdges, product | wreath⟩ := decomposition
    · obtain ⟨Gi, hle, supported, generates, _⟩ := product
      exact ⟨m, hm, part, surjective, noCrossEdges, Or.inl ⟨Gi, hle, supported, generates⟩⟩
    · unfold campbellWreathDecomposition at wreath
      obtain ⟨W, Δ, iso, B, H, hAutB, action⟩ := wreath
      exact ⟨m, hm, part, surjective, noCrossEdges,
        Or.inr (fun i j => ⟨(iso i).trans (iso j).symm⟩)⟩
  have listed := @conjecture V instV instEq Γ instAdj G instG hAut hReciprocal sourceIrreducible
  unfold campbellListed at listed
  unfold Listed
  rcases listed with nullGraph | completeGraph | fourCycle | star
  · exact Or.inl nullGraph.1
  · exact Or.inr (Or.inl completeGraph.1)
  · exact Or.inr (Or.inr (Or.inl fourCycle.1))
  · unfold campbellListedStar at star
    obtain ⟨k, r, K, e, H, hk, hkn, hcard, hcentre, hadj, hparity, haction⟩ := star
    exact Or.inr (Or.inr (Or.inr ⟨k, hk, hkn, K, hcard, hadj⟩))
