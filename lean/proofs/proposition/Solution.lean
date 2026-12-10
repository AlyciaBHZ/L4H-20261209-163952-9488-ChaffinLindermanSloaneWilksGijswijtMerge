import Target

/-! Counterexample. The seed s = [1, 2] contains a 1, its last entry is 2, and its curling
number is 1, so the tail length is t = 0 and the hypotheses hold. Its continuation is
1 2 1 1 2 1 2 ..., because 1 2 1 1 2 1 is the square of 1 2 1, so the term of index 6 is 2.
Gijswijt's sequence starts 1 1 2 1 1 2 2 2 3 ..., so G 4 = 1, and the claimed equality fails
at m = 4. The witness is the one of D5/S3/Combinatorics/ChaffinSloaneGijswijtMergeRefutation.lean
in the-omega-institute/trureturing (Apache License 2.0). -/

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have h4 := h [1, 2] 0 (by decide) (by decide) (by decide)
    (fun r hr => absurd hr (Nat.not_lt_zero r)) 4
  revert h4
  decide
