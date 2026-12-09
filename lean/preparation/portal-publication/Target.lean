import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-- The suffix of length p * k consists of k copies of the suffix of length p. -/
def GijswijtMerge.IsCurlAt (s : List ℕ) (p k : ℕ) : Prop :=
  0 < p ∧ p * k ≤ s.length ∧
    s.drop (s.length - p * k) = (List.replicate k (s.drop (s.length - p))).flatten

instance (s : List ℕ) (p k : ℕ) : Decidable (GijswijtMerge.IsCurlAt s p k) := by
  unfold GijswijtMerge.IsCurlAt
  infer_instance

/-- A nonempty suffix block repeats k times at the tail of s. -/
def GijswijtMerge.IsCurl (s : List ℕ) (k : ℕ) : Prop :=
  ∃ p ≤ s.length, GijswijtMerge.IsCurlAt s p k

instance (s : List ℕ) (k : ℕ) : Decidable (GijswijtMerge.IsCurl s k) := by
  unfold GijswijtMerge.IsCurl
  infer_instance

/-- The curling number. The value 1 on the empty list is a convention. -/
def GijswijtMerge.cn (s : List ℕ) : ℕ :=
  max 1 (((Finset.range (s.length + 1)).filter (fun k => 1 ≤ k ∧ GijswijtMerge.IsCurl s k)).sup id)

/-- Append the current curling number. -/
def GijswijtMerge.step (s : List ℕ) : List ℕ :=
  s ++ [GijswijtMerge.cn s]

/-- The list after t steps from the seed s. -/
def GijswijtMerge.iter : ℕ → List ℕ → List ℕ
  | 0, s => s
  | (t + 1), s => GijswijtMerge.step (GijswijtMerge.iter t s)

/-- The zero-based n-th term of the infinite continuation of s. -/
def GijswijtMerge.term (s : List ℕ) (n : ℕ) : ℕ :=
  (GijswijtMerge.iter (n + 1) s).getD n 0

/-- Gijswijt's sequence starts from the seed [1]. -/
abbrev GijswijtMerge.G (n : ℕ) : ℕ :=
  GijswijtMerge.term [1] n

/-- Question 12, for the seeds newly allowed by the proposed weakening of Theorem 23. -/
def wishpool_target_prop : Prop :=
  ∀ (s : List ℕ) (t : ℕ),
    1 ∈ s →
    s.getLast? ≠ some 1 →
    GijswijtMerge.cn (GijswijtMerge.iter t s) = 1 →
    (∀ r, r < t → GijswijtMerge.cn (GijswijtMerge.iter r s) ≠ 1) →
    ∀ m, GijswijtMerge.term s (s.length + t + m) = GijswijtMerge.G m
