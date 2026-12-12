import Target

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  let reachable (l height : ℕ) : Set (ℕ × ℕ) :=
    Nat.rec (motive := fun _ => Set (ℕ × ℕ))
      {p | p = (l, 1)}
      (fun _ previous =>
        {p | p ∈ previous ∨
          ∃ a ∈ previous, ∃ b ∈ previous,
            p = (a.1 + b.1, a.2 + b.2) ∨ p = (a.1 * b.1, a.2 + b.2)})
      height
  have leaf : (8, 1) ∈ reachable 8 0 := rfl
  have leaf1 : (8, 1) ∈ reachable 8 1 := Or.inl leaf
  have sq : (64, 2) ∈ reachable 8 1 :=
    Or.inr ⟨(8, 1), leaf, (8, 1), leaf, Or.inr rfl⟩
  have sum : (72, 3) ∈ reachable 8 2 :=
    Or.inr ⟨(64, 2), sq, (8, 1), leaf1, Or.inl rfl⟩
  have leaf2 : (8, 1) ∈ reachable 8 2 := Or.inl leaf1
  have repr : (576, 4) ∈ reachable 8 3 :=
    Or.inr ⟨(8, 1), leaf2, (72, 3), sum, Or.inr rfl⟩
  have predicted := (h 8 (by decide) (by decide)).1 2 (by decide)
  have bound := predicted.2 (show 4 ∈ {k | ∃ height, (576, k) ∈ reachable 8 height} from ⟨3, repr⟩)
  exact (by decide : ¬ (6 : ℕ) ≤ 4) bound
