import Mathlib

theorem ReciprocityAllWeights.LocalGlobalCompatibility.exists_glue {k B n : Type} [CommRing k] [CommRing B] [Algebra k B] [Fintype n] [DecidableEq n] (S : Subalgebra k B)
    {Good : Matrix n n B → Prop} (add : ∀ Y Z, Good Y → Good Z → Good (Y + Z)) (smul : ∀ c ∈ S, ∀ Z, Good Z → Good (c • Z))
    {η : ℕ → B} (mem : ∀ a, η a ∈ S) (idem : ∀ a, η a * η a = η a) (top : ∀ J : Ideal B, (∀ a, η a ∈ J) → 1 ∈ J)
    (part : ∀ a, ∃ Z Z', Good Z ∧ Z * Z' = η a • (1 : Matrix n n B)) : ∃ Z Z', Good Z ∧ Z * Z' = 1 := by
  obtain ⟨π, zero, succ⟩ : ∃ π : ℕ → B, π 0 = 1 ∧ ∀ d, π (d + 1) = π d * (1 - η d) :=
    ⟨fun d => ∏ a ∈ Finset.range d, (1 - η a), Finset.prod_range_zero _, fun d => Finset.prod_range_succ ..⟩
  have step (d) : π d ∈ S ∧ π d * π d = π d ∧ ∃ Z Z', Good Z ∧ Z * Z' = (1 - π d) • (1 : Matrix n n B) := by
    induction d with
    | zero =>
      obtain ⟨Z, -, good, -⟩ := part 0
      exact ⟨zero ▸ one_mem S, by simp [zero], Z, 0, good, by simp [zero]⟩
    | succ d ih =>
      obtain ⟨m, sq, Y, Y', good, eq⟩ := ih
      obtain ⟨Z, Z', good', eq'⟩ := part d
      refine ⟨succ d ▸ mul_mem m (sub_mem (one_mem S) (mem d)), ?_, (1 - π d) • Y + π d • Z, (1 - π d) • Y' + π d • Z',
        add _ _ (smul _ (sub_mem (one_mem S) m) _ good) (smul _ m _ good'), ?_⟩
      · rw [succ]
        linear_combination (1 - η d) ^ 2 * sq + π d * idem d
      have cross : (1 - π d) * π d = 0 := by linear_combination -sq
      simp only [add_mul, mul_add, smul_mul_smul_comm, eq, eq', cross, mul_comm (π d) (1 - π d), zero_smul, add_zero, zero_add, smul_smul,
        ← add_smul]
      congr 1
      rw [succ]
      linear_combination (2 - π d + η d) * sq
  have mono {x : B} {d d'} (le : d ≤ d') (h : x * π d = 0) : x * π d' = 0 := by
    induction le with
    | refl => exact h
    | step _ ih => rw [succ, ← mul_assoc, ih, zero_mul]
  obtain ⟨d, hd⟩ := top
    { carrier := {x | ∃ d, x * π d = 0}
      add_mem' := fun ⟨d, h⟩ ⟨d', h'⟩ => ⟨max d d', by rw [add_mul, mono (le_max_left ..) h, mono (le_max_right ..) h', add_zero]⟩
      zero_mem' := ⟨0, zero_mul _⟩
      smul_mem' := fun c x ⟨d, h⟩ => ⟨d, by rw [smul_eq_mul, mul_assoc, h, mul_zero]⟩ }
    fun a => ⟨a + 1, by rw [succ]; linear_combination -π a * idem a⟩
  rw [one_mul] at hd
  simpa [hd] using (step d).2.2
