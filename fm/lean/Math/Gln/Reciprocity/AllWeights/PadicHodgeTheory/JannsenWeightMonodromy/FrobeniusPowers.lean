import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.PurityDefs

open Matrix

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {k n : Type} [Field k] [Fintype n] [DecidableEq n]

namespace Power

open Module Polynomial

theorem maxGenEigenspace_le_pow {V : Type} [AddCommGroup V] [Module k V] (f : End k V) (α : k) (m : ℕ) :
    f.maxGenEigenspace α ≤ (f ^ m).maxGenEigenspace (α ^ m) := by
  intro x hx
  rw [End.mem_maxGenEigenspace] at hx ⊢
  obtain ⟨j, hj⟩ := hx
  obtain ⟨P, hP⟩ := sub_dvd_pow_sub_pow (X : k[X]) (C α) m
  have h : ((X : k[X]) ^ m - C α ^ m) ^ j = P ^ j * (X - C α) ^ j := by rw [hP, mul_pow, mul_comm]
  have h2 := congrArg (aeval f) h
  simp only [map_pow, map_sub, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, _root_.smul_pow, one_pow] at h2
  exact ⟨j, by rw [h2, End.mul_apply, hj, map_zero]⟩

theorem biSup_pow [IsAlgClosed k] {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (f : End k V) (m : ℕ)
    (S T : Set k) (h : ∀ α, α ^ m ∈ T ↔ α ∈ S) :
    ⨆ α ∈ S, f.maxGenEigenspace α = ⨆ β ∈ T, (f ^ m).maxGenEigenspace β := by
  have key : ∀ S T : Set k, (∀ α ∈ S, α ^ m ∈ T) →
      ⨆ α ∈ S, f.maxGenEigenspace α ≤ ⨆ β ∈ T, (f ^ m).maxGenEigenspace β := fun S T h =>
    iSup₂_le fun α hα => (maxGenEigenspace_le_pow f α m).trans
      (le_iSup₂_of_le (f := fun β (_ : β ∈ T) => (f ^ m).maxGenEigenspace β) (α ^ m) (h α hα) le_rfl)
  refine eq_of_le_of_inf_le_of_le_sup (z := ⨆ α ∈ Sᶜ, f.maxGenEigenspace α) (key S T fun α hα => (h α).2 hα) ?_ ?_
  · have hd := (f ^ m).independent_maxGenEigenspace.disjoint_biSup_biSup (s := T) (t := Tᶜ) disjoint_compl_right
    exact (hd.mono_right (key Sᶜ Tᶜ fun α hα hT => hα ((h α).1 hT))).le_bot.trans bot_le
  · rw [← iSup_union, Set.union_compl_self, iSup_univ, End.iSup_maxGenEigenspace_eq_top]
    exact le_top

theorem weightPart_pow [IsAlgClosed k] (A : Matrix n n k) {Q m : ℕ} (hm : m ≠ 0) (s : ℤ) :
    ReciprocityAllWeights.WeightMonodromy₂.weightPart (A ^ m) (Q ^ m) s = ReciprocityAllWeights.WeightMonodromy₂.weightPart A Q s := by
  have hA : (A ^ m).mulVecLin = (A.mulVecLin : End k (n → k)) ^ m := Matrix.toLin'_pow A m
  unfold ReciprocityAllWeights.WeightMonodromy₂.weightPart
  rw [hA]
  refine (biSup_pow _ m _ _ fun α => ?_).symm
  refine forall_congr' fun e => ?_
  have h1 : ‖e (α ^ m)‖ ^ 2 = (‖e α‖ ^ 2) ^ m := by rw [map_pow, norm_pow, ← pow_mul, ← pow_mul, mul_comm]
  have h2 : (((Q ^ m : ℕ) : ℝ)) ^ s = ((Q : ℝ) ^ s) ^ m := by
    rw [Nat.cast_pow, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]
  rw [h1, h2]
  exact pow_left_inj₀ (by positivity) (by positivity) hm

end Power

theorem isPure_pow_iff [IsAlgClosed k] (A N : Matrix n n k) {Q m : ℕ} (hQ : 0 < Q) (hm : m ≠ 0) (w : ℤ) :
    ReciprocityAllWeights.WeightMonodromy₂.IsPure (A ^ m) N (Q ^ m) w ↔ ReciprocityAllWeights.WeightMonodromy₂.IsPure A N Q w := by
  have _ := hQ
  simp only [ReciprocityAllWeights.WeightMonodromy₂.IsPure, Power.weightPart_pow A hm]

theorem isNilpotent_of_rel [CharZero k] {A N : Matrix n n k} (unit : IsUnit A) {q : ℕ} (hq : 1 < q) (rel : N * A = (q : k) • (A * N)) :
    IsNilpotent N := by
  obtain ⟨u, rfl⟩ := unit
  by_contra hN
  have hne : ∀ i : ℕ, N ^ i ≠ 0 := fun i hi => hN ⟨i, hi⟩
  have hpow : ∀ i : ℕ, N ^ i * (u : Matrix n n k) = (q : k) ^ i • ((u : Matrix n n k) * N ^ i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, mul_assoc, rel, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ']
  let f : Module.End k (Matrix n n k) :=
    (LinearMap.mulLeft k ((u⁻¹ : (Matrix n n k)ˣ) : Matrix n n k)).comp (LinearMap.mulRight k (u : Matrix n n k))
  have hinj : Function.Injective fun i : ℕ => (q : k) ^ i := by
    intro i j hij
    have : q ^ i = q ^ j := by
      have h : ((q ^ i : ℕ) : k) = ((q ^ j : ℕ) : k) := by simpa using hij
      exact_mod_cast h
    exact Nat.pow_right_injective hq this
  refine Module.Finite.not_linearIndependent_of_infinite (R := k) (fun i : ℕ => N ^ i)
    (f.eigenvectors_linearIndependent' _ hinj _ fun i => ⟨?_, hne i⟩)
  rw [Module.End.mem_eigenspace_iff]
  show ((u⁻¹ : (Matrix n n k)ˣ) : Matrix n n k) * (N ^ i * (u : Matrix n n k)) = _
  rw [hpow, mul_smul_comm, Units.inv_mul_cancel_left]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
