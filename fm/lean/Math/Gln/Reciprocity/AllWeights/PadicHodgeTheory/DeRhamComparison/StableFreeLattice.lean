import Mathlib

noncomputable section

open TensorProduct Filter Topology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

theorem StableFreeLattice.exists_kill_torsion (T : Type) [AddCommGroup T] [Module ℤ_[p] T] [Module.Finite ℤ_[p] T] :
    ∃ c : ℤ_[p], c ≠ 0 ∧ ∀ (a : ℤ_[p]) (t : T), a ≠ 0 → a • t = 0 → c • t = 0 := by
  obtain ⟨c, h1, h2⟩ := Submodule.annihilator_top_inter_nonZeroDivisors (Submodule.torsion_isTorsion (R := ℤ_[p]) (M := T))
  refine ⟨c, nonZeroDivisors.ne_zero h2, fun a t ha h => ?_⟩
  exact congrArg Subtype.val (Submodule.mem_annihilator.1 h1 ⟨t, ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, h⟩ trivial)

theorem StableFreeLattice.bijective_baseChange {L T : Type} [AddCommGroup L] [Module ℤ_[p] L] [AddCommGroup T] [Module ℤ_[p] T] {c : ℤ_[p]} (hc : c ≠ 0)
    (i : L →ₗ[ℤ_[p]] T) (j : T →ₗ[ℤ_[p]] L) (ij : i ∘ₗ j = c • LinearMap.id) (ji : j ∘ₗ i = c • LinearMap.id) :
    Function.Bijective (i.baseChange ℚ_[p]) := by
  have hc' : algebraMap ℤ_[p] ℚ_[p] c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hc
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have : (j ∘ₗ i).baseChange ℚ_[p] x = 0 := by rw [LinearMap.baseChange_comp, LinearMap.comp_apply, hx, map_zero]
    rw [ji, LinearMap.baseChange_smul, LinearMap.baseChange_id, LinearMap.smul_apply, LinearMap.id_apply, ← algebraMap_smul ℚ_[p]] at this
    exact (smul_eq_zero.1 this).resolve_left hc'
  · intro y
    refine ⟨j.baseChange ℚ_[p] ((algebraMap ℤ_[p] ℚ_[p] c)⁻¹ • y), ?_⟩
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ij, LinearMap.baseChange_smul, LinearMap.baseChange_id, LinearMap.smul_apply,
      LinearMap.id_apply, ← algebraMap_smul ℚ_[p], smul_inv_smul₀ hc']

theorem StableFreeLattice.continuous_of_level {Γ ι : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Fintype ι] [DecidableEq ι]
    (ρ : Γ →* Matrix ι ι ℤ_[p]) (h : ∀ n : ℕ, ∀ᶠ g in 𝓝 1, ∀ a l, (p : ℤ_[p]) ^ n ∣ ρ g a l - ρ 1 a l) : Continuous ρ := by
  refine continuous_of_continuousAt_one ρ (continuousAt_pi.2 fun a => continuousAt_pi.2 fun l => ?_)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
  filter_upwards [h n] with g hg
  rw [dist_eq_norm]
  exact ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).2 (Ideal.mem_span_singleton.2 (hg a l))).trans_lt hn

theorem exists_lattice {Γ T : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [AddCommGroup T] [Module ℤ_[p] T]
    [Module.Finite ℤ_[p] T] (act : Γ →* Module.End ℤ_[p] T)
    (level : ∀ n : ℕ, ∀ᶠ g in 𝓝 1, ∀ t, ∃ s, act g t - t = (p : ℤ_[p]) ^ n • s) :
    ∃ (r : ℕ) (x : Fin r → T) (ρ : Γ →* Matrix (Fin r) (Fin r) ℤ_[p]) (b : Module.Basis (Fin r) ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] T)),
      LinearIndependent ℤ_[p] x ∧ Continuous ρ ∧ (∀ g l, act g (x l) = ∑ a, ρ g a l • x a) ∧
      ∀ g, LinearMap.toMatrix b b ((act g).baseChange ℚ_[p]) = (ρ g).map (algebraMap ℤ_[p] ℚ_[p]) := by
  obtain ⟨c, hc, kill⟩ := StableFreeLattice.exists_kill_torsion (p := p) T
  let μ : T →ₗ[ℤ_[p]] T := c • LinearMap.id
  let L : Submodule ℤ_[p] T := LinearMap.range μ
  haveI : Module.IsTorsionFree ℤ_[p] L := .of_smul_eq_zero fun a y h => by
    by_cases ha : a = 0
    · exact .inl ha
    · obtain ⟨_, t, rfl⟩ := y
      exact .inr (Subtype.ext (kill (a * c) t (mul_ne_zero ha hc) ((mul_smul a c t).trans (congrArg Subtype.val h))))
  have st : ∀ g, ∀ y ∈ L, act g y ∈ L := by
    rintro g _ ⟨t, rfl⟩
    exact ⟨act g t, ((act g).map_smul c t).symm⟩
  let e := Module.finBasis ℤ_[p] L
  let r : Γ →* Module.End ℤ_[p] L :=
    { toFun g := (act g).restrict (st g)
      map_one' := by ext y; simp
      map_mul' a b := by ext y; simp }
  let ρ : Γ →* Matrix _ _ ℤ_[p] := (LinearMap.toMatrixAlgEquiv e).toMulEquiv.toMonoidHom.comp r
  have hρ : ∀ g a l, ρ g a l = e.repr (r g (e l)) a := fun g a l => LinearMap.toMatrixAlgEquiv_apply e (r g) a l
  have hx : ∀ g l, act g (e l) = ∑ a, ρ g a l • (e a : T) := fun g l => by
    have := congrArg L.subtype (e.sum_repr (r g (e l)))
    simp only [map_sum, map_smul, ← hρ] at this
    exact this.symm
  have bij := StableFreeLattice.bijective_baseChange hc L.subtype μ.rangeRestrict (by ext; rfl) (by ext; rfl)
  let b := (e.baseChange ℚ_[p]).map (LinearEquiv.ofBijective _ bij)
  have hb : ∀ l, b l = 1 ⊗ₜ (e l : T) := fun l => by simp [b]
  refine ⟨_, fun l => e l, ρ, b, e.linearIndependent.map' L.subtype L.ker_subtype, StableFreeLattice.continuous_of_level ρ fun n => ?_, hx, fun g => ?_⟩
  · filter_upwards [level n] with g hg a l
    obtain ⟨t, ht⟩ := (e l).2
    obtain ⟨s, hs⟩ := hg t
    have : r g (e l) - e l = (p : ℤ_[p]) ^ n • μ.rangeRestrict s := by
      apply Subtype.ext
      change act g (e l) - e l = (p : ℤ_[p]) ^ n • c • s
      rw [← ht, smul_comm, ← hs, smul_sub, ← map_smul]
      rfl
    refine ⟨e.repr (μ.rangeRestrict s) a, ?_⟩
    rw [hρ, hρ, map_one, Module.End.one_apply, ← Finsupp.sub_apply, ← map_sub, this, map_smul, Finsupp.smul_apply, smul_eq_mul]
  · ext a l
    have : (act g).baseChange ℚ_[p] (b l) = ∑ a, algebraMap ℤ_[p] ℚ_[p] (ρ g a l) • b a := by
      simp only [hb, LinearMap.baseChange_tmul, hx, tmul_sum, tmul_smul, algebraMap_smul]
    rw [LinearMap.toMatrix_apply, this, Matrix.map_apply]
    exact congrFun (b.repr_sum_self _) a

theorem eventually_fixes {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] (S : Finset Ω) :
    ∀ᶠ g : Gal(Ω/K) in 𝓝 1, ∀ s ∈ S, g s = s :=
  (S.eventually_all).2 fun s _ => (stabilizer_isOpen_of_isIntegral (K := K) s).mem_nhds (one_mem (MulAction.stabilizer Gal(Ω/K) s))

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
