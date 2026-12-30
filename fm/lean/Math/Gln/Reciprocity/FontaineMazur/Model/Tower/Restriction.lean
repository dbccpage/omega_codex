import Gln.AutomorphicForms.EigenvalueOneQuarter.Model.ProfileLaw

noncomputable section

open NumberField IsDedekindDomain Filter Topology ProfileModel RankModule MetricLattice

namespace FontaineMazurTheory.Model

variable {K F H : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Field H] [NumberField H]

theorem exists_restriction (σ : K →+* F) {Y : AdelicModel F} (good : IsGood Y) :
    ∃ X : AdelicModel K, IsGood X ∧ Extends σ X Y := by
  obtain ⟨G, D, _, _, dims, acts, evals⟩ := exists_gaussian (fun _ : Unit => σ) (pure ())
    (fun _ => Y.toGaussianModel) () (fun _ => good.dims) fun _ _ _ => rfl
  choose L lengths frames lim using exists_local _ _ _ (fun _ : Unit => Y.lattices) D acts evals
    (fun _ => good.lengths) fun _ => good.frames
  have a {ι : Type} [Fintype ι] (φ : Formula K ι) :
      dim ((φ.map σ).eval Y.toGaussianModel) = dim (φ.eval G) :=
    tendsto_nhds_unique tendsto_const_nhds (D.tendsto (evals φ))
  have b (𝔭) {ι : Type} [Fintype ι] (E : Expr K ι) :
      total σ Y.lattices 𝔭 E = 𝔭.normalizedLogNorm * val (E.eval (L 𝔭)) :=
    tendsto_nhds_unique tendsto_const_nhds (lim 𝔭 E)
  obtain ⟨θ, prices, c⟩ := exists_restrict (Λ := L) a b good.prices
  obtain ⟨d, fixed, rfl⟩ := exists_degree prices
  exact ⟨{ toGaussianModel := G, lattices := L, lattice_step_mem_uIcc := (frames · 1), degree := d
           deg_action := fixed }, ⟨dims, lengths, frames, prices⟩, a, b, fun φ => (c φ).symm⟩

theorem extends_comp {σ : K →+* F} {τ : F →+* H} {X Y Z} (h : Extends σ X Y) (h' : Extends τ Y Z) :
    Extends (τ.comp σ) X Z where
  a φ := by rw [← Formula.map_map, h'.a, h.a]
  b 𝔭 _ _ E := by
    rw [total_comp, ← h.b]
    exact Finset.sum_congr rfl fun 𝔓 _ => h'.b 𝔓 _
  c φ := by rw [← Formula.map_map, h'.c, h.c]

theorem exists_fields (Ω : Type) [Field Ω] [CharZero Ω] (algebraic : Algebra.IsAlgebraic ℚ Ω) :
    ∃ F : ℕ → Fields Ω, Monotone F ∧ ∀ {K : Type} [Field K] [NumberField K] (σ : K →+* Ω),
      ∃ k, ∀ x, σ x ∈ (F k).1 := by
  have : Countable Ω := Set.countable_univ_iff.1 <|
    (Algebraic.countable ℚ Ω).mono fun x _ => algebraic.isAlgebraic x
  obtain ⟨e, onto⟩ := exists_surjective_nat Ω
  refine ⟨fun k => ⟨.adjoin ℚ (e '' Set.Iic k), IntermediateField.finiteDimensional_adjoin
    fun x _ => (algebraic.isAlgebraic x).isIntegral⟩,
    fun k l le => IntermediateField.adjoin.mono _ _ _ (Set.image_mono (Set.Iic_subset_Iic.2 le)),
    fun {K} _ _ σ => ?_⟩
  let b := Module.finBasis ℚ K
  choose n hn using fun i => onto (σ (b i))
  refine ⟨Finset.univ.sup n, fun x => ?_⟩
  rw [← b.sum_repr x, map_sum]
  refine sum_mem fun i hi => ?_
  rw [map_rat_smul]
  have mem : σ (b i) ∈ e '' Set.Iic (Finset.univ.sup n) := ⟨n i, Set.mem_Iic.2 (Finset.le_sup hi), hn i⟩
  exact IntermediateField.smul_mem _ (IntermediateField.subset_adjoin ℚ _ mem)

theorem exists_models (Ω : Type) [Field Ω] [CharZero Ω] (algebraic : Algebra.IsAlgebraic ℚ Ω) :
    ∃ (F : ℕ → Type) (_ : ∀ k, Field (F k)) (_ : ∀ k, NumberField (F k)) (emb : ∀ k, F k →+* Ω)
      (Y : ∀ k, AdelicModel (F k)), (∀ k, IsGood (Y k)) ∧
      ∀ {K : Type} [Field K] [NumberField K] (σ : K →+* Ω), ∃ X : AdelicModel K, IsGood X ∧
        ∀ᶠ k in atTop, ∃ τ : K →+* F k, (emb k).comp τ = σ ∧ Extends τ X (Y k) := by
  obtain ⟨F, mono, exhaust⟩ := exists_fields Ω algebraic
  obtain ⟨A, good, compatible⟩ := proposition_one Ω
  refine ⟨fun k => (F k).1, inferInstance, inferInstance, fun k => algebraMap _ Ω, fun k => A (F k),
    fun k => good _, fun σ => ?_⟩
  obtain ⟨n, mem⟩ := exhaust σ
  obtain ⟨X, hX, h⟩ := exists_restriction (σ.codRestrict (F n).1 mem) (good (F n))
  refine ⟨X, hX, (eventually_ge_atTop n).mono fun k le => ⟨_, ?_, extends_comp h (compatible _ _ (mono le))⟩⟩
  rfl

end FontaineMazurTheory.Model
