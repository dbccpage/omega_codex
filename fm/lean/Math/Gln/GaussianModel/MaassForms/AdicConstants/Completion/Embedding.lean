import Gln.GaussianModel.MaassForms.AdicConstants.Completion.PadicMatrices
import Gln.GaussianModel.MaassForms.AdicConstants.Completion.FiniteExtension

noncomputable section
namespace Maass.Adic
open Filter GaussianFoundations GaussianFoundations.Galois Module Scalars
open scoped TensorProduct

private theorem exists_idempotent {F K E J : Type} [Field F] [NumberField F] [Field K] [CharZero K] [Field E] [Algebra K E] [Fintype J] (b : Basis J ℚ F) (f : F →+* E) :
    ∃ ε : J → K, ∑ t, ε t • f (b t) = 1 ∧ ∀ j, ∃ ψ : E →ₗ[K] K, ∀ x, ψ (f x) = ∑ t, ε t * b.repr (b t * x) j := by
  have := charZero_of_injective_algebraMap (algebraMap K E).injective
  have := Algebra.FormallyUnramified.of_isSeparable ℚ F
  have := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[ℚ] F)
  have := IsArtinianRing.of_finite K (K ⊗[ℚ] F)
  have := IsArtinianRing.isSemisimpleRing_of_isReduced (K ⊗[ℚ] F)
  let π := Algebra.TensorProduct.lift (Algebra.ofId K E) f.toRatAlgHom fun _ _ => .all ..
  obtain ⟨p, i, e⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (RingHom.ker π)
  obtain ⟨ε, s⟩ : ∃ ε : J → K, ∑ t, ε t • b.baseChange K t = 1 - p := ⟨_, Basis.sum_repr ..⟩
  refine ⟨ε, ?_, fun j => ?_⟩
  · have := congrArg π s
    rw [map_sub, show π p = 0 from e.ge (Ideal.mem_span_singleton_self p)] at this
    simpa [π] using this
  obtain ⟨ψ, h⟩ : (b.baseChange K).coord j ∘ₗ .mulLeft K (1 - p) ∈ LinearMap.range π.toLinearMap.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro x m
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 (e.le m)
    simp [← mul_assoc, i.one_sub_mul_self]
  exact ⟨ψ, fun x => by simpa [π, ← s, Finset.sum_mul] using LinearMap.congr_fun h (1 ⊗ₜ x)⟩

variable {τ : Scale} {𝒱 : Ultrafilter ℕ} {ι : τ.outer 𝒱 → Type} {L k : Lin} [World L] [Tensor k] {F E J : Type} [Field F] [NumberField F] [Fintype J]
  {ℓ : ℕ} [Fact ℓ.Prime] [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] [IsUltrametricDist E] (free : (𝒱 : Filter ℕ) ≤ atTop)
  {f : F →+* E} {a : ∀ i, Matrix (ι i) (ι i) F}
include free

variable (ℓ) in
private theorem exists_cutoff (b : Basis J ℚ F) (l : Levelwise a) (h : Bounded fun i => (a i).map f) :
    ∃ w : τ.outer 𝒱 → F, Levelwise (asMatrix w) ∧ (∀ C, ∀ᶠ i : ℕ × τ in (τ.outer 𝒱).𝒰, ‖f (w i) - 1‖ ≤ Real.exp (C * τ.N i.2)) ∧ ∀ j,
      (Bounded fun i => ((asMatrix w i).map (b.coord j)).map (algebraMap ℚ ℚ_[ℓ])) ∧ Bounded fun i => ((w i • a i).map (b.coord j)).map (algebraMap ℚ ℚ_[ℓ]) := by
  obtain ⟨ε, one, lin⟩ := exists_idempotent (K := ℚ_[ℓ]) b f
  let P {ι : τ.outer 𝒱 → Type} (a : ∀ i, Matrix (ι i) (ι i) F) (m : ℕ) (r : ℝ) :=
    ∀ j t, ∀ᶠ i in τ.𝒰, ∀ u v, ‖(b.repr (b t * a (m, i) u v) j : ℚ_[ℓ])‖ ≤ Real.exp (r * τ.N i)
  have big {ι : τ.outer 𝒱 → Type} {a : ∀ i, Matrix (ι i) (ι i) F} (l : Levelwise a) (m) : ∀ᶠ r in atTop, P a m r :=
    eventually_all.2 fun j => eventually_all.2 fun t => ((((l m).const_smul (b t)).coord (b.coord j)).bounded ℓ).eventually
  choose r large p p' using fun m : ℕ => ((eventually_ge_atTop (m + 1 : ℝ)).and ((big l m).and (big (a := asMatrix fun _ => 1) (fun _ => .const 1) m))).exists
  choose φ _ adm near using fun m => exists_approx ℓ τ (r m)
  have near : ∀ᶠ i : ℕ × τ in (τ.outer 𝒱).𝒰, ∀ t, ‖φ i.1 i.2 (ε t) - ε t‖ ≤ Real.exp (-r i.1 * τ.N i.2) :=
    eventually_all.2 fun t => ((τ.outer 𝒱).tendsto_cast.eventually_ge_atTop ‖ε t‖).mono fun i l => near _ _ _ <| by
      grw [← large, ← Real.add_one_le_exp, l]; dsimp only; nlinarith [i.1.cast_nonneg (α := ℝ), (τ.N i.2).cast_nonneg (α := ℝ)]
  let w (i : τ.outer 𝒱) := ∑ t, φ i.1 i.2 (ε t) • b t
  have bounded {ι : τ.outer 𝒱 → Type} {a : ∀ i, Matrix (ι i) (ι i) F} (p : ∀ m, P a m (r m)) (h : Bounded fun i => (a i).map f) (j) :
      Bounded fun i => ((w i • a i).map (b.coord j)).map (algebraMap ℚ ℚ_[ℓ]) := by
    obtain ⟨ψ, e⟩ := lin j
    refine ((h.linear ψ.toContinuousLinearMap).add (b := fun i : τ.outer 𝒱 => .of fun u v => ∑ t, (φ i.1 i.2 (ε t) - ε t) * b.repr (b t * a i u v) j) ⟨0, ?_⟩).congr
      (.of_forall fun i => by ext; simp [w, e, sub_mul, Finset.sum_mul])
    filter_upwards [near, (Scale.eventually_outer (p := fun i => ∀ t u v, ‖(b.repr (b t * a i u v) j : ℚ_[ℓ])‖ ≤ Real.exp (r i.1 * τ.N i.2))).2
      (.of_forall fun m => eventually_all.2 (p m j))] with i n p u v
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_nonneg _) fun t _ => by grw [norm_mul, n, p, ← Real.exp_add]; simp
  refine ⟨w, fun m => ?_, fun C => ?_, fun j => ⟨(bounded p' (bounded_scalar (f 1)) j).congr (.of_forall fun _ => by congr 2; ext; exact mul_one _), bounded p h j⟩⟩
  · exact (Admissible.sum (s := .univ) fun t _ => ((adm m fun _ => .of fun _ _ : Unit => ε t).map (algebraMap ℚ F)).const_smul (b t)).congr
      (.of_forall fun i => by ext; simp [w, Matrix.sum_apply, Rat.smul_def, mul_comm])
  have : ∀ᶠ i : ℕ × τ in (τ.outer 𝒱).𝒰, -C ≤ i.1 :=
    Scale.eventually_outer.2 (((tendsto_natCast_atTop_atTop.mono_left free).eventually_ge_atTop _).mono fun _ l => .of_forall fun _ => l)
  filter_upwards [near, this, eventually_all.2 fun t => exists_norm_le_exp (τ.outer 𝒱) (.toSpanSingleton ℚ_[ℓ] (f (b t)))] with i n c s
  rw [show f (w i) - 1 = ∑ t, (φ i.1 i.2 (ε t) - ε t) • f (b t) by rw [← one]; simp [w, Algebra.smul_def, sub_mul]]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_nonneg _) fun t _ => (s t _ _ (n t)).trans ?_
  rw [← Real.exp_add, ← add_mul]; gcongr; linarith [large i.1]

variable {𝓦 : Matrices τ ℚ Admissible L} {𝓜 : Matrices τ F Admissible L} {hat : Point (FieldUltrapower 𝒱 L) k} {𝓑 : Adic (τ.outer 𝒱) E k}

theorem reduces_of_rational (pure : ∀ {ι : τ.outer 𝒱 → Type} (R : Chart ι) (c : F) {a}, Levelwise a → (Bounded fun i => (a i).map (algebraMap ℚ ℚ_[ℓ])) →
      Reduces hat (levels 𝓜 R fun i => c • (a i).map (algebraMap ℚ F)) (𝓑.act (R.kernel fun i => f c • ((a i).map (algebraMap ℚ ℚ_[ℓ])).map (algebraMap _ E))))
    (R : Chart ι) (l : Levelwise a) (h : Bounded fun i => (a i).map f) : Reduces hat (levels 𝓜 R a) (𝓑.act (R.kernel fun i => (a i).map f)) := by
  let b := finBasis ℚ F
  have key {ι : τ.outer 𝒱 → Type} (R : Chart ι) {a} (l : Levelwise a) (h : ∀ j, Bounded fun i => ((a i).map (b.coord j)).map (algebraMap ℚ ℚ_[ℓ])) :
      Levelwise a ∧ (Bounded fun i => (a i).map f) ∧ Reduces hat (levels 𝓜 R a) (𝓑.act (R.kernel fun i => (a i).map f)) := by
    rw [← show ∑ j, (fun i => b j • ((a i).map (b.coord j)).map (algebraMap ℚ F)) = a by
      ext i u v; simpa [Matrix.sum_apply, Algebra.smul_def, mul_comm] using b.sum_repr (a i u v)]
    refine Finset.sum_induction_nonempty _ (fun a => Levelwise a ∧ (Bounded fun i => (a i).map f) ∧ Reduces hat (levels 𝓜 R a) (𝓑.act (R.kernel fun i => (a i).map f)))
      (fun a a' ⟨l, h, r⟩ ⟨l', h', r'⟩ => ?_) (Finset.univ_nonempty_iff.2 b.index_nonempty) fun j _ => ?_
    · simp only [Pi.add_apply, Matrix.map_add _ f.map_add, 𝓑.act_add R h h']
      exact ⟨fun m => (l m).add (l' m), h.add h', (r.add r').congr fun m => (𝓜.act_add _ (l m) (l' m)).symm⟩
    · have (i) (a : Matrix (ι i) (ι i) ℚ) : (b j • a.map (algebraMap ℚ F)).map f = f (b j) • (a.map (algebraMap ℚ ℚ_[ℓ])).map (algebraMap _ E) := by ext; simp
      simp only [this]
      exact ⟨fun m => (((l m).coord _).map _).const_smul _, (h j).smul_map _, pure R _ (fun m => (l m).coord _) (h j)⟩
  obtain ⟨w, lw, near, c⟩ := exists_cutoff ℓ free b l h
  obtain ⟨-, bw, r⟩ := key (.unit _) lw fun j => (c j).1
  have one : 𝓑.act ((Chart.unit _).kernel fun i => (asMatrix w i).map f) = 1 := by
    have := 𝓑.act_add (.unit _) (bw.sub .one) Bounded.one
    rwa [𝓑.act_null (a := fun i => (asMatrix w i).map f - 1) _ fun C => (near C).mono (by simp), 𝓑.act_unit, zero_add, funext fun _ => sub_add_cancel ..] at this
  refine Reduces.cancel ?_ r (by simp [one])
  convert (key R (a := fun i => w i • a i) (fun m => (lw m).smul (l m)) fun j => (c j).2).2.2 using 1
  · funext m
    exact ((𝓜.act_scalar_smul _ (lw m) (l m)).trans (commute_of_on (by simpa using! 𝓜.on_act (.unit τ) (lw m)) _)).symm
  · rw [one, mul_one, ← one_mul (𝓑.act _), ← one]
    exact (𝓑.act_scalar_smul R (c := fun i => f (w i)) bw h).symm.trans (by congr 2; ext; simp)

end Maass.Adic
