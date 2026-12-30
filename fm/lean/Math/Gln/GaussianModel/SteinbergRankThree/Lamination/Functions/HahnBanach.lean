import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.SmithNormalForm
import Gln.GaussianModel.SteinbergRankThree.Adic.OrdinaryOperatorLaws
import Gln.GaussianModel.SteinbergRankThree.Labels.TameFamilies.Bipolar
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Exponent

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Matrix
open scoped NNReal

private theorem exists_factor {O M W n : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [AddCommGroup M] [Module O M] [AddCommGroup W] [Module O W]
    [Fintype n] (k : ∀ d : O, d ≠ 0 → ∀ w : W, ∃ v, d • v = w) (B : Submodule O W) (ψ : M →ₗ[O] n → O) (φ : M →ₗ[O] W) (h : ∀ f, ψ f = 0 → φ f ∈ B) :
    ∃ q : (n → O) →ₗ[O] W, ∀ f, φ f - q (ψ f) ∈ B := by
  obtain ⟨b, d, e⟩ := Coef.exists_basis_dvd (LinearMap.range ψ)
  have (u : n) : ∃ f w, ψ f = d u • b u ∧ φ f = d u • w := by
    by_cases z : d u = 0
    · exact ⟨0, 0, by simp [z]⟩
    obtain ⟨f, a⟩ := (e (d u • b u)).2 fun v => by by_cases u = v <;> simp [*]
    exact ⟨f, (k _ z (φ f)).imp fun _ c => ⟨a, c.symm⟩⟩
  choose g w a c using this
  refine ⟨b.constr O w, fun f => ?_⟩
  choose x r using (e _).1 ⟨f, rfl⟩
  simpa [r, c, smul_smul, mul_comm] using h (f - ∑ u, x u • g u) (by simp [a, smul_smul, mul_comm (x _), ← r])

variable [Datum] {𝕜 : Coef}

private theorem exists_matrix {m n : Type} [Fintype n] {V : Type*} [AddCommGroup V] [Module 𝕜.int V] (ψ : V →ₗ[𝕜.int] n → Cl) (φ : V →ₗ[𝕜.int] m → Cl)
    {r δ : Cl} (hr : r ∈ 𝕜) (hδ : δ ∈ 𝕜) (z : δ ≠ 0) (l : ‖δ‖ ≤ ‖r‖) (b : ∀ f, ψ f ∈ 𝕜.cube n r) (k : ∀ f u, φ f u ∈ 𝕜) {C : Cl}
    (h : ∀ f, ψ f ∈ 𝕜.cube n δ → ∀ u, ‖φ f u‖ ≤ ‖C‖) :
    ∃ q : Matrix m n Cl, (∀ u v, q u v ∈ 𝕜 ∧ ‖q u v‖ * ‖δ‖ ≤ ‖C‖) ∧ ∀ f u, ‖(φ f - q *ᵥ ψ f) u‖ ≤ ‖C‖ := by
  classical
  have p : r ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 z).trans_le l)
  let χ : V × 𝕜.cube n δ →ₗ[𝕜.int] n → 𝕜.int :=
    { toFun f u := ⟨(ψ f.1 u + f.2.1 u) / r,
        have := add_mem (b f.1) (show f.2.1 ∈ 𝕜.cube n r from fun u => ⟨(f.2.2 u).1, (f.2.2 u).2.trans l⟩) u
        Coef.mem_int'.2 ⟨div_mem this.1 hr, by rw [norm_div]; exact div_le_one_of_le₀ this.2 (norm_nonneg _)⟩⟩
      map_add' f g := by ext; simp; ring
      map_smul' c f := by ext; simp only [Prod.smul_fst, map_smul]; simp [Subring.smul_def]; ring }
  obtain ⟨Q, a⟩ := exists_factor (fun d z w => ⟨d.1⁻¹ • w, smul_inv_smul₀ (a := d.1) (by simpa) w⟩) (𝕜.cube m C) χ (φ ∘ₗ .fst ..) fun f e u =>
    ⟨k _ u, h f.1 (by
      convert neg_mem f.2.2; ext v; simpa [χ, p, add_eq_zero_iff_eq_neg] using congr(($e v).1)) u⟩
  let q : Matrix m n Cl := .of fun u v => Q (fun j => if v = j then 1 else 0) u / r
  have e (f) : Q (χ f) = q *ᵥ (ψ f.1 + f.2) := by
    rw [Q.pi_apply_eq_sum_univ]; ext u; simp only [Finset.sum_apply, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun v _ => by simp [q, χ, Subring.smul_def]; ring
  simp only [e] at a
  refine ⟨q, fun u v => ?_, fun f u => by simpa using (a (f, 0) u).2⟩
  have := a (0, ⟨Pi.single v δ, fun w => by by_cases w = v <;> simp [*]⟩) u
  have : q u v * δ ∈ 𝕜 ∧ ‖q u v‖ * ‖δ‖ ≤ ‖C‖ := by simpa [mul_comm] using this
  exact ⟨by simpa [z] using div_mem this.1 hδ, this.2⟩

variable {σ : Scale} {ι : σ → Type} [∀ i, Fintype (ι i)] {α : Type} {t : ℝ}

theorem exists_norm_near {r : ℝ≥0} (p : 0 < r) : ∃ c : Cl, (∀ 𝕜 : Coef, c ∈ 𝕜) ∧ c ≠ 0 ∧ ‖c‖₊ ≤ r ∧ r ≤ ‖c‖₊ * ℓ := by
  obtain ⟨n, a, b⟩ := NNReal.exists_mem_Ico_zpow p.ne' one_lt_ell
  exact ⟨ℓ ^ (-n), fun _ => zpow_mem (natCast_mem ..) _, zpow_ne_zero _ (by exact_mod_cast ell_pos.ne'), by simpa using a,
    by simpa [zpow_add_one₀ ell_pos.ne'] using b.le⟩

theorem exists_norm_ge (r : ℝ≥0) : ∃ c : Cl, (∀ 𝕜 : Coef, c ∈ 𝕜) ∧ r ≤ ‖c‖₊ :=
  let ⟨n, h⟩ := pow_unbounded_of_one_lt r one_lt_ell
  ⟨(ℓ ^ n)⁻¹, fun _ => inv_mem (pow_mem (natCast_mem ..) _), by simpa using h.le⟩

theorem exists_ordinary {V : σ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module Cl (V i)] (M : ∀ i, Submodule 𝕜.int (V i)) (A : Finset α)
    (ψ : α → ∀ i, V i →ₗ[Cl] ι i → Cl) (φ : ∀ i, V i →ₗ[Cl] ι i → Cl) {C : ℝ≥0}
    (h : ∀ᶠ i in σ.𝒰, ∃ r, ∀ f ∈ M i, (∀ a ∈ A, (∀ u, ψ a i f u ∈ 𝕜) ∧ ‖ψ a i f‖₊ ≤ r) ∧ (∀ u, φ i f u ∈ 𝕜) ∧
      ((∀ a ∈ A, ‖ψ a i f‖₊ ≤ size t i) → ‖φ i f‖₊ ≤ C)) :
    ∃ (q : α → ∀ i, Matrix (ι i) (ι i) Cl) (D : ℝ≥0), (∀ a, Ordinary (q a)) ∧ ∀ᶠ i in σ.𝒰, (∀ a u v, ‖q a i u v‖₊ ≤ D * ℓ * size (-t) i) ∧
      ∀ f ∈ M i, ‖φ i f - ∑ a ∈ A, q a i *ᵥ ψ a i f‖₊ ≤ D := by
  classical
  obtain ⟨D, -, d⟩ := exists_norm_ge C
  have : ∀ᶠ i in σ.𝒰, ∃ q : α → Matrix (ι i) (ι i) Cl, (∀ a u v, q a u v ∈ 𝕜 ∧ ‖q a u v‖₊ ≤ ‖D‖₊ * ℓ * size (-t) i) ∧
      ∀ f ∈ M i, ‖φ i f - ∑ a ∈ A, q a *ᵥ ψ a i f‖₊ ≤ ‖D‖₊ := by
    filter_upwards [h] with i ⟨r, h⟩
    obtain ⟨δ, hδ, z, l, l'⟩ := exists_norm_near (size_pos t i)
    obtain ⟨s, hs, b⟩ := exists_norm_ge (r ⊔ ‖δ‖₊)
    obtain ⟨q, x, y⟩ := exists_matrix (V := M i) (n := A × ι i) (.pi fun p => (LinearMap.proj p.2 ∘ₗ ψ p.1 i).restrictScalars 𝕜.int ∘ₗ (M i).subtype)
      ((φ i).restrictScalars 𝕜.int ∘ₗ (M i).subtype) (hs 𝕜) (hδ 𝕜) z (le_sup_right.trans b) (C := D)
      (fun f p => let ⟨x, y⟩ := (h f f.2).1 p.1 p.1.2; ⟨x _, (pi_nnnorm_le_iff.1 y _).trans (le_sup_left.trans b)⟩) (fun f => (h f f.2).2.1)
      fun f k => pi_nnnorm_le_iff.1 (((h f f.2).2.2 fun a m => pi_nnnorm_le_iff.2 fun u => le_trans (k (⟨a, m⟩, u)).2 l).trans d)
    refine ⟨fun a => .of fun u v => if m : a ∈ A then q u (⟨a, m⟩, v) else 0, fun a u v => ?_, fun f m => pi_nnnorm_le_iff.2 fun u => ?_⟩
    · simp only [of_apply]; split_ifs
      · refine ⟨(x _ _).1, ?_⟩
        grw [size_neg, le_mul_inv_iff₀ (size_pos ..), l', ← mul_assoc]; gcongr; exact (x _ _).2
      · simp
    · rw [← NNReal.coe_le_coe, ← A.sum_attach]; simpa [mulVec, dotProduct, Fintype.sum_prod_type] using y ⟨f, m⟩ u
  obtain ⟨q, e⟩ := Filter.skolem.1 this
  refine ⟨fun a i => q i a, ‖D‖₊, fun a => ⟨⟨Real.log ℓ * (-t + 1), ?_⟩, 𝕜, e.mono fun i h u v => (h.1 a u v).1⟩,
    e.mono fun i h => ⟨fun a u v => (h.1 a u v).2, h.2⟩⟩
  filter_upwards [e, mul_size_le (‖D‖₊ * ℓ) (lt_add_one (-t))] with i h l u v
  rw [← size_eq_exp]; exact (h.1 a u v).2.trans l

theorem coe_size_eq_pow (t : ℝ) (i : σ) : (size t i : ℝ) = ((ℓ : ℝ) ^ t) ^ σ.N i := by rw [coe_size, Real.rpow_mul_natCast (by positivity)]

theorem one_lt_ell_real : (1 : ℝ) < ℓ := one_lt_ell

theorem ell_pos_real : (0 : ℝ) < ℓ := ell_pos

theorem le_rpow_of_forall {r : ℝ} (h : ∀ u > t, r ≤ (ℓ : ℝ) ^ u) : r ≤ (ℓ : ℝ) ^ t :=
  ge_of_tendsto ((Real.continuousAt_const_rpow ell_pos_real.ne').mono_left (nhdsWithin_le_nhds (s := .Ioi t))) (eventually_nhdsWithin_of_forall h)

theorem tendsto_ell_rpow : Tendsto (fun t : ℝ => (ℓ : ℝ) ^ t) atBot (nhds 0) := tendsto_rpow_atBot_of_base_gt_one _ one_lt_ell_real

theorem eq_zero_of_forall_rpow {E : Type*} [NormedAddCommGroup E] {x : E} (h : ∀ t : ℝ, ‖x‖ ≤ (ℓ : ℝ) ^ t) : x = 0 :=
  norm_le_zero_iff.1 (ge_of_tendsto' tendsto_ell_rpow h)

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {R : Chart ι} {Λ : ∀ i, Set (α → ι i → Cl)} {s : α → Bop K}

theorem _root_.SteinbergRankThree.Spanned.size_le (h : Spanned R Λ s) {A : Finset α} {q : α → ∀ i, Matrix (ι i) (ι i) Cl} (o : ∀ a ∈ A, Ordinary (q a)) (C : ℝ≥0)
    (l : ∀ᶠ i in σ.𝒰, ∀ v ∈ Λ i, ‖∑ a ∈ A, q a i *ᵥ v a‖₊ ≤ C * size t i) : ‖∑ a ∈ A, ordOp K R (q a) * s a‖ ≤ (ℓ : ℝ) ^ t :=
  le_rpow_of_forall fun u p => h.norm_le o (by positivity) <| by
    filter_upwards [l, mul_size_le C p] with i l k v m
    rw [← coe_size_eq_pow]; exact (l v m).trans k

end SteinbergRankThree.Lam
