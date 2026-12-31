import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Nodes.Operators
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Nodes.DiagonalCoefficients

namespace SteinbergRankThree.Rotations
open Maass Half Lam Filter Finset IsUltrametricDist
open scoped NNReal

variable [Datum] {σ : Scale} {𝕜 : Coef} {R : ℕ}

theorem nnnorm_mul_monomialAt_le {p z : Hs} (a : p ∈ region Hs R) (b : z ∈ region Hs R) {n} (d : Jet Hs n) (c : Cl) :
    ‖c * monomialAt p d.1 z‖₊ ≤ ‖c‖₊ * ℓ ^ (R * n) := by
  have := one_lt_ell.le
  grw [monomialAt, nnnorm_monomial_le fun j => nnnorm_sub_le_of_le (b.1 j) (a.1 j), ← pow_mul, d.2.le]

theorem taylorPoly_le_of_disc {p z : Hs} (a : p ∈ region Hs R) (b : z ∈ region Hs R) {g : Hs → Cl} (h : IsFn 𝕜 g) {u B} (l : R < u)
    (k : ∀ w ∈ disc p ((ℓ : ℝ≥0)⁻¹ ^ u), ‖g w‖₊ ≤ B) (n) : ‖taylorPoly n p g z‖₊ ≤ B * ℓ ^ (u * n) * ℓ ^ (R * n) := by
  refine nnnorm_sum_le_of_forall_le fun d _ => ?_
  have c := (h.cauchy (inv_pow_mul_height_lt a l)).1 k d.1
  rw [← pow_mul, inv_pow, mul_inv_le_iff₀ (pow_pos ell_pos _)] at c
  have := one_lt_ell.le
  grw [nnnorm_mul_monomialAt_le a b, jetOf, c, d.2.le]

theorem onFactor_taylorPoly_eq {f : (Fin 3 → Hs) → Cl} (h : IsFn 𝕜 f) (m n p z) :
    onFactor (P := fun _ => Hs) 1 (taylorPoly m p) (onFactor (P := fun _ => Hs) 2 (taylorPoly n p) f) z =
      ∑ d : Jet Hs m × Jet Hs n,
        (taylor (p, p) (pairAt f (z 0))).coeff (d.1.1.sumElim d.2.1) * monomialAt p d.2.1 (z 2) * monomialAt p d.1.1 (z 1) := by
  obtain ⟨K, a, k⟩ := ((eventually_pairAt h (z 0)).and (Coef.eventually_has p)).exists
  have e (y y') : f (Function.update (Function.update z 1 y) 2 y') = pairAt f (z 0) (y, y') :=
    congrArg f (funext fun j => by fin_cases j <;> simp)
  have t := (HasTaylor.sum (s := univ) fun (d : Jet Hs n) _ => ((isFn_coeff_taylor (F := fun y y' => pairAt f (z 0) (y, y')) a
    (isFn_point k) d.1).hasTaylor p).mul (hasTaylor_const p (monomialAt p d.1 (z 2)))).eq
  simp only [onFactor, taylorPoly, jetOf, e, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1), t, map_sum, MvPowerSeries.coeff_mul_C,
    coeff_taylor_pair a, sum_mul, Fintype.sum_prod_type]

variable (σ) in
theorem exists_nodes : ∃ C : ℕ, ∀ {s t τ η : ℝ}, 0 < s → 0 < t → t + 3 * s ≤ τ → 0 < η → η ≤ τ → ∀ (p : Hs) (μ : σ → Var Hs →₀ ℕ),
    (∀ᶠ i in σ.𝒰, (μ i).degree = expo (t + 2 * s) i) → ∃ R', ∀ (R : ℕ) (M : ℝ), ∃ (n : ℕ) (δ : Fin n → Dˣ) (Ψ : Fin n → σ → _),
      n * η ^ 4 ≤ (τ / s) ^ C * τ ^ 4 ∧ (∀ b, IsNode p (δ b) η (Ψ b)) ∧
        ∀ᶠ i in σ.𝒰, ∀ 𝕜, ∀ f ∈ Sec 𝕜 (region (Fin 3 → Hs) R') 1, ∀ z ∈ region (Fin 3 → Hs) R,
          ‖onFactor (P := fun _ => Hs) 0 (taylorPoly (expo τ i) p) (fun z => monomialAt p (μ i) (z 0) *
            onFactor (P := fun _ => Hs) 1 (taylorPoly (expo s i) p) (onFactor (P := fun _ => Hs) 2 (taylorPoly (expo t i) p) f) z -
              ∑ b, Ψ b i f z) z‖₊ ≤ size M i := by
  refine (exists_pointwise σ).imp fun C H s t τ η hs ht hτ hη le p μ hμ => (exists_region p).imp fun ρ hp R₀ M => ?_
  obtain ⟨R, l₀, l₁⟩ := exists_ge_ge R₀ ρ
  obtain ⟨q, hq⟩ := exists_nat_gt (-M / τ)
  obtain ⟨Δ, 𝕜, c, card, count, H⟩ := H hs (by linarith) hη le p hp (ρ + 1 + 3 * R + q) (by omega)
  obtain ⟨r, H⟩ := Filter.skolem.1 <| (H.and <| hμ.and <| (scaledExponent_add ht.le (add_pos hs hs).le).and (scaledExponent_add hs.le hs.le)).mono
    fun i ⟨H, a, b, c⟩ => Classical.skolem.1 fun d : Jet Hs (expo s i) × Jet Hs (expo t i) => H (μ i) (d.1.1.sumElim d.2.1) <| by
      have := d.1.2
      have := d.2.2
      rw [degree_sumElim, a, two_mul]; omega
  obtain ⟨K, k, l⟩ := ((Coef.eventually_has p).and (eventually_ge_atTop 𝕜)).exists
  choose u g using fun j => exists_grows_monomialAt (isFn_point k) (isFn_apply (A := fun _ : Fin 3 => Hs) j)
  choose Ψ node eq using fun δ => exists_isNode (𝕜 := K) (c := fun i => c i + u 2 * expo t i + u 1 * expo s i)
    (r := fun i β z => ∑ d, r i d δ β (z 0) * monomialAt p d.2.1 (z 2) * monomialAt p d.1.1 (z 1)) (by ordinary)
    (H.mono fun i H β => .sum fun d _ => .mul (.mul ⟨(((H d).1 δ β).isFn.mono l).comp (isFn_apply 0),
      fun m => ((H d).1 δ β).le (mem_region_pi.1 m 0)⟩ ((g 2 _).mono le_rfl (Nat.mul_le_mul_left _ d.2.2.le)))
        ((g 1 _).mono le_rfl (Nat.mul_le_mul_left _ d.1.2.le))) p δ
  refine ⟨#Δ, (Δ.equivFin.symm ·), fun b => Ψ (Δ.equivFin.symm b), card, fun _ => node _, ?_⟩
  obtain ⟨K₁, lin⟩ := (IsOper.sum (s := Δ) fun δ _ => (node δ).isOper).linear
  filter_upwards [H, lin, eventually_exponent_nat_mul 2 τ, eventually_exponent_nat_mul q τ, scaledExponent_mono (by linarith : s ≤ τ), scaledExponent_mono (by linarith : t ≤ τ),
    inv_pow_exponent_le_size (neg_lt.1 ((div_lt_iff₀ (hη.trans_le le)).1 hq))] with i H lin e₂ eq' ls lt small L f hf z m
  have sum (z) : ∑ b, Ψ (Δ.equivFin.symm b) i f z = ∑ δ ∈ Δ, Ψ δ i f z :=
    (Δ.equivFin.symm.sum_comp fun δ => Ψ δ i f z).trans (Δ.sum_coe_sort fun δ => Ψ δ i f z)
  simp only [sum]
  replace m := mem_region_pi.1 (region_mono l₀ m)
  have o := region_mono l₁ hp
  obtain ⟨E, a, b, e⟩ := ((eventually_ge_atTop K).and ((eventually_ge_atTop K₁).and (eventually_ge_atTop L))).exists
  have op (j : Fin 3) (n) := isLinear_onFactor (P := fun _ => Hs) (a := j) (fun _ l => isLinear_taylorPoly (fun j => l (k j)) n) a
  obtain ⟨_, fn⟩ := ((((((isFn_monomialAt k (μ i)).mono a).comp (isFn_apply 0)).mul ((op 1 (expo s i)).isFn ((op 2 (expo t i)).isFn (hf.1.mono e)))).sub
    ((lin E b).isFn (hf.1.mono e))).eventually_slice z 0).exists
  have := one_lt_ell.le
  have := ell_pos
  refine (taylorPoly_le_of_disc o (m 0) fn (u := ρ + 1 + (ρ + 1 + 3 * R + q))
    (B := (ℓ : ℝ≥0)⁻¹ ^ ((ρ + 1 + 3 * R + q) * expo (2 * τ) i) * ℓ ^ (R * expo τ i) * ℓ ^ (R * expo τ i)) (by omega) (fun w d => ?_) _).trans
      (le_of_eq_of_le ?_ small)
  · obtain ⟨_, hF⟩ := exists_pairAt_mem hf (disc_subset_region hp (inv_pow_mul_height_lt hp (by omega)) d)
    have b (x) := (nnnorm_mul_monomialAt_le o (m 1) x.1 _).trans <| mul_le_mul_left
      ((nnnorm_mul_monomialAt_le o (m 2) x.2 _).trans (mul_le_mul_left ((H x).2 _ _ hF w d) _)) _
    refine (le_of_eq_of_le (congrArg _ ?_) (nnnorm_sum_le_of_forall_le (s := univ) fun x _ => b x)).trans (by gcongr)
    simp only [onFactor_taylorPoly_eq hf.1, eq _ _ _ _ hf.1, nodeOper, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), sub_mul, sum_sub_distrib, sum_mul, mul_sum, sum_comm (γ := _ × _) (s := univ)]
    simp only [mul_assoc, mul_comm, mul_left_comm]
  · rw [eq', show expo (2 * τ) i = _ from e₂, inv_pow, inv_pow]; field_simp; ring

end SteinbergRankThree.Rotations
