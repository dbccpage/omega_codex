import Gln.GaussianModel.AllRanks.Variety.Amalgam

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology MulOpposite Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
variable {K F : Type} [OpField K] [OpField F] [Consts K F]
variable (E : Type) [AddCommGroup E] [Module ℚ E] [Countable E]

theorem exists_generic_character : ∃ χ : ℕ → E → ℚ, (∀ φ ψ, ∀ᶠ i in hyperfilter ℕ, χ i (φ + ψ) = χ i φ * χ i ψ) ∧ (∀ i, χ i 0 = 1) ∧
    ∀ (S : Finset E) (c : S → ℚ), (∀ᶠ i in hyperfilter ℕ, ∑ k, χ i k.1 * c k = 0) → c = 0 := by
  classical
  obtain ⟨P, inj⟩ : ∃ P : E →ₗ[ℚ] Polynomial ℚ, Injective P :=
    let ⟨f, inj⟩ := exists_injective_nat (Module.Basis.ofVectorSpaceIndex ℚ E)
    ⟨(Polynomial.basisMonomials ℚ).repr.symm.toLinearMap ∘ₗ Finsupp.lmapDomain ℚ ℚ f ∘ₗ (Module.Basis.ofVectorSpace ℚ E).repr.toLinearMap,
      (Polynomial.basisMonomials ℚ).repr.symm.injective.comp ((Finsupp.mapDomain_injective inj).comp (Module.Basis.ofVectorSpace ℚ E).repr.injective)⟩
  let n (i : ℕ) φ := ⌊i.factorial * (P φ).eval (i : ℚ)⌋
  have int φ : ∀ᶠ i : ℕ in hyperfilter ℕ, n i φ = i.factorial * (P φ).eval (i : ℚ) := by
    suffices ∀ᶠ i : ℕ in atTop, ∃ m : ℤ, i.factorial * (P φ).eval (i : ℚ) = m from Nat.hyperfilter_le_atTop (this.mono fun i ⟨m, e⟩ => by simp [n, e])
    induction P φ using Polynomial.induction_on' with
    | add _ _ h k => exact (h.and k).mono fun i ⟨⟨a, h⟩, b, k⟩ => ⟨a + b, by simp [mul_add, h, k]⟩
    | monomial k q => exact (eventually_ge_atTop q.den).mono fun i l => let ⟨c, e⟩ := Nat.dvd_factorial q.pos l; ⟨q.num * c * i ^ k, by
        push_cast [e, ← Rat.mul_den_eq_num, Polynomial.eval_monomial]; ring⟩
  have pos : ∀ᶠ i : ℕ in hyperfilter ℕ, (i : ℚ) ≠ 0 := Nat.hyperfilter_le_atTop ((eventually_ne_atTop 0).mono (by simp))
  refine ⟨fun i φ => (i : ℚ) ^ n i φ, fun φ ψ => ?_, by simp [n], fun S c h => by_contra fun z => ?_⟩
  · filter_upwards [int φ, int ψ, int (φ + ψ), pos] with i a b c p
    rw [← zpow_add₀ p]; congr 1; qify; simp [a, b, c, mul_add]
  obtain ⟨k, max⟩ := (Ultrafilter.eventually_exists_iff (f := hyperfilter ℕ)).1 <| .of_forall fun i =>
    exists_max_image {k | c k ≠ 0} (n i ·) (toFinite _) (ne_iff.1 z)
  have t (l : S) : Tendsto (fun i : ℕ => (i : ℚ) ^ (n i l - n i k) * c l) (hyperfilter ℕ) (𝓝 (if l = k then c l else 0)) := by
    obtain rfl | ne := eq_or_ne l k
    · simp
    by_cases e : c l = 0
    · simp [e]
    have u := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℚ)).mono_left Nat.hyperfilter_le_atTop
    suffices ∀ᶠ i : ℕ in hyperfilter ℕ, (i : ℚ) ^ (n i l - n i k) ≤ (i : ℚ)⁻¹ by
      simpa [ne] using (tendsto_const_nhds.squeeze' u (.of_forall fun _ => by positivity) this).mul_const (c l)
    filter_upwards [max, int l, int k, pos, ((Polynomial.finite_setOfPred_isRoot (sub_ne_zero.2 (inj.ne (Subtype.val_injective.ne ne)))).preimage
      Nat.cast_injective.injOn).compl_mem_hyperfilter] with i m a b p r
    have : n i l ≠ n i k := by qify; simpa [a, b, i.factorial_ne_zero, sub_eq_zero] using r
    exact (zpow_le_zpow_right₀ (by simpa [Nat.one_le_iff_ne_zero] using p) (by have := m.2 l e; omega)).trans_eq (zpow_neg_one _)
  refine max.exists.choose_spec.1 ?_
  simpa using tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum .univ fun l _ => t l) (tendsto_const_nhds (x := 0)) <|
    (h.and pos).mono fun i ⟨e, p⟩ => by simp only [zpow_sub₀ p, div_mul_eq_mul_div, ← Finset.sum_div, e, zero_div]

omit [AddCommGroup E] [Module ℚ E] [Countable E] in
variable {E} in
theorem free_of_generic {G I : Type} [OpField G] [Consts F G] [Algebra ℚ F] {U : Filter I} {χ : I → E → ℚ} {x : E → G} {S : Finset E} (a : E → F) {y : G}
    (ind : ∀ c : S → ℚ, (∀ᶠ i in U, ∑ k, χ i k.1 * c k = 0) → c = 0) (los : ∀ (m) (c : Fin m → S → F) (t), (∀ b, y ∣ comb F (fun k : S => x k) (c b)) → ‖y‖ < t →
      ∀ᶠ i in U, ∃ z : F, ‖z‖ < t ∧ ∀ b, z ∣ ∑ k, algebraMap ℚ F (χ i k.1) * c b k) :
    .ofReal (∑ k ∈ S, ‖a k‖) ≤ Rk (span Fᵐᵒᵖ ((fun k => x k * emb F G (a k)) '' S)) (ideal F y) + S.card * .ofReal ‖y‖ := by
  classical
  let L := comb F fun k : S => x k
  refine le_trans (by simp [Mx.Rk_pi_bot, ENNReal.ofReal_sum_of_nonneg, S.sum_attach fun k => ‖a k‖ₑ]) <|
    (Rk.triangle (.pi univ fun k : S => img (a k)) ((ideal F y).comap L) ⊥).trans (add_le_add ?_ (Rk.le_of_fg fun Z l g => ?_))
  · rw [← Rk.map_left, ← Submodule.iSup_map_single]
    exact Rk.mono_left (Submodule.map_le_iff_le_comap.2 (iSup_le fun k => Submodule.map_le_iff_le_comap.2
      (img_le.2 (Submodule.mem_comap.2 (Submodule.mem_comap.2 (subset_span ⟨k, k.2, by simp [L, Pi.single_apply, apply_ite]⟩))))))
  obtain ⟨m, c, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 g
  refine ge_of_tendsto (x := 𝓝[>] ‖y‖) (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal nhdsWithin_le_nhds) (by simp)) (eventually_mem_nhdsWithin.mono fun t lt => ?_)
  obtain ⟨T, large, h⟩ := (los m c t (fun b => l (subset_span ⟨b, rfl⟩)) lt).exists_mem
  choose z small d using fun ω : T => h ω ω.2
  obtain ⟨β, ω, -, sp, li⟩ := exists_linearIndependent' ℚ fun (ω : T) (k : S) => χ ω k
  have := li.finite
  have := Fintype.ofFinite β
  have top : span ℚ (range fun (ω : T) (k : S) => χ ω k) = ⊤ := by_contra fun n => by
    obtain ⟨u, n, k⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have := ind (fun k => u fun l => if k = l then 1 else 0) (mem_of_superset large fun ω m => (u.pi_apply_eq_sum_univ _).symm.trans (k (subset_span ⟨⟨ω, m⟩, rfl⟩)))
    exact n (LinearMap.ext fun v => by simp [u.pi_apply_eq_sum_univ v, congrFun this])
  let M : (S → F) →ₗ[Fᵐᵒᵖ] β → F := .pi fun b => comb F fun k => algebraMap ℚ F (χ (ω b) k)
  have inj : M.ker = ⊥ := LinearMap.ker_eq_bot'.2 fun v e => funext fun k => by
    simpa using (span_le (p := (Fintype.linearCombination ℚ v).ker)).2 (range_subset_iff.2 fun b => by
      simpa [M, Fintype.linearCombination_apply, Algebra.smul_def] using congrFun e b) ((sp.trans top).ge (x := Pi.single k 1) trivial)
  rw [← inj, ← Rk.map_bot]
  refine (Rk.mono_left (X' := .pi univ fun b => img (z (ω b))) ((Submodule.map_span_le ..).2 (forall_mem_range.2 fun j b _ => mem_img.2 (d _ j)))).trans ?_
  grw [Mx.Rk_pi_bot, Finset.sum_le_card_nsmul _ _ (.ofReal t) fun b _ => (Rk_img _).trans_le (ENNReal.ofReal_le_ofReal (small _).le), nsmul_eq_mul]
  exact mul_le_mul' (by simpa using li.fintype_card_le_finrank) le_rfl

variable (K F) in
theorem exists_many_variables [Serves K F] [Algebra ℚ F] : ∃ (G : Type) (_ : OpField G) (_ : Consts K G) (_ : Consts F G) (x : AddChar E G), Serves K G ∧
    (∀ a, emb F G (emb K F a) = emb K G a) ∧ (∀ (g : 𝔖) φ, g • x φ = x φ) ∧ ∀ (S : Finset E) (a : E → F) (y : G),
      .ofReal (∑ k ∈ S, ‖a k‖) ≤ Rk (span Fᵐᵒᵖ ((fun k => x k * emb F G (a k)) '' S)) (ideal F y) + S.card * .ofReal ‖y‖ := by
  classical
  obtain ⟨χ, add, zero, ind⟩ := exists_generic_character E
  obtain ⟨G, _, _, i, _, -, scalar, lift⟩ := exists_serves ((Power.diag (hyperfilter ℕ)).comp (emb K F))
  obtain ⟨f, hf, cf⟩ := lift F (Power.diag _) fun _ => rfl
  let _ : Consts F G := ⟨f⟩
  have this φ : ∃ x : G, (∀ g : 𝔖, g • x = x) ∧ Variety.Rep (fun ω => algebraMap ℚ F (χ ω φ)) (i x) := by
    have e (g : 𝔖) q : g • algebraMap ℚ F q = algebraMap ℚ F q := (MulSemiringAction.toRingHom 𝔖 F g).map_rat_algebraMap q
    obtain ⟨s, r⟩ : ∃ s : Power F (hyperfilter ℕ), Variety.Rep (fun ω => algebraMap ℚ F (χ ω φ)) s := ⟨_, .of_fixed fun g => funext fun _ => e g _, rfl⟩
    have fix (g : 𝔖) := ((r.smul g).eq_iff r).2 (by simp [e])
    obtain ⟨x, rfl⟩ := scalar s fix
    exact ⟨x, fun g => i.injective (by simp [fix]), r⟩
  choose x fix rep using this
  refine ⟨G, _, _, ⟨f⟩, ⟨x, i.injective ((((rep 0).eq_iff .one).2 (by simp [zero])).trans (map_one i).symm), fun φ ψ => i.injective <|
    (((rep _).eq_iff ((rep φ).mul (rep ψ))).2 (tendsto_nhds_of_eventually_eq ((add φ ψ).mono fun _ e => by simp [e]))).trans (map_mul ..).symm⟩,
    inferInstance, cf, fun g φ => fix φ g, fun S a y => ?_⟩
  exact free_of_generic (x := x) a (ind S) fun m c t l lt => Variety.Rep.eventually_dvd (t := t) (fun b => .sum fun k : S => (rep k).mul (.const (c b k))) (exists_rep (i y)).choose_spec
    (fun b => by simpa [← hf] using! map_dvd i (l b)) (by simpa)

end FormsAsCovers.Blur.True
