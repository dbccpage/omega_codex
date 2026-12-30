import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.PlacesOfPeriod
import Gln.GaussianModel.RankTwo.Square.Kernels.Jets
import Gln.GaussianModel.RankTwo.Square.Functions
import Gln.GaussianModel.RankTwo.BaseField.Basic

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs Lin.Sub Filter Topology Set Real
variable {L : Lin} [World L] {Θ : Integers.Theta L} {A : Posn → L.Sub Unit} {ε ℓ h : ℝ}

variable (Θ) in
structure IsEntry (A : Posn → L.Sub Unit) : Prop where
  mem (t) : Θ.field (A t)
  sites : ∃ S : Set Site, S.Countable ∧ ∀ t, On S (A t)
  rk_eq (t) : rk (A t) = 1 / 2
  uniformContinuous : UniformContinuous A
  bdl (t) : Bdl (A t)
  low : ∃ H, ∀ᶠ t in Posn.atTop, ht (A t) ≤ H * exp t.1
  congruent : ∀ ε > 0, ∀ᶠ h in 𝓝[>] 0, ∀ᶠ t in cocompact Posn, ∀ᶠ p : RayPrime in cofinite, ∀ s : Posn,
    distAt ((h * (exp s.1 * exp t.1) * log p) • Θ.primes.div p) (Θ.tr s (A t)) (Θ.tr s (A (t + p.frob))) ≤ ε

variable [Sheaves L] [Places L] {Q : Square Θ} [Q.Crossings] [Q.Taylor]

theorem Orbit.large_le : Q.large ≤ Q.hugeFor Θ.field := Taylor.large_le ⟨_, _, _, inferInstance, inferInstance, inferInstance, ⟨Θ.cover.galExt⟩⟩

theorem IsEntry.jets_le (a : IsEntry Θ A) {F : Q.Factor} (off : ∀ t, On F.sitesᶜ (A t)) {U} (m : Θ.field U) (e : 0 < ε) (l : 0 < ℓ) (k : 0 < h)
    (top : ∀ᶠ t in Posn.atTop, F.jets (strip t ℓ (2 * h)) U (A t) ≤ ε) : ∀ᶠ t in cocompact Posn, F.jets (strip t ℓ h) U (A t) ≤ 6 * ε := by
  obtain ⟨c, o, H⟩ := Orbit.frequently_reductionRankModulo Q
  obtain ⟨δ, con, d, thin⟩ := ((a.congruent ε e).and (Ioc_mem_nhdsGT (mul_pos k o))).exists
  refine con.mono fun t con => ?_
  have w := F.width_pos
  have θ : 0 < δ / c * exp t.1 := by positivity
  rw [Factor.jets, mass_strip l.le, div_le_iff₀ (mul_pos l k)]
  refine le_of_tendsto_of_frequently (((Q.tendsto_reductionRankModulo m (Θ.field.sup (a.mem t) (Θ.field.pow (F.K_mem _))) θ).mono_left Orbit.large_le).const_mul _) ?_
  refine (H (fun _ => A t) (fun p => A (t + p.frob)) _ ε θ (con.mono fun p k => ?_)).mp (Orbit.large_le (Q := Q) ?_)
  · simpa only [Prod.fst_zero, exp_zero, one_mul, Θ.tr_zero, a.mem, ← mul_assoc, mul_one, mul_div_cancel₀ _ o.ne'] using k 0
  filter_upwards [Q.eventually_unit, ((Posn.tendsto_atTop (f := fun x : PrimePlace L => t + x.1.frob)).2
    (tendsto_atTop_add_const_left _ t.1 (Q.tendsto_log_large.mono_left Q.hugeFor_le_large))).eventually top] with x u top near
  have lp := log_prime_pos x.1
  have p : Profile (strip (t + x.1.frob) ℓ (2 * h)) := by profile
  have zero := Crossings.vanishes F (τ := δ / c * exp t.1) (φ := strip t ℓ h) (-1) u .zero p (by profile) le_rfl <| .of_forall fun σ n => by
    obtain ⟨_, _⟩ := mem_of_strip n
    simp only [neg_one_zsmul, ← sub_eq_add_neg, Prod.fst_sub, RayPrime.frob_fst] at *
    rw [strip_of_mem (mem_boxAt_of_strip n), strip_of_mem (sub_mem_boxAt.1 (mem_boxAt_of_strip n)), min_eq_right (by linarith), mul_assoc, ← exp_add]
    grw [exp_le_one_iff.2 (by linarith), (div_le_iff₀ o).2 thin]; linarith
  rw [Factor.jets, mass_strip l.le, div_le_iff₀ (by positivity)] at top
  have cork := F.width_mul_corank_kernel_le p
  rw [mass_strip l.le] at cork
  replace near := (le_add_of_nonneg_left (Q.reductionRankModulo_nonneg ..)).trans near
  replace zero : Q.reductionRankModulo x (δ / c * exp t.1) (A t ⊔ (F.K (strip (t + x.1.frob) ℓ (2 * h))).pow Unit) (A t ⊔ (F.K (strip t ℓ h)).pow Unit) = 0 := by
    simp only [zero_add, F.T_width, inf_top_eq] at zero
    have := Q.reductionRankModulo_sup_pow x (δ / c * exp t.1) (X := F.K (strip (t + x.1.frob) ℓ (2 * h))) (Y := F.K (strip t ℓ h)) (by simp) (by simp) (off t)
    simpa [sup_comm (A t), reductionRankModulo, zero] using this
  grw [Q.reductionRankModulo_triangle _ _ U (A t ⊔ (F.K (strip (t + x.1.frob) ℓ (2 * h))).pow Unit), zero,
    Q.reductionRankModulo_triangle _ _ U (A (t + x.1.frob) ⊔ (F.K (strip (t + x.1.frob) ℓ (2 * h))).pow Unit), Q.reductionRankModulo_sup_pow _ _ (off _) (off _) (F.on_K _),
    Q.reductionRankModulo_le_excess _ _ U]
  linarith [mul_le_mul cork near (Q.reductionRankModulo_nonneg ..) (by positivity)]

variable (Q) in
theorem drift_le_of_distAt : ∃ c > 0, ∀ (A : Posn → L.Sub Unit) (h : ℝ) (t : Posn) (ε : ℝ), Q.IsFn Θ.field A → Q.IsFn Θ.field (fun _ => A t) → 0 < h →
    (∀ᶠ p : RayPrime in cofinite, distAt ((c * (h * exp t.1) * log p) • Θ.primes.div p) (A t) (A (t + p.frob)) ≤ ε) → Q.drift h A t ≤ 2 * ε := by
  refine (Orbit.frequently_reductionRankModulo Q).imp fun c => .imp_right fun H A h t ε a b o k => ?_
  have θ := mul_pos o (exp_pos t.1)
  have lim {A B : Posn → L.Sub Unit} (a : Q.IsFn Θ.field A) (b : Q.IsFn Θ.field B) :
      Tendsto (fun x => Q.reductionRankModulo x (h * exp t.1) (A (t + x.1.frob)) (B (t + x.1.frob))) Q.large (𝓝 (Q.taylor (h * exp t.1) t A B)) := by
    have := (Taylor.tendsto le_rfl a b).tendsto_at (a := (h * exp t.1, t)) ⟨θ, trivial⟩
    exact this.mono_left Orbit.large_le
  specialize H (fun _ => A t) (fun p => A (t + p.frob)) _ ε θ k
  rw [drift, add_comm]
  exact le_of_tendsto_of_frequently ((lim b a).add (lim a b)) H

end RankTwoForms.Square
