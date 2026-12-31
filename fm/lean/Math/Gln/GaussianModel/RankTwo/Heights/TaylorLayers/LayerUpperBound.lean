import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.Defs
import Gln.GaussianModel.RankTwo.Square.FarImages.SectionsTaylorTests

noncomputable section
namespace RankTwoForms.Heights.Thick
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology Square Real Finset
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ} {F : Q.Factor} {P : SubField L}
  {χ : Posn → ℝ} {δ ε θ Δ ℓ ℓ' ℓ'' r : ℝ} {ξ : Posn} {U Z : L.Sub ι} {A : Posn → L.Sub ι} {α β : Type} [Fintype α] [Fintype β] {a : α → Posn} {b : β → Posn}

theorem tendsto_cell (l : 0 < ℓ) : Tendsto (fun n : ℕ => ℓ / n) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat ℓ, (eventually_gt_atTop 0).mono fun _ p => div_pos l (mod_cast p)⟩

theorem exists_cells {p : ℝ → Prop} (l : 0 < ℓ) (o : sideOf ℓ ≤ 2⁻¹) (h : ∀ᶠ ℓ' in 𝓝[>] 0, p ℓ') : ∃ (ℓ' : ℝ) (N : ℕ) (c : Fin N → Posn), Tiling ℓ ℓ' c ∧ p ℓ' :=
  have ⟨_, m, h⟩ := ((eventually_gt_atTop 0).and (((tendsto_cell l).comp (tendsto_pow_atTop datum.d.succ_ne_zero)).eventually h)).exists
  have ⟨c, t⟩ := exists_tiling l o m
  ⟨_, _, c, t, by simpa using h⟩

theorem card_pos (t : Tiling ℓ ℓ' a) (l : 0 < ℓ) : (0 : ℝ) < Fintype.card α := pos_of_mul_pos_left (t.card_mul ▸ l) t.pos.le

theorem fst_cell_le (t : Tiling ℓ ℓ' a) (k) : (ξ + a k).1 ≤ ξ.1 + sideOf ℓ := by rw [Prod.fst_add]; linarith [t.fst_le k, sideOf_nonneg ℓ']

theorem rankModulo_le_sum_shifted_strips (c : Profile χ) (p : 0 ≤ θ) (t : Tiling ℓ ℓ' a) (z : On F.sitesᶜ Z) (u : U ≤ (F.K χ).pow ι) :
    exc U (Z ⊔ (F.K (χ + strip ξ ℓ θ)).pow ι) ≤ ∑ k, exc U (Z ⊔ (F.K (χ + strip (ξ + a k) ℓ' θ)).pow ι) := by
  rw [F.K_congr (φ := χ + strip ξ ℓ θ) (ψ := χ + ∑ k, strip (ξ + a k) ℓ' θ) (by profile) (by profile) (.add .rfl (t.indicator_ae ξ _))]
  induction (univ : Finset α) using cons_induction with
  | empty => simpa using (excess_eq_zero₂.2 (le_sup_of_le_right u)).le
  | cons k s n ih =>
    have e : F.K (χ + ∑ k ∈ cons k s n, strip (ξ + a k) ℓ' θ) = F.K (χ + ∑ k ∈ s, strip (ξ + a k) ℓ' θ) ⊓ F.K (χ + strip (ξ + a k) ℓ' θ) := by
      rw [← F.K_sup (by profile) (by profile), ← add_sup, sum_cons, add_comm (strip _ ℓ' θ),
        sup_eq_add (sum_inf_eq_zero (profile_strip p).1 fun _ m => strip_inf_strip p p (t.disjoint ξ (ne_of_mem_of_not_mem m n)))]
    have i (φ) := F.indep_K z φ
    have d (φ ψ) : Z ⊔ (F.K φ ⊓ F.K ψ).pow ι = (Z ⊔ (F.K φ).pow ι) ⊓ (Z ⊔ (F.K ψ).pow ι) := by
      refine eq_of_le_of_rk_le (by rw [Lin.Sub.pow_inf]; exact sup_inf_le) ?_
      have := rk_sup_add_inf (Z ⊔ (F.K φ).pow ι) (Z ⊔ (F.K ψ).pow ι)
      rw [← sup_sup_distrib_left, ← Lin.Sub.pow_sup, rk_sup_pow ((i _).sup_right (i _)), rk_sup_pow (i _), rk_sup_pow (i _)] at this
      rw [rk_sup_pow ((i _).inf_right (i _))]
      linear_combination this - (Nat.card ι - rk Z) * rk_sup_add_inf (F.K φ) (F.K ψ)
    grw [e, d, excess_inf_le₂, ih, sum_cons, add_comm]

variable [Q.Crossings]

theorem meanRankModulo_refine (h : ∀ᶠ t in cocompact Posn, ∀ s, ‖s - t‖ ≤ sideOf ℓ' → dist (A s) (A t) ≤ ε) (l : 0 < ℓ) (t : Tiling ℓ ℓ' a) (t' : Tiling ℓ' ℓ'' b) (ξ) :
    ∀ᶠ x in Q.hugeFor P, ∀ θ Z, |meanRankModulo Q x θ ξ (fun i : α × β => a i.1 + b i.2) A Z - meanRankModulo Q x θ ξ a A Z| ≤ ε := by
  filter_upwards [eventually_all.2 fun k => (Q.tendsto_leg (ξ + a k)).eventually h] with x h θ Z
  have n := card_pos t l; have m := card_pos t' t.pos
  have (f : α × β → ℝ) (g : α → ℝ) (h : ∀ k, |f k - g k.1| ≤ ε) : |(∑ k, f k) / Fintype.card (α × β) - (∑ k, g k) / Fintype.card α| ≤ ε := by
    have := (abs_sum_le_sum_abs ..).trans (univ.sum_le_sum fun k _ => h k)
    rw [← mul_div_mul_left _ (Fintype.card α : ℝ) m.ne', Fintype.card_prod, Nat.cast_mul, mul_comm _ (Fintype.card α : ℝ), ← sub_div, abs_div, div_le_iff₀' (by positivity)]
    simpa [mul_sum, mul_assoc, Fintype.sum_prod_type] using this
  refine this _ _ fun k => ?_
  grw [Q.abs_reductionRankModulo_sub_le, dist_self, add_zero]
  exact h k.1 _ (by simpa using (t'.norm_le k.2).trans (sub_le_self _ (sideOf_nonneg _)))

variable (u : F.Follows δ U A) (o : ∀ t, On F.sitesᶜ (A t)) (c : Profile χ) (w : mass χ < F.width) (p : 0 < θ)
include u o c w p

theorem width_mul_excess_le_reductionRankModulo (k : Θ.field ≤ P) (m : P U) (mz : P Z) (z : On F.sitesᶜ Z) (e : 0 < ε) : ∀ᶠ ℓ in 𝓝[>] 0, ∀ ξ : Posn, ∀ᶠ x in Q.hugeFor P,
    F.width * exc (U ⊓ (F.K χ).pow ι) (Z ⊔ (F.K (χ + strip ξ ℓ θ)).pow ι) ≤ ℓ * θ * (Q.reductionRankModulo x (θ * exp ξ.1) (A (ξ + x.1.frob)) Z + (δ + ε)) := by
  obtain ⟨η, pos, half, small⟩ := ((eventually_le_nhds one_half_pos).and (eventually_le_nhds (by positivity : 0 < ε / (5 * Nat.card ι + 1)))).exists_gt
  filter_upwards [(u.traces o).curry, ((F.follows_const Z le_rfl).traces fun _ => z).curry, Factor.eventually_scales (F := F) pos half p,
    Ioc_mem_nhdsGT (div_pos (sub_pos.2 w) (mul_pos two_pos p))] with ℓ u v s ⟨l, b⟩ ξ
  obtain ⟨h, u, v, s⟩ := (u.and (v.and s)).exists
  rw [le_div_iff₀' (by positivity)] at b small
  replace s := s χ c (by linarith)
  have K : P ((F.K χ).pow ι) := P.pow (k (F.K_mem χ))
  filter_upwards [s.eventually k (P.inf m K) (P.inf mz K) (u χ c) (v χ c) ξ] with x ⟨h, _⟩
  have q : Profile (strip ξ ℓ θ) := by profile
  have : F.jetsOver χ (strip ξ ℓ θ) (Z ⊓ (F.K χ).pow ι) ⊥ = rk Z := by
    have := F.width_mul_excess_kernel_add c q s.wide_strip
    rw [excess_of_ge₂ (F.K_add_le_left c q)] at this
    rw [Factor.jetsOver, bot_sup_eq, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_of_le_right (pow_mono (κ := ι) (F.K_add_le_left c q)), rk_inf_pow (F.indep_K z _),
      rk_inf_pow (F.indep_K z _), div_eq_iff (by rw [mass_strip l.le]; positivity), ← this]; ring
  rw [this, Factor.jetsOver, mass_strip l.le] at h
  have : exc (U ⊓ (F.K χ).pow ι) (Z ⊔ (F.K (χ + strip ξ ℓ θ)).pow ι) ≤ _ := excess_mono₃ le_rfl (sup_le_sup_right (inf_le_left (b := (F.K χ).pow ι)) _)
  grw [this, ← div_le_iff₀' (mul_pos l p)]
  exacts [by linarith, F.width_pos.le]

variable (l : 0 < ℓ) (l' : sideOf ℓ ≤ 2⁻¹)
include l

theorem eventually_rankModulo_le_meanRankModulo (k : Θ.field ≤ P) (m : P U) (mz : P Z) (z : On F.sitesᶜ Z) (e : 0 < ε) (d : θ * exp (ξ.1 + sideOf ℓ) ≤ Δ) :
    ∀ᶠ ℓ' in 𝓝[>] 0, ∀ ⦃α : Type⦄ [Fintype α] ⦃a : α → Posn⦄, Tiling ℓ ℓ' a → ∀ᶠ x in Q.hugeFor P,
      F.width * exc (U ⊓ (F.K χ).pow ι) (Z ⊔ (F.K (χ + strip ξ ℓ θ)).pow ι) ≤ ℓ * θ * (meanRankModulo Q x Δ ξ a A Z + (δ + ε)) := by
  filter_upwards [width_mul_excess_le_reductionRankModulo u o c w p k m mz z e] with ℓ' h α _ a t
  filter_upwards [eventually_all.2 fun k => h (ξ + a k)] with x h
  have v := F.width_pos; have := t.pos; have := card_pos t l
  calc _ ≤ ∑ k, ℓ' * θ * (Q.reductionRankModulo x Δ (A (ξ + a k + x.1.frob)) Z + (δ + ε)) := by
        grw [rankModulo_le_sum_shifted_strips c p.le t z inf_le_right, mul_sum]; refine sum_le_sum fun k _ => (h k).trans ?_
        have : θ * exp (ξ + a k).1 ≤ Δ := by grw [fst_cell_le t, d]
        grw [Q.reductionRankModulo_mono_depth _ _ this]
    _ = _ := by rw [← mul_sum, sum_add_distrib, meanRankModulo, sum_const, card_univ, nsmul_eq_mul, ← t.card_mul]; field_simp

include l' in
theorem width_mul_excess_le_of_rk_le (h : ∀ᶠ t in cocompact Posn, rk (A t) ≤ r) (ξ) :
    F.width * exc (U ⊓ (F.K χ).pow ι) ((F.K (χ + strip ξ ℓ θ)).pow ι) ≤ ℓ * θ * (r + δ) := by
  rw [← div_le_iff₀' (mul_pos l p)]
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨_, N, a, t, b⟩ := exists_cells l l' (eventually_rankModulo_le_meanRankModulo (ξ := ξ) u o c w p l le_top trivial trivial (On _).bot e le_rfl)
  obtain ⟨x, b, h⟩ := ((b t).and (eventually_all.2 fun k => (Q.tendsto_leg (ξ + a k)).eventually h)).exists
  have : meanRankModulo Q x (θ * exp (ξ.1 + sideOf ℓ)) ξ a A ⊥ ≤ r := (div_le_iff₀' (card_pos t l)).2 <| by
    simpa using univ.sum_le_sum fun k _ => (Q.reductionRankModulo_le_excess x (θ * exp (ξ.1 + sideOf ℓ)) _ ⊥).trans ((excess_bot₂ _).trans_le (h k))
  grw [bot_sup_eq, this] at b
  rw [div_le_iff₀' (mul_pos l p)]; linarith

end RankTwoForms.Heights.Thick
