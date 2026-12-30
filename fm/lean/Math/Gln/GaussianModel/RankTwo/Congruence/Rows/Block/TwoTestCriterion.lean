import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.InnerClasses
import Gln.GaussianModel.RankTwo.Congruence.Rows.MarkedPoints
import Gln.GaussianModel.RankTwo.Points.Blocks.RandomSlopes

noncomputable section
namespace RankTwoForms.Congruence.Rows.Block
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Lattices Finset Filter Topology MeasureTheory
open Points (slopes)
open Points.Blocks (bases slopes_mod prob_collide)

variable {K : Lin} [Tensor K] [ValuedField K] {Q : Type} {n : ℕ} {s θ ε v D η : ℝ}

theorem bdd_excMod {α : Type} (z : 0 < θ) (X Y : α → K.Sub Unit) : Bdd fun a => excMod θ (X a) (Y a) :=
  .of_mem fun _ => ⟨excMod_nonneg .., (excMod_le_rk ..).trans (rk_le_card _)⟩

theorem continuous_tube {𝒱 : Ultrafilter Q} {I : G × Q → K.Sub Unit} {A : G → K.Sub Unit} (i : TubeContinuous 𝒱 I) (a : Continuous A) :
    Continuous fun g => ultrafilterLimitMean 𝒱 fun q => excMod 1 (A g) (I (g, q)) := by
  refine (continuous_prod_of_continuous_lipschitzWith (fun z : K.Sub Unit × G => ultrafilterLimitMean 𝒱 fun q => excMod 1 z.1 (I (z.2, q))) 1
    (fun X => continuous_ultrafilterLimitMean 𝒱 i (excMod 1 X) one_pos (bdd_excMod one_pos ..) fun Y Z => ?_) fun g => .of_le_add fun X Y => ?_).comp (a.prodMk continuous_id)
  · grw [excMod_le_add X Y X Z, excess_le_dist₂ Z, dist_comm]; simp
  · have b X := bdd_excMod one_pos (fun _ => X) fun q => I (g, q)
    refine (Weight.mono _ (g := fun q => excMod 1 Y (I (g, q)) + dist X Y) (fun q => ?_) (b X) ((b Y).add (by fun_prop))).trans (by simp)
    grw [excMod_le_add X _ Y (I (g, q)), excess_le_dist₂ X]; simp

theorem eventually_even (z : 0 < η) : ∀ᶠ p : RayPrime in cofinite, ∀ᶠ ρ in atTop, ∃ β, Small ρ (3 * η) β ∧ ∀ g, β g < 1 → coord g 1 1 ∉ p.asIdeal ∧
    ∀ c, p.abv c ≤ 1 → (disc p 2 ρ g c).Nonempty ∧ #(disc p 2 ρ g c) ≤ 2 * (#(row p ρ g) / p : ℝ) := by
  classical
  obtain ⟨s, high⟩ := exists_altitude z
  filter_upwards [RayPrime.tendsto_val.eventually ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (half_pos z))] with p large
  have o : (1 : ℝ) ≤ p := mod_cast p.2.one_le
  filter_upwards [eventually_ge_atTop 1, eventually_card_line s 1, eventually_card_neighbour_proportion p s (half_pos z),
    eventually_card_disc p 2 s (ε := p / (p + 1) / p ^ 2 / 3) (by positivity), eventually_card_row p s (ε := 1 / (p + 1) / 3) (by positivity)] with ρ r line nbr discs rows
  replace high := high ρ r
  have pole : Small ρ (η + η) fun g => if coord g 1 1 ∈ p.asIdeal then 1 else 0 := by
    have m := measurable_coord fun γ => if γ 1 1 ∈ p.asIdeal then (1 : ℝ) else 0
    have b : Bdd fun g : G => if coord g 1 1 ∈ p.asIdeal then 1 else 0 := ⟨1, by grind⟩
    have k := high.add (.const ρ z.le)
    refine ⟨m, b, by grind, (integral_le_of_lines (fun Λ => ?_) (integrable_marked _ _ m b) (integrable_marked _ _ k.1 k.2)).trans k.le⟩
    by_cases l : altitude Λ ≤ s
    · refine le_trans ?_ (card_nsmul_le_sum _ _ η (by grind))
      rw [sum_boole, nsmul_eq_mul, ← div_le_iff₀' (one_pos.trans_le (line Λ l))]
      rw [filter_congr (q := (neighbour p · = Lattices.neighbourLattice₂ p Λ none)) fun g k => by rw [← neighbour_eq_none p, (mem_line.1 k).2]]
      linarith [(abs_le.1 (nbr Λ l none)).2]
    · exact sum_le_sum fun g k => by rw [(mem_line.1 k).2]; grind
  refine ⟨_, (high.add pole).mono (by linarith), fun g k => ⟨by grind, fun c i => ?_⟩⟩
  have l : altitude g ≤ s := by grind
  obtain ⟨⟨a, b⟩, d, -⟩ := And.intro (abs_le.1 (discs g l c i)) (abs_le.1 (rows g l))
  have pos : (0 : ℝ) < p / (p + 1) / p ^ 2 := by positivity
  refine ⟨nonempty_iff_ne_empty.2 fun e => by simp [e] at a; linarith, ?_⟩
  rw [← div_le_div_iff_of_pos_right (one_pos.trans_le (line g l))]
  linear_combination (norm := exact le_of_eq (by field)) b + 2 / p * d

theorem rowBlock_of_model (hη : η ∈ Set.Ioc 0 1) (hv : 0 < v) (hε : 0 < ε) (thin : ε ≤ D / n) (small : D / n ≤ 1 / 2) (hs : s ∈ Set.Icc 0 (η / 2)) :
    ∀ᶠ ϱ in 𝓝[>] 0, ∀ᶠ p : RayPrime in cofinite, ∀ {τ : Scale} {K : Lin} [Tensor K] [ValuedField K] {Q : Type} (𝒜 : Polys τ K p) {𝒰 : Ultrafilter ℝ} {𝒱 : Ultrafilter Q} {𝓕 I}
      {A : G → K.Sub Unit} {H : G → ℕ → K.Sub Unit}, (𝒰 : Filter ℝ) ≤ atTop → (𝓕 (1 : ℝ) fun a : Fld => 𝒜.kernel Unit 1 (datum.emb a) ϱ) →
      TubeContinuous 𝒱 I → Continuous A → (∀ x, Continuous (H · x)) → (∀ z, On 𝒜.sitesᶜ (I z)) → (∀ B x, On 𝒜.sitesᶜ (H B x)) → (∀ B x, rk (H B x) = 1 - v) →
      (D - η ^ 4 / 600) * v ≤ bases.prod ((slopes p).pow n) (fun z => 𝒜.rankOn (D / n) s ε (z.2 · % p) fun j => H z.1 (z.2 j % p)) →
      (mean 𝒰 fun g => excMod (D / n) (H (basis (neighbour p g)) (residue p g)) (A g)) < η ^ 3 * v / 8 →
      (mean 𝒰 fun g => ultrafilterLimitMean 𝒱 fun q => excMod 1 (A g) (I (g, q))) < η ^ 3 * v / 8 →
      RowBlock p 𝒰 𝒱 𝓕 I v D n η ϱ 𝒜.sites (fun a => 𝒜.kernel Unit 1 (datum.emb a) ϱ) η := by
  have z := hη.1; have he := hε.trans_le thin
  have total : n * (D / n) = D := mul_div_cancel₀ _ fun e => by simp [e] at he
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by simp), Ioc_mem_nhdsGT (show 0 < η * (D / n) * v / 2 by positivity),
    Ioc_mem_nhdsGT (show 0 < η ^ 2 / (16 * n + 4 * η) by positivity)] with ϱ ⟨hϱ, a⟩ ⟨_, b⟩ ⟨_, c⟩
  obtain ⟨m, mass, full⟩ : ∃ m : ℕ, m * ϱ ≤ η / 2 ∧ η / 2 < (m + 1) * ϱ :=
    ⟨_, (le_div_iff₀ hϱ).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ hϱ).1 (Nat.lt_floor_add_one _)⟩
  rw [le_div_iff₀ (by positivity)] at c
  have t := RayPrime.tendsto_val
  filter_upwards [eventually_even (η := η / 12) (by positivity), ((tendsto_const_div_atTop_nhds_zero_nat (2 * (n + m : ℝ))).comp t).eventually_le_const z,
    ((tendsto_const_div_atTop_nhds_zero_nat (n * (1 + n : ℝ))).comp t).eventually_le_const (u := η / 16) (by positivity)]
    with p even large apart τ K _ _ Q 𝒜 𝒰 𝒱 𝓕 I A H u factor cI cA cH oI oH rH onto model tube
  dsimp only [Function.comp] at large apart
  let μ := (slopes p).pow n
  let lack (B : G) (x : Fin n → ℕ) := D * v - 𝒜.rankOn (D / n) s ε (x · % p) fun j => H B (x j % p)
  have pos B x : 0 ≤ lack B x := sub_nonneg.2 ((𝒜.excess_inf_redMod_kernel_le (fun _ => oH ..) (fun _ => rH ..) _ _ hε.le (by linarith)).trans (by grw [thin, ← mul_assoc, total]))
  have bdd : Bdd fun z : G × _ => lack z.1 z.2 := .sub (by fun_prop) (.exc ..)
  have b₁ : Bdd fun Λ => μ (lack (basis Λ)) := (μ.bdd_apply bdd).comp _
  have m₁ : Measurable fun Λ => μ (lack (basis Λ)) := (Weight.IsIntegral.measurable μ (measurable_from_prod_countable_left fun x =>
    Continuous.measurable (by have := (redMod (K := K) (D / n)).continuous (ι := Unit); simp only [lack, Polys.rankOn]; fun_prop)) bdd).comp measurable_basis
  have s₁ := eventually_small u (f := fun g => μ (lack (basis (neighbour p g)))) (η := η ^ 4 * v / 512) (fun _ => μ.nonneg (pos _) (bdd.comp (_, ·))) (by
    rw [mean_neighbour u p _ m₁ b₁, ← Weight.ofMeasure_apply (b₁.integrable m₁.aestronglyMeasurable)]
    have : 0 < η ^ 4 * v := by positivity
    simp [lack, bases, μ] at onto ⊢; linarith) (m₁.comp (by fun_prop)) (b₁.comp _)
  have s₂ := eventually_small u (fun _ => excMod_nonneg ..) model (measurable_cases (fun x g => excMod (D / n) (H (basis (neighbour p g)) x) (A g))
    ((measurable_coord fun γ => (p.residue (γ 0 1) * (p.residue (γ 1 1))⁻¹).val).comp (measurable_mul_const (Points.toLine p)⁻¹)) fun x =>
      (continuous_excMod he (cH x).fst' cA.snd').measurable.comp (f := fun g => (basis (neighbour p g), g)) (by fun_prop)) (bdd_excMod he ..)
  have s₃ := eventually_small u (fun _ => Weight.nonneg _ (fun _ => excMod_nonneg ..) (bdd_excMod one_pos ..)) tube (continuous_tube cI cA).measurable
    (Weight.bdd_apply _ (bdd_excMod one_pos ..))
  refine ⟨⟨z.le, le_rfl⟩, ⟨⟨1, by simp, factor⟩, hϱ, fun _ => 𝒜.rk_kernel (.adm _) hϱ.le (by linarith) (by simp),
    𝒜.countable, fun _ => 𝒜.on_kernel ..⟩, oI, ?_⟩
  filter_upwards [s₁, s₂, s₃, u even] with ρ s₁ s₂ s₃ ⟨β, s₀, even⟩
  replace s₁ := s₁.const_mul (C := (η ^ 3 * v / 128)⁻¹) (by positivity)
  replace s₂ := ((s₂.add s₃).rowMean p).const_mul (C := (η * v * (η / 2))⁻¹) (by positivity)
  refine ⟨_, ((s₀.add s₁).add s₂).mono (by field_simp; norm_num), fun g k l φ hφ => ?_⟩
  have split {a b c : ℝ} (_ : 0 ≤ a) (_ : 0 ≤ b) (_ : 0 ≤ c) (_ : a + b + c < 1) : a < 1 ∧ b ≤ 1 ∧ c ≤ 1 := by and_intros <;> linarith
  obtain ⟨l₀, l₁, l₂⟩ := split (s₀.nonneg g) (s₁.nonneg g) (s₂.nonneg g) l
  rw [inv_mul_le_one₀ (by positivity)] at l₁ l₂
  refine exists_inner μ (fun j f => (Weight.pow_eval _ (fun x => f (x % p)) j).trans (slopes_mod ..)) hη hφ 𝒜 𝒱 oI (oH (basis (neighbour p g))) (rH _)
    (even g l₀).1 (even g l₀).2 ?_ (b := η * v * ϱ / 2) (fun y => ?_) hv hε thin hϱ (by linarith) hs.1 (by linarith [hs.2]) hη.2 (by linear_combination ϱ * b) large
  · rw [rowMean, div_le_iff₀' (mod_cast card_pos.2 ⟨g, mem_row_self k⟩)] at l₂
    rw [← sum_div, div_le_iff₀ (by positivity)]
    refine (sum_le_sum fun h k => ?_).trans (l₂.trans_eq (by ring))
    refine (Weight.mono _ (fun q => (excMod_triangle _ (A h) _).trans (add_le_add le_rfl (excMod_mono (θ' := 1) _ _ (by linarith))))
      (bdd_excMod he ..) ((bdd_excMod he ..).add (bdd_excMod one_pos ..))).trans (by simp [(mem_row.1 k).2])
  · refine (μ.prob_mono (t := _ ∪ {x | η ^ 2 * v / 8 ≤ lack (basis (neighbour p g)) x}) fun x => ?_).trans <| (μ.prob_union_le ..).trans <|
      (add_le_add (prob_collide p {(y : Motives.Qbar)}) (μ.prob_ge_le (pos _) (by positivity) (bdd.comp (_, ·)))).trans ?_
    · contrapose
      simp only [Set.mem_union, Set.mem_ofPred, not_or, not_not, Set.mem_compl_iff, mem_singleton, Nat.cast_inj, not_le, lack]
      exact fun ⟨⟨i, o⟩, l⟩ => ⟨.of_comp (f := Nat.cast) i, o, by linear_combination l + v * total + v / 8 * c + η * v / 2 * full⟩
    · grw [l₁, card_singleton, Nat.cast_one, apart]; field_simp; norm_num

end RankTwoForms.Congruence.Rows.Block
