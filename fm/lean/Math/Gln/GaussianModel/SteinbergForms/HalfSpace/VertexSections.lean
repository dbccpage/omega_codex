import Gln.GaussianModel.SteinbergForms.HalfSpace.Vertex.Filtration
import Gln.GaussianModel.SteinbergForms.HalfSpace.Vertex.Jets

noncomputable section
namespace SteinbergForms.Lam
open SteinbergRankThree.Half
open scoped NNReal MatrixGroups Topology
open Function Set Filter

open MvPowerSeries (coeff)

variable [SteinbergRankThree.Datum] {𝔪 : ℕ}

def Spans (𝔪 : ℕ) (χ : ℝ) : Prop := ∃ R C : ℕ, ∀ ε > 0, ∀ 𝕜 : Coef, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ∃ t : Finset (Hs 𝔪 → Cl),
  (∀ g ∈ t, g ∈ Sec 𝕜 (region (Hs 𝔪) R) ((ℓ : ℝ≥0) ^ m • canon ^ n) ⊓ Sec 𝕜 (region (Hs 𝔪) 0) 1) ∧ t.card ≤ (χ + ε) * (n + C * m) ^ 𝔪 ∧
    Sec 𝕜 (region (Hs 𝔪) R) ((ℓ : ℝ≥0) ^ m • canon ^ n) ⊓ Sec 𝕜 (region (Hs 𝔪) 0) 1 ≤
      Submodule.span 𝕜.int t ⊔ Sec 𝕜 (region (Hs 𝔪) 0) fun _ => (ℓ : ℝ≥0)⁻¹ ^ m

def Packs (𝔪 : ℕ) (χ : ℝ) : Prop := ∀ ε > 0, ∃ c > (0 : ℝ), ∀ᶠ η : ℝ in 𝓝[>] 0, ∃ (𝕜₀ : Coef) (Z : Finset (Hs 𝔪)), χ - ε ≤ Z.card * η ^ 𝔪 / 𝔪.factorial ∧
  (∀ z ∈ Z, z ∈ region (Hs 𝔪) 0 ∧ 𝕜₀.Has z) ∧ (Z : Set (Hs 𝔪)).Pairwise (fun y z => ‖y.vec - z.vec‖₊ = 1) ∧ ∃ n₀ : ℕ,
    ∀ 𝕜 ≥ 𝕜₀, ∀ (ι : Type) [Fintype ι] (n : ι → ℕ), (∀ i, n₀ ≤ n i) → ∀ a : Hs 𝔪 → (Var (Hs 𝔪) →₀ ℕ) → 𝕜.int,
      ∃ f ∈ ∏ i, Sec 𝕜 univ fun z => (canon z * (height z)⁻¹ ^ c) ^ n i,
        ∀ z ∈ Z, ∀ α : Var (Hs 𝔪) →₀ ℕ, (α.degree : ℝ) < η * ∑ i, n i → coeff α (taylor z f) = a z α

namespace Vertex.Polar
open SteinbergRankThree.Half.Vertex

variable {μ e : ℕ} {θ : Hs 𝔪 → Cl} {ω : Hs 𝔪 → ℝ≥0} {W : Submodule κ (Plane 𝔪)}

theorem spans (h : Polar μ θ ω) [Module.Finite κ W] (up : ∀ 𝕜, ∃ C, ∀ n : ℕ, Red (Sec 𝕜 (region (Hs 𝔪) 1) (ω ^ n)) ≤ W ^ (n + C)) {B : ℕ}
    (r : ∀ n : ℕ, 𝔪.factorial * Module.finrank κ ↥(W ^ n) ≤ e * (n + B) ^ 𝔪) : Spans 𝔪 (e * (μ : ℝ)⁻¹ ^ 𝔪 / 𝔪.factorial) := by
  refine ⟨2, 2 * μ, fun ε p 𝕜 => ?_⟩
  obtain ⟨C, up⟩ := up 𝕜
  have t : Tendsto (fun N : ℕ => e * ((μ : ℝ)⁻¹ + ((𝔪 + 1) * μ + C + B) / N) ^ 𝔪 / 𝔪.factorial) atTop _ :=
    ((((tendsto_const_div_atTop_nhds_zero_nat _).const_add _).pow 𝔪).const_mul _).div_const (𝔪.factorial : ℝ)
  rw [add_zero] at t
  filter_upwards [eventually_forall_ge_atTop.2 (t.eventually_le_const (lt_add_of_pos_right _ p)), eventually_gt_atTop 0] with n k z m
  obtain ⟨t, a, b, c⟩ := exists_generators (M := Sec 𝕜 (region (Hs 𝔪) 2) ((ℓ : ℝ≥0) ^ m • canon ^ n) ⊓ _) inf_le_right
    (H := (κ ∙ red (θ ^ (n / μ))) * W ^ (m + m + (𝔪 + 1) * μ + n / μ + C)) (pow_pos (inv_pos.2 ell_pos) m) fun c l f i k => by
      obtain ⟨g, s, rfl⟩ := h.exists_mul (m := m + m) (n := n) i fun z m => by
        rw [pow_add, mul_assoc, ← inv_mul_le_iff₀ (pow_pos ell_pos _), ← inv_pow]
        exact (mul_le_mul' l.le le_rfl).trans ((nnnorm_mul ..).ge.trans (k.1.2 z m))
      rw [red_mul (h.pow_mem 𝕜 _) (h.Sec_le (region_mono zero_le_one) _ s)]
      exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (up _ (red_mem s))
  refine ⟨t, a, le_trans ?_ (mul_le_mul_of_nonneg_right (k (n + 2 * μ * m) (by simp)) (by positivity)), c⟩
  replace b := b.trans ((finrank_mul_le ..).trans (mul_le_of_le_one_left' (finrank_span_singleton (h.isUnit _).ne_zero).le))
  have := h.pos
  calc (t.card : ℝ) ≤ e * (m + m + (𝔪 + 1) * μ + (n / μ : ℕ) + C + B) ^ 𝔪 / 𝔪.factorial := by
        rw [le_div_iff₀' (by positivity)]; exact_mod_cast (Nat.mul_le_mul_left 𝔪.factorial b).trans (r _)
    _ ≤ e * (m + m + (𝔪 + 1) * μ + n / μ + C + B) ^ 𝔪 / 𝔪.factorial := by gcongr; exact Nat.cast_div_le
    _ = _ := by rw [div_mul_eq_mul_div, mul_assoc (e : ℝ), ← mul_pow]; congr 3; push_cast; field_simp; ring

theorem decay (h : Polar μ θ ω) (𝕜 : Coef) {c : ℝ} {n j : ℕ} (l : j + ⌈c * n⌉₊ + (𝔪 + 1) * μ ≤ n / μ) :
    (𝕜.int ∙ θ ^ (n / μ)) * Sec 𝕜 univ ω ^ j ≤ Sec 𝕜 univ fun z => (canon z * (height z)⁻¹ ^ c) ^ n := by
  have t : 𝕜.int ∙ θ ^ (n / μ) ≤ Sec 𝕜 univ ((‖θ ·‖₊) ^ (n / μ)) :=
    (Submodule.span_singleton_le_iff_mem ..).2 (pow_mem_Sec ⟨h.isFn.mono bot_le, fun _ _ => le_rfl⟩ _)
  refine Submodule.mul_le.2 fun f a g b => Sec_mono .rfl (fun z _ => ?_) (mul_mem_Sec (t a) (Sec_pow_le j b))
  have o := h.one_le z
  have p := canon_pos z
  have a : (ω z)⁻¹ ^ ⌈c * n⌉₊ ≤ ((height z)⁻¹ ^ c) ^ n := by
    refine (pow_le_pow_left' (inv_anti₀ (height_pos z) (h.height_le z)) _).trans ?_
    rw [← NNReal.rpow_mul_natCast, ← NNReal.rpow_natCast]
    exact NNReal.rpow_le_rpow_of_exponent_ge (by simp) (inv_le_one_of_one_le₀ (by simp)) (Nat.le_ceil _)
  have b : ((ω z ^ (𝔪 + 1)) ^ μ)⁻¹ ≤ canon z ^ (n % μ) := inv_le_of_inv_le₀ (by positivity) <| (inv_pow ..).ge.trans <|
    pow_le_pow ((inv_canon_le z).trans (pow_le_pow_left' (h.height_le z) _)) (one_le_pow₀ o) (n.mod_lt h.pos).le
  obtain ⟨d, k⟩ := Nat.exists_eq_add_of_le l
  calc _ ≤ ‖θ z‖₊ ^ (n / μ) * ω z ^ j * ω z ^ d := le_mul_of_one_le_right' (one_le_pow₀ o)
    _ = ((ω z ^ (𝔪 + 1)) ^ μ)⁻¹ * (canon z ^ μ) ^ (n / μ) * (ω z)⁻¹ ^ ⌈c * n⌉₊ := by rw [← h.eq, k, inv_pow]; field_simp; ring
    _ ≤ _ := (mul_le_mul' (mul_le_mul' b le_rfl) a).trans_eq (by rw [← pow_mul, ← pow_add, n.mod_add_div, mul_pow])

theorem packs (h : Polar μ θ ω) (o : 1 ≤ W) (low : ∀ 𝕜, W ≤ Red (Sec 𝕜 univ ω))
    (grid : ∀ g : ℕ, 0 < g → ∃ Z : Finset (Plane 𝔪 →ₐ[κ] κ), e * g ^ 𝔪 ≤ Z.card ∧ ∃ C : ℕ, ∀ (n : ℕ) (a), ∃ b ∈ W ^ (g * n + C), a - b ∈ vanish Z ^ n) :
    Packs 𝔪 (e * (μ : ℝ)⁻¹ ^ 𝔪 / 𝔪.factorial) := fun ε p => by
  obtain ⟨b, ⟨pb, lt⟩, near⟩ : ∃ b ∈ Ioo 0 (μ : ℝ)⁻¹, e * (μ : ℝ)⁻¹ ^ 𝔪 / 𝔪.factorial - ε < e * b ^ 𝔪 / 𝔪.factorial :=
    (Eventually.and (Ioo_mem_nhdsLT (inv_pos.2 (Nat.cast_pos.2 h.pos))) (nhdsWithin_le_nhds
      (continuousAt_const.eventually_lt (g := fun b : ℝ => e * b ^ 𝔪 / 𝔪.factorial) (x₀ := (μ : ℝ)⁻¹) (by fun_prop) (sub_lt_self _ p)))).exists
  obtain ⟨c, pc, sum⟩ : ∃ c > 0, (μ : ℝ)⁻¹ = b + 3 * c := ⟨((μ : ℝ)⁻¹ - b) / 3, by linarith, by ring⟩
  refine ⟨c, pc, ?_⟩
  have t := ((((tendsto_nat_floor_mul_div_atTop pb.le).comp tendsto_inv_nhdsGT_zero).pow 𝔪).const_mul (e : ℝ)).div_const (𝔪.factorial : ℝ)
  filter_upwards [t.eventually_const_le near, Ioo_mem_nhdsGT pb] with η near ⟨pη, lη⟩
  have pos : 0 < ⌊b * η⁻¹⌋₊ := Nat.floor_pos.2 ((one_le_div pη).2 lη.le)
  have le : ⌊b * η⁻¹⌋₊ * η ≤ b := (le_mul_inv_iff₀ pη).1 (Nat.floor_le (by positivity))
  rw [comp_apply, div_inv_eq_mul, mul_pow, ← mul_assoc] at near
  generalize ⌊b * η⁻¹⌋₊ = g at near le pos
  obtain ⟨Z, card, C, jets⟩ := grid g pos
  obtain ⟨𝕜₀, has⟩ := (Z.eventually_all.2 fun χ _ => Coef.eventually_has (lift χ).1).exists
  have inj : Injective fun χ => (lift (𝔪 := 𝔪) χ).1 := Subtype.val_injective.comp (injective_surjInv _)
  refine ⟨𝕜₀, Z.map ⟨_, inj⟩, near.trans (by rw [Z.card_map]; gcongr; exact_mod_cast card), Finset.forall_mem_map.2 fun χ m => ⟨(lift χ).2, has χ m⟩,
    Finset.forall_mem_map.2 fun χ _ => Finset.forall_mem_map.2 fun ψ _ n => nnnorm_lift_sub (inj.ne_iff.1 n), ⌈(g + C + (𝔪 + 1) * μ + 3) / c⌉₊, fun 𝕜 l ι _ n big a => ?_⟩
  simp only [Nat.ceil_le, div_le_iff₀' pc] at big
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact ⟨0, zero_mem _, fun _ _ _ l => (l.not_ge (by simp)).elim⟩
  have := g.cast_nonneg (α := ℝ); have := C.cast_nonneg (α := ℝ); have : (0 : ℝ) ≤ (𝔪 + 1) * μ := by positivity
  have r := HasRed.prod (s := .univ) fun i =>
    have l := singleton_subset_iff.2 (h.pow_mem 𝕜 (n i / μ))
    HasRed.mul ⟨Submodule.span_le.2 l, Red_span l⟩ ((h.hasRed 𝕜).pow ⌈(b + c) * n i⌉₊)
  have deg : g * ⌈η * ∑ i, n i⌉₊ + C ≤ ∑ i, ⌈(b + c) * n i⌉₊ := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have s : (b + c) * ∑ i, n i ≤ ∑ i, ⌈(b + c) * n i⌉₊ := by push_cast [Finset.mul_sum]; gcongr; exact Nat.le_ceil _
    have t : (n i : ℝ) ≤ ∑ i, n i := mod_cast Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ i)
    have u := Nat.ceil_lt_add_one (a := η * ∑ i, n i) (by positivity)
    rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Nat.cast_mul]
    linarith [big i, mul_le_mul_of_nonneg_left t pc.le, mul_le_mul_of_nonneg_left u.le g.cast_nonneg, mul_le_mul_of_nonneg_left le (∑ i, n i).cast_nonneg]
  obtain ⟨f, m, k⟩ := exists_jets r.le (n := ⌈η * ∑ i, n i⌉₊) (fun χ m i => l (has χ m i)) (fun φ => by
    obtain ⟨φ, rfl⟩ := (IsUnit.prod_univ_iff.2 fun i => h.isUnit (n i / μ)).dvd (a := φ)
    obtain ⟨ψ, p, q⟩ := jets ⌈η * ∑ i, n i⌉₊ φ
    refine ⟨_ * ψ, ?_, mul_sub _ φ ψ ▸ Ideal.mul_mem_left _ _ q⟩
    rw [r.eq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Submodule.prod_span]
    exact Submodule.mul_mem_mul (Submodule.subset_span (finsetProd_mem_finsetProd _ _ _ (by simp))) (pow_le_pow_left' (low 𝕜) _ (pow_le_pow_right' o deg p)))
    fun χ => a (lift χ)
  refine ⟨f, Finset.prod_le_prod (fun i _ => h.decay 𝕜 ?_) m, Finset.forall_mem_map.2 fun χ m α l => k χ m α (Nat.lt_ceil.2 l)⟩
  rw [← Nat.floor_div_eq_div (K := ℝ), div_eq_inv_mul, sum]
  refine Nat.le_floor ?_; push_cast
  linarith [big i, Nat.ceil_lt_add_one (a := c * n i) (by positivity), Nat.ceil_lt_add_one (a := (b + c) * n i) (by positivity)]

end Vertex.Polar

theorem exists_volume (𝔪 : ℕ) : ∃ χ > 0, Spans 𝔪 χ ∧ Packs 𝔪 χ := by
  obtain ⟨μ, θ, ω, W, h, _, o, low, up, e, p, ⟨B, r⟩, grid⟩ := Vertex.exists_filtration 𝔪
  exact ⟨_, by have := h.pos; positivity, h.spans up r, h.packs o low grid⟩

end SteinbergForms.Lam
