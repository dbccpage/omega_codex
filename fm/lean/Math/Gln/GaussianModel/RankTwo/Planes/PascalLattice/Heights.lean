import Gln.GaussianModel.RankTwo.Planes.PascalLattice.SublatticePolynomials
import Gln.GaussianModel.RankTwo.Planes.PascalLattice.Heights.CoefficientReduction

noncomputable section
namespace RankTwoForms.Planes.Pascal.Reduce
open Finset NumberField Filter Topology Real Matrix
open GaussianFoundations.Motives (Qbar)

variable {K : Subfield Qbar} {P : Problem} {β : Qbar} {l ℓ ϱ c C : ℝ} {N : ℕ} {m : ℕ × ℕ} {t : Pt}

theorem pow_div_le (σ : Qbar →+* ℂ) {z A S : ℝ} {i : ℕ} (hS : 0 < S) (hi : i ≤ S) (hc : 0 ≤ c) (hA : 0 ≤ A) (h0 : 0 ≤ z)
    (hz : z ≤ A * (c * fldRoot S ^ 2)) : ‖σ (invFact i)‖ * z ^ i ≤ exp ((3 + 2 * factConst + 2 * c) * (S * log (2 + A))) := by
  have half : 1 / 2 ≤ log (2 + A) := by linarith [log_le_log two_pos (le_add_of_nonneg_right hA), one_sub_inv_le_log_of_pos two_pos]
  calc _ ≤ ‖σ (invFact i)‖ * ((2 + A) * (exp c * fldRoot S ^ 2)) ^ i := by grw [hz]; gcongr <;> linarith [add_one_le_exp c]
    _ = exp (i * log (2 + A)) * exp (i * c) * (‖σ (invFact i)‖ * (fldRoot S ^ 2) ^ i) := by
      rw [exp_nat_mul, exp_nat_mul, exp_log (by linarith), mul_pow, mul_pow]; ring
    _ ≤ exp (S * log (2 + A)) * exp (S * c) * exp ((factConst + 1) * S) := by gcongr; exact norm_invFact_le σ hS hi
    _ ≤ _ := by rw [← exp_add, ← exp_add, exp_le_exp]; nlinarith [mul_nonneg hc hS.le, mul_pos factConst_pos hS]

def InBox (P : Problem) (ϱ : ℝ) (N : ℕ) (t : Pt) : Prop :=
  ∀ j v, ‖((P.B.1 *ᵥ fun k => (t k : Adele)) j).1 v‖ ≤ ϱ * fldRoot (P.s * P.w) * fldRoot N ^ 2

theorem inBox {X : Board} {x : Fld} {a : Pt} (z : ‖toArch x * X.area.root.1‖ ≤ c * fldRoot (X.s * X.w)) (e : ∀ j, x * t j = a j) (l : ∀ j, ‖site X N t j‖ ≤ ϱ) :
    InBox ⟨X.B, X.s, X.w, X.α⟩ (c * ϱ) N a := fun j v => by
  have E : ((X.B.1 *ᵥ fun k => (a k : Adele)) j).1 = fldRoot N ^ 2 • (toArch x * X.area.root.1 * site X N t j) := by
    have o : X.area.root.1 * X.area⁻¹.root.1 = 1 := congrArg Prod.fst X.area.root_mul_inv
    rw [site, Pi.smul_apply, mul_smul_comm, smul_inv_smul₀ (by positivity)]
    simp only [Board.axes, mulVec, dotProduct, Fin.sum_univ_two, Prod.fst_add, Prod.fst_mul, toAdele_fst, ← e, map_mul, Matrix.smul_apply, smul_eq_mul, Letters.arch_apply]
    linear_combination -(toArch x * ((X.B j 0).1 * toArch (t 0) + (X.B j 1).1 * toArch (t 1))) * o
  grw [ArchOf.norm_apply_le, E, norm_smul, norm_mul_le_of_le z (l j), norm_of_nonneg (by positivity)]
  exact le_of_eq (by ring)

theorem exists_place (σ : Qbar →+* ℂ) : ∃ (τ : Qbar →+* ℂ) (v : InfinitePlace Fld), τ.comp datum.emb = v.embedding ∧ ∀ x, ‖σ x‖ = ‖τ x‖ := by
  obtain h | h := InfinitePlace.embedding_mk_eq (σ.comp datum.emb)
  exacts [⟨σ, _, h.symm, fun _ => rfl⟩, ⟨ComplexEmbedding.conjugate σ, _, h.symm, by simp⟩]

def rate (ϱ : ℝ) : ℝ := 3 + 2 * factConst + 2 * (2 * |ϱ|)

theorem rate_mul (o : 1 ≤ c) : 1 + rate (c * ϱ) ≤ (1 + rate ϱ) * c := by
  rw [rate, rate, abs_mul, abs_of_pos (one_pos.trans_le o)]; nlinarith [factConst_pos]

structure Witness (P : Problem) (β : Qbar) (ℓ l : ℝ) : Prop where
  den : P.Denominator β
  length (σ : Qbar →+* ℂ) (v : InfinitePlace Fld) : σ.comp datum.emb = v.embedding → ∀ i, ‖σ β * ((P.B i 0).1 v * σ P.α + (P.B i 1).1 v)‖ ≤ ℓ
  le : P.s * log (2 + ℓ / fldRoot (P.s / P.w)) + P.w * log (2 + column P.B 0 * fldRoot (P.s / P.w)) ≤ l

namespace Witness
variable (H : Witness P β ℓ l)
include H

theorem size : P.Bound l := ⟨β, ℓ, H.den, H.length, H.le⟩

theorem below (hN : 0 < N) (ht : InBox P ϱ N t) (hm : m ∈ triangle (P.s * N) (P.w * N)) : Below (lead β m * monom P.α m t) (exp (rate ϱ * l * N)) := by
  intro τ
  obtain ⟨σ, v, e, n⟩ := exists_place τ
  have L := H.length σ v e
  have hℓ : 0 ≤ ℓ := (norm_nonneg _).trans (L 0)
  have col := column_nonneg P.B 0
  have det : (P.B 0 0).1 v * (P.B 1 1).1 v - (P.B 0 1).1 v * (P.B 1 0).1 v = 1 := congrArg (·.1 v) ((det_fin_two _).symm.trans P.B.2)
  let u (j) : ℂ := (P.B j 0).1 v * σ (intEmb (t 0)) + (P.B j 1).1 v * σ (intEmb (t 1))
  have hu (j) : ‖u j‖ ≤ |ϱ| * fldRoot (P.s * P.w) * fldRoot N ^ 2 := by
    have (a : FldInt) : σ (intEmb a) = toArch a v := congr($e a)
    grw [← le_abs_self ϱ, ← ht j v]; simp [u, this, mulVec, dotProduct]
  have hS : (0 : ℝ) < P.s * N := by positivity
  have hW : (0 : ℝ) < P.w * N := by positivity
  have r : fldRoot (P.s / P.w) = fldRoot P.s / fldRoot P.w := by rw [div_eq_mul_inv (P.s : ℝ), fldRoot_mul, fldRoot_inv, ← div_eq_mul_inv] <;> positivity
  have x : ‖σ (β * (intEmb (t 0) - P.α * intEmb (t 1)))‖ ≤ ℓ / fldRoot (P.s / P.w) * (2 * |ϱ| * fldRoot (P.s * N) ^ 2) := by
    have e : σ (β * (intEmb (t 0) - P.α * intEmb (t 1))) =
        σ β * ((P.B 1 0).1 v * σ P.α + (P.B 1 1).1 v) * u 0 - σ β * ((P.B 0 0).1 v * σ P.α + (P.B 0 1).1 v) * u 1 := by
      simp only [u, map_mul, map_sub]
      linear_combination -(σ β * (σ (intEmb (t 0)) - σ P.α * σ (intEmb (t 1)))) * det
    grw [e, norm_sub_le, norm_mul _ (u 0), norm_mul _ (u 1), L, L, hu, hu]
    rw [r, fldRoot_mul P.s.pos P.w.pos, fldRoot_mul P.s.pos (mod_cast hN)]; exact le_of_eq (by field)
  have y : ‖σ (intEmb (t 1))‖ ≤ column P.B 0 * fldRoot (P.s / P.w) * (2 * |ϱ| * fldRoot (P.w * N) ^ 2) := by
    have e : σ (intEmb (t 1)) = (P.B 0 0).1 v * u 1 - (P.B 1 0).1 v * u 0 := by linear_combination -σ (intEmb (t 1)) * det
    grw [e, norm_sub_le, norm_mul, norm_mul, abs_le_column, abs_le_column, hu, hu]
    rw [r, fldRoot_mul P.s.pos P.w.pos, fldRoot_mul P.w.pos (mod_cast hN)]; exact le_of_eq (by field)
  simp only [triangle, mem_filter, mem_product, mem_range_succ_iff, Nat.le_floor_iff hS.le, Nat.le_floor_iff hW.le] at hm
  have := factConst_pos
  calc _ = _ := by rw [n]; simp only [lead, monom, map_mul, map_pow, norm_mul, norm_pow]; ring
    _ ≤ _ := mul_le_mul (pow_div_le σ hS hm.1.1 (by positivity) (by positivity) (norm_nonneg _) x)
      (pow_div_le σ hW hm.1.2 (by positivity) (by positivity) (norm_nonneg _) y) (by positivity) (by positivity)
    _ ≤ _ := by grw [← exp_add, rate, ← H.le]; exact le_of_eq (by congr 1; ring)

theorem eventually_below (C : ℝ) : ∀ᶠ N : ℕ in atTop, ∀ T ⊆ triangle (P.s * N) (P.w * N), ∀ f, Short P.α β C T f →
    ∀ ϱ t, InBox P ϱ N t → Below (f t) (exp ((1 + rate ϱ) * l * N)) := by
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_exp_iff.2 H.size.pos)).const_mul ((P.s + 1) * (P.w + 1) * |C|)
  filter_upwards [lim.eventually_le_const (u := 1) (by simp), eventually_gt_atTop 0] with N few hN T sub f ⟨c, hc, e⟩ ϱ t ht σ
  have few : #(triangle (P.s * N) (P.w * N)) * |C| ≤ exp l ^ N := calc
    _ ≤ (P.s * N + N : ℝ) * (P.w * N + N) * |C| := by
      grw [triangle, card_filter_le, card_product, card_range, card_range]
      push_cast
      gcongr <;> first | exact Nat.floor_le (by positivity) | exact mod_cast hN
    _ ≤ _ := (div_le_one (by positivity)).1 (le_of_eq_of_le (by ring) few)
  rw [e, Finset.sum_apply, map_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => |C| * exp (rate ϱ * l * N)) fun m hm => ?_).trans ?_
  · grw [Pi.smul_apply, smul_eq_mul, mul_assoc, map_mul, norm_mul, H.below hN ht (sub hm) σ, hc m hm σ, ← le_abs_self C]
  · grw [sum_const, nsmul_eq_mul, card_le_card sub, ← mul_assoc, few, ← exp_nat_mul, ← exp_add]
    exact le_of_eq (by congr 1; ring)

theorem setting (le : fldRange ≤ K) (hα : P.α ∈ K) (hβ : β ∈ K) (hC : Radius K C) (hN : 0 < N) : Setting K P.α β (P.s * N) (P.w * N) C := by
  refine ⟨by positivity, by positivity, hC, hα, H.den.ne_zero, mem_subfieldIntegers.2 ⟨hβ, H.den.integral⟩, le, H.den.mul,
    fun p k hk => H.den.choose p.ideal.asIdeal k (by simpa using p.2) ?_ ?_⟩
  · rw [p.mem_ideal_pow, map_natCast, ZMod.natCast_eq_zero_iff, p.absNorm_ideal]
    exact Nat.not_dvd_of_pos_of_lt p.2.pos (lt_self_pow₀ p.2.one_lt one_lt_two)
  · rwa [mul_div_mul_right _ _ (by positivity), Nat.le_floor_iff (by positivity)] at hk

theorem exists_basis [NumberField K] (hK : fldRange ≤ K) (hα : P.α ∈ K) (hβ : β ∈ K) (ϱ : ℝ) : ∀ᶠ N : ℕ in atTop,
    ∃ f : triangle (P.s * N) (P.w * N) → Pt → Qbar, (∀ m, IsInt K P.α (P.s * N) (P.w * N) (f m)) ∧
      polys P.α (P.s * N) (P.w * N) ≤ .span Qbar (.range f) ∧
      ∀ m (t : Pt), InBox P ϱ N t → Below (f m t) (exp ((1 + rate ϱ) * l * N)) := by
  obtain ⟨C, hC⟩ := exists_radius K
  have hC : Radius K (max C 1) := fun x hx => (hC x hx).imp fun y h => ⟨h.1, fun σ => le_max_of_le_left (h.2 σ)⟩
  filter_upwards [H.eventually_below (max C 1), eventually_gt_atTop 0] with N below hN
  have E := H.setting hK hα hβ hC hN
  choose f int leads T sub short using fun m : triangle (P.s * N) (P.w * N) => E.exists_short le_sup_right m.2
  exact ⟨f, int, polys_le_of_leads E.s E.w fun m hm => ⟨_, lead_ne_zero H.den.ne_zero, _, Submodule.subset_span (Set.mem_range_self _), leads ⟨m, hm⟩⟩,
    fun m => below _ (sub m) _ (short m) _⟩

end Witness

theorem witness_zero (z : P.α = 0) (l : (P.w : ℝ) ≤ P.s) : Witness P 1 (Lattices.size P.B) (6 * (P.s * log (Lattices.size P.B))) := by
  refine ⟨⟨one_ne_zero, isIntegral_one, by simp [z, isIntegral_zero], fun 𝔭 k p _ _ =>
    ⟨1, fun o => p.ne_one (Ideal.absNorm_eq_one_iff.2 (𝔭.eq_top_iff_one.2 o)), by cases k <;> simp [z, isIntegral_zero, isIntegral_one]⟩⟩,
    fun σ v _ i => by simpa [z] using (abs_le_column P.B 1 i v).trans (column_le ..), ?_⟩
  have b := Lattices.two_le_size P.B; have := column_nonneg P.B 0
  have r := (one_le_div P.w.pos).2 l
  have half : 1 / 2 ≤ log (Lattices.size P.B) := by linarith [log_le_log two_pos b, one_sub_inv_le_log_of_pos two_pos]
  have q : 2 + Lattices.size P.B ≤ Lattices.size P.B ^ 2 := by nlinarith
  have y : 2 + column P.B 0 * fldRoot (P.s / P.w) ≤ Lattices.size P.B ^ 2 * (P.s / P.w) := by
    grw [column_le, fldRoot_le_sqrt r, sqrt_le_self_iff.2 (.inr r), ← q]; linarith
  grw [y, div_le_self (by positivity) (one_le_fldRoot r), q, log_mul (by positivity) (by positivity), log_le_self (zero_le_one.trans r), log_pow,
    mul_add, mul_div_cancel₀ _ P.w.pos.ne']
  push_cast; nlinarith [P.s.pos]

theorem exists_field (α β : Qbar) : ∃ (K : Subfield Qbar) (_ : NumberField K), fldRange ≤ K ∧ α ∈ K ∧ β ∈ K := by
  let E := IntermediateField.adjoin fldRange {α, β}
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic fldRange Qbar := .tower_top (K := ℚ) _
  have : FiniteDimensional fldRange E := IntermediateField.finiteDimensional_adjoin fun x _ => this.isIntegral.isIntegral x
  exact ⟨E.toSubfield, .of_module_finite fldRange E, fun x h => E.algebraMap_mem ⟨x, h⟩,
    IntermediateField.subset_adjoin _ _ (.inl rfl), IntermediateField.subset_adjoin _ _ (.inr rfl)⟩

theorem exists_witness [NumberField K] (hα : P.α ∈ K) : ∃ (β : ℤ) (ℓ l : ℝ), Witness P β ℓ l := by
  have alg (x : Qbar) : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 ((AlgebraicClosure.isAlgebraic ℚ).1 x)
  choose d d0 int using fun k => (alg (Ring.choose P.α k)).exists_integral_multiple
  let β := ∏ k ∈ range (⌊(P.s / P.w : ℝ)⌋₊ + 2), d k
  have h (k) (hk : k ≤ ⌊(P.s / P.w : ℝ)⌋₊ + 1) : IsIntegral ℤ (β ^ k * Ring.choose P.α k) := by
    obtain rfl | k0 := eq_or_ne k 0
    · simp [isIntegral_one]
    obtain ⟨c, e⟩ : d k ∣ β ^ k := dvd_pow (dvd_prod_of_mem _ (mem_range_succ_iff.2 hk)) k0
    convert (isIntegral_intCast c).mul (int k) using 1
    rw [← Int.cast_pow, e, zsmul_eq_mul]; push_cast; ring
  refine ⟨β, ‖(β : ℂ)‖ * (column P.B 0 * house (⟨P.α, hα⟩ : K) + column P.B 1), _,
    ⟨Int.cast_ne_zero.2 (prod_ne_zero_iff.2 fun k _ => d0 k), isIntegral_intCast _, by simpa using h 1 (by omega),
      fun 𝔭 k p _ hk => ⟨1, fun o => p.ne_one (Ideal.absNorm_eq_one_iff.2 (𝔭.eq_top_iff_one.2 o)), ?_⟩⟩, fun σ v _ i => ?_, le_rfl⟩
  · simpa using h k (Nat.le_succ_of_le (Nat.le_floor hk))
  · have : ‖σ P.α‖ ≤ house (⟨P.α, hα⟩ : K) := norm_embedding_le_house (⟨P.α, hα⟩ : K) (σ.comp K.subtype)
    have col := column_nonneg P.B 0
    grw [map_intCast, norm_mul, norm_add_le, norm_mul, abs_le_column, abs_le_column, this]

instance : Heights where
  round_int := exists_radius
  exists_basis ϱ := .intro (1 + rate ϱ) fun X l ⟨x, c, x₀, o, int, z, b⟩ => by
    have := b.pos
    obtain ⟨β, _, den, length, le⟩ := b
    obtain ⟨K, n, k₁, k₂, k₃⟩ := exists_field X.α β
    obtain ⟨k, y, Y⟩ := X.aux.imp fun k h => int 0 _ (h 0)
    have y₀ : y ≠ 0 := by rintro rfl; simp [x₀] at Y
    have lift t (m : t ∈ X.pts) : ∃ a : Pt, (∀ j, x * t j = a j) ∧ y • t = auxMu ^ k • a := (Classical.skolem.1 fun j => int j _ (m j trivial)).imp fun a e =>
      ⟨e, funext fun j => RingOfIntegers.coe_injective (by simp only [Pi.smul_apply, smul_eq_mul, map_mul, ← RingOfIntegers.coe_eq_algebraMap, ← Y, ← e]; ring)⟩
    refine ⟨K, n, ?_⟩
    filter_upwards [Witness.exists_basis ⟨den, length, le⟩ k₁ k₂ k₃ (c * ϱ), eventually_gt_atTop 0] with N ⟨f, I, span, small⟩ p
    have s : (0 : ℝ) < X.s * N := by positivity
    have w : (0 : ℝ) < X.w * N := by positivity
    choose g J E using fun m => ((I m).on (Λ := ⊤) k₁).transport (Λ' := X.pts) (C := y • 1) (k := k) s w
      (fun _ => polys_basis (α := X.α) s w (.inr (by simp)) (.inr (by simp))) fun t m => (lift t m).imp fun _ h => ⟨trivial, by rw [smul_mulVec, one_mulVec, h.2]⟩
    simp only [smul_mulVec, one_mulVec] at E
    refine ⟨g, J, fun u m => ?_, fun m t i h σ => ?_⟩
    · obtain ⟨v, i, e⟩ := exists_smul y₀ (polys_affine s w 0 (auxMu ^ k) m)
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Qbar).1 (span i)
      refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨a, eq_of_smul (pow_ne_zero k auxMu_ne_zero) (sum_mem fun m _ => Submodule.smul_mem _ _ (J m).poly) m fun t => ?_⟩
      simpa only [zero_add, Finset.sum_apply, Pi.smul_apply, E _ _ _ (smul_comm ..)] using e t
    obtain ⟨a, e, e'⟩ := lift t i
    grw [E m t a e', small m a (inBox z e h) σ, rate_mul o]; exact le_of_eq (by congr 1; field)
  exists_basis_zero ϱ := .intro ((1 + rate ϱ) * 6) fun X z l e => by
    have H := witness_zero (P := ⟨X.B, X.s, X.w, X.α⟩) z l
    have := H.size.pos
    filter_upwards [H.exists_basis le_rfl (z ▸ zero_mem _) (one_mem _) (X.area.skew * ϱ)] with N ⟨f, I, span, small⟩
    refine ⟨f, I, span, fun m t h σ => ?_⟩
    grw [small m t (inBox (x := 1) (by rw [map_one, one_mul, ← e]; exact Board.norm_root_le _) (fun _ => one_mul _) h) σ, rate_mul X.area.one_le_skew]
    exact le_of_eq (by congr 1; ring)
  round K _ α s w hK hα hs hw := by
    obtain ⟨s, rfl⟩ : ∃ a : Leg, (a : ℝ) = s := ⟨_, Leg.coe_real hs⟩
    obtain ⟨w, rfl⟩ : ∃ a : Leg, (a : ℝ) = w := ⟨_, Leg.coe_real hw⟩
    obtain ⟨β, ℓ, l, H⟩ := exists_witness (P := ⟨1, s, w, α⟩) hα
    obtain ⟨C, hC⟩ := exists_radius K
    refine ⟨fun ϱ => (1 + rate (ϱ / fldRoot (s * w))) * l, ?_⟩
    filter_upwards [H.eventually_below C, eventually_gt_atTop 0] with N below hN f poly mem
    obtain ⟨g, int, short⟩ := (H.setting hK hα (intCast_mem ..) hC hN).round poly mem
    refine ⟨g, int, fun ϱ t ht => below _ le_rfl _ short _ t fun j v => ?_⟩
    rw [div_mul_cancel₀ ϱ (exp_ne_zero _)]
    exact (Adele.norm_apply_le _ v).trans (by simpa using ht j)

end RankTwoForms.Planes.Pascal.Reduce
