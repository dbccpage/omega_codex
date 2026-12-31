import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Vertex.Liouville
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CanonicalWeight
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Rees

noncomputable section
namespace SteinbergRankThree.Half.Vertex
open scoped NNReal
open Function Filter
open Submodule (span subset_span span_le)

variable [Datum] {𝕜 : Coef} {μ : ℕ} {f θ : Hs → Cl} {ω : Hs → ℝ≥0} {W : Submodule κ Plane} {z : Hs}

theorem height_of_mem (m : z ∈ region Hs 0) : height z = 1 := (mem_region_iff_height.1 m).antisymm (one_le_height z)

theorem canon_of_mem (m : z ∈ region Hs 0) : canon z = 1 :=
  le_antisymm (by simpa [height_of_mem m] using canon_le z) (by simpa [height_of_mem m, inv_le_one₀] using inv_canon_le z)

theorem mem_of_isVertex (h : z.IsVertex) (l : height z < ℓ) : z ∈ region Hs 0 := by
  have k (a) : ∃ c : ℚ_[ℓ], ‖z.form a‖₊ = ‖c‖₊ := by
    obtain ⟨γ, m⟩ := h
    choose i _ e using fun a : Fin 3 → ℚ_[ℓ] => Finset.exists_mem_eq_sup _ Finset.univ_nonempty (‖a ·‖₊)
    rw [← inv_smul_smul γ z, Hs.form_smul]
    simp only [Hs.factor, nnnorm_mul, nnnorm_inv, mem_region_zero.1 m, Pi.nnnorm_def, e]
    rw [← nnnorm_inv, ← nnnorm_mul]; exact ⟨_, rfl⟩
  refine mem_region.2 fun g m => ?_
  obtain ⟨c, e⟩ : ∃ c : ℚ_[ℓ], ‖g z‖₊ = ‖c‖₊ := by
    obtain ⟨i, rfl⟩ | ⟨_, ⟨a, -, rfl⟩, rfl⟩ := m
    · simpa [Hs.form, Hs.coord_eq] using k (Pi.single i.castSucc 1)
    · exact (k a).elim fun c e => ⟨c⁻¹, by simpa⟩
  have l := (le_height m z).trans_lt l
  rw [e] at l ⊢
  exact (Padic.norm_le_pow_iff_norm_lt_pow_add_one c 0).2 (by simpa using NNReal.coe_lt_coe.2 l)

theorem decayingWeightFunction_ne (z : Hs) : decayingWeightFunction z ≠ 0 := by
  have k (a b c : ℚ_[ℓ]) := Hs.form_eq_zero (z := z) (a := ![a, b, c])
  have := k 1 0 0; have := k 0 1 0; have := k 1 1 0; have := k 0 1 1; have := k 1 1 1
  clear k; simp_all [-Hs.form_eq_zero, decayingWeightFunction, Hs.form_apply, Fin.sum_univ_three]

theorem Sec_pow_le {Y : Set Hs} (n : ℕ) : Sec 𝕜 Y ω ^ n ≤ Sec 𝕜 Y (ω ^ n) :=
  n.rec (Submodule.one_le.2 (Integral 𝕜 Y).one_mem) fun n h => Submodule.mul_le.2 fun _ a _ b => pow_succ ω n ▸ mul_mem_Sec (h a) b

structure Polar (μ : ℕ) (θ : Hs → Cl) (ω : Hs → ℝ≥0) : Prop where
  pos : 0 < μ
  isFn : IsFn ⊥ θ
  isInv : IsInv ⊥ θ
  eq (z : Hs) : ‖θ z‖₊ * ω z = canon z ^ μ
  height_le (z : Hs) : height z ≤ ω z
  one : ∀ z ∈ region Hs 0, ω z = 1

theorem exists_polar : ∃ K θ ω, Polar (2 * K) θ ω := by
  obtain ⟨c, p, h⟩ := spike_decay
  obtain ⟨K, l⟩ := exists_nat_gt c⁻¹
  refine ⟨K, (decayingWeightFunction · ^ K), fun z => (canon z ^ 2 / ‖decayingWeightFunction z‖₊) ^ K, by simpa using (inv_pos.2 p).trans l, by is_fn, by unfold decayingWeightFunction; is_fn,
    fun z => by rw [nnnorm_pow, ← mul_pow, mul_div_cancel₀ _ (by simp [decayingWeightFunction_ne]), pow_mul], fun z => ?_, fun z m => by simp [canon_of_mem m, nnnorm_spike m]⟩
  refine le_trans ?_ (pow_le_pow_left' (a := height z ^ c) ?_ K)
  · rw [← NNReal.rpow_mul_natCast]; simpa using NNReal.rpow_le_rpow_of_exponent_le (one_le_height z) ((inv_le_iff_one_le_mul₀' p).1 l.le)
  · rw [le_div_comm₀ (NNReal.rpow_pos (height_pos z)) (nnnorm_pos.2 (decayingWeightFunction_ne z)), div_eq_mul_inv, ← NNReal.inv_rpow]; exact h z

namespace Polar

theorem one_le (h : Polar μ θ ω) (z) : 1 ≤ ω z := (one_le_height z).trans (h.height_le z)
theorem nnnorm_eq (h : Polar μ θ ω) (m : z ∈ region Hs 0) : ‖θ z‖₊ = 1 := by simpa [h.one z m, canon_of_mem m] using h.eq z
theorem ne_zero (h : Polar μ θ ω) (z) : θ z ≠ 0 := nnnorm_ne_zero_iff.1 (left_ne_zero_of_mul ((h.eq z).trans_ne (pow_pos (canon_pos z) _).ne'))

theorem pow (h : Polar μ θ ω) {p : ℕ} (l : 0 < p) : Polar (μ * p) (θ · ^ p) (ω ^ p) :=
  ⟨mul_pos h.pos l, h.isFn.pow p, h.isInv.pow p, fun z => by simp [pow_mul, ← h.eq, mul_pow], fun z => (h.height_le z).trans (le_self_pow (h.one_le z) l.ne'),
    fun z m => by simp [h.one z m]⟩

theorem Sec_le (h : Polar μ θ ω) {Y} (l : region Hs 0 ⊆ Y) (n : ℕ) : Sec 𝕜 Y (ω ^ n) ≤ Sec 𝕜 (region Hs 0) 1 := Sec_mono l fun z m => by simp [h.one z m]
theorem hasRed (h : Polar μ θ ω) (𝕜) : HasRed (Sec 𝕜 .univ ω) (Red (Sec 𝕜 .univ ω)) := ⟨by simpa using h.Sec_le (Set.subset_univ _) 1, rfl⟩

theorem pow_mem (h : Polar μ θ ω) (𝕜) (k : ℕ) : θ ^ k ∈ Sec 𝕜 (region Hs 0) 1 :=
  (Integral 𝕜 _).pow_mem ⟨h.isFn.mono bot_le, fun _ m => (h.nnnorm_eq m).le⟩ k

theorem isUnit (h : Polar μ θ ω) (k : ℕ) : IsUnit (red (θ ^ k)) := .of_mul_eq_one (red (θ⁻¹ ^ k)) <| by
  rw [← red_mul (g := θ⁻¹ ^ k) (h.pow_mem ⊥ k) ⟨h.isInv.isFn.pow k, fun z m => by simp [h.nnnorm_eq m]⟩, ← red_one]
  exact congrArg red (funext fun z => by simp [h.ne_zero])

theorem exists_finset {K} (h : Polar (2 * K) θ ω) : ∃ s : Finset (Hs → Cl), (∀ g ∈ s, g ∈ Sec ⊥ .univ ω) ∧ Set.EqOn (maxNorm s) ω (region Hs 1) ∧
    1 ∈ s ∧ (∀ i, xy i ∈ red '' s) ∧ Algebra.adjoin κ (red '' s) = ⊤ := by
  classical
  obtain ⟨-, C, k⟩ := ample_canon
  obtain ⟨t, p, e⟩ := k 1
  let s : Finset (Hs → Cl) := insert 1 (t.image (fun g z => g z ^ K / θ z) ∪ (.image (fun i z => coord z i) .univ ∪ lines.image fun a z => (Hs.wall a (coord z))⁻¹))
  have g {g} (m : g ∈ generators Hs) : g ∈ Sec ⊥ .univ ω := ⟨isFn_of_mem m, fun z _ => (le_height m z).trans (h.height_le z)⟩
  have d (z) : ω z = (canon z ^ 2) ^ K / ‖θ z‖₊ := by rw [← pow_mul, ← h.eq]; simp [h.ne_zero]
  have w {a} (m : a ∈ lines) := g (.inr ⟨_, ⟨a, norm_lines m, rfl⟩, rfl⟩)
  have l : ∀ g ∈ s, g ∈ Sec ⊥ .univ ω := by
    simp only [s, Finset.forall_mem_insert, Finset.forall_mem_union, Finset.forall_mem_image]
    refine ⟨⟨isFn_one, fun z _ => by simpa using h.one_le z⟩, fun g m => ⟨((p g m).isFn.pow K).div h.isInv, fun z _ => ?_⟩, fun i _ => g (.inl ⟨i, rfl⟩), fun _ => w⟩
    rw [d, nnnorm_div, nnnorm_pow]; gcongr; exact (p g m).le z
  have x (i) : xy i ∈ red '' s := ⟨(coord · i), Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))),
    red_eq ((h.hasRed ⊥).le (g (.inl ⟨i, rfl⟩))) (by simp)⟩
  refine ⟨s, l, fun z m => (Finset.sup_le fun g m => (l g m).2 z trivial).antisymm ?_, by simp [s], x,
    subalgebra_eq_top (fun i => Algebra.subset_adjoin (x i)) fun a m => ?_⟩
  · obtain ⟨g, k, b⟩ := (Finset.le_sup_iff (pow_pos (canon_pos z) 2)).1 (e m).ge
    refine Finset.le_sup_of_le (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ k))) ?_
    rw [d, nnnorm_div, nnnorm_pow]; gcongr
  refine ⟨_, Algebra.subset_adjoin ⟨_, Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))), rfl⟩, plane_ext fun z => ?_⟩
  have r := res_wall (coord_le z.2) (norm_lines m)
  have i := (h.hasRed ⊥).le (w m)
  rw [map_mul, ev_aeval, ← r.2, ev_red i, ← res_mul r.1 (i.2 z z.2), mul_inv_cancel₀, res_one, map_one]
  exact wall_ne_zero (show Hs.wall a ∈ walls (P := Hs) from ⟨a, norm_lines m, rfl⟩) _

theorem exists_subspace {K} (h : Polar (2 * K) θ ω) : ∃ W : Submodule κ Plane, W.FG ∧ 1 ≤ W ∧ (∀ i, xy i ∈ W) ∧ Algebra.adjoin κ (W : Set Plane) = ⊤ ∧
    ∀ 𝕜, W ≤ Red (Sec 𝕜 .univ ω) ∧ ∃ C, ∀ n : ℕ, Red (Sec 𝕜 (region Hs 1) (ω ^ n)) ≤ W ^ (n + C) := by
  obtain ⟨s, l, e, o, x, top⟩ := h.exists_finset
  replace o : 1 ≤ span κ (red '' s) := Submodule.one_le.2 (subset_span ⟨1, o, red_one⟩)
  refine ⟨_, Submodule.fg_span (s.finite_toSet.image red), o, fun i => subset_span (x i), by rwa [Algebra.adjoin_span], fun 𝕜 => ?_⟩
  replace l : (s : Set (Hs → Cl)) ⊆ Sec 𝕜 .univ ω := fun g m => ⟨(l g m).1.mono bot_le, (l g m).2⟩
  have sp {s : Set (Hs → Cl)} (l : s ⊆ Sec 𝕜 (region Hs 0) 1) : HasRed (span 𝕜.int s) _ := ⟨span_le.2 l, Red_span l⟩
  have r := sp (l.trans (h.hasRed 𝕜).le)
  have sub := region_mono (P := Hs) zero_le_one
  have small {N H n} (r : HasRed N H) (k : Sec 𝕜 (region Hs 1) (ω ^ n) ≤ N ⊔ Sec 𝕜 (region Hs 1) ((2⁻¹ : ℝ≥0) • ω ^ (n : ℕ))) :
      Red (Sec 𝕜 (region Hs 1) (ω ^ n)) ≤ H :=
    r.eq ▸ Red_le_of_small r.le two_inv_lt_one (k.trans (sup_le_sup_left (Sec_mono sub fun z m => by simp [h.one z m]) _))
  obtain ⟨d, g⟩ := ((domain_region 𝕜 1).generate (𝓡 := ∅) (τ := 1) (by simp) (fun g m => (l m).1) e ⟨1, Set.forall_mem_image.2 fun _ _ => le_rfl⟩).exists
  obtain ⟨t, m, f⟩ := (domain_region 𝕜 1).finite (τ := ω ^ d) <| by
    obtain ⟨n, b⟩ := h.isInv.isFn.exists_bound
    refine ⟨((((ℓ : ℝ≥0) ^ 1) ^ 3) ^ (2 * K) * ℓ ^ (n * 2)) ^ d, Set.forall_mem_image.2 fun z m => pow_le_pow_left' ?_ d⟩
    refine le_trans ?_ (mul_le_mul' (pow_le_pow_left' ((canon_le z).trans (pow_le_pow_left' (mem_region_iff_height.1 m) 3)) _) (b 1 z m))
    simp [← h.eq, h.ne_zero, mul_comm _ (ω z)]
  obtain ⟨C, c⟩ := exists_le_of_fg (fun _ _ => pow_le_pow_right' o) (Submodule.fg_span (t.finite_toSet.image red))
    fun a _ => exists_mem_pow o subset_span (top ▸ Algebra.mem_top)
  replace f := (small ((sp fun g k => h.Sec_le sub d (m g k)).mul ⟨Sec_mono sub fun _ _ => le_rfl, rfl⟩) (f _ (by simp))).trans
    (mul_le_of_le_of_le_one c (liouville 𝕜))
  refine ⟨r.eq.ge.trans (Red_mono (span_le.2 l)), C, fun n => ?_⟩
  refine (Red_mono (Sec_mono .rfl fun z _ => pow_le_pow_right' (h.one_le z) (n.le_add_left d))).trans ?_
  refine (small (n := d + n) ((r.pow n).mul ⟨h.Sec_le sub d, rfl⟩) ?_).trans ((mul_le_mul' le_rfl f).trans (pow_add ..).ge)
  simpa only [one_mul] using g 1 (one_mem _) n 2⁻¹ (by simp)

theorem exists_mul (h : Polar μ θ ω) {m n : ℕ} (a : f ∈ Sec 𝕜 (region Hs 0) 1) (b : ∀ z ∈ region Hs 2, ‖f z‖₊ ≤ ℓ ^ m * canon z ^ n) :
    ∃ g ∈ Sec 𝕜 (region Hs 1) (ω ^ (m + 3 * μ + n / μ)), θ ^ (n / μ) * g = f := by
  refine ⟨fun z => f z / θ z ^ (n / μ), ⟨a.1.div (IsFn.mono (h.isInv.pow _) bot_le), fun z k => ?_⟩,
    funext fun z => mul_div_cancel₀ _ (pow_ne_zero _ (h.ne_zero z))⟩
  obtain ⟨y, v, s, l⟩ := (a.1.mul ((h.isFn.mono bot_le).pow m)).exists_isVertex (μ * m + n : ℕ) z
  have e (z) : ‖f z * θ z ^ m‖₊ / canon z ^ ((μ * m + n : ℕ) : ℝ) ≤ 1 ↔ ‖f z‖₊ ≤ ω z ^ m * canon z ^ n := by
    rw [NNReal.rpow_natCast, div_le_one (by simp), pow_add, pow_mul, ← h.eq, mul_comm (f z), nnnorm_mul, nnnorm_pow, mul_pow, mul_assoc]
    exact mul_le_mul_iff_right₀ (pow_pos (nnnorm_pos.2 (h.ne_zero z)) _)
  replace l := (e z).1 <| l.trans <| (e y).2 <| by
    obtain l | l := lt_or_ge (height y) ℓ
    · have m := mem_of_isVertex v l
      simpa [h.one y m, canon_of_mem m] using a.2 y m
    refine (b y (mem_region_iff_height.2 ?_)).trans (by gcongr; exact l.trans (h.height_le y))
    exact (height_le_spread z y).trans ((mul_le_mul' s (mem_region_iff_height.1 k)).trans (pow_succ' ..).ge)
  have c : canon z ^ (n % μ) ≤ (ω z ^ 3) ^ μ :=
    pow_le_pow ((canon_le z).trans (pow_le_pow_left' (h.height_le z) 3)) (one_le_pow₀ (h.one_le z)) (n.mod_lt h.pos).le
  rw [← n.mod_add_div μ, pow_add, pow_mul, ← h.eq] at l
  rw [nnnorm_div, nnnorm_pow, Pi.pow_apply]
  exact NNReal.div_le_of_le_mul (l.trans ((mul_le_mul' le_rfl (mul_le_mul' c le_rfl)).trans_eq (by ring)))

end Polar

theorem exists_filtration : ∃ (μ : ℕ) (θ : Hs → Cl) (ω : Hs → ℝ≥0) (W : Submodule κ Plane), Polar μ θ ω ∧ Module.Finite κ W ∧ 1 ≤ W ∧
    (∀ 𝕜, W ≤ Red (Sec 𝕜 .univ ω)) ∧ (∀ 𝕜, ∃ C, ∀ n : ℕ, Red (Sec 𝕜 (region Hs 1) (ω ^ n)) ≤ W ^ (n + C)) ∧
    ∃ e > 0, (∃ C : ℕ, ∀ n : ℕ, 2 * Module.finrank κ ↥(W ^ n) ≤ e * (n + C) ^ 2) ∧
      ∀ g : ℕ, ∃ Z : Finset (Plane →ₐ[κ] κ), e * g ^ 2 ≤ Z.card ∧ ∃ C : ℕ, ∀ (n : ℕ) (a), ∃ b ∈ W ^ (g * n + C), a - b ∈ vanish Z ^ n := by
  obtain ⟨K, θ, ω, h⟩ := exists_polar
  obtain ⟨W, f, o, x, t, k⟩ := h.exists_subspace
  have := Module.Finite.of_fg f
  have p : ℓ.Prime := Fact.out
  refine ⟨_, _, _, W ^ ℓ, h.pow p.pos, inferInstance, one_le_pow_of_one_le' o _, fun 𝕜 => ?_, fun 𝕜 => (k 𝕜).2.imp fun C l n => ?_,
    chart.exists_volume ell_eq_zero p.two_le o x t⟩
  · exact (pow_le_pow_left' (k 𝕜).1 _).trans (((h.hasRed 𝕜).pow ℓ).eq.ge.trans (Red_mono (Sec_pow_le _)))
  · rw [← pow_mul, ← pow_mul]; exact (l _).trans (pow_le_pow_right' o (by nlinarith [p.pos]))

end SteinbergRankThree.Half.Vertex
