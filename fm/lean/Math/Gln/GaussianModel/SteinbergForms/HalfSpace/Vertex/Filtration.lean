import Gln.GaussianModel.SteinbergForms.HalfSpace.Vertex.Liouville
import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.Peaks
import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.Vertices
import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.MaximumPrinciple
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Rees

noncomputable section
namespace SteinbergForms.Lam.Vertex
open SteinbergRankThree.Half SteinbergRankThree.Half.Vertex
open scoped NNReal
open Function Filter
open Submodule (span subset_span span_le)

variable [SteinbergRankThree.Datum] {𝔪 : ℕ} {𝕜 : Coef} {μ : ℕ} {f θ : Hs 𝔪 → Cl} {ω : Hs 𝔪 → ℝ≥0} {W : Submodule κ (Plane 𝔪)} {z : Hs 𝔪}

theorem Sec_pow_le {Y : Set (Hs 𝔪)} (n : ℕ) : Sec 𝕜 Y ω ^ n ≤ Sec 𝕜 Y (ω ^ n) :=
  n.rec (Submodule.one_le.2 (Integral 𝕜 Y).one_mem) fun n h => Submodule.mul_le.2 fun _ a _ b => pow_succ ω n ▸ mul_mem_Sec (h a) b

structure Polar (μ : ℕ) (θ : Hs 𝔪 → Cl) (ω : Hs 𝔪 → ℝ≥0) : Prop where
  pos : 0 < μ
  isFn : IsFn ⊥ θ
  isInv : IsInv ⊥ θ
  eq (z : Hs 𝔪) : ‖θ z‖₊ * ω z = canon z ^ μ
  height_le (z : Hs 𝔪) : height z ≤ ω z
  one : ∀ z ∈ region (Hs 𝔪) 0, ω z = 1

theorem polar_standardVertexPeak (𝔪) : Polar (peakDeg 𝔪) standardVertexPeak fun z : Hs 𝔪 => canon z ^ peakDeg 𝔪 / ‖standardVertexPeak z‖₊ :=
  ⟨by simp [peakDeg], isFn_spike, isInv_spike, fun z => mul_div_cancel₀ _ (by simp),
    fun z => by rw [← inv_div, NNReal.le_inv_iff_mul_le (by simp), mul_comm]; exact spike_mul_height z,
    fun z m => by simp [canon_of_mem_region m, nnnorm_spike m]⟩

namespace Polar

theorem one_le (h : Polar μ θ ω) (z) : 1 ≤ ω z := (one_le_height z).trans (h.height_le z)
theorem nnnorm_eq (h : Polar μ θ ω) (m : z ∈ region (Hs 𝔪) 0) : ‖θ z‖₊ = 1 := by simpa [h.one z m, canon_of_mem_region m] using h.eq z
theorem ne_zero (h : Polar μ θ ω) (z) : θ z ≠ 0 := nnnorm_ne_zero_iff.1 (left_ne_zero_of_mul ((h.eq z).trans_ne (pow_pos (canon_pos z) _).ne'))

theorem pow (h : Polar μ θ ω) {p : ℕ} (l : 0 < p) : Polar (μ * p) (θ · ^ p) (ω ^ p) :=
  ⟨mul_pos h.pos l, h.isFn.pow p, h.isInv.pow p, fun z => by simp [pow_mul, ← h.eq, mul_pow], fun z => (h.height_le z).trans (le_self_pow (h.one_le z) l.ne'),
    fun z m => by simp [h.one z m]⟩

theorem Sec_le (h : Polar μ θ ω) {Y} (l : region (Hs 𝔪) 0 ⊆ Y) (n : ℕ) : Sec 𝕜 Y (ω ^ n) ≤ Sec 𝕜 (region (Hs 𝔪) 0) 1 := Sec_mono l fun z m => by simp [h.one z m]
theorem hasRed (h : Polar μ θ ω) (𝕜) : HasRed (Sec 𝕜 .univ ω) (Red (Sec 𝕜 .univ ω)) := ⟨by simpa using h.Sec_le (Set.subset_univ _) 1, rfl⟩

theorem pow_mem (h : Polar μ θ ω) (𝕜) (k : ℕ) : θ ^ k ∈ Sec 𝕜 (region (Hs 𝔪) 0) 1 :=
  (Integral 𝕜 _).pow_mem ⟨h.isFn.mono bot_le, fun _ m => (h.nnnorm_eq m).le⟩ k

theorem isUnit (h : Polar μ θ ω) (k : ℕ) : IsUnit (red (θ ^ k)) := .of_mul_eq_one (red (θ⁻¹ ^ k)) <| by
  rw [← red_mul (g := θ⁻¹ ^ k) (h.pow_mem ⊥ k) ⟨h.isInv.isFn.pow k, fun z m => by simp [h.nnnorm_eq m]⟩, ← red_one]
  exact congrArg red (funext fun z => by simp [h.ne_zero])

theorem exists_finset (h : Polar μ θ ω) : ∃ s : Finset (Hs 𝔪 → Cl), (∀ g ∈ s, g ∈ Sec ⊥ .univ ω) ∧ Set.EqOn (maxNorm s) ω (region (Hs 𝔪) 1) ∧
    1 ∈ s ∧ (∀ i, xy i ∈ red (𝔪 := 𝔪) '' s) ∧ Algebra.adjoin κ (red (𝔪 := 𝔪) '' s) = ⊤ := by
  classical
  obtain ⟨t, e⟩ := (finiteUpToPowers_logForm (m := 𝔪) 1).exists_le
  let s : Finset (Hs 𝔪 → Cl) := insert 1 (t.image (fun g z => logForm g z ^ μ / θ z) ∪ (.image (fun i z => coord z i) .univ ∪ (lines 𝔪).image fun a z => (Hs.wall a (coord z))⁻¹))
  have g {g} (m : g ∈ generators (Hs 𝔪)) : g ∈ Sec ⊥ .univ ω := ⟨isFn_of_mem m, fun z _ => (le_height m z).trans (h.height_le z)⟩
  have d (z) : ω z = canon z ^ μ / ‖θ z‖₊ := by rw [← h.eq]; simp [h.ne_zero]
  have w {a} (m : a ∈ lines 𝔪) := g (.inr ⟨_, ⟨a, norm_lines m, rfl⟩, rfl⟩)
  have l : ∀ g ∈ s, g ∈ Sec ⊥ .univ ω := by
    simp only [s, Finset.forall_mem_insert, Finset.forall_mem_union, Finset.forall_mem_image]
    refine ⟨⟨isFn_one, fun z _ => by simpa using h.one_le z⟩, fun g m => ⟨((isFn_logForm g).pow μ).div h.isInv, fun z _ => ?_⟩, fun i _ => g (.inl ⟨i, rfl⟩), fun _ => w⟩
    rw [d, nnnorm_div, nnnorm_pow]; gcongr; exact logForm_le g z
  have x (i) : xy i ∈ red (𝔪 := 𝔪) '' s := ⟨(coord · i), Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))),
    red_eq ((h.hasRed ⊥).le (g (.inl ⟨i, rfl⟩))) (by simp)⟩
  refine ⟨s, l, fun z m => (Finset.sup_le fun g m => (l g m).2 z trivial).antisymm ?_, by simp [s], x,
    subalgebra_eq_top (fun i => Algebra.subset_adjoin (x i)) fun a m => ?_⟩
  · obtain ⟨γ, c⟩ := exists_logForm_eq z
    obtain ⟨g, k, b⟩ := e γ z m
    rw [c] at b
    refine Finset.le_sup_of_le (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ k))) ?_
    rw [d, nnnorm_div, nnnorm_pow]; gcongr
  refine ⟨_, Algebra.subset_adjoin ⟨_, Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))), rfl⟩, plane_ext fun z => ?_⟩
  have r := res_wall (coord_le z.2) (norm_lines m)
  have i := (h.hasRed ⊥).le (w m)
  rw [map_mul, ev_aeval, ← r.2, ev_red i, ← res_mul r.1 (i.2 z z.2), mul_inv_cancel₀, res_one, map_one]
  exact wall_ne_zero (show Hs.wall a ∈ walls (P := Hs 𝔪) from ⟨a, norm_lines m, rfl⟩) _

theorem exists_subspace (h : Polar μ θ ω) : ∃ W : Submodule κ (Plane 𝔪), W.FG ∧ 1 ≤ W ∧ (∀ i, xy i ∈ W) ∧ Algebra.adjoin κ (W : Set (Plane 𝔪)) = ⊤ ∧
    ∀ 𝕜, W ≤ Red (Sec 𝕜 .univ ω) ∧ ∃ C, ∀ n : ℕ, Red (Sec 𝕜 (region (Hs 𝔪) 1) (ω ^ n)) ≤ W ^ (n + C) := by
  obtain ⟨s, l, e, o, x, top⟩ := h.exists_finset
  replace o : 1 ≤ span κ (red (𝔪 := 𝔪) '' s) := Submodule.one_le.2 (subset_span ⟨1, o, red_one⟩)
  refine ⟨_, Submodule.fg_span (s.finite_toSet.image red), o, fun i => subset_span (x i), by rwa [Algebra.adjoin_span], fun 𝕜 => ?_⟩
  replace l : (s : Set (Hs 𝔪 → Cl)) ⊆ Sec 𝕜 .univ ω := fun g m => ⟨(l g m).1.mono bot_le, (l g m).2⟩
  have sp {s : Set (Hs 𝔪 → Cl)} (l : s ⊆ Sec 𝕜 (region (Hs 𝔪) 0) 1) : HasRed (span 𝕜.int s) _ := ⟨span_le.2 l, Red_span l⟩
  have r := sp (l.trans (h.hasRed 𝕜).le)
  have sub := region_mono (P := Hs 𝔪) zero_le_one
  have small {N H n} (r : HasRed N H) (k : Sec 𝕜 (region (Hs 𝔪) 1) (ω ^ n) ≤ N ⊔ Sec 𝕜 (region (Hs 𝔪) 1) ((2⁻¹ : ℝ≥0) • ω ^ (n : ℕ))) :
      Red (Sec 𝕜 (region (Hs 𝔪) 1) (ω ^ n)) ≤ H :=
    r.eq ▸ Red_le_of_small r.le two_inv_lt_one (k.trans (sup_le_sup_left (Sec_mono sub fun z m => by simp [h.one z m]) _))
  obtain ⟨d, g⟩ := ((domain_region 𝕜 1).generate (𝓡 := ∅) (τ := 1) (by simp) (fun g m => (l m).1) e ⟨1, Set.forall_mem_image.2 fun _ _ => le_rfl⟩).exists
  obtain ⟨t, m, f⟩ := (domain_region 𝕜 1).finite (τ := ω ^ d) <| by
    obtain ⟨n, b⟩ := h.isInv.isFn.exists_bound
    refine ⟨((((ℓ : ℝ≥0) ^ 1) ^ (𝔪 + 1)) ^ μ * ℓ ^ (n * 2)) ^ d, Set.forall_mem_image.2 fun z m => pow_le_pow_left' ?_ d⟩
    refine le_trans ?_ (mul_le_mul' (pow_le_pow_left' ((canon_le z).trans (pow_le_pow_left' (mem_region_iff_height.1 m) _)) _) (b 1 z m))
    simp [← h.eq, h.ne_zero, mul_comm _ (ω z)]
  obtain ⟨C, c⟩ := exists_le_of_fg (fun _ _ => pow_le_pow_right' o) (Submodule.fg_span (t.finite_toSet.image red))
    fun a _ => exists_mem_pow o subset_span (top ▸ Algebra.mem_top)
  replace f := (small ((sp fun g k => h.Sec_le sub d (m g k)).mul ⟨Sec_mono sub fun _ _ => le_rfl, rfl⟩) (f _ (by simp))).trans
    (mul_le_of_le_of_le_one c (liouville 𝕜))
  refine ⟨r.eq.ge.trans (Red_mono (span_le.2 l)), C, fun n => ?_⟩
  refine (Red_mono (Sec_mono .rfl fun z _ => pow_le_pow_right' (h.one_le z) (n.le_add_left d))).trans ?_
  refine (small (n := d + n) ((r.pow n).mul ⟨h.Sec_le sub d, rfl⟩) ?_).trans ((mul_le_mul' le_rfl f).trans (pow_add ..).ge)
  simpa only [one_mul] using g 1 (one_mem _) n 2⁻¹ (by simp)

theorem exists_mul (h : Polar μ θ ω) {m n : ℕ} (a : f ∈ Sec 𝕜 (region (Hs 𝔪) 0) 1) (b : ∀ z ∈ region (Hs 𝔪) 2, ‖f z‖₊ ≤ ℓ ^ m * canon z ^ n) :
    ∃ g ∈ Sec 𝕜 (region (Hs 𝔪) 1) (ω ^ (m + (𝔪 + 1) * μ + n / μ)), θ ^ (n / μ) * g = f := by
  refine ⟨fun z => f z / θ z ^ (n / μ), ⟨a.1.div (IsFn.mono (h.isInv.pow _) bot_le), fun z k => ?_⟩,
    funext fun z => mul_div_cancel₀ _ (pow_ne_zero _ (h.ne_zero z))⟩
  obtain ⟨y, v, s, l⟩ := exists_isVertex (a.1.mul ((h.isFn.mono bot_le).pow m)) (μ * m + n : ℕ) z
  have e (z) : ‖f z * θ z ^ m‖₊ / canon z ^ ((μ * m + n : ℕ) : ℝ) ≤ 1 ↔ ‖f z‖₊ ≤ ω z ^ m * canon z ^ n := by
    rw [NNReal.rpow_natCast, div_le_one (by simp), pow_add, pow_mul, ← h.eq, mul_comm (f z), nnnorm_mul, nnnorm_pow, mul_pow, mul_assoc]
    exact mul_le_mul_iff_right₀ (pow_pos (nnnorm_pos.2 (h.ne_zero z)) _)
  replace l := (e z).1 <| l.trans <| (e y).2 <| by
    obtain l | l := lt_or_ge (height y) ℓ
    · have m := v.mem_region_of_lt (R := 0) (by simpa)
      simpa [h.one y m, canon_of_mem_region m] using a.2 y m
    refine (b y (mem_region_iff_height.2 ?_)).trans (by gcongr; exact l.trans (h.height_le y))
    exact (height_le_spread z y).trans ((mul_le_mul' s (mem_region_iff_height.1 k)).trans (pow_succ' ..).ge)
  have c : canon z ^ (n % μ) ≤ (ω z ^ (𝔪 + 1)) ^ μ :=
    pow_le_pow ((canon_le z).trans (pow_le_pow_left' (h.height_le z) _)) (one_le_pow₀ (h.one_le z)) (n.mod_lt h.pos).le
  rw [← n.mod_add_div μ, pow_add, pow_mul, ← h.eq] at l
  rw [nnnorm_div, nnnorm_pow, Pi.pow_apply]
  exact NNReal.div_le_of_le_mul (l.trans ((mul_le_mul' le_rfl (mul_le_mul' c le_rfl)).trans_eq (by ring)))

end Polar

theorem exists_filtration (𝔪 : ℕ) : ∃ (μ : ℕ) (θ : Hs 𝔪 → Cl) (ω : Hs 𝔪 → ℝ≥0) (W : Submodule κ (Plane 𝔪)), Polar μ θ ω ∧ Module.Finite κ W ∧ 1 ≤ W ∧
    (∀ 𝕜, W ≤ Red (Sec 𝕜 .univ ω)) ∧ (∀ 𝕜, ∃ C, ∀ n : ℕ, Red (Sec 𝕜 (region (Hs 𝔪) 1) (ω ^ n)) ≤ W ^ (n + C)) ∧
    ∃ e > 0, (∃ C : ℕ, ∀ n : ℕ, 𝔪.factorial * Module.finrank κ ↥(W ^ n) ≤ e * (n + C) ^ 𝔪) ∧
      ∀ g : ℕ, 0 < g → ∃ Z : Finset (Plane 𝔪 →ₐ[κ] κ), e * g ^ 𝔪 ≤ Z.card ∧ ∃ C : ℕ, ∀ (n : ℕ) (a), ∃ b ∈ W ^ (g * n + C), a - b ∈ vanish Z ^ n := by
  have h := polar_standardVertexPeak 𝔪
  obtain ⟨W, f, o, x, t, k⟩ := h.exists_subspace
  have := Module.Finite.of_fg f
  have p : ℓ.Prime := Fact.out
  refine ⟨_, _, _, W ^ ℓ, h.pow p.pos, inferInstance, one_le_pow_of_one_le' o _, fun 𝕜 => ?_, fun 𝕜 => (k 𝕜).2.imp fun C l n => ?_,
    chart.exists_volume ell_eq_zero p.two_le o x t⟩
  · exact (pow_le_pow_left' (k 𝕜).1 _).trans (((h.hasRed 𝕜).pow ℓ).eq.ge.trans (Red_mono (Sec_pow_le _)))
  · rw [← pow_mul, ← pow_mul]; exact (l _).trans (pow_le_pow_right' o (by nlinarith [p.pos]))

end SteinbergForms.Lam.Vertex
