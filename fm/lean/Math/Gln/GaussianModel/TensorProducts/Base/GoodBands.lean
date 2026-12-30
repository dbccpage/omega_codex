import Gln.GaussianModel.TensorProducts.Base.BandValues
import Gln.GaussianModel.TensorProducts.Base.BandConvexity
import Gln.GaussianModel.TensorProducts.LocalCalculus.Rules

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.Limit Real

variable {I P ι κ : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R L L' a b α c : ι → ℝ} {𝒯 𝒮 : Theory R P} {δ ρ : ℝ} {U u H K : ι → P → ℝ} {q : ι → ℕ}

variable (P) in
theorem Base.exists_convex (d : 0 < δ) (bL : Bounded R fun i => exp (L i)) (l : ∀ i, -L i ≤ a i ∧ a i ≤ b i ∧ b i ≤ L i) {ε : ℝ} (e : ε = 1 ∨ ε = -1) :
    ∃ (H : ι → P → ℝ) (M : ι → ℝ), Bounded R M ∧ (∀ i, IsConvex (H i)) ∧ BoundedSize R H ∧
      ∀ i p, z p = 0 → |H i p - ε * tauFunctional (plateau (a i) (b i) δ) p| ≤ M i * z' p := by
  obtain ⟨C, C0, h⟩ := exists_actualBand P d
  choose H c s v _ using fun i => h (a i) (b i) ε (l i).2.1 e
  have m : Bounded R fun i => C * exp (C * (|a i| + |b i|)) := ((Bounded.const C).mul ((bL.mul bL).pow ⌈C⌉₊)).of_nonneg (fun _ => by positivity) fun i => by
    rw [← exp_add, ← exp_nat_mul]; have := l i
    gcongr _ * exp (?_ * (?_ + ?_))
    exacts [Nat.le_ceil C, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩]
  exact ⟨H, _, m, c, ⟨_, m, s⟩, fun i p z => (v i p (.inl z)).trans_eq (by rw [z, zero_add])⟩

namespace Theory

theorem Slim.null_of_concave (s : 𝒯.Slim U) (g : 𝒯.Good u) (v : 𝒯.Vertical u) (c : ∀ i, IsConvex (H i)) (c' : ∀ i, IsConvex (K i)) (b : BoundedSize R H)
    (b' : BoundedSize R K) (w : 𝒯.Vertical H) (e : ∀ i, ∀ p ∈ 𝒯.good i, U i p ≠ 0 → u i p = H i p ∧ H i p + K i p = 0) :
    𝒯.Null fun i => cut (U i) * dv (u i) := by
  have a := Actual.of_convex c b w
  have f : 𝒯.IsFlat U H := .of_concave a c c' b' <| .of_zero fun i p m => by
    obtain z | z := eq_or_ne (U i p) 0; exacts [by simp [z], by simp [(e i p m z).2]]
  exact ((Null.flat s f.flat).add (((Lives.cut s).mul (.vertical (g.sub a.good) (v.sub w))).null
    fun i p m k => k.2 (sub_eq_zero.2 (e i p m k.1.ne').1))).congr fun i => by rw [divisor_sub₂]; ring

structure HasVerticalGraphs (𝒯 : Theory R P) (L : ι → ℝ) : Prop where
  sharp (i) : ∀ p ∈ 𝒯.good i, z p = 0
  nonneg (i) : 0 ≤ L i
  bounded : Bounded R fun i => exp (L i)
  vertical : 𝒯.Vertical fun i => GaussianTensorProducts.baseUpperBound (L i)

theorem hasVerticalGraphs_of_le (sharp : ∀ i, ∀ p ∈ 𝒯.good i, z p = 0) (l : ∀ i, 0 ≤ L i) (b : Bounded R fun i => exp (L i))
    (le : ∀ i, ∀ p ∈ 𝒯.good i, GaussianTensorProducts.baseUpperBound (L i) p ≤ 𝒯.roof i p ∨ majorant p ≤ 𝒯.roof i p) : 𝒯.HasVerticalGraphs L := by
  obtain ⟨H, _, -, -, ⟨M, m, s⟩, e⟩ := Base.exists_convex P one_pos b (fun i => ⟨le_rfl, neg_le_self (l i), le_rfl⟩) (.inl rfl)
  refine ⟨sharp, l, b, .of_le_mul (m.add (.const 1)) fun i p k => ?_⟩
  have r := baseUpperBound_nonneg (l i) p; have M0 := (s i).nonneg; have h := majorant_pos p
  have : GaussianTensorProducts.baseUpperBound (L i) p ≤ (M i + 1) * majorant p := by
    unfold GaussianTensorProducts.baseUpperBound; split_ifs with z
    · have := (abs_le.1 (e i p (sharp i p k))).1; rw [z] at this; unfold ceiling; linarith [(s i).le p]
    · nlinarith
  rw [abs_of_nonneg r]; obtain u | u := le i p k <;> nlinarith

theorem hasVerticalGraphs_full (sharp : ∀ i, ∀ p ∈ 𝒯.good i, z p = 0) (l : ∀ i, 0 ≤ L i) (b : Bounded R fun i => exp (L i)) : 𝒯.full.HasVerticalGraphs L :=
  hasVerticalGraphs_of_le sharp l b fun _ _ _ => .inr le_rfl

namespace HasVerticalGraphs
variable (h : 𝒯.HasVerticalGraphs L)
include h

theorem comp (e : κ → ι) : (𝒯.comp e).HasVerticalGraphs fun k => L (e k) := ⟨fun _ => h.sharp _, fun _ => h.nonneg _, h.bounded.comp e, h.vertical.comp e⟩

theorem mono (l : 𝒯.TheoryLe 𝒮) : 𝒮.HasVerticalGraphs L := ⟨fun i p m => h.sharp i p (l.good i m), h.nonneg, h.bounded, l.vertical h.vertical⟩

theorem lower (z : ∀ i, 0 ≤ L' i) (l : ∀ i, L' i ≤ L i) : 𝒯.HasVerticalGraphs L' := ⟨h.sharp, z, h.bounded.of_nonneg (fun _ => exp_nonneg _) fun i => exp_le_exp.2 (l i),
  h.vertical.of_le fun i p _ => (abs_of_nonneg (baseUpperBound_nonneg (z i) p)).trans_le (baseUpperBound_mono (z i) (l i) p)⟩

theorem vertical_of_near {e : ι → ℝ} (s : BoundedSize R u) (b : Bounded R c) (k : Negligible R e)
    (l : ∀ i, ∀ p ∈ 𝒯.good i, z' p = 0 → |u i p| ≤ c i * ceiling (L i) p + e i * majorant p) : 𝒯.Vertical u := by
  obtain ⟨M, m, s⟩ := s
  refine Below.trans ⟨_, _, m.max b, k.abs, fun i p g => ?_⟩ h.vertical
  have := majorant_pos p; have := ceiling_nonneg (h.nonneg i) p
  rw [abs_of_nonneg (baseUpperBound_nonneg (h.nonneg i) p), GaussianTensorProducts.baseUpperBound]; split_ifs with z
  · grw [l i p g z, ← le_max_right, ← le_abs_self]
  · grw [(s i).abs_le p, ← le_max_left, ← abs_nonneg]; simp

theorem vertical_of_le (s : BoundedSize R u) (b : Bounded R c) (l : ∀ i, ∀ p ∈ 𝒯.good i, z' p = 0 → |u i p| ≤ c i * ceiling (L i) p) : 𝒯.Vertical u :=
  h.vertical_of_near s b .zero (by simpa only [zero_mul, add_zero])

theorem vertical_z' : 𝒯.Vertical fun _ p => z' p := h.vertical_of_le size_z' (.const 0) fun _ _ _ z => by rw [z]; simp

theorem vertical_ceiling : 𝒯.Vertical fun i => ceiling (L i) :=
  h.vertical.of_le fun i p _ => (abs_of_nonneg (ceiling_nonneg (h.nonneg i) p)).trans_le (ceiling_le_baseUpperBound p)

theorem actual_z : 𝒯.Actual fun _ p => z p := .of_convex (fun _ => convex_z) size_z (.below_of_isNegligibleAtGoodPlaces (.of_zero h.sharp))

theorem actual_z' : 𝒯.Actual fun _ p => z' p := .of_convex (fun _ => convex_z') size_z' h.vertical_z'

omit h in
theorem _root_.GaussianTensorProducts.Base.bounded_log (b : Bounded R fun i => (q i : ℝ)) : Bounded R fun i => log (q i) :=
  b.of_nonneg (fun _ => log_natCast_nonneg _) fun _ => log_le_self (Nat.cast_nonneg _)

theorem actual_fibreAt (b : Bounded R fun i => (q i : ℝ)) (k : ∀ i, q i ≠ 0) : 𝒯.Actual fun i p => zp (q i) p :=
  have a := h.actual_z.const_mul (Base.bounded_log b)
  ((Actual.unit (fun i => zp_sub_log_mul_z_mem_units (k i)) ((boundedSize_zp b).sub a.size)).add a).congr fun _ _ => sub_add_cancel ..

theorem actual_zp' (b : Bounded R fun i => (q i : ℝ)) (k : ∀ i, q i ≠ 0) : 𝒯.Actual fun i p => zp' (q i) p :=
  have a := h.actual_z'.const_mul (Base.bounded_log b)
  ((Actual.unit (fun i => zp'_unit (k i)) ((size_zp' b).sub a.size)).add a).congr fun _ _ => sub_add_cancel ..

theorem actual_fibreSum {S : ι → Finset ℕ} (b : Bounded R c) (k : ∀ i, ∀ q ∈ S i, q.Prime ∧ q ≤ c i) : 𝒯.Actual fun i p => zs (S i) p :=
  .sum_finset (u := fun _ q p => zp q p) (Base.bounded_card b fun i q m => (k i q m).2) <|
    (h.comp (Sigma.fst (β := fun i => S i))).actual_fibreAt ((b.comp Sigma.fst).of_nonneg (fun _ => Nat.cast_nonneg _) fun x => (k _ _ x.2.2).2) fun x => (k _ _ x.2.2).1.ne_zero

theorem band_plateau_null_of_le (d : 0 < δ) (l : ∀ i, -L i ≤ a i ∧ a i ≤ b i ∧ b i ≤ L i) (le : ∀ i (p : P), tauFunctional (plateau (a i) (b i) δ) p ≤ ceiling (L i) p) :
    𝒯.Slim (fun i => tauFunctional (plateau (a i) (b i) δ)) ∧ ∀ {U}, 𝒯.Slim U → (∀ i, ∀ p ∈ 𝒯.good i, U i p ≠ 0 → z' p = 0) →
      𝒯.Null fun i => cut (U i) * dv (tauFunctional (plateau (a i) (b i) δ)) := by
  obtain ⟨H, M, m, c, s, e⟩ := Base.exists_convex P d h.bounded l (.inl rfl)
  obtain ⟨K, _, -, c', s', e'⟩ := Base.exists_convex P d h.bounded l (.inr rfl)
  have pos (i) (p : P) : 0 ≤ tauFunctional (plateau (a i) (b i) δ) p := band_nonneg (fun _ => plateau_nonneg (l i).2.1 d) p
  have eq (i p) (g : p ∈ 𝒯.good i) (z : z' p = 0) : tauFunctional (plateau (a i) (b i) δ) p = H i p ∧ H i p + K i p = 0 := by
    have x := e i p (h.sharp i p g); have y := e' i p (h.sharp i p g)
    rw [z, mul_zero, abs_nonpos_iff] at x y; constructor <;> linarith
  have v : 𝒯.Vertical H := h.vertical_of_le s (.const 1) fun i p g z => by rw [← (eq i p g z).1, abs_of_nonneg (pos i p), one_mul]; exact le i p
  have slim : 𝒯.Slim fun i => tauFunctional (plateau (a i) (b i) δ) :=
    (Slim.posPart ((Actual.of_convex c s v).sub (h.actual_z'.const_mul m)).good (v.sub (h.vertical_z'.const_mul m))).congr fun i p g => by
      obtain z | z := eq_or_ne (tauFunctional (plateau (a i) (b i) δ) p) 0
      · rw [z, max_eq_right]; linarith [abs_le.1 (e i p (h.sharp i p g))]
      · rw [← (eq i p g (z_eq_zero_of_band_ne_zero z).2).1, (z_eq_zero_of_band_ne_zero z).2, mul_zero, sub_zero, max_eq_left (pos i p)]
  exact ⟨slim, fun k fin => k.null_of_concave slim.good slim.vertical c c' s s' v fun i p g z => eq i p g (fin i p g z)⟩

theorem slim_ceilingFunction : 𝒯.Slim fun i => ceiling (L i) := (h.band_plateau_null_of_le one_pos (fun i => ⟨le_rfl, neg_le_self (h.nonneg i), le_rfl⟩) fun _ _ => le_rfl).1

theorem band_plateau_le_ceiling (d : 0 < δ) (l : ∀ i, -L i + δ ≤ a i ∧ a i ≤ b i ∧ b i + δ ≤ L i) (i) (p : P) : tauFunctional (plateau (a i) (b i) δ) p ≤ ceiling (L i) p :=
  band_le_ceiling_of_support_bound (h.nonneg i) (fun _ k => let ⟨_, _⟩ := plateau_ne_zero (l i).2.1 d k; ⟨abs_le.2 ⟨by linarith [l i], by linarith [l i]⟩, plateau_le_one⟩) p

theorem isCuttingDivisor_band_plateau (d : 0 < δ) (l : ∀ i, -L i + δ ≤ a i ∧ a i ≤ b i ∧ b i + δ ≤ L i) : 𝒯.Slim fun i => tauFunctional (plateau (a i) (b i) δ) :=
  (h.band_plateau_null_of_le d (fun i => ⟨by linarith [l i], (l i).2.1, by linarith [l i]⟩) (h.band_plateau_le_ceiling d l)).1

theorem slim_strip_of_le (r : 0 < ρ) (l : ∀ i, |α i| + 2 * ρ ≤ L i) : 𝒯.Slim fun i => strip ρ (α i) :=
  h.isCuttingDivisor_band_plateau r fun i => ⟨by linarith [l i, neg_abs_le (α i)], by linarith, by linarith [l i, le_abs_self (α i)]⟩

theorem null_cut_mul_band_plateau (d : 0 < δ) (l : ∀ i, -L i + δ ≤ a i ∧ a i ≤ b i ∧ b i + δ ≤ L i) (s : 𝒯.Slim U) (fin : ∀ i, ∀ p ∈ 𝒯.good i, U i p ≠ 0 → z' p = 0) :
    𝒯.Null fun i => cut (U i) * dv (tauFunctional (plateau (a i) (b i) δ)) :=
  (h.band_plateau_null_of_le d (fun i => ⟨by linarith [l i], (l i).2.1, by linarith [l i]⟩) (h.band_plateau_le_ceiling d l)).2 s fin

theorem null_strip (r : 0 < ρ) (l : ∀ i, |α i| + 2 * ρ ≤ L i) (s : 𝒯.Slim U) (fin : ∀ i, ∀ p ∈ 𝒯.good i, U i p ≠ 0 → z' p = 0) :
    𝒯.Null fun i => cut (U i) * dv (strip ρ (α i)) :=
  h.null_cut_mul_band_plateau r (fun i => ⟨by linarith [l i, neg_abs_le (α i)], by linarith, by linarith [l i, le_abs_self (α i)]⟩) s fin

theorem null_dv_zp (b : Bounded R fun i => (q i : ℝ)) (k : ∀ i, q i ≠ 0) : 𝒯.Null fun i => dv (zp (q i) : P → ℝ) :=
  have a := h.actual_z.const_mul (Base.bounded_log b)
  ((Null.unit (fun i => zp_sub_log_mul_z_mem_units (k i)) ((boundedSize_zp b).sub a.size)).add (.idle ((IsNegligibleAtGoodPlaces.of_zero h.sharp).const_mul (Base.bounded_log b)))).congr
    fun _ => by rw [← divisor_add₂]; simp only [sub_add_cancel]

theorem null_zp' (b : Bounded R fun i => (q i : ℝ)) (k : ∀ i, q i ≠ 0) (s : 𝒯.Slim U) (fin : ∀ i, ∀ p ∈ 𝒯.good i, U i p ≠ 0 → z' p = 0) :
    𝒯.Null fun i => cut (U i) * dv (zp' (q i) : P → ℝ) :=
  have a := h.actual_z'.const_mul (Base.bounded_log b)
  (((Null.unit (fun i => zp'_unit (k i)) ((size_zp' b).sub a.size)).mul_left (.cut s)).add
    (((Lives.cut s).mul (.vertical a.good (h.vertical_z'.const_mul (Base.bounded_log b)))).null fun i p g m => m.2 (mul_eq_zero_of_right _ (fin i p g m.1.ne')))).congr
    fun _ => by rw [← mul_add, ← divisor_add₂]; simp only [sub_add_cancel]

end HasVerticalGraphs
end Theory
end GaussianTensorProducts
