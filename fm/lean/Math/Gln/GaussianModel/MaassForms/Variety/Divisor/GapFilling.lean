import Gln.GaussianModel.MaassForms.Variety.Divisor.Petridis
import Gln.GaussianModel.MaassForms.Variety.StableHull.Basic

namespace Maass.Fractions
open GaussianFoundations GaussianFoundations.Galois Filter Topology Varieties
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {N P Q R X Y Z : ∀ n, Sys (Ω n)} {Y₀ Y₁ K B : ∀ n, (Ω n).Sub Unit} {θ : I → ℝ} {c t δ ε Λ : ℝ} {s : Finset ι}

variable (𝓕) in
def Gens (P Q : ∀ n, Sys (Ω n)) : Prop := ∀ᶠ n in 𝓕.𝒰, Gen (𝓕.const n) (P n) (Q n)

theorem Gens.incl (g : Gens 𝓕 P Q) : 𝓕.Incl P Q := fun _ e => Eventually.mono g fun _ g => g.incl e.le
theorem Gens.over (g : Gens 𝓕 P Q) (q : 𝓕.Over Q) : 𝓕.Over P := (g.and q).mono fun _ h => h.1.over h.2

abbrev seq (K B : ∀ n, (Ω n).Sub Unit) : ∀ n, Sys (Ω n) := fun n => sys (K n) (B n)

variable [∀ n, Complete (Ω n)]

theorem Gens.bounded (g : Gens 𝓕 P Q) (q : 𝓕.Bounded Q) : 𝓕.Bounded P := g.incl.bounded (g.over q.over) q

variable [DecidableEq ι]

theorem dimOver_mono (h : 𝓕.Incl X Y) (x : 𝓕.Bounded X) (y : 𝓕.Bounded Y) (z : 𝓕.Bounded Z) : 𝓕.dimOver s (X * Z) ≤ 𝓕.dimOver s (Y * Z) :=
  ((h.covers x.over y.over).mul_right z.over).dimOver_le (y.mul z) (x.mul z).over

theorem tendsto_dim (s) (x : 𝓕.Bounded X) : ∀ᶠ Λ in atTop, Tendsto (fun p : 𝓕.Pad × I =>
    (p.1.sys p.2 * X p.2).hull (𝓕.const p.2) (Λ * p.1.unit s p.2) / p.1.unit s p.2) ((𝓕.late s).curry 𝓕.𝒰) (𝓝 (𝓕.dimOver s X)) := by
  filter_upwards [x.hullOver_eq s, eventually_ge_atTop 0] with Λ e l
  rw [← e]; exact tendsto_curry_hullOver (L := fun _ => Λ) s x.over (.of_forall fun _ => l) tendsto_const_nhds

theorem le_of_pads {f g : 𝓕.Pad × I → ℝ} {a b : ℝ} (p : Tendsto f ((𝓕.late s).curry 𝓕.𝒰) (𝓝 a)) (q : Tendsto g ((𝓕.late s).curry 𝓕.𝒰) (𝓝 b))
    (h : ∀ T, ∀ᶠ n in 𝓕.𝒰, f (T, n) ≤ g (T, n)) : a ≤ b := le_of_tendsto_of_tendsto p q (eventually_curry_iff.2 (.of_forall h))

theorem tendsto_multiplicity_mean_dim (s) (x : 𝓕.Bounded X) (e : 0 < ε) : ∀ᶠ Λ in atTop, ∀ᶠ T : 𝓕.Pad in 𝓕.late s,
    |𝓕.hullIn (T.sys * X) (T.unit s) Λ - 𝓕.dimOver s X| < ε ∧
      Tendsto (fun n => tail (𝓕.const n) (T.sys n * X n) (Λ * T.unit s n) / T.unit s n) 𝓕.𝒰 (𝓝 0) := by
  filter_upwards [x.hullOver_eq s, eventually_ge_atTop 0, (tendsto_id.atTop_div_const two_pos).eventually (x.late s)] with Λ d l flat
  filter_upwards [flat, Metric.tendsto_nhds.1 (tendsto_hullOver s x.over l) ε e] with T flat near
  have t {Λ} := tendsto_hullIn (Λ := Λ) (T.over.mul x.over) (T.unit_pos s)
  refine ⟨d ▸ near, ?_⟩
  convert ((t l).sub (t (Λ := Λ / 2) (by positivity))).const_mul 2 using 2
  · simp only [tail, Pi.mul_apply]; ring_nf
  · simp [flat Λ (half_le_self l)]

variable (𝓕) in
def Fills (s : Finset ι) (t : ℝ) (N Y Z : ∀ n, Sys (Ω n)) : Prop := ∀ ⦃M⦄, 𝓕.Bounded M →
  𝓕.dimOver s (Y * M * N) - t * 𝓕.dimOver s (Y * M) ≤ 𝓕.dimOver s (Z * M * N) - t * 𝓕.dimOver s (Z * M)

theorem fills (s) (h : ∀ᶠ n in 𝓕.𝒰, Petridis (𝓕.const n) t (θ n) (N n) (Y n) (Z n)) (small : Tendsto θ 𝓕.𝒰 (𝓝 0)) (b : 𝓕.Bounded N)
    (y : 𝓕.Bounded Y) (z : 𝓕.Bounded Z) : Fills 𝓕 s t N Y Z := fun M m => by
  refine (eventually_const (f := (atTop : Filter ℝ))).1 ?_
  filter_upwards [eventually_ge_atTop 0, tendsto_dim s ((y.mul m).mul b), tendsto_dim s (y.mul m), tendsto_dim s ((z.mul m).mul b),
    tendsto_dim s (z.mul m), (tendsto_id.atTop_div_const two_pos).eventually (tendsto_dim s (y.mul m))] with Λ l t₁ t₂ t₃ t₄ t₅
  refine (le_of_pads (t₁.sub (t₂.const_mul t)) (((t₃.sub (t₄.const_mul t)).add ((t₂.sub t₅).const_mul 2)).add
    ((small.comp (tendsto_snd.mono_left curry_le_prod)).const_mul Λ)) fun T => ?_).trans (by simp)
  filter_upwards [h, m.over.mul T.over] with n h m
  have p := T.unit_pos s n
  convert div_le_div_of_nonneg_right (h m.top (mul_nonneg l p.le)) p.le using 1 <;>
    simp only [tail, Pi.mul_apply, mul_assoc, mul_left_comm _ (T.sys n), mul_comm (M n) (T.sys n), id, Function.comp] <;> field_simp

theorem dimOver_le_sub (T : 𝓕.Pad) (x : 𝓕.Bounded X) (g : ∀ᶠ n in 𝓕.𝒰, Generates (𝓕.const n) (K n) (Y₁ n) (B n) ∧ sys (Y₁ n) (B n) = T.sys n * X n)
    (corank : Tendsto (fun n => exc (Y₁ n) (K n) / exc (Y₁ n) (B n) / T.unit s n) 𝓕.𝒰 (𝓝 c)) : 𝓕.dimOver s X ≤ 𝓕.dimOver s (seq K B) + c := by
  have b : 𝓕.Bounded (seq K B) := Gens.bounded (g.mono fun _ h => ⟨_, _, _, h.1, rfl, h.2⟩) (T.bounded.mul x)
  obtain ⟨Λ, l, e, e'⟩ := ((eventually_ge_atTop 0).and ((x.hullOver_eq s).and (b.hullOver_eq s))).exists
  refine le_of_forall_pos_le_add fun ε p => ?_
  rw [← e, ← e', add_assoc, ← one_mul (𝓕.hullOver s (seq K B) Λ)]
  refine T.hullOver_le_sub x.over l ?_ (tendsto_const_nhds.congr' (g.mono fun n ⟨g, e⟩ => by simp only [← e, Sys.rank_sys, g.eq, div_self g.pos.ne']))
  filter_upwards [g, corank.eventually_le_const (lt_add_of_pos_right c p)] with n ⟨g, e⟩ h
  rw [div_le_iff₀ (T.unit_pos s n), div_le_iff₀ g.pos, excess_of_ge₂ g.le] at h
  exact ⟨⟨_, _, _, g.lo, g.le, rfl, e⟩, by simpa only [← e, Sys.rank_sys, Sys.size_sys]⟩

theorem exists_chain (T : 𝓕.Pad) (x : 𝓕.Bounded X) (bN : 𝓕.Bounded N) (l : 0 < Λ) (d : 0 < δ)
    (g : ∀ᶠ n in 𝓕.𝒰, Generates (𝓕.const n) (Y₀ n) (Y₁ n) (B n) ∧ sys (Y₁ n) (B n) = T.sys n * X n)
    (flat : Tendsto (fun n => tail (𝓕.const n) (T.sys n * (X n * N n)) (Λ * T.unit s n) / T.unit s n) 𝓕.𝒰 (𝓝 0))
    (base : 𝓕.dimOver s (seq Y₀ B * N) ≤ 𝓕.hullIn (seq Y₀ B * N) (T.unit s) Λ + ε) (i : ℕ) (lim : Tendsto θ 𝓕.𝒰 (𝓝 c))
    (h : ∀ᶠ n in 𝓕.𝒰, Between (𝓕.const n) (Y₀ n) (K n) (Y₁ n) ∧
      (i * δ * (exc (Y₁ n) (K n) / exc (Y₁ n) (B n)) + (sys (K n) (B n) * N n).hull (𝓕.const n) (Λ * T.unit s n)) / T.unit s n ≤ θ n) :
    ∃ Y : ∀ n, (Ω n).Sub Unit, (∀ᶠ n in 𝓕.𝒰, Between (𝓕.const n) (Y₀ n) (Y n) (K n)) ∧ Fills 𝓕 s (i * δ) N (seq Y B) (seq Y₀ B) ∧
      𝓕.dimOver s (seq Y B * N) - (i + 1) * δ * 𝓕.dimOver s (seq Y B) ≤ c - i * δ * 𝓕.dimOver s X + ε := by
  have bounded {Y : ∀ n, (Ω n).Sub Unit} (y : ∀ᶠ n in 𝓕.𝒰, Between (𝓕.const n) (Y₀ n) (Y n) (Y₁ n)) : 𝓕.Bounded (seq Y B) :=
    Gens.bounded ((g.and y).mono fun _ h => ⟨_, _, _, h.1.1.upper h.2, rfl, h.1.2⟩) (T.bounded.mul x)
  induction i generalizing K θ c with
  | zero =>
    have b := bounded (g.mono fun _ g => ⟨g.1.lo, le_rfl, g.1.le⟩)
    refine ⟨Y₀, (g.and h).mono fun _ h => ⟨h.1.1.lo, le_rfl, h.2.1.lo⟩, fun _ _ => le_rfl, ?_⟩
    have k := bounded (h.mono fun _ => And.left)
    have le := le_of_tendsto_of_tendsto (tendsto_hullIn (k.mul bN).over (T.unit_pos s) l.le) lim (h.mono fun _ h => by simpa using h.2)
    have gen : Gens 𝓕 (seq Y₀ B) (seq K B) := (g.and h).mono fun _ h => (h.1.1.lower h.2.1).gen
    push_cast
    linarith [mul_nonneg d.le (dimOver_nonneg (s := s) b.over),
      ((gen.incl.covers b.over k.over).mul_right bN.over).hullIn_le (k.mul bN).over (b.mul bN).over (T.unit_pos s) l.le]
  | succ i step =>
    push_cast at h ⊢
    have t0 : 0 < (i + 1) * δ := by positivity
    obtain ⟨Y, y⟩ := skolem.1 ((g.and (h.and bN.over)).mono fun n h =>
      exists_petridis (𝓕.term n).rich h.2.2 h.1.1 h.2.1.1 t0.le (mul_pos l (T.unit_pos s n)))
    have inside : ∀ᶠ n in 𝓕.𝒰, Between (𝓕.const n) (Y₀ n) (Y n) (Y₁ n) := (y.and h).mono fun _ ⟨y, h⟩ => ⟨y.1.mem, y.1.lo, y.1.hi.trans h.1.hi⟩
    have cost := (y.and h).mono fun n h => (div_le_div_of_nonneg_right h.1.2.1 (T.unit_pos s n).le).trans h.2.2
    have fill {Z : ∀ n, (Ω n).Sub Unit} (z : ∀ᶠ n in 𝓕.𝒰, Between (𝓕.const n) (Y₀ n) (Z n) (Y n)) : Fills 𝓕 s ((i + 1) * δ) N (seq Y B) (seq Z B) := by
      refine fills s ?_ (zero_div Λ ▸ flat.div_const Λ) bN (bounded inside) (bounded ((z.and inside).mono fun _ ⟨z, y⟩ => ⟨z.mem, z.lo, z.hi.trans y.hi⟩))
      filter_upwards [y, z, g] with n y z g
      rw [div_div, mul_comm _ Λ, ← mul_assoc, ← g.2]; exact y.2.2 _ z
    have corank := 𝓕.tendsto_lim (f := fun n => exc (Y₁ n) (Y n) / exc (Y₁ n) (B n) / T.unit s n) (a := 0) (b := (c + 1) / ((i + 1) * δ)) (by
      filter_upwards [cost, lim.eventually_le_const (lt_add_one c), ((bounded inside).mul bN).over.hull_mem (T.unit_pos s) l.le] with n a b ⟨p, _⟩
      rw [add_div, mul_div_assoc] at a
      exact ⟨div_nonneg (div_nonneg (exc_nonneg ..) (exc_nonneg ..)) (T.unit_pos s n).le,
        (le_div_iff₀' t0).2 ((le_add_of_nonneg_right p).trans (a.trans b))⟩)
    obtain ⟨Z, z, -, le⟩ := step (K := Y) (lim.sub (corank.const_mul δ)) (inside.and (cost.mono fun n h => by linear_combination h))
    refine ⟨Y, y.mono fun _ => And.left, fill ((g.and inside).mono fun _ h => ⟨h.1.1.lo, le_rfl, h.2.lo⟩), ?_⟩
    have a := fill z .one
    rw [mul_one, mul_one] at a
    linarith [mul_le_mul_of_nonneg_left (dimOver_le_sub T x ((g.and inside).mono fun _ h => ⟨h.1.1.upper h.2, h.1.2⟩) corank) d.le]

theorem le_dimOver_sub_mul_dimOver_add (s) (next : ∀ᶠ n in 𝓕.𝒰, IsNext (𝓕.const n) (θ n) (N n) (P n) (Q n) (R n)) (small : Tendsto θ 𝓕.𝒰 (𝓝 0))
    (b : 𝓕.Bounded N) (p : 𝓕.Bounded P) (q : 𝓕.Bounded Q) (r : 𝓕.Bounded R) (x : 𝓕.Bounded X) {L : ℕ} (L0 : 0 < L) (e : 0 < ε) :
    ∀ᶠ T : 𝓕.Pad in 𝓕.late s, ∃ Y, Gens 𝓕 (T.sys * (X * P)) Y ∧ Gens 𝓕 Y (T.sys * (X * Q)) ∧ Fills 𝓕 s (1 - (L : ℝ)⁻¹) N Y (T.sys * (X * P)) ∧
      𝓕.dimOver s (Y * N) - 𝓕.dimOver s Y ≤ 𝓕.dimOver s (X * R) - (1 - (L : ℝ)⁻¹) * 𝓕.dimOver s (X * Q) + ε := by
  replace e : 0 < ε / 3 := by positivity
  obtain ⟨Λ, l, h₁, h₂, h₃, h₄⟩ := ((eventually_gt_atTop 0).and ((tendsto_multiplicity_mean_dim s ((x.mul p).mul b) e).and ((tendsto_multiplicity_mean_dim s (x.mul q) e).and
    ((tendsto_multiplicity_mean_dim s ((x.mul q).mul b) e).and (tendsto_multiplicity_mean_dim s (x.mul r) e))))).exists
  filter_upwards [h₁, h₂, h₃, h₄, (tendsto_dimOver_pad s ((x.mul p).mul b)).eventually_le_const (lt_add_of_pos_right _ e)] with T h₁ h₂ h₃ h₄ h₅
  have hall := (next.and (T.over.mul x.over)).mono fun n h => h.1.hall h.2.top (mul_pos l (T.unit_pos s n)).le
  simp only [skolem, mul_comm _ ((T.sys * X) _)] at hall
  simp only [Pi.mul_apply, mul_assoc] at hall h₂ h₃
  obtain ⟨Y₀, K, Y₁, B, h⟩ := hall
  have same (M : ∀ n, Sys (Ω n)) : ∀ᶠ n in 𝓕.𝒰, (seq Y₀ B * M) n = (T.sys * (X * P) * M) n := h.mono fun n h => congrArg (· * M n) h.2.2.1
  have ratio : (L - 1 : ℕ) * (L : ℝ)⁻¹ = 1 - (L : ℝ)⁻¹ := by rw [Nat.cast_pred L0]; field_simp
  obtain ⟨Y, y, fill, le⟩ := exists_chain (Y₀ := Y₀) (Y₁ := Y₁) (B := B) (K := K) (δ := (L : ℝ)⁻¹) (ε := 2 * (ε / 3)) T (x.mul q) b l (by positivity)
    (h.mono fun _ h => ⟨h.1, h.2.2.2.1⟩) (by simpa only [Pi.mul_apply, mul_assoc] using h₃.2)
    (by rw [dimOver_congr (same N), hullIn_congr (same N) (.of_forall fun _ => rfl), mul_assoc]; linarith [(abs_lt.1 h₁.1).1]) (L - 1)
    ((((tendsto_hullIn (T.over.mul (x.mul r).over) (T.unit_pos s) l.le).add h₃.2).add h₂.2).add (small.mul_const Λ)) (h.mono fun n ⟨_, k, _, _, h⟩ => ⟨k, by
      have := T.unit_pos s n
      simp only [ratio, div_le_iff₀ this, add_mul, div_mul_cancel₀ _ this.ne', Pi.mul_apply]
      linarith [mul_nonneg (inv_nonneg.2 L.cast_nonneg) (div_nonneg (exc_nonneg (Y₁ n) (K n)) (exc_nonneg (Y₁ n) (B n)))]⟩)
  rw [add_mul, ratio] at le
  refine ⟨seq Y B, ?_, ?_, fun M m => ?_, by linarith [(abs_lt.1 h₄.1).2]⟩
  · exact (h.and y).mono fun _ ⟨⟨g, k, e, _⟩, y⟩ => ⟨_, _, _, g.lower ⟨y.mem, y.lo, y.hi.trans k.hi⟩, e, rfl⟩
  · exact (h.and y).mono fun _ ⟨⟨g, k, _, e, _⟩, y⟩ => ⟨_, _, _, g.upper ⟨y.mem, y.lo, y.hi.trans k.hi⟩, rfl, e⟩
  · rw [mul_assoc (T.sys * _), ← dimOver_congr (same M), ← dimOver_congr (same _), ← mul_assoc, ← ratio]; exact fill m

end
end Maass.Fractions
