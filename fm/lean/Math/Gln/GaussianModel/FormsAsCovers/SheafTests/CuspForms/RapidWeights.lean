import Gln.GaussianModel.FormsAsCovers.SheafTests.CuspForms.LatticeDoubleCosets
import Gln.GaussianModel.FormsAsCovers.SheafTests.CuspForms.TameSmoothing
import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.LatticeAtlas

noncomputable section

namespace FormsAsCovers.Tests.Cusp

open Grand Grand.𝔸 Grand.Limit FormsAsCovers.Tube NumberField Global
open RamanujanBound.Cusp (GA global compArch)
open RamanujanBound.Change (detPos)
open RamanujanBound.Cusp.Spectrum (archGL)
open Grand.Cusp (unitsOff mem_unitsOff height height_pos)
open scoped Matrix.Norms.Operator Classical

variable {n N d : ℕ} [HasField n] {g : GA (frank n) (Fld n)} {C r : ℝ}

def extent (g : GA (frank n) (Fld n)) : ℝ := height g⁻¹ * Real.exp |detPos g|

theorem extent_pos (g : GA (frank n) (Fld n)) : 0 < extent g := mul_pos (height_pos _) (Real.exp_pos _)

variable [IsPrincipalIdealRing (𝓞 (Fld n))]

theorem isLip_detPos : IsLip fun a => detPos (g * archGL a) := by
  obtain ⟨l, -, e⟩ := exists_real n
  refine isLip_smooth (F := fun a => detPos g - Real.log (l a).det) (fun a => contDiffAt_const.sub (.log (ContDiff.contDiffAt ?_) ?_)) fun a => ?_
  · simp only [Matrix.det_apply']
    exact .sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => (Matrix.entryLinearMap ℝ ℝ (σ i) i ∘ₗ l).toContinuousLinearMap.contDiff)
  · simpa only [e, RamanujanBound.Cusp.Spectrum.compArch_archGL] using (realGL (rep n (archGL a))).det_ne_zero
  obtain ⟨x, o⟩ := exists_frame (g := archGL a) (mem_unitsOff.2 (by simp))
  rw [RamanujanBound.Change.detPos_mul, ← spot_lattice (N := 1) (g := archGL a), lattice_frame o, spot_span, ← realGL_adelic, ← o, e]
  simp [sub_eq_add_neg]

variable [NeZero n] [NeZero N] {f : Lattices n N → ℝ}

variable (n N) in
theorem exists_size : ∃ B > 0, ∀ g, ∃ x ∈ frames n, span N x = lattice N g ∧ size x.1 ≤ B * extent g := by
  have : NeZero (frank n) := ⟨(HasField.fieldRank_pos n).ne'⟩
  obtain ⟨B, red⟩ := Grand.Cusp.exists_reduced_mem (Grand.Cusp.isOpen_unitsOff (n := frank n) (E := Fld n) (S := ∅))
    (fun g m h e => mem_unitsOff.2 fun v o => e v ▸ mem_unitsOff.1 m v o) fun g => let ⟨γ, m⟩ := exists_basis g⁻¹; ⟨γ⁻¹, by
      simpa only [mul_inv_rev, inv_inv, map_inv, SetLike.mem_coe] using inv_mem m⟩
  obtain ⟨l, -, e⟩ := exists_real n
  obtain ⟨C, pos, le⟩ := (l ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap).toContinuousLinearMap.bound
  refine ⟨C * max B 1, by positivity, fun g => ?_⟩
  have := height_pos g⁻¹
  have key {t h} (a : |t| ≤ |detPos g|) (b : ∀ i j, ‖GaussianFoundations.Ideles.arch (h.1 i j)‖ ≤ B * height g⁻¹) :
      ‖(realGL (rep n (Grand.Cusp.scale t * h))).1‖ ≤ C * max B 1 * extent g := by
    rw [e, mul_assoc]
    refine (le (Matrix.of.symm (compArch (Grand.Cusp.scale t * h)).1)).trans (mul_le_mul_of_nonneg_left ?_ pos.le)
    simp only [pi_norm_le_iff_of_nonempty]
    intro i j
    rw [Matrix.of_symm_apply, show (compArch (Grand.Cusp.scale t * h)).1 i j = t.exp • GaussianFoundations.Ideles.arch (h.1 i j) by
      rw [RamanujanBound.Cusp.compArch_apply]; simp [Grand.Cusp.scale, Algebra.smul_def, RamanujanBound.Cusp.arch_dilate], norm_smul_of_nonneg t.exp_pos.le, extent, mul_comm, ← mul_assoc]
    grw [b, ← a, ← le_abs_self, ← le_max_left]
  obtain ⟨γ, h, m, o, b⟩ := red g⁻¹
  have a : |-detPos g⁻¹ / (frank n * Module.finrank ℚ (Fld n))| ≤ |detPos g| := by
    rw [Grand.Cusp.detPos_inv, neg_neg, abs_div]
    exact div_le_self (abs_nonneg _) (le_trans (by exact_mod_cast Nat.mul_pos (HasField.fieldRank_pos n) Module.finrank_pos) (le_abs_self _))
  generalize -detPos g⁻¹ / _ = t at a o
  obtain ⟨x, k⟩ := exists_frame (g := Grand.Cusp.scale t * h) (mul_mem (mem_unitsOff.2 (by simp [Grand.Cusp.scale_eq_torus])) m)
  refine ⟨x⁻¹, inv_mem (mem_frames.2 ⟨_, k⟩), ?_, max_le ?_ ?_⟩
  · rw [← inv_inv g, o, mul_assoc, mul_inv_rev, ← map_inv global, lattice_global, lattice_frame (x := x⁻¹) (by simp only [map_inv, k])]
  · rw [← realGL_adelic, map_inv, ← k, ← map_inv, (Grand.Cusp.commute_scale t h).eq, mul_inv_rev, ← Grand.Cusp.scale_neg]
    exact key (by rwa [abs_neg]) fun i j => (b i j).2
  · rw [Prod.fst_inv, inv_inv, ← realGL_adelic, ← k]
    exact key a fun i j => (b i j).1

structure Bound (f : Lattices n N → ℝ) (d : ℕ) (C : ℝ) : Prop where
  pos : 0 < C
  support {z} : f z ≠ 0 → ∃ g, lattice N g = z
  le (g : _) : extent g ^ d * |f (lattice N g)| ≤ C

structure IsWeight (f : Lattices n N → ℝ) : Prop where
  lipschitz (g : _) : IsLip fun a => f (lattice N (g * archGL a))
  bound (d : ℕ) : ∃ C, Bound f d C

theorem IsWeight.frames (w : IsWeight f) (x) (m : x ∈ frames n) : ∃ C, ∀ g g' : GL (Fin n) ℝ, (g, 1) ∈ frames n → (g', 1) ∈ frames n →
    ‖g.1 - 1‖ ≤ 2⁻¹ → ‖g'.1 - 1‖ ≤ 2⁻¹ → f (span N (x * (g, 1))) ≤ f (span N (x * (g', 1))) + C * ‖g.1 - g'.1‖ := by
  obtain ⟨h, o⟩ := mem_frames.1 m
  obtain ⟨l, i, e⟩ := exists_real n
  obtain ⟨K, -, anti⟩ := l.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 i)
  have c := (l.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 i)).isCompact_preimage (isCompact_closedBall 0 2)
  obtain ⟨L, lip⟩ := w.lipschitz h _ (Units.isClosedEmbedding_embedProduct.isCompact_preimage (c.prod (c.image MulOpposite.continuous_op)))
  have k {g} (m : (g, 1) ∈ Global.frames n) : ∃ a, l a.1 = g.1 ∧ l a⁻¹.1 = g⁻¹.1 ∧ lattice N (h * archGL a) = span N (x * (g, 1)) := by
    obtain ⟨a, k⟩ := mem_frames.1 m
    have one := finiteGL_restrictScalarsGL_eq_one (g := a) |>.1 (by rw [← reframe_rep, k]; simp [reframe, adelic, Chain.join])
    refine ⟨compArch a, by rw [← e, k, realGL_adelic], by rw [← map_inv, ← e, map_inv, map_inv, k, realGL_adelic], lattice_frame ?_⟩
    rw [show archGL (compArch a) = a from GA.ext (by simp) (by simp [one]), map_mul, map_mul, o, k]
  refine ⟨|L| * K, fun g g' m m' p q => ?_⟩
  obtain ⟨⟨a, a₁, a₂, a₃⟩, b, b₁, b₂, b₃⟩ := And.intro (k m) (k m')
  replace p := max_le_iff.1 (size_le p)
  replace q := max_le_iff.1 (size_le q)
  simp only [← a₁, ← a₂, ← b₁, ← b₂, ← mem_closedBall_zero_iff] at p q
  rw [← a₁, ← b₁, ← a₃, ← b₃, ← sub_le_iff_le_add', mul_assoc]
  exact (le_abs_self _).trans ((lip a ⟨p.1, _, p.2, rfl⟩ b ⟨q.1, _, q.2, rfl⟩).trans
    (mul_le_mul (le_abs_self L) (by simpa only [dist_eq_norm] using anti.le_mul_dist a b) (norm_nonneg _) (abs_nonneg L)))

section

variable {P : Type} [Divisors P] {S : Set P} {c : P → Chain n} {τ : P → ℝ → ℝ} (K : Charts S c τ N)

theorem IsWeight.smooth (w : IsWeight f) : f ∈ K.atlas.smooth := K.smooth w.frames

theorem exists_decays (d : ℕ) : ∃ (e : ℕ) (B : ℝ), ∀ f C, Bound f e C → K.net.Decays f d (B * C) := by
  obtain ⟨⟨M, h⟩, B, pos, red⟩ := And.intro K.net_decays (exists_size n N)
  refine ⟨M * d, (2 * B) ^ (M * d), fun f C b => h f d _ (mul_pos (by positivity) b.pos) fun z ne => ?_⟩
  obtain ⟨g, rfl⟩ := b.support ne
  obtain ⟨x, m, e, l⟩ := red g
  have := size_pos x.1
  exact ⟨x, m, e, by grw [l, ← mul_assoc, mul_pow, mul_assoc, b.le]⟩

theorem IsWeight.rapid (w : IsWeight f) {Z} (s : f.support ⊆ Z) : K.net.Rapid Z f :=
  ⟨w.smooth K, s, fun d => let ⟨e, _, h⟩ := exists_decays K d; ⟨_, h f _ (w.bound e).choose_spec⟩⟩

variable {φ : GA (frank n) (Fld n) → ℂ} {χ : ℝ → ℂ}

variable (N) in
def weight (φ : GA (frank n) (Fld n) → ℂ) (χ : ℝ → ℂ) (z : Lattices n N) : ℝ := (χ (spot z) * value N φ z).re

omit [NeZero n] in
theorem support_weight : (weight N φ χ).support ⊆ spot ⁻¹' χ.support := fun _ => mt fun e => by simp [weight, e]

namespace IsTame

variable (t : IsTame N φ)
include t

section
omit [NeZero n]

theorem value : value N φ (lattice N g) = φ g⁻¹ := value_lattice t.left t.level

theorem value_span {x} (m : x ∈ frames n) : Cusp.value N φ (span N x) = φ ((resEquiv n).symm ⟨Frame.toGL x, m⟩)⁻¹ := by rw [← lattice_toGL m, t.value]

theorem exists_ne (ne : φ g ≠ 0) : ∃ x ∈ frames n, spot (span N x) = -detPos g ∧ Cusp.value N φ (span N x) ≠ 0 := by
  obtain ⟨x, γ, e⟩ := exists_global g⁻¹
  exact ⟨x, mem_frames.2 ⟨_, e⟩, by simpa [← lattice_frame e, lattice_global, t.value, spot_lattice]⟩

theorem bound (d : ℕ) : ∃ C, ∀ (χ : ℝ → ℂ) (A r : ℝ), 0 < A → (∀ s, χ s ≠ 0 → ‖χ s‖ ≤ A ∧ |s| ≤ r) → Bound (weight N φ χ) d (C * (A * r.exp ^ d)) := by
  obtain ⟨C, le⟩ := t.decays d
  refine ⟨max C 1, fun χ A r pos h => ⟨by positivity, not_imp_comm.1 fun o => by simp [weight, value_zero o], fun g => ?_⟩⟩
  rw [weight, t.value, spot_lattice]
  by_cases z : χ (detPos g) = 0
  · rw [z, zero_mul, Complex.zero_re, abs_zero, mul_zero]; positivity
  have := extent_pos g; have := height_pos g⁻¹
  grw [Complex.abs_re_le_norm, norm_mul, (h _ z).1, extent, (h _ z).2, ← le_max_left, ← le g⁻¹]
  exact le_of_eq (by ring)

theorem isWeight (l : LocallyLipschitz χ) (c : HasCompactSupport χ) : IsWeight (weight N φ χ) := by
  refine ⟨fun g => ?_, fun d => ?_⟩
  · simp only [weight, t.value, spot_lattice]
    exact ((isLip_detPos.comp l).prod (t.lipschitz g)).comp (F := fun p => (p.1 * p.2).re) (Complex.reCLM.contDiff.comp contDiff_mul).locallyLipschitz
  obtain ⟨⟨A, p, a⟩, r, b⟩ := And.intro (c.isCompact_range l.continuous).isBounded.exists_pos_norm_le c.isBounded.exists_norm_le
  exact ⟨_, (t.bound d).choose_spec χ A r p fun s z => ⟨a _ ⟨s, rfl⟩, b s (subset_closure z)⟩⟩

end

theorem rapid (l : LocallyLipschitz χ) (c : HasCompactSupport χ) {Z} (s : χ.support ⊆ Z) : K.net.Rapid (spot ⁻¹' Z) (weight N φ χ) :=
  (t.isWeight l c).rapid K (support_weight.trans (Set.preimage_mono s))

theorem net_decays (d : ℕ) : ∃ (e : ℕ) (C : ℝ), ∀ (χ : ℝ → ℂ) (A r : ℝ), 0 < A → (∀ s, χ s ≠ 0 → ‖χ s‖ ≤ A ∧ |s| ≤ r) →
    K.net.Decays (weight N φ χ) d (C * (A * r.exp ^ e)) :=
  let ⟨e, B, h⟩ := exists_decays K d; let ⟨C, b⟩ := t.bound e
  ⟨e, B * C, fun χ A r p k => mul_assoc B C _ ▸ h _ _ (b χ A r p k)⟩

end IsTame

end

end FormsAsCovers.Tests.Cusp
