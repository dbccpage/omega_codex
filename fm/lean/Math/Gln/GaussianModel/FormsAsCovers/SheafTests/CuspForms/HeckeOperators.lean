import Gln.GaussianModel.FormsAsCovers.SheafTests.CuspForms.RapidWeights
import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.NormsToLattices
import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.LocalMatrices

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Tests.Cusp

open Grand Grand.Limit FormsAsCovers.Tube NumberField Global Filter Topology
open RamanujanBound.Cusp (GA global comp LatAt heckeOp)
open RamanujanBound.Statement (matrixAt HasSatake)
open RamanujanBound.Lat (down std)
open RamanujanBound.Change (detPos)
open Grand.Cusp (height height_pos)
open scoped Matrix.Norms.Operator Classical

section

variable {E : Type} [Field E] [NumberField E] {k j N : ℕ} {v : GaussianFoundations.Ideles.Place E}

theorem norm_eq_one {a : 𝓞 E} (o : a ∉ v.asIdeal) : ‖algebraMap E (v.adicCompletion E) a‖ = 1 := (FinitePlace.norm_eq_one_iff_notMem ..).2 o

theorem detPos_down {h : GL (Fin k) (v.adicCompletion E)} (m : h • std _ _ k ∈ down j (std _ _ k : LatAt k v)) : detPos (matrixAt v h) = j * Real.log v.asIdeal.absNorm := by
  rw [RamanujanBound.Change.Constant.detPos_at, RamanujanBound.Change.Whittaker.norm_det,
    show (h • std _ _ k : LatAt k v).level = -j by linarith [RamanujanBound.Lat.level_std.symm.trans (RamanujanBound.Lat.mem_up.1 (RamanujanBound.Lat.mem_down.1 m)).2.2]]
  simp

open RamanujanBound.Cusp RamanujanBound.Cusp.Spectrum in
theorem level_heckeOp {φ : GA k E → ℂ} (o : ↑N ∉ v.asIdeal) (l : ∀ h ∈ Spectrum.principal k N E, ∀ g, φ (g * h) = φ g) (h)
    (m : h ∈ Spectrum.principal k N E) (g) : heckeOp v j φ (g * h) = heckeOp v j φ g := by
  have mem {a} := matrixAt_mem_of_norm (n := k) (N := N) (v := v) (h := a) (by simpa using norm_eq_one o)
  rw [← isUnramified_heckeOp (fun a m => l _ (mem m)) _ (inv_mem (comp_mem m v)), mul_assoc]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [mul_assoc, (commute_matrixAt (by simp) _).eq, ← mul_assoc, l _ (mul_mem m (mem (inv_mem (comp_mem m v))))]

end

variable {n N j d : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] {v : GaussianFoundations.Ideles.Place (Fld n)} {g : GA (frank n) (Fld n)}
  {f w : Lattices n N → ℝ} {z : Lattices n N} {C ε : ℝ}

@[irreducible] def hecke (v : GaussianFoundations.Ideles.Place (Fld n)) (j : ℕ) (f : Lattices n N → ℝ) : Lattices n N → ℝ := value N fun g => (heckeOp v j (fun g => f (lattice N g⁻¹)) g).re

theorem hecke_support (ne : hecke v j f z ≠ 0) : ∃ g, lattice N g = z := by_contra fun o => ne (by rw [hecke, value_zero o])

theorem hecke_ext (s : ∀ {z}, w z ≠ 0 → ∃ g, lattice N g = z) (e : ∀ g, hecke v j f (lattice N g) = w (lattice N g)) : hecke v j f = w := funext fun z => by
  by_cases o : ∃ g, lattice N g = z
  · exact o.choose_spec ▸ e _
  · rw [not_not.1 (mt hecke_support o), not_not.1 (mt s o)]

variable (ε f) in
def trim (z : Lattices n N) : ℝ := f z - max (-ε) (min ε (f z))

theorem IsWeight.trim (h : IsWeight f) (p : 0 ≤ ε) : IsWeight (trim f ε) :=
  ⟨fun g => (h.lipschitz g).comp (LocallyLipschitz.id.sub ((LocallyLipschitz.id.const_min ε).const_max (-ε))), fun d => (h.bound d).imp fun C b =>
    ⟨b.pos, fun ne => b.support fun e => ne (by simp [Cusp.trim, e, p]), fun g =>
      (mul_le_mul_of_nonneg_left (by unfold Cusp.trim; generalize f _ = x; clear * - p; grind) (pow_pos (extent_pos g) d).le).trans (b.le g)⟩⟩

theorem Bound.sub_trim (b : Bound f (d * 2) C) (p : 0 < ε) : Bound (f - trim f ε) d √(C * ε) := by
  refine ⟨Real.sqrt_pos.2 (mul_pos b.pos p), fun ne => b.support fun e => ne (by simp [trim, e, p.le]), fun g => Real.le_sqrt_of_sq_le ?_⟩
  have := extent_pos g
  grw [← b.le g, mul_pow, pow_mul, mul_assoc, sq |_|, Pi.sub_apply, trim, sub_sub_cancel]
  generalize f _ = x
  gcongr _ * (?_ * ?_) <;> clear * - p <;> grind

variable (o : ↑N ∉ v.asIdeal)
include o

theorem hecke_lattice : hecke v j f (lattice N g) = ∑ A ∈ down j (std _ _ _ : LatAt (frank n) v), f (lattice N ((matrixAt v A.rep)⁻¹ * g)) := by
  rw [hecke, value_lattice]
  · simp only [heckeOp, Complex.re_sum, Complex.ofReal_re, mul_inv_rev, inv_inv]
  · intro γ g; simp only [heckeOp, mul_assoc, mul_inv_rev (global γ), ← map_inv global, lattice_global]
  · exact fun h m g => congrArg _ (level_heckeOp o (fun h m g => by rw [mul_inv_rev, lattice_level (inv_mem m)]) h m g)

theorem hecke_zero (h : IsWeight f) : hecke v 0 f = f := hecke_ext (h.bound 0).choose_spec.support fun g => by
  rw [hecke_lattice o, RamanujanBound.Lat.down_zero, Finset.sum_singleton, ← map_inv]
  refine congrArg f <| lattice_level (RamanujanBound.Cusp.Spectrum.matrixAt_mem_of_norm (by simpa using norm_eq_one o) ?_)
  rw [← mul_one _⁻¹, ← QuotientGroup.eq, ← RamanujanBound.Cusp.smul_std_eq_iff]; simp

theorem hecke_sub : hecke v j (f - w) = hecke v j f - hecke v j w :=
  hecke_ext (fun ne => ((sub_ne_zero.1 ne).ne_or_ne 0).elim hecke_support hecke_support) (by simp [hecke_lattice o])

theorem exists_of_hecke (ne : hecke v j f z ≠ 0) : ∃ y, f y ≠ 0 ∧ spot y = spot z - j * Real.log v.asIdeal.absNorm := by
  obtain ⟨g, rfl⟩ := hecke_support ne
  obtain ⟨A, m, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hecke_lattice o ▸ ne)
  refine ⟨_, ne, ?_⟩
  rw [spot_lattice, spot_lattice, RamanujanBound.Change.detPos_mul, Grand.Cusp.detPos_inv, detPos_down (j := j) (by simpa), neg_add_eq_sub]

theorem hecke_weight {φ : GA (frank n) (Fld n) → ℂ} {α} (t : IsTame N φ) (s : HasSatake v φ α) (χ) :
    hecke v j (weight N φ χ) = weight N φ fun σ => RamanujanBound.heckeValue v.asIdeal.absNorm α j * χ (σ - j * Real.log v.asIdeal.absNorm) :=
  hecke_ext (not_imp_comm.1 fun o => by simp [weight, value_zero o]) fun g => by
    have : heckeOp v j φ g⁻¹ = _ * φ g⁻¹ := congrFun ((RamanujanBound.Cusp.hasSatake_iff.1 s).2 j) g⁻¹
    rw [hecke_lattice o, weight, t.value, mul_right_comm, ← this, mul_comm, heckeOp, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun A m => ?_
    rw [weight, t.value, spot_lattice, spot_lattice, RamanujanBound.Change.detPos_mul, Grand.Cusp.detPos_inv, detPos_down (j := j) (by simpa), neg_add_eq_sub,
      mul_inv_rev, inv_inv]

omit o [NeZero N] [IsPrincipalIdealRing (𝓞 (Fld n))] in
variable (v j) in
theorem extent_down : ∃ B > 0, ∀ A ∈ down j (std _ _ _ : LatAt (frank n) v), ∀ g, extent g ≤ B * extent ((matrixAt v A.rep)⁻¹ * g) := by
  have : NeZero (frank n) := ⟨(HasField.fieldRank_pos n).ne'⟩
  refine ((eventually_gt_atTop 0).and ((eventually_all_finset _).2 fun A _ => ?_)).exists
  generalize matrixAt v A.rep = h
  obtain ⟨B, l, p⟩ := ((Grand.Cusp.height_compact (isCompact_singleton (x := h))).and (eventually_ge_atTop 0)).exists
  refine (eventually_ge_atTop (B * Real.exp |detPos h|)).mono fun C le g => ?_
  have := extent_pos (h⁻¹ * g); have := height_pos (g⁻¹ * h)
  grw [← le, extent, l g⁻¹ h rfl, show detPos g = detPos h + detPos (h⁻¹ * g) by simp, abs_add_le, Real.exp_add, extent, mul_inv_rev, inv_inv, mul_mul_mul_comm]

variable (j d) in
theorem exists_bound_hecke : ∃ B, ∀ (f : Lattices n N → ℝ) C, Bound f d C → Bound (hecke v j f) d (B * C) := by
  obtain ⟨B, p, l⟩ := extent_down j v
  refine ⟨((down j (std _ _ _ : LatAt (frank n) v)).card + 1) * B ^ d, fun f C b => ?_⟩
  have := b.pos
  refine ⟨by positivity, hecke_support, fun g => ?_⟩
  have := extent_pos g
  grw [hecke_lattice o, Finset.abs_sum_le_sum_abs, Finset.mul_sum, Finset.sum_le_card_nsmul _ _ (B ^ d * C) fun A m => by grw [l A m g, mul_pow, mul_assoc, b.le],
    nsmul_eq_mul, mul_assoc]
  gcongr; simp

variable (j) in
theorem IsWeight.hecke (h : IsWeight f) : IsWeight (hecke v j f) := by
  refine ⟨fun g C c => ?_, fun d => ⟨_, (exists_bound_hecke j d o).choose_spec _ _ (h.bound d).choose_spec⟩⟩
  choose L l using fun g => h.lipschitz g C c
  refine ⟨∑ A ∈ down j (std _ _ _ : LatAt (frank n) v), L ((matrixAt v A.rep)⁻¹ * g), fun a p b q => ?_⟩
  simp only [hecke_lattice o, ← mul_assoc, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun A _ => l _ a p b q

variable [NeZero n]

variable (j) in
theorem IsWeight.compact (h : IsWeight f) (p : 0 < ε) : ∃ R, ∀ z, Cusp.hecke v j (Cusp.trim f ε) z ≠ 0 → ∃ x ∈ Global.frames n, span N x = z ∧ size x.1 ≤ R := by
  obtain ⟨⟨B, _, l⟩, D, _, red⟩ := And.intro (extent_down j v) (exists_size n N)
  obtain ⟨C, b⟩ := h.bound 1
  refine ⟨D * (B * (C / ε)), fun z ne => ?_⟩
  obtain ⟨g, rfl⟩ := hecke_support ne
  obtain ⟨A, m, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hecke_lattice o ▸ ne)
  refine (red g).imp fun x k => ⟨k.1, k.2.1, ?_⟩
  grw [k.2.2, l A m]
  gcongr
  rw [le_div_iff₀ p]
  refine le_trans ?_ (b.le ((matrixAt v A.rep)⁻¹ * g))
  rw [pow_one]
  refine mul_le_mul_of_nonneg_left (le_of_not_ge fun s => ne ?_) (extent_pos _).le
  simp only [Cusp.trim, min_eq_right (abs_le.1 s).2, max_eq_right (abs_le.1 s).1, sub_self]

variable (j d) in
theorem IsWeight.converges (h : IsWeight f) {P : Type} [Divisors P] {S : Set P} {c : P → Chain n} {τ} (K : Charts S c τ N) :
    ∃ C, ∀ ε > 0, K.net.Decays (Cusp.hecke v j f - Cusp.hecke v j (Cusp.trim f ε)) d (C * √ε) := by
  obtain ⟨e, B, k⟩ := exists_decays K d
  obtain ⟨⟨D, l⟩, C, b⟩ := And.intro (exists_bound_hecke j e o) (h.bound (e * 2))
  exact ⟨B * D * √C, fun ε p => by simpa only [hecke_sub o, Real.sqrt_mul b.pos.le, mul_assoc] using k _ _ (l _ _ (b.sub_trim p))⟩

end FormsAsCovers.Tests.Cusp
