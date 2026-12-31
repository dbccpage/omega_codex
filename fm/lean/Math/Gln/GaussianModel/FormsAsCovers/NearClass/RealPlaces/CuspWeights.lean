import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.RapidDecomposition
import Gln.GaussianModel.FormsAsCovers.SheafTests.CuspForms.RapidWeights
import Gln.GaussianModel.FormsAsCovers.SheafTests.CuspForms.TameCharacter
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.LeftDerivativeBounds

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Near.Copy
open Grand Grand.𝔸 Filter Topology NumberField Tests.Global Tests.Cusp
open RamanujanBound.Cusp (GA compArch)
open RamanujanBound.Cusp.Spectrum (archGL)
open RamanujanBound.Change (detPos)
open Grand.Cusp (height height_pos)
open mixedEmbedding (mixedSpace)
open Infinity.Capelli (IsOrbit Takes envelope mat det_mat)
open Infinity.Thom (Bdd)
open Infinity.Norm (Two)
open Tests.Flat (Label std)
open scoped ContDiff Classical Matrix.Norms.Operator

section
variable {I X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set X} {w : I → ℝ} {x : X}

theorem iterated_le {F : I → X → E} (h : Bdd U w F) (m : x ∈ U) (k) : ∀ᶠ C in atTop, ∀ i, ‖iteratedFDeriv ℝ k (F i) x‖ ≤ C * |w i| := by
  induction k generalizing E with
  | zero =>
    obtain ⟨C, -, le⟩ := h.base.le {x} isCompact_singleton (by simpa)
    exact (eventually_ge_atTop C).mono fun _ l i => by grw [norm_iteratedFDeriv_zero, le i x rfl, l]
  | succ k step =>
    let b := Module.finBasis ℝ X
    simp only [← norm_iteratedFDeriv_fderiv]
    exact step ((Bdd.sum h.base.isOpen .univ fun j _ => (h.der (b j)).clm (ContinuousLinearMap.smulRightL ℝ X E (b.coord j).toContinuousLinearMap)).congr
      fun i y _ => ContinuousLinearMap.coe_injective (b.ext fun j => by simp [Finsupp.single_apply]))

theorem exists_smooth {F : I → X → ℝ} (h : Bdd U w F) (m : x ∈ U) : ∃ C ≥ 0, ∀ i, ∃ G, G =ᶠ[𝓝 x] F i ∧ ContDiff ℝ 2 G ∧ Two G x (C * |w i|) := by
  obtain ⟨C, p, le⟩ := ((eventually_ge_atTop 0).and ((Set.finite_Iic 2).eventually_all.2 fun k _ => iterated_le h m k)).exists
  obtain ⟨r, pr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h.base.isOpen.mem_nhds m)
  let β : ContDiffBump x := ⟨_, r, half_pos pr, half_lt_self pr⟩
  have eq i : (fun y => β y * F i y) =ᶠ[𝓝 x] F i := β.eventuallyEq_one.mono fun y e => by simp [e]
  refine ⟨C, p, fun i => ⟨_, eq i, contDiff_iff_contDiffAt.2 fun y => ?_, Two.congr (fun k l => le k l i) (eq i)⟩⟩
  by_cases m : y ∈ tsupport β
  · exact β.contDiffAt.mul ((h.base.smooth i y (sub (β.tsupport_eq.subset m))).of_le (by simp))
  · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq ((notMem_tsupport_iff_eventuallyEq.1 m).mono fun y z => by simp [z])

theorem bdd_shifts {χ : ℝ → ℂ} (s : ContDiff ℝ ∞ χ) (c : HasCompactSupport χ) : Bdd .univ 1 fun t σ : ℝ => χ (σ + t) :=
  Bdd.coind (α := {χ : ℝ → ℂ // ContDiff ℝ ∞ χ ∧ HasCompactSupport χ}) (fun χ t σ => χ.1 (σ + t))
    (fun ⟨χ, s, c⟩ => ⟨isOpen_univ, fun _ _ _ => (s.comp (contDiff_id.add contDiff_const)).contDiffAt, fun _ _ _ =>
      (c.exists_bound_of_continuous s.continuous).imp fun C l => ⟨(norm_nonneg _).trans (l 0), by simp [l]⟩⟩)
    (fun ⟨χ, s, c⟩ v => ⟨⟨(fderiv ℝ χ · v), (contDiff_infty_iff_fderiv.1 s).2.clm_apply contDiff_const, c.fderiv_apply ℝ v⟩,
      fun _ _ _ => by rw [fderiv_comp_add_right]⟩) ⟨χ, s, c⟩

end

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] {φ : GA (frank n) (Fld n) → ℂ} {χ : ℝ → ℂ}
  {ι : GL (Fin (frank n)) ℂ ≃ₜ* GL (Fin (frank n)) (mixedSpace (Fld n))} {v : {v : InfinitePlace (Fld n) // v.IsComplex}} (e : ∀ g i j, (ι g i j).2 v = g i j)
include e

theorem exists_complex : ∃ Λ : Label n →L[ℝ] Infinity.Capelli.Mat (frank n), ∀ g, (g, 1) ∈ frames n →
    ∃ b, Λ (columns g.1) = mat b ∧ rep n (archGL (ι b)) = adelic (g, 1) := by
  obtain ⟨l, inj, real⟩ := exists_real n
  obtain ⟨r, inv⟩ := l.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  let c : Matrix (Fin (frank n)) (Fin (frank n)) (mixedSpace (Fld n)) →ₗ[ℝ] Infinity.Capelli.Mat (frank n) := ⟨⟨fun a i j => (a i j).2 v, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine ⟨(c ∘ₗ r ∘ₗ columnsL.symm.toLinearEquiv.toLinearMap).toContinuousLinearMap, fun g m => ?_⟩
  obtain ⟨a, k⟩ := mem_frames.1 m
  have one := finiteGL_restrictScalarsGL_eq_one (g := a) |>.1 (by rw [← reframe_rep, k]; simp [Tube.reframe, adelic, Chain.join])
  refine ⟨ι.symm (compArch a), ?_, by rw [ι.apply_symm_apply, show archGL (compArch a) = a from GA.ext (by simp) (by simp [one]), k]⟩
  show c (r g.1) = _
  rw [show g.1 = l (compArch a).1 by rw [← real, k, realGL_adelic], ← r.comp_apply, inv]
  exact funext₂ fun i j => .trans (by rw [ι.apply_symm_apply]; rfl) (e _ i j)

theorem isRapid_weight (t : IsTame N φ) (decays : ∀ D ∈ envelope (frank n), ∃ ψ, Takes ι D φ ψ ∧ Grand.Cusp.Decays ψ) (s : ContDiff ℝ ∞ χ)
    (c : HasCompactSupport χ) : IsRapid (weight N φ χ) := fun d => by
  have : NeZero (frank n) := ⟨(fieldRank_pos n).ne'⟩
  choose o orbit _ using (decays 1 (one_mem _)).choose_spec.1
  have bdd := Infinity.Capelli.bdd_toForm (f := o) (w := fun x => (height x ^ d)⁻¹) fun D m K compact det => by
    obtain ⟨ψ, takes, fast⟩ := decays D m
    obtain ⟨C, le⟩ := fast d
    have := isCompact_iff_compactSpace.1 compact
    let u (g : K) : GL (Fin (frank n)) ℂ := .mkOfDetNeZero _ (det g g.2)
    have cont : Continuous u := Units.isOpenEmbedding_val.continuous_iff.2 continuous_subtype_val
    obtain ⟨B, pB, near⟩ := ((eventually_ge_atTop 0).and (Grand.Cusp.height_compact (isCompact_range
      (RamanujanBound.Cusp.Spectrum.continuous_archGL.comp (ι.continuous.comp cont.inv))))).exists
    refine ⟨B ^ d * C, fun x g m => ?_⟩
    obtain ⟨f, p, q⟩ := takes x
    obtain rfl : o x = f := Infinity.Capelli.Weights.ext fun g h => (orbit x (.mkOfDetNeZero _ h)).trans (p _).symm
    have := height_pos x
    rw [abs_of_pos (by positivity), le_mul_inv_iff₀' (by positivity), show D (o x) g = _ from q (u ⟨g, m⟩)]
    grw [near x (archGL (ι (u ⟨g, m⟩)⁻¹)) ⟨_, rfl⟩, mul_pow, mul_assoc, le]
  obtain ⟨Λ, complex⟩ := exists_complex e
  have det : ContDiff ℝ ∞ fun a : Label n => (Matrix.of a).transpose.det := by simp only [Matrix.det_apply', Matrix.transpose_apply, Matrix.of_apply]; fun_prop
  have op : IsOpen {a : Label n | (Λ a, 1, 0) ∈ Infinity.Newton.dom (frank n) ∧ (Matrix.of a).transpose.det ≠ 0} :=
    (bdd.base.isOpen.preimage (f := fun a => (Λ a, 1, 0)) (by fun_prop)).inter (isOpen_ne_fun det.continuous continuous_const)
  obtain ⟨C, pC, smooth⟩ := exists_smooth (x := std) (((((bdd_shifts s c).reindex (κ := GA (frank n) (Fld n)) detPos).pull op (fun a m => (det.contDiffAt.log m.2).neg) (Set.mapsTo_univ ..)).smul
    (((bdd.reindex Inv.inv).pull (Φ := fun a => (Λ a, 1, 0)) op (fun _ _ => by fun_prop) fun _ => And.left).clm (.proj ∅))).clm Complex.reCLM) <| by
      obtain ⟨b, e, -⟩ := complex 1 (one_mem _)
      rw [← columns_one]; exact ⟨⟨one_ne_zero, (congrArg (Matrix.of · |>.det) e).trans_ne (det_mat b)⟩, Matrix.det_one.trans_ne one_ne_zero⟩
  obtain ⟨⟨B, pB, reduce⟩, r, bound⟩ := And.intro (exists_size n N) c.isCompact.isBounded.exists_norm_le
  refine ⟨C * (B * r.exp) ^ d, by positivity, fun x m => ?_⟩
  obtain ⟨H, eH⟩ := mem_frames.1 m
  obtain ⟨y, my, same, le⟩ := reduce H
  refine ⟨y, my, same.trans (lattice_frame eH), ?_⟩
  have position g : spot (span N ((g, 1) * x)) = -Real.log (Matrix.of (columns g.1)).transpose.det + detPos H := by
    rw [spot_mul, ← lattice_frame eH, spot_lattice, spot_span, Real.log_abs]; rfl
  by_cases on : detPos H ∈ tsupport χ
  swap
  · have one : (Matrix.of (std (n := n))).transpose.det = 1 := columns_one (n := n) ▸ Matrix.det_one
    have lim := ((det.continuous.tendsto' _ _ one).log one_ne_zero).neg.add_const (detPos H)
    rw [Real.log_one, neg_zero, zero_add] at lim
    refine ⟨0, contDiff_const, fun _ _ => by have := size_pos y.1; simp; positivity, (lim.eventually (notMem_tsupport_iff_eventuallyEq.1 on)).mono ?_⟩
    rintro _ z g - rfl; rw [weight, position, z]; simp
  obtain ⟨G, eq, smooth, two⟩ := smooth H
  refine ⟨G, smooth, fun k l => (two k l).trans ?_, eq.mono ?_⟩
  · have := size_pos y.1; have := height_pos H⁻¹
    grw [le, extent, show |detPos H| ≤ r from bound _ on, abs_of_pos (by positivity)]
    apply le_of_eq; simp only [mul_pow]; field_simp
  rintro _ eq g m rfl
  obtain ⟨b, eb, k⟩ := complex g m
  rw [eq, weight, position, ← lattice_frame (g := archGL (ι b) * H) (by rw [map_mul, map_mul, k, eH]), t.value, mul_inv_rev, ← map_inv, ← map_inv, ← orbit]
  beta_reduce
  rw [eb, show Infinity.Capelli.toForm (o H⁻¹) (mat b, 1, 0) = _ from Infinity.Newton.Forms.of_apply (x := (mat b, 1, 0))
    (s := fun x hx => (ContDiffAt.comp (g := o H⁻¹) x ((o H⁻¹).smooth hx.2) contDiffAt_fst).smul contDiffAt_const) ⟨one_ne_zero, det_mat b⟩]
  simp [Infinity.exteriorUnit]; rfl

end FormsAsCovers.Near.Copy
