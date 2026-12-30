import Gln.GaussianModel.RankTwo.SignComparison.Defs
import Gln.GaussianModel.RankTwo.SignComparison.FarClasses.LowerBounds
import Gln.GaussianModel.RankTwo.SignComparison.FarClasses.LimitRelations
import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.FarSide

noncomputable section
namespace RankTwoForms.Same.Side
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Planes Points Descent Congruence Heights.Complete Arithmetic ValuedField Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] [GaussianFoundations.Complete Ω] {S : GenericSurface Ω} {W : AllFields τ L} {Y : Coordinate W}
  {R : S.Realises Y} {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] (ℋ : Huge L S)

variable {ℋ} in
theorem lim_eq {H φ v y} {F : FarLegs R Θ H} {𝒦 : Kinds φ} {M : Descent.DegreeOneModuleWithFarModel F.toCoeff v} (𝓛 : ℋ.Limit 𝒦 y M) {x : F.I → ℋ.K.Sub Unit} {z : F.I → L.Sub Unit}
    [HasLim x] [HasLim z] {X} (e : F.incl X = ulim F.𝒰 z) (r : ∀ i, rk (x i) = rk X)
    (h : ∀ ε > 0, ∃ θ > 0, ∀ᶠ i in F.𝒰, excMod θ (x i) (ℋ.old (z i)) ≤ ε) : 𝓛.valued.lim x = M.far.emb X := by
  have eq : (𝓛.valued.lim fun i => ℋ.old (z i)) = M.far.emb X := by simpa [e] using 𝓛.far X
  refine eq_of_le_of_rk_le (excess_eq_zero₂.1 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_) (exc_nonneg ..)))
    (ge_of_tendsto' (𝓛.valued.stages.const.rk (𝓛.valued.rep x)) (by simp [r]))
  obtain ⟨θ, p, h⟩ := h ε p
  have deep : ∀ᶠ j in 𝓛.valued.l, j.1 ≤ θ := by
    rw [𝓛.filter, eventually_depths]
    filter_upwards [Ioo_mem_nhdsGT p] with t m using 𝓛.depth.mono fun i l => (mul_le_of_le_one_right m.1.le l.2).trans m.2.le
  refine le_of_tendsto (𝓛.valued.stages.const.exc (𝓛.valued.rep x) (eq ▸ 𝓛.valued.rep _)) ?_
  filter_upwards [deep, 𝓛.valued.pos, 𝓛.valued.index.eventually h] with j l q h
  rw [← excMod_eq_excess _ _ q]; exact le_trans (by gcongr) h

variable [Large L] (𝔈 : Algebraic R Θ)

def Compares (φ : Lattices.Lat → ℝ) (ν : 𝔈.coeff.surf.Prim) (m : ℝ) : Prop := ∃ slow, Tendsto slow atTop atTop ∧ ∀ x < m, ∀ᶠ c in 𝓝[>] (0 : ℝ),
  ∀ (𝒦 : Kinds fun Λ => -c * φ Λ) (θ : ℕ → ℝ), 𝒦.Slow (c ^ 3) slow → (∀ k, θ k ∈ Set.Ioc 0 1) → Tendsto θ atTop (𝓝 0) → (∀ᶠ k in atTop, (𝒦.kind k).Valid) →
    ∃ 𝒴 : ℕ → Set _, (∀ k, 𝒴 k ∈ ℋ.frames.complete (𝒦.kind k)) ∧ ∀ y : ℕ → _, (∀ k, y k ∈ 𝒴 k) →
      ∀ H v (F : FarLegs R Θ H) (M : Descent.DegreeOneModuleWithFarModel F.toCoeff v) (j : 𝔈.coeff.Hom F.toCoeff), 1 - 2 * c ^ 2 ≤ v → SharpLimit ℋ 𝒦 θ y M →
        (∀ᶠ i in F.𝒰, (F.σ i).2.2 = 0) →
        (∀ ⦃ι : Type⦄ [Finite ι] (X : 𝔈.coeff.k.Sub ι), F.incl (j.emb X) = ulim F.𝒰 fun i => 𝔈.value X (F.σ i) 1) → ∀ β, M.Bounds β → c * x ≤ ⟪j.prim ν, β.2⟫

variable {ℋ 𝔈} in
theorem Compares.hasFar [ValuedLimits] {φ : Lattices.Form} {ν m} (compare : Compares ℋ 𝔈 φ.f ν m) (same : ∀ p, Θ.primes.div p = W.primes.div p)
    (diagonals : HasDiagonals S) (modules : HasSharp Θ R ℋ) (types : ℋ.HasTypes R φ) : 𝔈.HasFar Q φ.f φ.a ν m := by
  obtain ⟨⟨c₀, g, pos, slow, types⟩, C, lip⟩ := And.intro types φ.lipschitz
  obtain ⟨g', slow', compare⟩ := compare
  have type (a : ℝ) : IsType (a * φ.f ·) := ⟨lip.continuous.measurable.const_mul _, .mul (.const _) ⟨C, lip.abs_le⟩, by simp [integral_const_mul, φ.mean]⟩
  choose c types compare hc tiny small using fun j : ℕ => (types.and ((compare _ (sub_lt_self m (Nat.one_div_pos_of_nat (n := j)))).and
    (Eventually.and (Ioo_mem_nhdsGT one_half_pos) (Eventually.and (Ioo_mem_nhdsGT (Nat.one_div_pos_of_nat (n := j)))
    (nhdsWithin_le_nhds (ContinuousAt.eventually_lt (f := (· * C)) (g := fun _ => 1 / 2) (by fun_prop) (by fun_prop) (by simp))))))).exists
  have zero : Tendsto c atTop (𝓝 0) := squeeze_zero (hc · |>.1.le) (tiny · |>.2.le) tendsto_one_div_add_atTop_nhds_zero_nat
  choose 𝒦 θ H 𝒴 hθ tθ valid ok low mem cheap using fun j => modules _ (type (-c j))
    (fun Λ => by grw [abs_mul, abs_neg, lip.abs_le, abs_of_pos (hc j).1]; exact le_of_lt (small j))
    (c j ^ 3) ⟨pow_pos (hc j).1 3, (pow_le_pow_left₀ (hc j).1.le (hc j).2.le 3).trans (by norm_num)⟩ (fun r => min (g r) (g' r))
    (tendsto_atTop.2 fun b => ((slow.eventually_ge_atTop b).and (slow'.eventually_ge_atTop b)).mono fun _ => le_min_iff.2)
  choose 𝒵 late compare using fun j => compare j (𝒦 j) (θ j) ⟨(ok j).1, (ok j).2.mono fun _ l => l.trans (min_le_right ..)⟩ (hθ j) (tθ j) (valid j)
  choose y hy E typical using fun j => types j (𝒦 j) (fun k => {y ∈ 𝒴 j k ∩ 𝒵 j k | y.1.Valid}) ⟨(ok j).1, (ok j).2.mono fun _ l => l.trans (min_le_left ..)⟩
    fun k => inter_mem (inter_mem (mem j k) (late j k)) (mem_inf_of_left (preimage_mem_comap eventually_valid))
  refine ⟨_, (eventually_countable_forall.2 typical).and (typical_hasUnit Q same), fun t big => ?_⟩
  obtain ⟨d, depths, deep⟩ := Join.exists_depths big low
  refine ⟨d, depths, fun F window main J values => ?_⟩
  let F' (j) : FarLegs R Θ (H j) := { F with
    tendsto := tendsto_atTop_mono' _ (window.mono fun _ => And.left) (big.comp F.tendsto)
    low Z _ m l := F.low Z m fun ε p => by filter_upwards [l, window, F.tendsto.eventually (deep j ε p)] with i l m h using l.trans (h _ m) }
  choose M Λ using fun j => cheap j (y j) (fun k => (hy j k).1.1) (F' j)
  have square (j) : ∫ Λ, (-c j * φ.f Λ) ^ 2 = c j ^ 2 := by simp [mul_pow, integral_const_mul, φ.mean_sq]
  have vol (j) : 1 - 2 * c j ^ 2 ≤ 1 - 2 * c j ^ 3 - ∫ Λ, (-c j * φ.f Λ) ^ 2 := by rw [square]; nlinarith [sq_nonneg (c j), (hc j).2]
  obtain ⟨D, norm, sign, out⟩ := exists_far (F := F.toCoeff) (ν := J.prim ν) diagonals ⟨c, _, tendsto_nhdsWithin_iff.2 ⟨zero, .of_forall (hc · |>.1)⟩,
    fun ε p => (zero.eventually_le_const (half_pos p)).mono fun j l => by rw [square]; nlinarith [sq_nonneg (c j)], M⟩ fun x (l : x < m - 0) =>
      ((tendsto_one_div_add_atTop_nhds_zero_nat.const_sub _).eventually_const_le l).mono fun j l β b => (mul_le_mul_of_nonneg_left l (hc j).1.le).trans
        (compare j _ (hy j · |>.1.2) _ _ (F' j) (M j) J (vol j) (Λ j).some main values β b)
  refine ⟨D, norm, by simpa using sign, fun P B u A e l η ⟨typical, _, unit⟩ tu eq he tl near => ?_⟩
  rw [out _ e B.shallow A.spec _ _ η (type (l / (2 * cosh (P.ξ.1 / 2)))) (fun ε p => ?_) near]
  · simp only [mul_assoc, ← sq, integral_const_mul, φ.mean_sq]; field_simp
  filter_upwards [zero.eventually_le_const (pos P.ξ.1 l), (zero.rpow_const (p := 1 / 5) (by norm_num)).eventually_le_const (u := ε) (by simpa)] with j a b
  have c0 := (hc j).1
  refine ⟨c j ^ (3 / 5 : ℝ), by positivity, by grw [← b, sq, ← rpow_add c0, ← rpow_add_one c0.ne']; norm_num, ?_⟩
  obtain ⟨Λ, -⟩ := Λ j
  obtain ⟨g, ⟨T, cT, o⟩, range, h⟩ := typical j P B (Λ.along tu eq (A := A) he) l rfl tl a ((mul_le_mul_of_nonneg_left (vol j) (M j).Y.pos.le).trans Λ.unit_le)
  exact Λ.nonempty_at tu eq he (fun k => (hy j k).2) (depths.tendsto.comp (F.tendsto.comp tu)) unit cT o range h

end RankTwoForms.Same.Side
