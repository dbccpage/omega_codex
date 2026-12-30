import Gln.GaussianModel.RankTwo.SignComparison.Legs.RandomPaths
import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.BoundedHeightField
import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.ResidueFields.BoundedDensity
import Gln.GaussianModel.RankTwo.SignComparison.Places.Basic

noncomputable section
namespace RankTwoForms.Same.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Planes Points Descent Arithmetic ArithmeticSynthesis Filter Topology MeasureTheory

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {W : AllFields τ L}
  {Y : Coordinate W} {R : S.Realises Y} {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] {ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter LogLeg} {d : ℕ → ℝ}
  (deep : Tendsto d atTop atTop)

variable (L 𝒰 d) in
abbrev field : SubField (FieldUltrapower 𝒰 L) := low ⊤ 𝒰 fun σ => √(d ⌊σ.1⌋₊) * σ.1.exp

include deep

theorem field_eval (big : ↑𝒰 ≤ remote) (C : Closure Θ) (X : Lin.Sub _ ι) : field L 𝒰 d (C.eval (t := id) big 1 X) := by
  have h := C.isFunction_fn X
  have := h.hasLim id 1
  refine low_ultralimit fun ε p => ?_
  obtain ⟨c, k⟩ := h.exists_ht p
  filter_upwards [big k, big ((Real.tendsto_sqrt_atTop.comp (deep.comp (tendsto_nat_floor_atTop.comp (tendsto_remote.1 tendsto_id)))).eventually_ge_atTop c)] with σ k l
  obtain ⟨Z, -, b, h, n⟩ := k 1
  exact ⟨Z, trivial, b, (dist_comm ..).trans_le n, h.trans (mul_le_mul_of_nonneg_right l σ.1.exp_pos.le)⟩

variable {Q} in
theorem Random.keeps {P : Arithmetic.Path W} (r : Random Θ P) {c} (sound : ∀ᶠ i in P.𝒰, Sound Q c (P.x i)) (t : Tendsto P.σ P.𝒰 𝒰)
    {B : P.Chosen R (Canonical R)} (A : B.Residue Q fun i => d ⌊(P.σ i).1⌋₊) (f : Mat ι κ) {X} (m : field L 𝒰 d X) :
    rk (X.map f) ≤ rk ((A.red (FieldUltraproduct.reindex (fun _ => L) t X)).map f) := by
  refine keeps_low t A.isReduction f (fun Z H h p η e => ?_) m
  replace deep := deep.comp (tendsto_nat_floor_atTop.comp (tendsto_remote.1 tendsto_id))
  have pos := sound.exists.choose_spec.pos
  have k := ENNReal.tendsto_ofReal ((Real.tendsto_sqrt_atTop.comp deep).inv_tendsto_atTop.const_mul (H * (P.ξ.1 + 1).exp / (h * η * c)))
  rw [mul_zero, ENNReal.ofReal_zero] at k
  have avoid := r (fun σ => {x | (Bdl (Z σ) ∧ ht (Z σ) ≤ H * (√(d ⌊σ.1⌋₊) * σ.1.exp)) ∧ Stepanov.HasBoundedDensityAt Q c (σ.1 - (P.ξ.1 + 1) + 2) x ∧
      ¬rk ((Z σ).map f) - Maass.Remote.rkAt x.2 (h * d ⌊σ.1⌋₊ * Q.unit x) f (Z σ) ≤ η}) fun ξ =>
    tendsto_nhds_bot_mono k ((deep.eventually_gt_atTop 0).mono fun σ (q : 0 < d ⌊σ.1⌋₊) => by
      by_cases b : Bdl (Z σ) ∧ ht (Z σ) ≤ H * (√(d ⌊σ.1⌋₊) * σ.1.exp); swap; simp [b]
      refine (measure_mono fun _ => And.right).trans ((Stepanov.window_le_liouville_bound Q (Maass.Remote.cost_rk_map_sub_rkAt_height_bound f b.1) pos (mul_pos p q) e _ _).trans ?_)
      grw [b.2, add_sub_cancel_right, Real.exp_sub]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      simp only [Pi.inv_apply, Function.comp, id]; field_simp; rw [Real.sq_sqrt q.le])
  filter_upwards [avoid, sound, P.position_fst.eventually (Ioo_mem_nhds (sub_one_lt _) (lt_add_one _))] with i n s l b
  by_contra k
  exact n ⟨b, ⟨mem_primesIn.2 ⟨by linarith [l.2], by linarith [l.1]⟩, s.regular, s.unit_pos, s.le⟩, by rwa [mul_assoc]⟩

theorem exists_field [Q.HasMembers Y] (𝔈 : Algebraic R Θ) (big : ↑𝒰 ≤ remote) : ∃ (F : Coeff S) (incl : SitedFieldEmbedding F.k (FieldUltrapower 𝒰 L)) (j : 𝔈.coeff.Hom F),
    incl.range = field L 𝒰 d ∧ (∀ {ι : Type} [Finite ι] (X : S.const.lin.Sub ι), incl (F.f X) = R.atLegs (Arithmetic.Legs.generic (σ := id) big) (S.const.incl X)) ∧
      ∀ ⦃ι : Type⦄ [Finite ι] (X : 𝔈.coeff.k.Sub ι), incl (j.emb X) = ulim 𝒰 fun σ => 𝔈.value X σ 1 := by
  obtain ⟨F, u, e⟩ := exists_sub (push 𝔈.coeff (𝔈.eval (t := id) big 1).toSitedFieldEmbedding) (P := field L 𝒰 d) (ArithmeticSynthesis.rich_of_ultrapower_le (constants_le_low le_top))
    fun _ _ _ => field_eval deep big _ _
  obtain ⟨j, k⟩ := exists_lift u (toPush ..) fun _ _ _ => e.ge (field_eval deep big _ _)
  exact ⟨F, u.emb, j, e, fun X => (emb_f u X).trans (𝔈.eval_f Q big 1 _ X), fun _ _ X => congr($(k).emb X)⟩

end RankTwoForms.Same.Legs
