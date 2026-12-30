import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.CoordinateFunctions.Value
import Gln.GaussianModel.Foundations.Existence.Flags.MeasurableFamilies
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants

noncomputable section
namespace SteinbergRankThree.Coordinates
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Maass.Adic Half Filter Topology Set

variable {K : Lin} [Tensor K] [Complete K] {φ ψ : Emb K K} {δ ε : ℝ}

theorem exists_events {u : Label K ℝ} (w : u.IsUniform) (p : 0 < ε) : ∃ (n : ℕ) (V : Fin n → Set ℝ), ∃ δ > 0,
    ∀ {y : GaussianFoundations.Flag (K.Sub Unit)} {X} {φ ψ : Emb K K}, u.HasIntegral y X → (∀ a, dist (φ (u (V a))) (ψ (u (V a))) ≤ δ) →
      dist (y.map (.ofEmb φ)) (y.map (.ofEmb ψ)) ≤ δ → dist (φ X) (ψ X) ≤ ε := by
  obtain ⟨n, n0, small⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually_le_const (u := ε / 6) (by positivity))).exists
  have q : (0 : ℝ) < n := by positivity
  let d (t : ℝ) : Fin (n + 1) := .clamp ⌊t * n⌋₊ n
  have m a : MeasurableSet (d ⁻¹' {a}) :=
    (measurable_from_nat (f := (Fin.clamp · n))).comp (Nat.measurable_floor.comp (measurable_mul_const _)) (.singleton a)
  refine ⟨_, fun a => d ⁻¹' {a}, ε / 6 / (n + 1) ^ 2, by positivity, fun {y X φ ψ} h ev fl => ?_⟩
  have lo := w.excess_le_of_shift_of_antitone (ε := 1 / n) h (u.hasIntegral_mix (X := fun a : Fin (n + 1) => y (a / n + 1 / n)) d m fun _ => h.off _)
    (fun s t l => y.antitone (by simp only [d, Fin.clamp]; gcongr)) (by positivity) le_rfl fun t a _ => (excess_eq_zero₂.2 <| y.antitone <| by
      simp only [d, Fin.clamp, add_le_add_iff_right, div_le_iff₀ q]; grw [min_le_left, Nat.floor_le (by positivity)]).le
  have hi := w.excess_le_of_shift_of_antitone (ε := 1 / n) (u.hasIntegral_mix (X := fun a : Fin (n + 1) => y (a / n)) d m fun _ => h.off _) h
    y.antitone (by positivity) le_rfl fun t a b => (excess_eq_zero₂.2 <| y.antitone <| by
      have := Nat.lt_floor_add_one ((t + 1 / n) * n); have : 0 < 1 / (n : ℝ) := by positivity
      simp only [d, Fin.clamp, Nat.cast_min, le_div_iff₀ q, le_min_iff]
      constructor <;> nlinarith [one_div_mul_cancel q.ne']).le
  set L := (u.partition d m).mix fun a => y (a / n + 1 / n)
  set U := (u.partition d m).mix fun a => y (a / n)
  have step (t : ℝ) : exc (φ (y (t + 1 / n))) (ψ (y t)) ≤ n * (ε / 6 / (n + 1) ^ 2) := by
    have := (Existence.Flags.sub_mul_exc_le_dist₂ _ _ (le_add_of_nonneg_right (a := t) (one_div_pos.2 q).le)).trans fl
    rwa [add_sub_cancel_left, one_div_mul_eq_div, div_le_iff₀' q] at this
  have sup (A B : Fin (n + 1) → K.Sub Unit) (s : Finset _) : exc (s.sup A) (s.sup B) ≤ ∑ a ∈ s, exc (A a) (B a) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => grw [Finset.sup_cons, Finset.sup_cons, Finset.sum_cons, excess_sup_sup, ih]
  have mid : exc (φ L) (ψ U) ≤ ε / 6 := by
    simp only [L, U, Maass.Partition.mix, Hom.map_finsetSup, Hom.map_inf, Lin.Sub.pow_unit, Label.partition_apply]
    refine (sup ..).trans ((Finset.sum_le_sum fun a _ => (excess_inf_inf ..).trans (add_le_add (step _) ((excess_le_dist₂ ..).trans (ev a)))).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; field_simp
  rw [← φ.excess_hom_eq] at lo; rw [← ψ.excess_hom_eq] at hi
  simp only [Nat.card_unique, Nat.cast_one] at lo hi
  rw [dist_eq_two_mul_excess, φ.rk_eq, ψ.rk_eq]
  linarith [excess_triangle₄ (φ X) (φ L) (ψ X), excess_triangle₄ (φ L) (ψ U) (ψ X)]

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {𝒜 : Adic σ F K} {z : Fin 3 → F}

variable (φ 𝒜 z) in
structure KeepsCounts : Prop where
  onto (Y : K.Sub Unit) : ∃ X, φ X = Y
  count {w M} : 0 < w → IsProblem M → count 𝒜 z w ((fun μ => ⟨μ.shift, μ.thick, φ μ.sub⟩) '' M) = count 𝒜 z w M

theorem keepsCounts_perm (g) : KeepsCounts (perm g) 𝒜 z := ⟨fun Y => ⟨_, perm_perm_inv g Y⟩, fun _ _ => count_perm 𝒜 g⟩

theorem keepsCounts_turn (hz : LinearIndependent ℚ_[ℓ] z) {Θ : K.Sub (Unit ⊕ Unit)} (p : IsPacking Θ) : KeepsCounts (turnEmb p) 𝒜 z where
  onto Y := ⟨Θ.relPreimage Y, by
    ext y; simp only [turnEmb_apply, mem_turn, Lin.Sub.mem_relPreimage]
    exact ⟨fun ⟨_, ⟨_, m, r⟩, s⟩ => (p.auto.eq_iff (y' := y) r (s ())).1 rfl ▸ m, fun m => (p.auto.target y).imp fun _ r => ⟨⟨y, m, r⟩, fun _ => r⟩⟩⟩
  count {w M} hw hM := by
    have hm := isLevel_stdLevel σ
    have hN := IsProblem.image (μ := fun μ : Mark F K => (⟨μ.shift, μ.thick, turnEmb p μ.sub⟩ : Mark F K)) hM.finite hM.thick
    obtain ⟨S, c, o⟩ := exists_on Θ
    obtain ⟨R, d, top, off⟩ := (hM.union hN).exists_chart 𝒜 hm.poly hw c
    have k (ζ A) : turnEmb p (kernel 𝒜 z R ζ A) = kernel 𝒜 z R ζ A := turnEmb_of_indep p (On.indep (on_kernel 𝒜 R) o d.symm)
    have a := rk_sol 𝒜 R hz hm hw hM fun _ m => off _ (.inl m)
    have b := rk_sol 𝒜 R hz hm hw hN fun _ m => off _ (.inr m)
    rw [← (turnEmb p).rk_eq] at a
    refine (by simpa [top, hw.ne'] using ·) (b.symm.trans (Eq.trans (congrArg rk ?_) a))
    lift M to Finset (Mark F K) using hM.finite
    simp only [sol, top, top_inf_eq, iInf_image]
    simp only [Finset.mem_coe, ← Finset.inf_eq_iInf, Hom.map_finsetInf, Hom.map_sup, k]

namespace Reader
variable (q : Reader K)

def load : ℝ := (∑ a, mass (q.thickAt 0 a)) / mass q.scaledThicknessAt

omit [Complete K] in
theorem load_translate (g) : (q.translate g).load = q.load := by
  have b : (q.translate g).scaledThicknessAt = fun u => q.scaledThicknessAt (u * g) := by simp [translate]
  have t (a : Fin q.n) : (q.translate g).thickAt 0 a = fun u => q.thickAt 0 a (u * g) :=
    funext fun u => show Real.exp 0 * q.height * (q.thick a (u * g + 0) - _) = _ by rw [Real.exp_zero, one_mul, add_zero]; rfl
  show (∑ a : Fin q.n, mass ((q.translate g).thickAt 0 a)) / _ = _
  simp only [b, t, mass_comp_mul, ← Finset.sum_div, div_div_div_cancel_right₀ (pow_pos (modulus_pos _) 3).ne', load]

variable (hz : LinearIndependent ℚ_[ℓ] z) (ζ : Fin 3 → F)

include hz in
theorem isShadow_map (k : KeepsCounts φ 𝒜 z) : IsShadow (fun _ => True)
    (within 𝒜 z (q.degreeAt 0) (range fun a => ⟨ζ, q.thickAt 0 a, φ (q.sub a)⟩) q.scaledThicknessAt) ((q.flag 𝒜 z ζ).map (.ofEmb φ)) := by
  refine (q.isShadow 𝒜 hz ζ).map (GaussianFoundations.Flag.Map.isEmb_ofEmb φ) (fun Y => iff_of_true trivial ((k.onto Y).imp fun _ e => ⟨trivial, e⟩)) fun X => ?_
  have e X := k.count (q.degreeAt_pos 0) ((q.isProblem 0 ζ).insert (μ := ⟨0, q.scaledThicknessAt, X⟩) q.isThickness_scaledThicknessAt)
  simp only [image_insert_eq, Pattern.problem, ← range_comp'] at e
  simp only [within_eq, Pattern.problem, ← e, show φ (⊥ : K.Sub Unit) = ⊥ by simp]; rfl

include hz in
theorem dist_map_flag (k : KeepsCounts φ 𝒜 z) (k' : KeepsCounts ψ 𝒜 z) (h : ∀ a, dist (φ (q.sub a)) (ψ (q.sub a)) ≤ δ) :
    dist ((q.flag 𝒜 z ζ).map (.ofEmb φ)) ((q.flag 𝒜 z ζ).map (.ofEmb ψ)) ≤ √(2 * (2 * q.load * δ)) := by
  have s := q.flag_lawSupportedIn_Icc 𝒜 hz ζ
  refine CoordinateFunctions.dist_le_sqrt (q.isShadow_map hz ζ k) (q.isShadow_map hz ζ k') (s.map _) (s.map _) fun X _ => ?_
  let μ (φ : Emb K K) (X) (a : Option (Fin q.n)) : Mark F K := a.elim ⟨0, q.scaledThicknessAt, X⟩ fun a => ⟨ζ, q.thickAt 0 a, φ (q.sub a)⟩
  have t (φ X) : ∀ a, IsThickness (μ φ X a).thick | none => q.isThickness_scaledThicknessAt | some a => q.isThickness_thickAt 0 a
  have e X : |count 𝒜 z (q.degreeAt 0) (range (μ φ X)) - count 𝒜 z (q.degreeAt 0) (range (μ ψ X))| ≤ (∑ a, mass (q.thickAt 0 a)) * δ := by
    refine (abs_count_sub_le 𝒜 hz (q.degreeAt_pos 0) (t φ X) (t ψ X) (by rintro (_ | _) <;> rfl)).trans ?_
    simpa [μ, massDist_self, Finset.sum_mul] using Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (mass_nonneg (q.thickAt 0 a))
  simp only [Option.range_eq, μ, Function.comp_def, Option.elim] at e
  rw [within_eq, within_eq, ← sub_div, abs_div, abs_of_pos q.mass_scaledThicknessAt, sub_sub_sub_comm]
  have := q.mass_scaledThicknessAt
  grw [abs_sub, e, e]; apply le_of_eq; unfold load; ring

theorem exists_swap [AdicAction σ K] {k : SubField K} (r : k.Rich) (o : q.In k.toClass) (g : Equiv.Perm Site) (p : 0 < ε) :
    ∃ Θ, k Θ ∧ ∀ h z, dist (turn Θ (q.coord h z)) (perm g (q.coord h z)) ≤ ε := by
  obtain ⟨n, V, η, pos, stack⟩ := exists_events q.uniform p
  obtain ⟨δ, δ0, a, b⟩ := ((eventually_le_nhds pos).and
    ((Continuous.tendsto (f := fun δ => √(2 * (2 * q.load * δ))) (by fun_prop) 0).eventually_le_const (u := η) (by simpa))).exists_gt
  obtain ⟨Θ, m, -, pk, d⟩ := r.exists_swap_family (X := Sum.elim q.sub fun a => q.label (V a))
    (Sum.rec (fun a => Constants.le_baseConstantPart (o.sub a)) fun _ => Constants.le_baseConstantPart (o.label _)) g countable_empty nofun δ0
  simp only [← turnEmb_apply pk] at d
  refine ⟨Θ, m, fun h z => ?_⟩
  have hz := Pattern.indep_of_coe (z := z) (z' := lower (coefOf z.vec 0) z.vec) (by simp [lower, (Pattern.coefOf_spec z 0).1])
  rw [← turnEmb_apply pk]
  exact stack ((q.translate h).hasIntegral _ hz _) (fun i => (d (.inr i)).le.trans a) <|
    ((q.translate h).dist_map_flag hz _ (keepsCounts_turn hz pk) (keepsCounts_perm g) fun i => (d (.inl i)).le).trans (by rwa [load_translate])

end Reader
end SteinbergRankThree.Coordinates
