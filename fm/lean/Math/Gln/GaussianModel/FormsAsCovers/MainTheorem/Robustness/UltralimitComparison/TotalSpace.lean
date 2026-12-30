import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.ThetaPolytopes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.GenericPlaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.EnoughThetaFunctions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ShtukaTotalSpace

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open Filter Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Cover.Model NumberField Counted Total
open GaussianFoundations (Lin World)
open scoped Grand.Volume

theorem exists_widths {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} (B : Diagonal.Fibration X) {H : P → ℝ} (convex : IsConvex H) (le : X.first ≤ H) {Q : ℕ → P → ℝ}
    (c : ∀ j, IsConvex (Q j)) (pos : 0 ≤ Q) (mono : Monotone Q) :
    ∃ Z : Widths X, Z.Absorbs B ∧ Q ≤ Z.W ∧ ∀ j, ∃ D, IsPolytope D ∧ Z.W j = H + Q j + fun p => D ((X.val B.stage p).comp B.exp) := by
  have : Countable B.V := have := B.chart.finite; Finsupp.Countable.of_moduleFinite (R := ℚ)
  obtain ⟨φ, onto⟩ := exists_surjective_nat B.V
  let D (j : ℕ) (G : Val B.V) : ℝ := ∑ i ∈ Finset.range j, max (G (φ i)) 0
  have poly (j) : IsPolytope (D j) := by
    induction j with
    | zero => exact .zero
    | succ j h => simp only [D, Finset.sum_range_succ]; exact h.add (by fun_prop)
  have nonneg (j G) : 0 ≤ D j G := by positivity
  refine ⟨⟨fun j => H + Q j + fun p => D j ((X.val B.stage p).comp B.exp), fun j p => le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le p) (pos j p)) (nonneg ..),
    fun i j l p => add_le_add (add_le_add le_rfl (mono l p)) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono l) fun _ _ _ => le_max_right ..),
    fun j => Divisors.add_mem (Divisors.add_mem convex (c j)) (X.isConvex ((poly j).comp B.exp))⟩, ?_,
    fun j p => le_add_of_le_of_nonneg (le_add_of_nonneg_left ((X.first_nonneg.trans le) p)) (nonneg ..), fun j => ⟨_, poly j, rfl⟩⟩
  rintro _ ⟨s, ne, rfl⟩ ε p
  obtain ⟨k, big⟩ := exists_nat_gt ε⁻¹
  choose i e using fun ψ => onto (k • ψ)
  refine (s.eventually_all.2 fun ψ _ => eventually_gt_atTop (i ψ)).mono fun j l x => Finset.sup'_le _ _ fun ψ m =>
    le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (add_nonneg ((X.first_nonneg.trans le) x) (pos j x))) p.le)
  dsimp only; generalize (X.val B.stage x).comp B.exp = G
  refine (inv_mul_le_iff₀ p).1 (le_trans ?_ (Finset.single_le_sum (f := fun i => max (G (φ i)) 0) (fun _ _ => le_max_right ..) (Finset.mem_range.2 (l ψ m))))
  rw [e, map_nsmul, nsmul_eq_mul]
  exact (le_total 0 (G ψ)).elim (fun z => le_max_of_le_left (by gcongr)) fun z => le_max_of_le_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) z)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] (c : Polytopes.Ready L n)
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} (T : Total c.𝓖 𝓗 S) (full : T.IsFull) (C : full.fibres.base.Small)
local notation "𝔠" => fun p => Pair.chain (Prod.fst (Total.place T p))

set_option maxHeartbeats 1600000 in
theorem true_holds (E : Source.Has.Embedding (W := T.source) (𝓖 := c.𝓖) (T.source.has (some true)) c.M (c.Θ.γ 0)) : ∀ᶠ A in T.counted.models,
    ∀ (good : IsGood (W := T.counted) T.P full.fibres C A) (s : Split (W := T.counted) full.fibres C A), ∃ I : Inside (good.fibred A.places s).toFibration c.M.X, I.hom = E.hom ∧
      Generates (c.Θ.Q 𝔠) I.fn ∧ ∀ Z : Widths A.places.model, Z.Absorbs (good.fibred A.places s).toFibration → c.Θ.Q 𝔠 ≤ Z.W → Z.Holds I.fn c.M.X.tower (c.Θ.Q 𝔠) := by
  filter_upwards [eventually_holds (W := T.counted) (P' := T.P) c.Θ E c.exhausts, eventually_inside (W := T.counted) (P' := T.P) (H := full.fibres) (o := ()) c.Θ E rfl
    (fun ψ φ e => (congrFun e (some true)).symm.trans (show (0 + (0 + 0) : Exponent n) = 0 by simp)) C] with A holds inside good s
  obtain ⟨I, eq⟩ := inside A.places good s
  have := holds A.places 𝔠 fun p ψ => by change Over.val (T.place p) (-((ψ + Total.legs n 0, 0), 0)) = _; rw [map_neg]; simp [Over.val, Pair.val]
  rw [← eq] at this
  exact ⟨I, eq, this.1, fun Z base => this.2 Z (I.covers base)⟩

end FormsAsCovers.Summit.Robustness.Bridge
