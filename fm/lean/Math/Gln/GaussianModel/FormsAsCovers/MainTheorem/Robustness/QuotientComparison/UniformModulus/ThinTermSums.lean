import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Moduli.UniformOverSums
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.InfinitelyManyTerms

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone Pairs
open Ground.Cell (limit)
open Robustness.Compare (Wish Facts)
open Robustness.Covers (Cvx)
open Robustness.Compare (hit)
variable {B : Ground} {P J : Type} [Limit.Divisors P] {d N W : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter}
  {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]

set_option maxHeartbeats 1000000 in
theorem exists_uniform {ν : Type} (b : ν → Bundle N W H A h f) {𝓩} {G : Deg H} (thin : AreThin h f G 𝓩 fun i => (b i).R.twist (b i).S.cv) (consts : ∀ x, f x ∈ B.consts) (cG : Cvx G)
    (nef : ∀ Z ∈ 𝓩, Cvx Z) (k : ℕ) (r : ℝ) : ∃ (V : ℝ) (ω : ℝ → ℝ), Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ ∀ θ₀ > 0, ∀ T : Finset ν, ∀ᶠ m : ℕ in atTop,
    ∀ {I κ : Type} [Fintype κ] [DecidableEq κ] {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} (s : Summands N W H A h f κ c) (Γ : Robustness.Values.Bed H (s.O.𝕋 m)) {ι Z a}, Z ∈ 𝓩 → Fintype.card κ ≤ k →
    (∀ l, s.term l ∈ b '' T ∧ (s.cell l).Within r) → Γ.R.IsRowMatrixModel (total (s.leaf m)) ι → Weak.ample H a → Under G Z a →
      Γ.R.dim a ≤ V ∧ ∀ θ ∈ Set.Ici θ₀, Γ.R.Kernels a (θ • (G + m • Z)) (ω θ) := by
  classical
  obtain ⟨V, V0, size⟩ := thin.exists_dim
  choose ρ ker ρ0 small using fun j : ℕ => ((thin.eventually_kernels consts cG nef r (ω := V / (j + 2)) (by positivity)).and (Ioc_mem_nhdsGT (Nat.one_div_pos_of_nat (n := j)))).exists
  choose! last stop least using fun θ (z : 0 < θ) => have e : ∃ j, ρ j < θ := (exists_nat_one_div_lt z).imp fun j => (small j).trans_lt
    (⟨_, Nat.find_spec e, fun _ => Nat.find_min e⟩ : ∃ j, ρ j < θ ∧ ∀ i < j, ¬ρ i < θ)
  have top : Tendsto last (𝓝[>] 0) atTop := tendsto_atTop.2 fun j => (((Set.finite_Iio j).eventually_all.2 fun i _ => Ioc_mem_nhdsGT (ρ0 i)).mono fun θ k =>
    not_lt.1 fun l => (k _ l).2.not_gt (stop θ (k _ l).1))
  refine ⟨2 * k * V, fun θ => 2 * k * (V / (last θ + 1)), by simpa [div_eq_mul_inv] using ((tendsto_one_div_add_atTop_nhds_zero_nat.comp top).const_mul V).const_mul (2 * k : ℝ), fun θ₀ z T => ?_⟩
  filter_upwards [(Set.finite_Iio (last θ₀)).eventually_all.2 fun j _ => T.eventually_all.2 fun i _ => ker j i] with m ker I κ _ _ 𝒰 c s Γ ι Z a inside few each of gb low
  have cp : Cvx (G + m • Z) := cG.add (Products.Rough.convex_nsmul (nef Z inside) m)
  replace few : (Fintype.card (κ ⊕ κ) : ℝ) ≤ 2 * k := by rw [Fintype.card_sum]; norm_cast; omega
  have all {p : Bundle N W H A h f → Prop} l (k : ∀ i ∈ T, p (b i)) : p (s.term l) := Set.forall_mem_image.2 k _ (each l).1
  have dim := ((kernels_total (v := 0) Γ of gb V0.le).1 fun l => all (p := fun b => (((b.R.twist b.S.cv).rows h (s.cell l) m).map ((s.outlet l).φ m)).dim _ ≤ V) l fun i _ =>
    size i Z inside _ gb low _ _ m).trans (mul_le_mul_of_nonneg_right few V0.le)
  refine ⟨dim, fun θ (above : θ₀ ≤ θ) q sec unit => ?_⟩
  have θ0 := z.trans_le above
  obtain e | ⟨j, e⟩ := (last θ).eq_zero_or_pos.imp_right Nat.exists_eq_add_one.2
  · exact le_add_of_nonneg_of_le (Mx.rk_nonneg _) (by simpa only [e, Nat.cast_zero, zero_add, div_one] using dim)
  have le := not_lt.1 (least θ θ0 j (by omega))
  have early : j < last θ₀ := not_le.1 fun l => least θ θ0 _ (by omega) ((stop θ₀ z).trans_le above)
  refine (kernels_less Γ ((kernels_total Γ of gb (ω := V / (j + 2)) (by positivity)).2 (cp.smul (ρ0 j).le) fun l =>
    all (p := fun b => (((b.R.twist b.S.cv).rows h (s.cell l) m).map ((s.outlet l).φ m)).Kernels _ _ _) l fun i mem =>
      ker j early i mem _ _ (each l).2 Z inside a gb low) gb (cp.smul θ0.le) (cp.smul (sub_nonneg.2 le)).congr q sec unit).trans ?_
  grw [few, e, Nat.cast_succ, add_assoc (j : ℝ), one_add_one_eq_two]

end FormsAsCovers.Summit.Prime.Inner.Folding
