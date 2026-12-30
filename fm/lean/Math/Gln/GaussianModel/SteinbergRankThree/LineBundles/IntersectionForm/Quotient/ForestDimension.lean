import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Quotient.RayDimensionBound
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.TwistedModule

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Curves Filter Finset

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {A I κ : Type} [Fintype A] [Fintype I]
  [DecidableEq A] [DecidableEq I] {D : ThickGraphForest σ A κ} {w : A → ℝ} {τ : Twist K} [τ.Sound] {Z : τ.Stage I}

private instance {P : Type} [Leaf P] (J : Jets K P) : Nonsingular K J.Fun := .of_forms J.jetAt fun _ h => Jets.Fun.ext h

variable (D) in
def ThickGraphForest.ideals (L : Label K (A → Hs) (A → Γ) (A → G)) (w : A → ℝ) (𝔉 : Finset (Finset κ)) : L.Sub :=
  𝔉.sup fun F => L.T (.pi fun a => canonical (w a)) (piWeight (fun a => metric (w a)) * D.mono F)

namespace Twist.Stage.Row

variable (R : Z.Row A)

private abbrev ys : Label K (I × Fin 2 → Clˣ) (I × Fin 2 → Period) (I × Fin 2 → Odometer) := .pi Z.torus fun _ _ n => R.apart_all (Sum.inr_injective.ne n)

omit [τ.Sound] in
private theorem kinds : IsProduct (Pt.kinds A _) R.pi (.pi _ R.apart) R.ys := isProduct_kinds _ _ _ (fun _ => rfl) fun _ => rfl

private abbrev Y : τ.Setup R.ys I := ⟨fun a k => ⟨(· (a, k)), Pi.evalMonoidHom _ (a, k), isFn_apply (A := fun _ => Clˣ) _, fun _ _ => rfl⟩, Z.copy, R.toOver.apart,
  fun a => (Set.disjoint_union_right.1 (R.kinds.allSites ▸ R.toOver.avoid a)).2⟩

variable (I) in
private abbrev pol : Polarisation (I × Fin 2 → Clˣ) (I × Fin 2 → Period) := .pi fun _ => Torus.polarisation

private def N (k : ℕ) := R.Y.lat ((pol I).cocycle 1 ^ (k + 1)) ((pol I).weight 1 ^ (k + 1)) (Finsupp.equivFunOnFinite.symm fun _ => k)

private theorem exists_le_sections : ∃ d : ℕ, ∀ k : ℕ, ∀ x ∈ R.N k, x ∈ R.ys.sections ((pol I).cocycle ((k + 1 : ℕ) * 1 + τ.margin + k * d)) := by
  obtain ⟨d, r⟩ := (Sound.regular R.Y).raises
  have e (t) : R.Y.cocycle t = (pol I).cocycle t := by
    rw [Setup.cocycle, ← Fintype.prod_prod_type']; ext; simp [Character.cocycle, prod_pow]
  refine ⟨d, fun k x m => ?_⟩
  have := R.Y.twist_le (M := fun c => (R.ys.sections ((pol I).cocycle 1 ^ (k + 1) * R.Y.cocycle τ.margin *
    ∏ a, (∏ b, (R.Y.y a b).cocycle d) ^ c a)).restrictScalars _) (fun _ m => by simpa using m.1.1) (fun a b c x m => by
      simp only [Finsupp.add_apply, pow_add, prod_mul_distrib (f := fun _ => _ ^ _), Finsupp.single_apply, pow_ite, pow_one, pow_zero, prod_mul_distrib, Fintype.prod_ite_eq]
      rw [← mul_assoc, mul_right_comm]; exact (r a b).mem m) _ m
  simp only [Finsupp.coe_equivFunOnFinite_symm, prod_pow] at this
  rw [e, show ∏ a, ∏ b, (R.Y.y a b).cocycle d = _ from e d] at this
  rwa [R.ys.sections_congr (((pol I).cocycle_add (by positivity) (by positivity)).trans ((((pol I).cocycle_add (by positivity) (by positivity)).trans
    (((pol I).cocycle_nat_mul _ _).mul (.refl _))).mul ((pol I).cocycle_nat_mul _ _)))]

def widen (w : A → ℝ) (k : ℕ) (a : A) : ℝ := w a + (2 * #{i | R.active i = a} * k : ℕ)

omit [DecidableEq I] [τ.Sound] in
theorem wide_widen {r : Sheaf σ A} (h : r.Wide w) (k) : r.Wide (R.widen w k) := h.imp fun _ h => ⟨fun a => (h.1 a).trans_le (by simp [widen, -Nat.cast_mul]), h.2⟩

omit [TatePeriod] [DecidableEq A] in
private theorem isNefApproximable_of_wide {r : Sheaf σ A} : r.Wide w → IsNefApproximable (.pi fun a => canonical (w a)) (piWeight (fun a => metric (w a)) * r) :=
  fun ⟨_, l, n⟩ => ((n.isWide l).isGood (n.keeps_mul w)).isNefApproximable_of_isGood

private theorem isTensor {r : Sheaf σ A} (h : r.Wide w) (k : ℕ) : R.kinds.IsTensor (Label.pi _ R.apart).allSites
    (R.toOver.obj (Sheaf.cocycle _ w) (Sheaf.weight _ w r) (k • ampleWeight I).1)
    ((Label.pi _ R.apart).lat (.pi fun a => canonical (R.widen w k a)) (piWeight (fun a => metric (R.widen w k a)) * r)) (R.N k) := by
  let L := Label.pi _ R.apart
  let X : τ.Setup L Empty := ⟨Empty.elim, Empty.elim, Subsingleton.pairwise, (·.elim)⟩
  have c : L.allSites.Countable := L.countable.union L.chart.sites.countable_toSet
  have f := ((((pol I).isGood (σ := σ) (H := I × Fin 2 → Odometer) one_pos).isNefApproximable_of_isGood.pow (k + 1)).mul (R.Y.isFair_cocycle_weight τ.margin))
  have d := R.kinds.disjoint.symm
  have e : ∀ᶠ i : σ in σ.𝒰, ∀ (M : Type) [CommMonoid M] (x : A → M) (y : I × Fin 2 → M) (u : M),
      (∏ a, x a ^ expo (w a) i) * u * (∏ b, y b ^ expo 1 i) * (((∏ c, x (R.active c) ^ 2) * ∏ b, y b) ^ k) ^ expo 1 i =
        (∏ a, x a ^ expo (R.widen w k a) i) * u * ((∏ b, y b) ^ expo 1 i) ^ (k + 1) := by
    have ⟨_, l, n⟩ := h
    filter_upwards [eventually_all.2 fun a => (scaledExponent_add ((n.nonneg a).trans (l a).le) (Nat.cast_nonneg (2 * #{i | R.active i = a} * k))).and
      (eventually_exponent_nat_mul (2 * #{i | R.active i = a} * k) 1)] with i e M _ x y u
    simp only [mul_one] at e
    rw [← prod_fiberwise' univ R.active (x · ^ 2)]
    simp only [prod_const]
    simp only [widen, e, pow_add, pow_mul, prod_mul_distrib, prod_pow, mul_pow, pow_one,
      pow_right_comm _ (expo 1 i)]; ac_rfl
  rw [Over.obj, ampleWeight_fst, map_nsmul, N, Setup.lat, Setup.lat]
  convert IsProduct.IsTensor.twist (h := R.kinds) (X := R.toOver.setup) (X₁ := X) (X₂ := R.Y) ⟨L.actsOff c subset_rfl, subset_rfl, L.stableOff_lat subset_rfl,
    R.ys.offLat_lat f c d, R.kinds.map_slices (isNefApproximable_of_wide (R.wide_widen h k)) f c subset_rfl d⟩ Sound.regular (.emptySum Empty I) ⟨(·.elim), (·.elim)⟩
    ⟨fun _ => rfl, fun _ _ _ => rfl⟩ (·.elim) d (fun a => (Set.disjoint_union_right.1 (R.kinds.allSites ▸ R.toOver.avoid a)).1)
    (Finsupp.equivFunOnFinite.symm fun _ => k) using 1
  · refine congrArg₂ _ ?_ ?_
    · refine (R.pi.lat_congr (.mul (k := (Pt.kinds A _).cocycle (.pi fun a => canonical (R.widen w k a)) ((pol I).cocycle 1 ^ (k + 1)))
        (fun γ => e.mono fun i e => funext fun z => ?_) (.refl _)) (.mul (τ := (Pt.kinds A _).weight (piWeight (fun a => metric (R.widen w k a)) * r)
        ((pol I).weight 1 ^ (k + 1))) (.of_eq (e.mono fun i e g z => ?_)) (.refl _))).trans ?_
      · have := e _ (fun a => ((Pt.x z a).factor (unitMat (ProductGroup.x γ a))⁻¹)⁻¹ ^ 3) (fun b => Torus.polarisation.factor (ProductGroup.y γ b) (Pt.y z b)) 1
        simp only [← pow_mul _ 3, mul_one] at this
        simp only [Cocycle.mul_apply, Line.cocycle_toFun, Line.factor_nsmul, Factors.cocycle_apply, Cocycle.pow_apply, Map.line_apply_factor,
          Polarisation.line_factor, Polarisation.cocycle_toFun, Polarisation.pi_factor, Fintype.prod_sum_type]
        exact this
      · have o (μ : ProductLine A (I × Fin 2)) : (k • μ).ω g z = μ.ω g z ^ k := by rw [Line.ω, Line.log_nsmul, mul_comm, NNReal.rpow_mul_natCast]; rfl
        simp only [Pi.mul_apply, Line.weight, o, Factors.weight, Pi.pow_apply, Map.ω_line, ω_line, Polarisation.weight, polar_ω]
        exact e _ (fun a => canon (Pt.x z a)) (fun b => Torus.theta (Pt.y z b)) _
      · refine congrArg₂ _ ?_ ?_
        · ext; simp only [Cocycle.mul_apply, Factors.cocycle_apply, Setup.cocycle, Cocycle.prod_apply, mul_assoc]; rfl
        · ext : 3; simp only [Pi.mul_apply, Factors.weight, Setup.weight, Finset.prod_apply, mul_assoc]; rfl
    · simp [ampleWeight]
  · rw [Subsingleton.elim (Finsupp.equivFunOnFinite.symm _ : Empty →₀ ℕ) 0]; simp [Setup.solutions, L]
  · rfl

theorem exists_generic (h : D.Wide w) : ∃ C : ℝ, ∀ k ≥ (1 : ℕ), ∃ r ∈ Set.Icc 0 (C * k ^ (2 * Fintype.card I)), ∀ 𝔉,
    (R.sum h 𝔉).generic (k • ampleWeight I) = r * realModuleDim₂ (D.ideals (.pi _ R.apart) (R.widen w k) 𝔉) := by
  obtain ⟨⟨d, l⟩, C, u⟩ := And.intro R.exists_le_sections (R.ys.exists_realDim_sections_cocycle_le_pow (pol I))
  refine ⟨|C| * (2 + τ.margin + d) ^ (2 * Fintype.card I), fun k o => ⟨rlen ((R.N k).map R.ys.family) (deep 1 ((R.N k).map R.ys.family)),
    ⟨realLength_nonneg .., ?_⟩, fun 𝔉 => ?_⟩⟩ <;> have t := R.isTensor (h ∅) k
  · let f : R.ys.Fun →ₗ[(Bop K)ᵐᵒᵖ] _ := .pi R.ys.jetAt
    replace o : (1 : ℝ) ≤ k := mod_cast o
    rw [t.off.isLat.rlen_deep_eq_mul_rdim zero_le_one, one_mul]
    refine (ENNReal.toReal_mono (R.ys.dim_sections_ne_top _) ((dim_mono (Submodule.span_le.2 ?_)).trans (dim_map_le f _))).trans
      ((u ((k + 1 : ℕ) * 1 + τ.margin + k * d) (by positivity)).trans ?_)
    · exact fun _ ⟨x, m, e⟩ => ⟨x, l k x m, e⟩
    · grw [show Fintype.card (Var (I × Fin 2 → Clˣ)) = 2 * Fintype.card I by simp [mul_comm], mul_assoc, ← mul_pow, le_abs_self C]
      gcongr; push_cast; nlinarith [τ.margin.cast_nonneg (α := ℝ)]
  obtain ⟨M, t, i, s⟩ : ∃ M, R.kinds.IsTensor (Label.pi _ R.apart).allSites ((R.sum h 𝔉).obj (k • ampleWeight I)) M (R.N k) ∧ IsLat M ∧
      .span (Bop K)ᵐᵒᵖ (M : Set _) = D.ideals (.pi _ R.apart) (R.widen w k) 𝔉 := by
    induction 𝔉 using cons_induction with
    | empty => exact ⟨⊥, { t with stable := by simp [StableOff], eq := (Submodule.map_bot _).trans (by simp [tensorOff]) },
        ⟨⊥, Submodule.fg_bot, by simp [opn, deep]⟩, by simp [ThickGraphForest.ideals]⟩
    | cons F _ _ n =>
      obtain ⟨M, t, i, s⟩ := n
      simp only [Row.sum, ThickGraphForest.ideals, sup_cons] at s ⊢
      exact ⟨_, (R.isTensor (h F) k).sup_first t, (Label.isLat_lat _ (isNefApproximable_of_wide (R.wide_widen (h F) k))).sup i, by
        rw [← s, ← Label.span_lat, ← Submodule.span_union, ← Submodule.span_span_of_tower (UnitBallSubring₆ K) (Bop K)ᵐᵒᵖ (_ ∪ _), Submodule.span_union, Submodule.span_eq,
          Submodule.span_eq]⟩
  rw [← s, ← one_mul (realModuleDim₂ _), ← i.rlen_deep_eq_mul_rdim zero_le_one, Pieces.generic, rlen, ← relLength_map_eq R.kinds.slices_injective, map_deep, t.eq, ← t.acts.tensor_deep,
    t.acts.relLength_tensor t.stable ⟨t.off, t.off.deep 1, (deep_mono zero_le_one le_rfl).trans_eq (deep_zero _), 1, le_rfl⟩ (i.relLength_ne_top ⟨1, le_rfl⟩)]
  exact ENNReal.toReal_mul

theorem hasDim_of_le [DecidableEq κ] (h : D.Wide w) {𝔉 n} {C : ℝ} (g : ∀ᶠ k : ℕ in atTop,
    realModuleDim₂ (D.ideals (.pi _ R.apart) (R.widen w k) {∅}) - realModuleDim₂ (D.ideals (.pi _ R.apart) (R.widen w k) 𝔉) ≤ C * k ^ n) :
    ((R.sum h {∅}).modulo (R.sum h 𝔉)).HasDim (n + 2 * Fintype.card I) := by
  obtain ⟨B, e⟩ := R.exists_generic h
  refine (R.saturates h 𝔉).hasDim (R.lattices h _) (R.lattices h _) (C := B * |C|) ?_
  filter_upwards [g, eventually_ge_atTop 1] with k g o
  obtain ⟨r, ⟨p, l⟩, e⟩ := e k o
  grw [e, e, ← mul_sub, g, le_abs_self C, l]; exact le_of_eq (by ring)

end SteinbergRankThree.Bundles.Twist.Stage.Row
