import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.FlatGraphs.Basic
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Powers
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.TameLines

noncomputable section

namespace SteinbergRankThree.Bundles

open GaussianFoundations Maass RankTwoForms Half Lam MeasureTheory Function Set Filter Flat
open scoped NNReal MatrixGroups

variable [Datum] {σ : Scale} {P Δ H : Type} [Leaf P] [Group Δ] [MulAction Δ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Δ H]
  {ψ : Gt → ℝ} {S : Set Gt}

namespace Flat

theorem nef_twist_alone (γ : GL (Fin 3) ℚ_[ℓ]) : Half.Nef ⊥ fun z : Hs × Hs => (canon z.1 * canon z.2) ^ 24 * twist (γ • z.1) z.2 := by
  obtain ⟨j, f, -, e⟩ := Ideals.exists_unit γ
  convert (((f ⊥).1.comp isFn_fst).nef.pow 24).mul (((nef_canons.pow 24).sup (toric_spread.nef.mul (toric_twoPeak.nef.pow 12))).comp
    (φ := fun z : Hs × Hs => (γ • z.1, z.2)) (by is_fn)) using 2 with z
  simp only [twist, mul_max, diagonalProximity, Pi.sup_apply, Pi.mul_apply, Pi.pow_apply, e z.1]
  have := canon_ne_zero (γ • z.1); have := canon_ne_zero z.2
  congr 1 <;> field_simp

open Classical in
theorem nef_logGraphs (h : Sparse logSpread S) (U : Set Gt) (g g') : Half.Nef ⊥ fun z : Hs × Hs => (canon z.1 * canon z.2) ^ (graphCostWidth + 24) *
    ∏ᶠ δ ∈ Lam.shift g g' ⁻¹' S, twist (unitMat δ • z.1) z.2 * if Lam.shift g g' δ ∈ U then logGap (unitMat δ • z.1) z.2 else 1 := by
  set T := Lam.shift g g' ⁻¹' S
  obtain e | ⟨δ₀, m⟩ := T.eq_empty_or_nonempty
  · simp only [e, finprod_mem_empty, mul_one]; exact nef_canons.pow _
  have near (z : Hs × Hs) : ∃ δ ∈ T, ∀ ε ≠ δ, ε ∈ T → ℓ ^ 8 ≤ spread (unitMat ε • z.1) z.2 := by
    by_cases! c : ∃ δ ∈ T, spread (unitMat δ • z.1) z.2 < ℓ ^ 8
    exacts [c.imp fun _ k => ⟨k.1, fun _ => far_of_near h k.1 k.2⟩, ⟨δ₀, m, fun ε _ => c ε⟩]
  choose d mem far using near
  let e (δ : Dˣ) (z : Hs × Hs) := twist (unitMat δ • z.1) z.2 * if Lam.shift g g' δ ∈ U then logGap (unitMat δ • z.1) z.2 else 1
  let w (δ : Dˣ) (z : Hs × Hs) := ∏ᶠ ε ∈ T \ {δ}, gap (unitMat ε • z.1) z.2
  have one {U : Set Dˣ} {f : Dˣ → ℝ≥0} {δ} (m : δ ∈ U) (k : ∀ ε ≠ δ, ε ∈ U → f ε = 1) : ∏ᶠ ε ∈ U, f ε = f δ :=
    (finprod_eq_single (fun ε => ∏ᶠ _ : ε ∈ U, f ε) δ fun ε n => by simp +contextual [k ε n]).trans (by simp [m])
  have off (z ε) (n : ε ≠ d z) (m : ε ∈ T) : e ε z = 1 := by simp only [e, twist_eq_one (far z ε n m), logGap_of_far (far z ε n m), ite_self, mul_one]
  suffices Half.Nef ⊥ fun z : Hs × Hs => (canon z.1 * canon z.2) ^ (graphCostWidth + 24) * e (d z) z by
    simpa only [← fun z => one (mem z) (off z)] using this
  refine nef_of_isLUB (ω := fun (δ : T) z => (canon z.1 * canon z.2) ^ (graphCostWidth + 24) * (w δ z * e δ z))
    ((nef_canons.pow (graphCostWidth + 24)).mul (.ell 8)) (fun z => mul_le_mul_right (mul_le_of_le_of_le_one (twist_le ..) (ite_le_one (logGap_le_one ..) le_rfl)) _)
    (fun δ => ?_) (fun ⟨δ, m⟩ z => mul_le_mul_right ?_ _) fun z B k => ?_
  · have := nef_graphs.choose_spec.choose_spec ⊥ (unitMat '' (T \ {δ.1}))
      (Set.Pairwise.image (((h.shift g g').mono sdiff_subset).imp fun _ _ h z => le_sup_left.trans (le_sup_left.trans (h z))))
    simp only [finprod_mem_image (show Injective unitMat from Units.map_injective matL.injective).injOn] at this
    have n : Half.Nef ⊥ fun z : Hs × Hs => (canon z.1 * canon z.2) ^ 24 * e δ z := by
      simp only [e]; split_ifs; exacts [nef_twist _, by simpa using nef_twist_alone (unitMat δ)]
    convert this.mul n using 2 with z
    rw [pow_add]; exact mul_mul_mul_comm ..
  all_goals have x : w (d z) z = 1 := finprod_mem_eq_one_of_forall_eq_one fun ε m => gap_of_far (far z ε m.2 m.1)
  · obtain rfl | n := eq_or_ne δ (d z); · simp only [x, one_mul, le_rfl]
    dsimp only; rw [off z δ n m, mul_one]
    exact (one (U := T \ {δ}) ⟨mem z, n.symm⟩ fun ε n m => gap_of_far (far z ε n m.1)).trans_le
      (le_mul_of_one_le_of_le (one_le_twist ..) (by split_ifs; exacts [gap_le_logGap .., gap_le_one ..]))
  · simpa only [x, one_mul] using k ⟨_, mem z⟩

theorem isWeight_graphsOf (a b : Map P Δ H Hs Γ G) (m : MeasurableSet S) (c : IsCompact (closure S)) :
    IsWeight fun _ : σ => graphsOf a b S logGap := .of_locally fun R C k => by
  classical
  obtain ⟨s, e⟩ := exists_finset a b c k R
  exact ⟨_, .prod (s := s) fun δ _ => .ite (measurable_shift a b δ m) (.of_bounded (ω := fun z => logGap (unitMat δ • a.leaf z) (b.leaf z))
    fun _ => ⟨1, by simp⟩) (.const 1), fun _ => e _ (by simp +contextual) (by simp +contextual [logGap_of_far])⟩

end Flat

variable [IsLamination P Δ H]

abbrev Map.TameCanon (a : Map P Δ H Hs Γ G) (p : Polarisation P Δ) : Prop := (a.line (Lam.polarisation.line G)).Tame p

theorem exists_nef_graphsOf (a b : Map P Δ H Hs Γ G) (p : Polarisation P Δ) (m : MeasurableSet S) (c : IsCompact (closure S))
    (h : Sparse logSpread S) : ∃ ν : Line P Δ H, ν.Nef ∧ (a.TameCanon p → b.TameCanon p → ν.Tame p) ∧
      ∀ U ⊆ S, ∀ g, Half.Nef ⊥ fun z => ν.ω g z * graphsOf a b U logGap g z := by
  have v := isVertical_graphsOf a b m c twist_pos twist_smul twist_eq_one isTrop_twist
  obtain ⟨_, q, n⟩ := (tame_vert p fun g z => Real.logb ℓ (graphsOf a b S twist g z)).exists_nef
  obtain ⟨W, rfl⟩ := q.1
  have k := nef_line (H := G) Lam.polarisation
  refine ⟨_, (((a.nef k).add (b.nef k)).nsmul (graphCostWidth + 24)).add n,
    fun x y => ((Line.Tame.add x y).nsmul _).add ((tame_of_mem_powers q).add (tame_vert ..)), fun U s g => ?_⟩
  classical
  convert (((nef_canons.pow (graphCostWidth + 24)).mul (nef_logGraphs h U (a.base g) (b.base g))).comp (a.isFn.prodMk b.isFn)).mul (W.nef g) using 2 with z
  have e : (∏ᶠ δ ∈ Lam.shift (a.base g) (b.base g) ⁻¹' S, twist (unitMat δ • a.leaf z) (b.leaf z) *
      if Lam.shift (a.base g) (b.base g) δ ∈ U then logGap (unitMat δ • a.leaf z) (b.leaf z) else 1) =
      graphsOf a b S twist g z * graphsOf a b U logGap g z := by
    obtain ⟨δ, n⟩ := exists_nearest a b h g z
    refine (finprod_congr fun _ => finprod_eq_if).trans ((n.graphProd (F := fun u y z => if u ∈ S then twist y z * if u ∈ U then logGap y z else 1 else 1)
      (by simp +contextual) (by simp +contextual [twist_eq_one, logGap_of_far])).trans ?_)
    rw [n.graphsOf le_rfl twist_eq_one, n.graphsOf s logGap_of_far]
    split_ifs with x y y; exacts [rfl, rfl, (x (s y)).elim, (mul_one _).symm]
  have r (n : ℕ) (ν : Line P Δ H) : (n • ν).ω g z = ν.ω g z ^ n := by induction n <;> simp [succ_nsmul, pow_succ, *]
  have t : (vert Δ fun g z => Real.logb ℓ (graphsOf a b S twist g z)).ω g z = graphsOf a b S twist g z := by
    rw [Line.ω, log_vert v, rpow_logb (graphsOf_pos a b twist_pos ..)]
  simp only [Line.ω_add, r, Map.ω_line, ω_line, t, Pi.mul_apply, Pi.pow_apply, e, show Lam.polarisation.ω = canon ^ 2 from rfl, sq, mul_pow]
  ac_rfl

theorem Flat.isNef_layers (h : IsLogEdge ψ) {a b : Map P Δ H Hs Γ G} {ν : Line P Δ H} {t} (l : ∀ u, ψ u ≤ t)
    (nef : ∀ U ⊆ support ψ, ∀ g, Half.Nef ⊥ fun z => ν.ω g z * graphsOf a b U logGap g z) : IsNef (ν.weight (σ := σ) t * logWeight a b ψ) := by
  let Q (t : ℝ) := IsNef (ν.weight (σ := σ) t * logWeight a b fun u => ψ u ⊓ t)
  have zero : Q 0 := by
    have e : (fun u => ψ u ⊓ 0) = 0 := funext fun u => min_eq_right (h.nonneg u)
    simp only [Q, e, Line.weight_zero, logWeight_zero, mul_one]; exact .one
  have step {p q} (n : 0 ≤ p) (l : p < q) (e : ∀ u, ψ u < q → ψ u ≤ p) (k : Q p) : Q q := by
    have s : {u | q ≤ ψ u} ⊆ support ψ := fun u m => ((n.trans_lt l).trans_le m).ne'
    have n' := n.trans l.le
    refine (k.mul (((ν.isMetric_ω.toIsWeight.mul (isWeight_graphsOf a b (measurableSet_le measurable_const h.measurable) (h.isCompact s))).isNef
      (nef _ s)).power (.expo (q - p)))).congr ((ν.isMetric q).toIsWeight.mul
      (isWeight_logWeight (h.map₂ h.1 (fun r _ => r ⊓ q) (by intros; positivity) (by simpa)) a b)) fun R g => ?_
    filter_upwards [eventually_exponent_eq_add_sub n l.le] with i f z _
    obtain ⟨δ, c⟩ := exists_nearest a b h.sparse g z
    have r {p} (n : 0 ≤ p) := c.logWeight (ψ := fun u => ψ u ⊓ p) (support_comp_subset (g := (· ⊓ p)) (min_eq_left n) ψ) i
    simp only [Pi.mul_apply, Line.weight, r n, r n', c.graphsOf s logGap_of_far, mem_ofPred_eq]
    split_ifs with x
    · rw [min_eq_right x, min_eq_right (l.le.trans x), f]; ring
    · rw [min_eq_left (e _ (not_le.1 x)), min_eq_left (le_of_not_ge x), f]; ring
  have all (V : Finset ℝ) : ∀ q > 0, (∀ u, 0 < ψ u → ψ u < q → ψ u ∈ V) → Q q := by
    clear nef
    induction V using Finset.induction_on_max with
    | empty => exact fun q p e => step le_rfl p (by grind) zero
    | insert p V m i =>
      intro q n e
      by_cases c : 0 < p ∧ p < q
      exacts [step c.1.le c.2 (by grind) (i p c.1 (by grind)), i q n (by grind)]
  have : Q t := ((h.nonneg 1).trans (l 1)).eq_or_lt.elim (· ▸ zero) fun p => all h.finite.toFinset t p (by simp)
  simpa [Q, l] using this

namespace IsLogEdge

variable (h : IsLogEdge ψ)
include h

theorem exists_nef (a b : Map P Δ H Hs Γ G) (p : Polarisation P Δ) :
    ∃ ν : Line P Δ H, ν.Nef ∧ ∀ t, (∀ u, ψ u ≤ t) → IsNef (ν.weight (σ := σ) t * logWeight a b ψ) :=
  (exists_nef_graphsOf a b p (measurableSet_support h.measurable) h.compact h.sparse).imp fun _ k => ⟨k.1, fun _ l => isNef_layers h l k.2.2⟩

theorem exists_power {a b : Map P Δ H Hs Γ G} {p : Polarisation P Δ} (x : a.TameCanon p) (y : b.TameCanon p) : ∃ ν ∈ powers H p,
    ∀ φ t, IsSimple φ → support φ ⊆ support ψ → (∀ u, φ u ≤ t) → IsNef (ν.weight (σ := σ) t * logWeight a b φ) := by
  obtain ⟨μ, -, t, k⟩ := exists_nef_graphsOf a b p (measurableSet_support h.measurable) h.compact h.sparse
  refine (t x y).neg.exists_nef.imp fun ν n => ⟨n.1, fun φ t o s l => ?_⟩
  rw [← neg_add_cancel_right ν μ, Line.add_weight, mul_assoc]
  exact (n.2.isNef t).mul (isNef_layers ⟨o, h.sparse.mono le_rfl s⟩ l fun U m => k U (m.trans s))

end IsLogEdge

end SteinbergRankThree.Bundles
