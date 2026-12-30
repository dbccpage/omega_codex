import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Defs

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half MeasureTheory Function Filter Topology Set
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {ι : Type} {a b : ι} {ψ φ : Gt → ℝ} {S : Set Gt} {t ε : ℝ}

@[fun_prop] theorem continuous_shift {X : Type*} [TopologicalSpace X] {g g' : X → G} (c : Continuous g) (c' : Continuous g') (δ) :
    Continuous fun x => shift (g x) (g' x) δ := by
  have := G.isOpenEmbedding_toGt.continuous; unfold shift; fun_prop

theorem finprod_shift_smul (F : Gt → ℝ≥0 → ℝ≥0) (γ γ' : Γ) (g g' y z) :
    ∏ᶠ δ, F (shift (γ • g) (γ' • g') δ) (gap (unitMat δ • γ • y) (γ' • z)) = ∏ᶠ δ, F (shift g g' δ) (gap (unitMat δ • y) z) := by
  have e (γ : Γ) : G.toGt (Γ.toG γ) = toGt γ := rfl
  have f (γ : Γ) (z : Hs) : γ • z = unitMat γ • z := congrArg (· • z) (Units.ext rfl : (Γ.toSL γ).toGL = unitMat γ)
  rw [← finprod_comp_equiv ((Equiv.mulLeft γ'.1).trans (Equiv.mulRight γ.1⁻¹))]
  simp [shift, Γ.smul_G, f, e, mul_assoc, mul_smul]

theorem graphGap_le_one (a b : ι) (S g z) : graphGap a b S g z ≤ 1 :=
  finprod_mem_induction (· ≤ 1) le_rfl (fun _ _ => mul_le_one') fun _ _ => gap_le_one ..

@[simp] theorem graphGap_smul (a b : ι) (S) (γ : ι → Γ) (g z) : graphGap a b S (γ • g) (γ • z) = graphGap a b S g z :=
  finprod_shift_smul (fun u r => ∏ᶠ _ : u ∈ S, r) ..

theorem graphWeight_le_one (a b : ι) (ψ) (i : σ) (g z) : graphWeight a b ψ i g z ≤ 1 :=
  finprod_induction (· ≤ 1) le_rfl (fun _ _ => mul_le_one') fun _ => pow_le_one' (gap_le_one ..) _

@[simp] theorem graphWeight_smul (a b : ι) (ψ) (i : σ) (γ : ι → Γ) (g z) : graphWeight a b ψ i (γ • g) (γ • z) = graphWeight a b ψ i g z :=
  finprod_shift_smul (fun u r => r ^ expo (ψ u) i) ..

theorem graphWeight_comm (a b : ι) (ψ : Gt → ℝ) : graphWeight (σ := σ) b a (fun u => ψ u⁻¹) = graphWeight a b ψ := by
  funext i g z
  refine finprod_eq_of_bijective _ inv_bijective fun δ => ?_
  rw [gap_comm, ← gap_smul (unitMat δ)⁻¹]; simp [-gap_smul, shift, mul_assoc]

theorem Sparse.shift {B} (h : Sparse B S) (g g') : (shift g g' ⁻¹' S).Pairwise fun δ ε => ∀ z, B ≤ spread (unitMat δ • z) (unitMat ε • z) := h _ _

theorem Sparse.subsingleton (h : Sparse graphSpread S) (g g' y z) : {δ | Lam.shift g g' δ ∈ S ∧ gap (unitMat δ • y) z ≠ 1}.Subsingleton := by
  rintro δ ⟨p, p'⟩ ε ⟨q, q'⟩
  by_contra n
  have l := h.shift g g' (x := δ) (mem_preimage.2 p) (y := ε) (mem_preimage.2 q) n y
  generalize unitMat δ • y = u, unitMat ε • y = v at *
  rw [gap_comm] at q'
  have := exists_spread_le_of_gap.choose_spec u v ((gap_triangle u z v).trans_lt (max_lt ((gap_le_one u z).lt_of_ne p') ((gap_le_one z v).lt_of_ne q')))
  rw [graphSpread] at l
  simpa using (le_sup_right.trans l).trans this

theorem isSimple_inside (p : 0 < ε) (ψ) : IsSimple (inside ε ψ) := isSimple_below p _

theorem inside_le_lower (p : 0 < ε) (ψ u) : inside ε ψ u ≤ ψ.lower ε u := below_le p _ u

theorem inside_le (p : 0 < ε) (ψ u) : inside ε ψ u ≤ ψ u := (inside_le_lower p ψ u).trans (by simp)

theorem lower_le_inside (p : 0 < ε) (ψ : Profile 𝔾) (u) : ψ.lower (2 * ε) u ≤ inside ε ψ u := by
  have : max (ψ u - max ε 0) 0 < inside ε ψ u + ε := lt_below_add p (ψ.lower ε) u
  exact max_le (by grind) ((isSimple_inside p ψ).nonneg u)

theorem support_inside (ε ψ) : support (inside ε ψ) ⊆ support ψ :=
  support_below.trans fun u h z => h (by simp [z])

theorem isEdge_inside (p : 0 < ε) {ψ : Profile 𝔾} (s : Sparse graphSpread (support ψ)) : IsEdge (inside ε ψ) :=
  ⟨isSimple_inside p ψ, s.mono le_rfl (support_inside ε ψ)⟩

theorem exists_region_of_gap (R) : ∃ R' ≥ R, ∀ y, ∀ z ∈ region Hs R, gap y z ≠ 1 → y ∈ region Hs R' := by
  obtain ⟨B, h⟩ := exists_spread_le_of_gap
  obtain ⟨n, l⟩ := pow_unbounded_of_one_lt B one_lt_ell
  refine ⟨n + R, by simp, fun y z m e => ?_⟩
  rw [mem_region_iff_height] at *
  grw [height_le_spread z y, spread_comm, h y z ((gap_le_one ..).lt_of_ne e), m, l, pow_add]

variable [Fintype ι] {ρ τ : σ → (ι → G) → (ι → Hs) → ℝ≥0} {v w : ι → ℝ}

theorem finite_graphs (a b : ι) (c : IsCompact S) {C : Set (ι → G)} (k : IsCompact C) (R) :
    ∃ F : Finset Dˣ, ∀ g ∈ C, ∀ z ∈ region (ι → Hs) R, ∀ δ, shift (g a) (g b) δ ∈ S → gap (unitMat δ • z a) (z b) ≠ 1 → δ ∈ F := by
  obtain ⟨R', l, h⟩ := exists_region_of_gap R
  have := G.isOpenEmbedding_toGt.continuous
  refine ⟨(finite_units ((k.prod c).image (f := fun p => G.toGt (p.1 b) * p.2 * (G.toGt (p.1 a))⁻¹) (by fun_prop)) R').toFinset, fun g p z m δ s n => ?_⟩
  rw [mem_region_pi] at m
  exact (Finite.mem_toFinset _).2 ⟨⟨(g, _), ⟨p, s⟩, by simp [shift, mul_assoc]⟩, z a, region_mono l (m a), h _ _ (m b) n⟩

theorem isWeight_gap (a b : ι) (γ : GL (Fin 3) ℚ_[ℓ]) : IsWeight fun (_ : σ) (_ : ι → G) (z : ι → Hs) => gap (γ • z a) (z b) :=
  .of_bounded fun _ => ⟨1, by simp⟩

theorem measurable_shift (a b : ι) (δ) : Measurable fun g : ι → G => shift (g a) (g b) δ := Continuous.measurable (by fun_prop)

theorem isWeight_graphGap (a b : ι) (m : MeasurableSet S) (c : IsCompact (closure S)) : IsWeight fun _ : σ => graphGap a b S := by
  classical
  refine .of_locally fun R C k => ?_
  obtain ⟨F, h⟩ := finite_graphs a b c k R
  refine ⟨_, .prod (s := F) fun δ _ => .ite (measurable_shift a b δ m) (isWeight_gap a b (unitMat δ)) (.const 1), fun i g p z q => ?_⟩
  simp only [graphGap, mem_preimage, finprod_eq_if]
  exact finprod_eq_prod_of_mulSupport_subset _ fun δ n => h g p z q δ (subset_closure (by simp_all)) (by simp_all)

theorem IsSimple.isWeight_graphWeight (h : IsSimple ψ) (a b : ι) : IsWeight (graphWeight (σ := σ) a b ψ) := by
  refine .of_locally fun R C k => ?_
  obtain ⟨F, k⟩ := finite_graphs a b h.compact k R
  refine ⟨_, .prod (s := F) fun δ _ => (isWeight_gap a b (unitMat δ)).profile (p := fun g => ψ (shift (g a) (g b) δ))
    (.of_finite (fun _ _ => h.finite.subset (by grind)) fun _ => h.measurable.comp (measurable_shift a b δ) (.singleton _)), fun i g p z q => ?_⟩
  exact finprod_eq_prod_of_mulSupport_subset _ fun δ n => k g p z q δ (subset_closure fun e => n (by simp [e])) fun e => n (by simp [e])

theorem isNef_graphGap (a b : ι) (m : MeasurableSet S) (c : IsCompact (closure S)) (s : Sparse graphSpread S) :
    IsNef fun (_ : σ) g z => (canon (z a) * canon (z b)) ^ graphCostWidth * graphGap a b S g z := by
  have k (a : ι) := (isNef_canon (σ := σ) (H := G)).toIsWeight.eval (H := fun _ => G) (P := fun _ => Hs) a
  refine ((((k a).mul (k b)).pow _).mul (isWeight_graphGap a b m c)).isNef (𝕜 := ⊥) fun g => ?_
  have := (nef_graphs.choose_spec.choose_spec ⊥ (unitMat '' (shift (g a) (g b) ⁻¹' S))
    (Set.Pairwise.image ((s.shift _ _).imp fun _ _ h z => le_sup_left.trans (h z)))).comp (φ := fun z : ι → Hs => (z a, z b)) (by is_fn)
  simp only [finprod_mem_image (show Injective unitMat from Units.map_injective matL.injective).injOn] at this
  exact this

namespace Needs

theorem one : Needs (σ := σ) (0 : ι → ℝ) 1 := ⟨by simp, .const fun _ => 1, by simpa [piWeight] using IsNef.one⟩

theorem isWeight (h : Needs v ρ) : IsWeight ρ := by
  convert h.isNef.toIsWeight.div (IsMetric.pi fun a => isMetric_metric (v a)) with i g z
  exact (mul_div_cancel_left₀ _ (Finset.prod_pos fun _ _ => metric_pos ..).ne').symm

theorem mul (h : Needs v ρ) (k : Needs w τ) : Needs (v + w) (ρ * τ) := by
  refine ⟨fun a => add_nonneg (h.1 a) (k.1 a), h.2.mul_right k.2,
    (h.3.mul k.3).congr ((IsMetric.pi fun a => isMetric_metric _).toIsWeight.mul (h.isWeight.mul k.isWeight)) fun R g => ?_⟩
  filter_upwards [eventually_all.2 fun a => metric_add (σ := σ) (h.1 a) (k.1 a)] with i e z _
  simp only [piWeight, Pi.add_apply, Pi.mul_apply, e, Finset.prod_mul_distrib]; ring

theorem mono (h : Needs v ρ) (l : v ≤ w) : Needs w ρ := by
  simpa using h.mul (w := w - v) (τ := 1) ⟨fun a => sub_nonneg.2 (l a), one.2, (IsNef.pi fun a => isNef_metric _).mul .one⟩

theorem prod {α : Type*} {F : Finset α} {w : α → ι → ℝ} {ρ : α → σ → _} (h : ∀ k ∈ F, Needs (w k) (ρ k)) : Needs (∑ k ∈ F, w k) (∏ k ∈ F, ρ k) := by
  induction F using Finset.cons_induction with
  | empty => exact one
  | cons a F _ i => rw [Finset.forall_mem_cons] at h; rw [Finset.sum_cons, Finset.prod_cons]; exact h.1.mul (i h.2)

theorem isWide (h : Needs v ρ) (l : ∀ a, v a < w a) :
    IsWide (Polarisation.pi fun _ : ι => polarisation).ω fun i g z => piWeight (fun a => metric (w a)) i g z * ρ i g z := by
  refine ((IsWide.pi fun a => isWide_metric (sub_pos.2 (l a))).mul_right h.3).congr (Polarisation.ample _)
    (h.mono fun a => (l a).le).3.toIsWeight fun R g => ?_
  filter_upwards [eventually_all.2 fun a => metric_add (σ := σ) (sub_pos.2 (l a)).le (h.1 a)] with i e z _
  simp only [piWeight, ← mul_assoc, ← Finset.prod_mul_distrib, ← e, sub_add_cancel]

theorem keeps_mul (h : Needs v ρ) (w : ι → ℝ) :
    (Cocycle.pi fun a => canonical (w a)).Keeps fun i g z => piWeight (fun a => metric (w a)) i g z * ρ i g z :=
  (Cocycle.Keeps.pi fun _ => keeps_metric _).mul_right h.2

end Needs

theorem keeps_graphWeight (a b : ι) (ψ) : (1 : Cocycle σ (ι → Hs) (ι → Γ)).Keeps (graphWeight a b ψ) := .of_invariant fun _ _ _ _ => graphWeight_smul ..

variable [DecidableEq ι]

theorem piWeight_single (a : ι) (t) (i : σ) (g : ι → G) (z : ι → Hs) :
    piWeight (fun c => metric ((Pi.single a t : ι → ℝ) c)) i g z = canon (z a) ^ expo t i :=
  (Fintype.prod_eq_single a fun c n => by simp [n]).trans (by simp [metric])

theorem Needs.eval (a : ι) {ρ : σ → G → Hs → ℝ≥0} (p : 0 ≤ t) (k : ∀ (γ : Γ) i g z, ρ i (γ • g) (γ • z) = ρ i g z) (n : IsNef (metric t * ρ)) :
    Needs (Pi.single a t) fun i g z => ρ i (g a) (z a) :=
  ⟨(Pi.single_nonneg (α := fun _ => ℝ)).2 p, .of_invariant fun _ _ _ _ => k .., by
    simp only [piWeight_single]; exact n.eval (H := fun _ => G) (P := fun _ => Hs) a⟩

theorem needs_graphGap (a b : ι) (m : MeasurableSet S) (c : IsCompact (closure S)) (s : Sparse graphSpread S) (p : 0 ≤ t) :
    Needs (Pi.single a (graphCostWidth * t) + Pi.single b (graphCostWidth * t)) fun (i : σ) g z => graphGap a b S g z ^ expo t i := by
  have k (a) : ∀ c, 0 ≤ (Pi.single a (graphCostWidth * t) : ι → ℝ) c := (Pi.single_nonneg (α := fun _ => ℝ)).2 (by positivity)
  refine ⟨fun c => add_nonneg (k a c) (k b c), .of_invariant fun _ _ _ _ => by rw [graphGap_smul], ((isNef_graphGap a b m c s).power (.expo t)).congr
    ((IsMetric.pi fun a => isMetric_metric _).toIsWeight.mul ((isWeight_graphGap a b m c).power (.expo t))) fun R g => ?_⟩
  filter_upwards [eventually_all.2 fun c => metric_add (σ := σ) (k a c) (k b c), eventually_exponent_nat_mul graphCostWidth t] with i e f z _
  have h (a) := piWeight_single a (graphCostWidth * t) i g z
  simp only [piWeight, Pi.add_apply, e, Finset.prod_mul_distrib] at h ⊢
  rw [h, h, f]; ring

theorem IsEdge.needs (h : IsEdge ψ) (l : ∀ u, ψ u ≤ t) (a b : ι) :
    Needs (Pi.single a (graphCostWidth * t) + Pi.single b (graphCostWidth * t)) (graphWeight (σ := σ) a b ψ) := by
  let Q (t : ℝ) := Needs (Pi.single a (graphCostWidth * t) + Pi.single b (graphCostWidth * t)) (graphWeight (σ := σ) a b fun u => ψ u ⊓ t)
  have zero : Q 0 := by unfold Q graphWeight; simpa [h.nonneg, Pi.one_def] using Needs.one (σ := σ) (ι := ι)
  have step {p q} (n : 0 ≤ p) (l : p < q) (e : ∀ u, ψ u < q → ψ u ≤ p) (k : Q p) : Q q := by
    have s : {u | q ≤ ψ u} ⊆ support ψ := fun u m => ((n.trans_lt l).trans_le m).ne'
    have k := k.mul (needs_graphGap a b (measurableSet_le measurable_const h.measurable) (h.compact.closure_of_subset (s.trans subset_closure))
      (h.sparse.mono le_rfl s) (sub_pos.2 l).le)
    rw [add_add_add_comm, ← Pi.single_add, ← Pi.single_add, ← mul_add, add_sub_cancel] at k
    have n' := n.trans l.le
    refine ⟨k.1, keeps_graphWeight _ _ _, k.3.congr ((IsMetric.pi fun a => isMetric_metric _).toIsWeight.mul
      ((h.map₂ h.1 (fun r _ => r ⊓ q) (by intros; positivity) (by simpa)).isWeight_graphWeight a b)) fun R g => ?_⟩
    filter_upwards [eventually_exponent_eq_add_sub n l.le] with i f z _
    have c := (h.sparse.subsingleton (g a) (g b) (z a) (z b)).finite
    have r (F : Gt → ℝ≥0 → ℝ≥0) (x : ∀ u, F u 1 = 1) (y : ∀ u r, ψ u = 0 → F u r = 1) :=
      finprod_eq_prod_of_mulSupport_subset (s := c.toFinset) (fun δ => F (shift (g a) (g b) δ) (gap (unitMat δ • z a) (z b))) fun δ n =>
        c.mem_toFinset.2 ⟨fun e => n (y _ _ e), fun e => n (by simp only [e, x])⟩
    simp only [Pi.mul_apply, graphWeight, graphGap, mem_preimage, mem_ofPred_eq, finprod_eq_if]
    rw [r (fun u r => r ^ expo (ψ u ⊓ p) i) (by simp) (by simp +contextual [n]), r (fun u r => r ^ expo (ψ u ⊓ q) i) (by simp) (by simp +contextual [n']),
      r (fun u r => if q ≤ ψ u then r else 1) (by simp) (by grind), ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    congr 2; funext δ; split_ifs with x
    · rw [min_eq_right x, min_eq_right (l.le.trans x), f, pow_add]
    · simp [e _ (not_le.1 x), le_of_not_ge x]
  have all (V : Finset ℝ) : ∀ q > 0, (∀ u, 0 < ψ u → ψ u < q → ψ u ∈ V) → Q q := by
    induction V using Finset.induction_on_max with
    | empty => exact fun q p e => step le_rfl p (by grind) zero
    | insert p V m i =>
      intro q n e
      by_cases c : 0 < p ∧ p < q
      exacts [step c.1.le c.2 (by grind) (i p c.1 (by grind)), i q n (by grind)]
  have : Q t := ((h.nonneg 1).trans (l 1)).eq_or_lt.elim (· ▸ zero) fun p => all h.finite.toFinset t p (by simp)
  simpa [Q, l] using this

end SteinbergRankThree.Lam
