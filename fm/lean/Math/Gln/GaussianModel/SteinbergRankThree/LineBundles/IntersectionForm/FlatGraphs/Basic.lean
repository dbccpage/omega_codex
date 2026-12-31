import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.FlatGraphs.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.FlatGraphs.VerticalTwist
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Weights

noncomputable section

namespace SteinbergRankThree.Bundles

open GaussianFoundations Maass RankTwoForms Half Lam MeasureTheory Function Set Filter Flat
open scoped NNReal MatrixGroups

variable [Datum] {σ : Scale} {P Δ H : Type} [Leaf P] [Group Δ] [MulAction Δ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Δ H]
  (a b : Map P Δ H Hs Γ G) {ψ φ : Gt → ℝ} {S T : Set Gt} {g : H} {z : P} {δ : Dˣ}

theorem graphProd_smul {F : Gt → Hs → Hs → ℝ≥0} (h : ∀ u (γ : GL (Fin 3) ℚ_[ℓ]) y z, F u (γ • y) (γ • z) = F u y z) (γ : Δ) (g z) :
    graphProd a b F (γ • g) (γ • z) = graphProd a b F g z := by
  have e (γ : Γ) : G.toGt (Γ.toG γ) = toGt γ := rfl
  have f (γ : Γ) (z : Hs) : γ • z = unitMat γ • z := congrArg (· • z) (Units.ext rfl : (Γ.toSL γ).toGL = unitMat γ)
  rw [graphProd, ← finprod_comp_equiv ((Equiv.mulLeft (b.hom γ).1).trans (Equiv.mulRight (a.hom γ).1⁻¹))]
  simp [graphProd, Map.leaf_smul, Map.base_smul, Lam.shift, Γ.smul_G, f, e, mul_assoc, mul_smul, h]

theorem logWeight_le_one (ψ) (i : σ) (g z) : logWeight a b ψ i g z ≤ 1 :=
  finprod_induction (· ≤ 1) le_rfl (fun _ _ => mul_le_one') fun _ => pow_le_one' (logGap_le_one ..) _

@[simp] theorem logWeight_zero : logWeight (σ := σ) a b 0 = 1 := by ext; simp [logWeight, graphProd]

@[simp] theorem logWeight_smul (ψ) (i : σ) (γ : Δ) (g z) : logWeight a b ψ i (γ • g) (γ • z) = logWeight a b ψ i g z := graphProd_smul a b (by simp) ..

@[simp] theorem gapWeight_smul (ψ) (i : σ) (γ : Δ) (g z) : gapWeight a b ψ i (γ • g) (γ • z) = gapWeight a b ψ i g z := graphProd_smul a b (by simp) ..

theorem keeps_logWeight (ψ) : (1 : Cocycle σ P Δ).Keeps (logWeight a b ψ) := .of_invariant fun _ _ _ _ => logWeight_smul ..

theorem logWeight_comm (ψ : Gt → ℝ) : logWeight (σ := σ) b a (fun u => ψ u⁻¹) = logWeight a b ψ := by
  funext i g z
  refine finprod_eq_of_bijective _ inv_bijective fun δ => ?_
  dsimp only; rw [logGap_comm, ← logGap_smul (unitMat δ)⁻¹]; simp [-logGap_smul, Lam.shift, mul_assoc]

theorem graphTube_mono (h : S ⊆ T) : graphTube a b S ⊆ graphTube a b T := fun _ ⟨δ, m, l⟩ => ⟨δ, h m, l⟩

variable {a b} in
theorem logWeight_eq_one (h : (g, z) ∉ graphTube a b (support ψ)) (i : σ) : logWeight a b ψ i g z = 1 :=
  finprod_eq_one_of_forall_eq_one fun δ => by_contra fun n => h ⟨δ, fun e => n (by simp [e]), (logGap_le_one ..).lt_of_ne fun e => n (by simp [e])⟩

namespace Flat

theorem measurable_shift (δ) : Measurable fun g => Lam.shift (a.base g) (b.base g) δ :=
  have h : Measurable fun g : G × G => Lam.shift g.1 g.2 δ := Continuous.measurable (by fun_prop)
  (h.comp (a.measurable.prodMk b.measurable) :)

theorem exists_finset (c : IsCompact (closure S)) {C : Set H} (k : IsCompact C) (R) : ∃ s : Finset Dˣ, ∀ F : Gt → Hs → Hs → ℝ≥0,
    (∀ u ∉ S, ∀ y z, F u y z = 1) → (∀ u y z, ℓ ^ 8 ≤ spread y z → F u y z = 1) → ∀ g ∈ C, ∀ z ∈ region P R,
      graphProd a b F g z = ∏ δ ∈ s, F (Lam.shift (a.base g) (b.base g) δ) (unitMat δ • a.leaf z) (b.leaf z) := by
  obtain ⟨R', r⟩ := (a.isFn.prodMk b.isFn).exists_mapsTo R
  have := G.isOpenEmbedding_toGt.continuous; have := a.continuous; have := b.continuous
  refine ⟨(finite_units ((k.prod c).image (f := fun p => G.toGt (b.base p.1) * p.2 * (G.toGt (a.base p.1))⁻¹) (by fun_prop)) (8 + R')).toFinset,
    fun F x y g p z m => finprod_eq_prod_of_mulSupport_subset _ fun δ n => ?_⟩
  obtain ⟨u, v⟩ := mem_region_prod.1 (r m)
  refine (Finite.mem_toFinset _).2 ⟨⟨(g, _), ⟨p, subset_closure (by_contra fun e => n (x _ e ..))⟩, by simp [Lam.shift, mul_assoc]⟩,
    a.leaf z, region_mono le_add_self u, ?_⟩
  rw [mem_region_iff_height] at v ⊢
  grw [height_le_spread (b.leaf z), spread_comm, le_of_not_ge fun l => n (y _ _ _ l), v, pow_add]

theorem isWeight_graphProd (h : IsSimple ψ) {F : Hs → Hs → ℝ≥0} (l : ∀ y z, F y z ≤ 1) (f : ∀ {y z}, ℓ ^ 8 ≤ spread y z → F y z = 1) :
    IsWeight fun i : σ => graphProd a b fun u y z => F y z ^ expo (ψ u) i := .of_locally fun R C k => by
  obtain ⟨s, e⟩ := exists_finset a b h.compact k R
  refine ⟨_, .prod (s := s) fun δ _ => .profile (τ := fun _ z => F (unitMat δ • a.leaf z) (b.leaf z)) (.of_bounded fun _ => ⟨1, by simp [l]⟩)
    (p := fun g => ψ (Lam.shift (a.base g) (b.base g) δ))
    (.of_finite (fun _ _ => h.finite.subset (by grind)) fun _ => h.measurable.comp (measurable_shift a b δ) (.singleton _)), fun i => ?_⟩
  exact e _ (by simp +contextual) (by simp +contextual [f])

theorem graphsOf_pos {F : Hs → Hs → ℝ≥0} (p : ∀ y z, 0 < F y z) (S g z) : 0 < graphsOf a b S F g z :=
  finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun _ => by classical exact ite_pos (p ..) one_pos

theorem isVertical_graphsOf (m : MeasurableSet S) (c : IsCompact (closure S)) {F : Hs → Hs → ℝ≥0} (p : ∀ y z, 0 < F y z)
    (i : ∀ (γ : GL (Fin 3) ℚ_[ℓ]) y z, F (γ • y) (γ • z) = F y z) (f : ∀ {y z}, ℓ ^ 8 ≤ spread y z → F y z = 1)
    (t : IsTrop fun z : Hs × Hs => Real.logb ℓ (F z.1 z.2)) : IsVertical Δ fun g z => Real.logb ℓ (graphsOf a b S F g z) := by
  classical
  have h {C} (k : IsCompact C) (R) : ∃ s : Finset Dˣ, ∀ g ∈ C, ∀ z ∈ region P R, graphsOf a b S F g z =
      ∏ δ ∈ s with Lam.shift (a.base g) (b.base g) δ ∈ S, F (unitMat δ • a.leaf z) (b.leaf z) := (exists_finset a b c k R).imp fun s e => by
    simp only [Finset.prod_filter]; exact e _ (by simp +contextual) (by simp +contextual [f])
  refine ⟨fun γ g z => by rw [graphsOf, graphProd_smul a b (by simp [i])], fun R => .of_locally (β := Set Dˣ) fun C k => ?_, fun g => .of_locally fun R => ?_⟩
  · obtain ⟨s, e⟩ := h k R
    refine ⟨_, .of_sets (Z := fun δ => {g | δ ∈ s ∧ Lam.shift (a.base g) (b.base g) δ ∈ S}) (fun δ => .inter (.const _) (measurable_shift a b δ m))
      fun _ _ => s.finite_toSet.subset fun _ ⟨_, x, _⟩ => x.1, fun g x g' y r => funext fun z => ?_⟩
    rw [e g x z z.2, e g' y z z.2]; congr 3; exact Finset.coe_injective (by simpa using r)
  · obtain ⟨s, e⟩ := h (isCompact_singleton (x := g)) R
    refine ⟨_, .sum (s := {δ ∈ s | Lam.shift (a.base g) (b.base g) δ ∈ S}) fun δ _ =>
      t.comp (f := fun z => (unitMat δ • a.leaf z, b.leaf z)) (by have := a.isFn; have := b.isFn; is_fn), fun z r => ?_⟩
    dsimp only; rw [e g rfl z r, NNReal.coe_prod, Real.logb_prod _ _ fun _ _ => by simpa using (p _ _).ne']

theorem far_of_near (h : Sparse logSpread S) {g g' y z ε} (m : Lam.shift g g' δ ∈ S) (l : spread (unitMat δ • y) z < ℓ ^ 8) (n : ε ≠ δ)
    (k : Lam.shift g g' ε ∈ S) : ℓ ^ 8 ≤ spread (unitMat ε • y) z := not_lt.1 fun x => by
  have := le_sup_right.trans ((h.shift g g' (x := ε) k (y := δ) m n y).trans (spread_triangle _ z _))
  rw [spread_comm z] at this
  exact this.not_gt ((mul_lt_mul'' x l zero_le zero_le).trans_eq (pow_add ..).symm)

def Nearest (S : Set Gt) (g : H) (z : P) (δ : Dˣ) : Prop :=
  ∀ ε ≠ δ, Lam.shift (a.base g) (b.base g) ε ∈ S → ℓ ^ 8 ≤ spread (unitMat ε • a.leaf z) (b.leaf z)

theorem exists_nearest (h : Sparse logSpread S) (g z) : ∃ δ, Nearest a b S g z δ := by
  by_cases! c : ∃ δ, Lam.shift (a.base g) (b.base g) δ ∈ S ∧ spread (unitMat δ • a.leaf z) (b.leaf z) < ℓ ^ 8
  exacts [c.imp fun _ k _ => far_of_near h k.1 k.2, ⟨1, fun ε _ => c ε⟩]

variable {a b}

theorem nearest_of_logGap (h : Sparse logSpread S) (m : Lam.shift (a.base g) (b.base g) δ ∈ S) (l : logGap (unitMat δ • a.leaf z) (b.leaf z) < 1) :
    Nearest a b S g z δ := fun _ => far_of_near h m (not_le.1 fun k => l.ne (logGap_of_far k))

namespace Nearest

variable (h : Nearest a b S g z δ)
include h

theorem graphProd {F : Gt → Hs → Hs → ℝ≥0} (s : ∀ u ∉ S, ∀ y z, F u y z = 1) (f : ∀ u y z, ℓ ^ 8 ≤ spread y z → F u y z = 1) :
    graphProd a b F g z = F (Lam.shift (a.base g) (b.base g) δ) (unitMat δ • a.leaf z) (b.leaf z) :=
  finprod_eq_single _ δ fun ε n => (em _).elim (fun m => f _ _ _ (h ε n m)) (s _ · _ _)

theorem logWeight (s : support ψ ⊆ S) (i : σ) :
    logWeight a b ψ i g z = logGap (unitMat δ • a.leaf z) (b.leaf z) ^ expo (ψ (Lam.shift (a.base g) (b.base g) δ)) i :=
  h.graphProd (fun u n => by simp [support_subset_iff'.1 s u n]) (by simp +contextual [logGap_of_far])

theorem gapWeight (s : support ψ ⊆ S) (i : σ) :
    gapWeight a b ψ i g z = gap (unitMat δ • a.leaf z) (b.leaf z) ^ expo (ψ (Lam.shift (a.base g) (b.base g) δ)) i :=
  h.graphProd (fun u n => by simp [support_subset_iff'.1 s u n]) (by simp +contextual [gap_of_far])

open Classical in
theorem graphsOf (s : T ⊆ S) {F : Hs → Hs → ℝ≥0} (f : ∀ {y z}, ℓ ^ 8 ≤ spread y z → F y z = 1) :
    graphsOf a b T F g z = if Lam.shift (a.base g) (b.base g) δ ∈ T then F (unitMat δ • a.leaf z) (b.leaf z) else 1 :=
  h.graphProd (fun u n _ _ => ite_eq_right (mt (@s u) n)) (by simp +contextual [f])

end Nearest

theorem cut_of_far {y z} (l : ℓ ^ 8 ≤ spread y z) : (1 ⊔ ℓ ⊓ ℓ ^ 5 / spread y z : ℝ≥0) = 1 :=
  max_eq_left (inf_le_right.trans (div_le_one_of_le₀ ((pow_le_pow_right₀ one_lt_ell.le (by simp)).trans l) zero_le))

end Flat

variable {a b}

theorem isWeight_logWeight (h : IsSimple ψ) (a b : Map P Δ H Hs Γ G) : IsWeight (logWeight (σ := σ) a b ψ) :=
  isWeight_graphProd a b h logGap_le_one logGap_of_far

theorem isWeight_gapWeight (h : IsSimple ψ) (a b : Map P Δ H Hs Γ G) : IsWeight (gapWeight (σ := σ) a b ψ) :=
  isWeight_graphProd a b h gap_le_one gap_of_far

theorem isLogEdge_inside {ε} (p : 0 < ε) {ψ : Profile 𝔾} (s : Sparse logSpread (support ψ)) : IsLogEdge (inside ε ψ) :=
  ⟨isSimple_inside p ψ, s.mono le_rfl (support_inside ε ψ)⟩

namespace IsLogEdge

variable (h : IsLogEdge ψ)
include h

theorem isEdge : IsEdge ψ := ⟨h.1, h.sparse.mono le_sup_left le_rfl⟩

protected theorem indicator (m : MeasurableSet S) : IsLogEdge (S.indicator ψ) := ⟨h.1.indicator m, h.sparse.mono le_rfl (by simp)⟩

theorem logWeight_eq (n : ψ (Lam.shift (a.base g) (b.base g) δ) ≠ 0) (l : logGap (unitMat δ • a.leaf z) (b.leaf z) < 1) (i : σ) :
    logWeight a b ψ i g z = logGap (unitMat δ • a.leaf z) (b.leaf z) ^ expo (ψ (Lam.shift (a.base g) (b.base g) δ)) i :=
  (nearest_of_logGap h.sparse n l).logWeight le_rfl i

variable (a b : Map P Δ H Hs Γ G)

theorem gapWeight_le (i : σ) (g z) : gapWeight a b ψ i g z ≤ logWeight a b ψ i g z := by
  obtain ⟨δ, n⟩ := exists_nearest a b h.sparse g z
  grw [n.gapWeight le_rfl, n.logWeight le_rfl, gap_le_logGap]

theorem le_gapWeight : ∃ C, ∀ᶠ i : σ in σ.𝒰, ∀ g z, logWeight a b ψ i g z ≤ size C i * gapWeight a b ψ i g z := by
  have k (t) : ∀ᶠ C in atTop, ∀ᶠ i : σ in σ.𝒰, ((ℓ : ℝ≥0) ^ 37) ^ expo t i ≤ size C i :=
    eventually_atTop.2 (((IsCount.expo t).pow_le_size _).imp fun _ e _ l => e.mono fun _ x => x.trans (size_mono l))
  refine (h.finite.eventually_all.2 fun t _ => k t).exists.imp fun C e => (h.finite.eventually_all.2 e).mono fun i e g z => ?_
  obtain ⟨δ, n⟩ := exists_nearest a b h.sparse g z
  grw [n.gapWeight le_rfl, n.logWeight le_rfl, logGap_le_gap, mul_pow, e _ (mem_range_self _)]

theorem parts (S : Set Gt) (i : σ) (g z) : logWeight a b (S.indicator ψ) i g z = logWeight a b ψ i g z ∧ logWeight a b (Sᶜ.indicator ψ) i g z = 1 ∨
    logWeight a b (S.indicator ψ) i g z = 1 ∧ logWeight a b (Sᶜ.indicator ψ) i g z = logWeight a b ψ i g z := by
  obtain ⟨δ, n⟩ := exists_nearest a b h.sparse g z
  rw [n.logWeight le_rfl, n.logWeight (by simp), n.logWeight (by simp)]
  by_cases m : Lam.shift (a.base g) (b.base g) δ ∈ S <;> simp [m]

theorem mul_parts (S : Set Gt) : logWeight (σ := σ) a b (S.indicator ψ) * logWeight a b (Sᶜ.indicator ψ) = logWeight a b ψ := by
  funext i g z; obtain e | e := h.parts a b S i g z <;> simp [e]

theorem inf_parts (S : Set Gt) : logWeight (σ := σ) a b (S.indicator ψ) ⊓ logWeight a b (Sᶜ.indicator ψ) = logWeight a b ψ := by
  funext i g z; obtain e | e := h.parts a b S i g z <;> simp [e, logWeight_le_one]

theorem sup_parts (S : Set Gt) : logWeight (σ := σ) a b (S.indicator ψ) ⊔ logWeight a b (Sᶜ.indicator ψ) = 1 := by
  funext i g z; obtain e | e := h.parts a b S i g z <;> simp [e, logWeight_le_one]

theorem isCompact (s : S ⊆ support ψ) : IsCompact (closure S) := h.compact.closure_of_subset (s.trans subset_closure)

theorem isVertical_graphCut (m : MeasurableSet S) (s : S ⊆ support ψ) : IsVertical Δ (graphCut a b S) := by
  refine isVertical_graphsOf a b m (h.isCompact s) (by simp) (by simp) cut_of_far ?_
  convert IsTrop.zero.sup (IsTrop.one.inf ((IsTrop.natCast 5).sub toric_spread.isTrop)) using 2 with z
  have p := spread_pos z.1 z.2
  have q := div_pos (pow_pos ell_pos 5) p
  rw [logb_sup one_pos (lt_min ell_pos q), logb_inf ell_pos q]
  simp [Real.logb_div, p.ne', (Fact.out : ℓ.Prime).ne_zero, Real.logb_pow, Real.logb_self_eq_one one_lt_ell_real]

theorem graphCut_mem (s : S ⊆ support ψ) (g z) : graphCut a b S g z ∈ Icc 0 1 := by
  obtain ⟨δ, n⟩ := exists_nearest a b h.sparse g z
  rw [graphCut, n.graphsOf s cut_of_far]; split_ifs
  · exact ⟨Real.logb_nonneg one_lt_ell_real (NNReal.one_le_coe.2 le_sup_left),
      ((logb_le_iff (by simp) ell_pos).2 (sup_le one_lt_ell.le inf_le_left)).trans (Real.logb_self_eq_one one_lt_ell_real).le⟩
  · simp

theorem graphCut_eq_one (s : S ⊆ support ψ) (m : (g, z) ∈ graphTube a b S) : graphCut a b S g z = 1 := by
  obtain ⟨δ, m, l⟩ := m
  rw [graphCut, (nearest_of_logGap h.sparse (s m) l).graphsOf s cut_of_far, ite_eq_left m, spread_of_logGap l, div_one,
    min_eq_left (le_self_pow₀ one_lt_ell.le (by simp)), max_eq_right one_lt_ell.le]
  exact Real.logb_self_eq_one one_lt_ell_real

theorem graphCut_eq_zero (s : S ⊆ support ψ) (m : (g, z) ∈ graphTube a b (support ψ \ S)) : graphCut a b S g z = 0 := by
  obtain ⟨δ, m, l⟩ := m
  rw [graphCut, (nearest_of_logGap h.sparse m.1 l).graphsOf s cut_of_far, ite_eq_right m.2]; simp

end IsLogEdge

end SteinbergRankThree.Bundles
