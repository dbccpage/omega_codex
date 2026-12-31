import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TateCurve
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.Labels
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.MeasurableExtension
import Gln.GaussianModel.SteinbergRankThree.Labels.TameFamilies.Basic

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Filter Topology MeasureTheory Set Matrix
open scoped Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

namespace Odometer

local instance (i : σ) : NeZero (σ.N i) := ⟨(σ.N_pos i).ne'⟩

instance : TotallyDisconnectedSpace Odometer := inferInstanceAs (TotallyDisconnectedSpace ℤ_[ℓ])
instance : ContinuousConstSMul Period Odometer := ⟨fun _ => continuous_const_add _⟩

variable {Z Z' : Set Odometer}

theorem generated : (inferInstance : MeasurableSpace Odometer) = .generateFrom {Z | IsClopen Z} :=
  BorelSpace.measurable_eq.trans isTopologicalBasis_isClopen.borel_eq_generateFrom

theorem exists_period {Z : Set ℤ_[ℓ]} (h : IsClopen Z) : ∃ n : ℕ, ∀ g ∈ Z, ∀ x, g + ℓ ^ n * x ∈ Z := by
  obtain ⟨δ, p, l⟩ := h.1.isCompact.exists_thickening_subset_open h.2 le_rfl
  refine (PadicInt.exists_pow_neg_lt ℓ p).imp fun n k g m x => l (Metric.mem_thickening_iff.2 ⟨g, m, ?_⟩)
  rw [dist_self_add_left, norm_mul, PadicInt.norm_p_pow]
  exact (mul_le_of_le_one_right (by positivity) x.2).trans_lt k

variable (K) in
include K in
theorem val_mem (h : IsClopen Z) :
    ∀ᶠ i in σ.𝒰, ∀ (k : ℤ) (u : ZMod (σ.N i)), (((k : ZMod _) + u).val : Odometer) ∈ Z ↔ (k + u.val : Odometer) ∈ Z := by
  obtain ⟨n, h⟩ : ∃ n : ℕ, ∀ g ∈ Z, ∀ x, g + ℓ ^ n * x ∈ Z := exists_period h
  filter_upwards [AdicField.dvd (K := K) ⟨ℓ ^ n, pow_pos (Fact.out : ℓ.Prime).pos n⟩] with i d k u
  have H {a b : ℤ} (e : (a : ZMod (σ.N i)) = b) (m : (a : Odometer) ∈ Z) : (b : Odometer) ∈ Z := by
    obtain ⟨x, e⟩ := (Int.natCast_dvd_natCast.2 d).trans ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 e)
    simpa [eq_add_of_sub_eq' e] using h _ m x
  have e : (((k + u).val : ℤ) : ZMod (σ.N i)) = (k + u.val : ℤ) := by simp
  exact_mod_cast Iff.intro (H e) (H e.symm)

variable (K) in
include K in
theorem sum_indicator (h : IsClopen Z) : ∀ᶠ i in σ.𝒰, ∑ u : ZMod (σ.N i), Z.indicator 1 (u.val : Odometer) = σ.N i * volume.real Z := by
  classical
  filter_upwards [val_mem K h] with i e
  have c (a : Odometer) : Continuous fun g => Z.indicator (1 : Odometer → ℝ) (g + a) := (h.continuous_indicator continuous_const).comp (by fun_prop)
  have k := (denseRange 0).equalizer (continuous_finsetSum .univ fun (u : ZMod (σ.N i)) _ => c u.val)
    (continuous_const (y := ∑ u : ZMod (σ.N i), Z.indicator 1 (u.val : Odometer))) <| funext fun k =>
      Fintype.sum_equiv (.addLeft (k.int : ZMod _)) _ _ fun u => by simp only [smul_def, add_zero, Equiv.coe_addLeft, indicator_apply, e, Pi.one_apply]
  replace k := congr(∫ g, $k g)
  rw [integral_finsetSum _ fun _ _ => (c _).integrable_of_hasCompactSupport (.of_compactSpace _)] at k
  simpa [integral_add_right_eq_self, integral_indicator_one h.2.measurableSet, -ZMod.natCast_val] using k.symm

variable (R : Chart fun i => ZMod (σ.N i))

theorem ordinary_ite {ι : σ → Type} {a : ∀ i, Matrix (ι i) (ι i) Cl} (h : ∀ i u v, a i u v = 0 ∨ a i u v = 1) : Ordinary a :=
  .of_int ⊥ fun i u v => (h i u v).elim (· ▸ zero_mem _) (· ▸ one_mem _)

theorem norm_ite {a} (h : ∀ i u v, a i u v = 0 ∨ a i u v = 1) : ‖ordOp K R a‖ ≤ 1 :=
  norm_ordOp_le_one R (C := 1) (.of_forall fun i u v => by obtain h | h := h i u v <;> simp [h])

open Classical in
def mask (Z : Set Odometer) (i : σ) : Matrix (ZMod (σ.N i)) (ZMod (σ.N i)) Cl := .diagonal fun u => if (u.val : Odometer) ∈ Z then 1 else 0

def cycle (k : Period) (i : σ) : Matrix (ZMod (σ.N i)) (ZMod (σ.N i)) Cl := .of fun u v => if u = k.int + v then 1 else 0

theorem mask_cases (Z) (i : σ) (u v) : mask Z i u v = 0 ∨ mask Z i u v = 1 := by rw [mask, diagonal_apply]; grind
theorem cycle_cases (k) (i : σ) (u v) : cycle k i u v = 0 ∨ cycle k i u v = 1 := by rw [cycle, of_apply]; grind

theorem mask_mul (Z Z') : ordOp K R (mask Z) * ordOp K R (mask Z') = ordOp K R (mask (Z ∩ Z')) := by
  rw [← ordOp_mul R (ordinary_ite (mask_cases _)) (ordinary_ite (mask_cases _))]
  congr 1; ext1 i; simp only [mask, diagonal_mul_diagonal]; congr 1; grind

theorem rank_mask (o : ordMap K R (fun _ => 1) = 1) (h : IsClopen Z) : (ordOp K R (mask Z)).rank = volume.real Z := by
  classical
  have a := ordinary_ite (mask_cases (σ := σ) Z)
  rw [rank_ordOp_of_one o a]
  refine tendsto_nhds_unique (tendsto_ordRank_of_regular (.of_forall fun _ => ⟨0⟩) (.of_forall fun i => ?_) a a)
    (tendsto_const_nhds.congr' ((sum_indicator K h).mono fun i e => ?_))
  · simp only [mask, diagonal_mul_diagonal]; congr 1; grind
  · dsimp only
    rw [eq_div_iff (by simp [NeZero.ne]), ZMod.card, mul_comm, ← e, mask, rank_diagonal]
    simp [indicator_apply, Fintype.card_subtype, -ZMod.natCast_val]

variable (K) in
include σ in
theorem exists_shift {S : Set Site} (c : S.Countable) : ∃ (T : Finset Site) (e : Set Odometer → Bop K) (u : Period →* Bop K), Disjoint S T ∧
    IsCutting T volume e ∧ e univ = 1 ∧ ∀ k, (u k).On T ∧ ‖u k‖ ≤ 1 ∧ ∀ Z, MeasurableSet Z → u k * e Z = e (k • Z) * u k := by
  obtain ⟨R, d, o⟩ := exists_chart_one (K := K) (ι := fun i => ZMod (σ.N i)) (by simpa using Scale.Poly.N) (.of_forall fun _ => ⟨0⟩) c
  have pi : IsPiSystem {Z : Set Odometer | IsClopen Z} := fun _ a _ b _ => a.inter b
  let B := (fun Z => (Z, ordOp K R (mask Z))) '' {Z | IsClopen Z}
  have b : Prod.fst '' B = {Z | IsClopen Z} := by simp [B, image_image]
  obtain ⟨e, h, v⟩ := exists_isCutting (S := R.sites) (μ := volume) (B := B) (b ▸ generated) (b ▸ pi) (b ▸ isClopen_univ) <| by
    rintro _ ⟨Z, m, rfl⟩ _ ⟨Z', m', rfl⟩
    exact ⟨m.2.measurableSet, by simp [mask_mul], on_ordOp .., norm_ite R (mask_cases _), by simp [commute_iff_eq, mask_mul, inter_comm],
      by rw [mask_mul, rank_mask R o (m.inter m')]⟩
  replace v {Z} (m : IsClopen Z) : e Z = ordOp K R (mask Z) := v _ ⟨Z, m, rfl⟩
  have x (k) := ordinary_ite (cycle_cases (σ := σ) k)
  have y (Z) := ordinary_ite (mask_cases (σ := σ) Z)
  rw [← ordOp_eq_one] at o
  refine ⟨R.sites, e, ⟨⟨fun k => ordOp K R (cycle k), ?_⟩, fun k l => ?_⟩, d, h, ?_, fun k => ⟨on_ordOp .., norm_ite R (cycle_cases _), fun Z m => ?_⟩⟩
  · rw [← o]; congr 1; ext; simp [cycle, one_apply]
  · refine .trans (congrArg (ordOp K R) ?_) (ordOp_mul R (x k) (x l)); ext; simp [cycle, mul_apply, add_assoc]
  · rw [← o, v isClopen_univ]; congr 1; ext1; simp [mask]
  have := (inferInstance : Transversal Period Odometer).invariant
  refine sub_eq_zero.1 <| eq_zero_of_generators (f := fun Z => ordOp K R (cycle k) * e Z - e (k • Z) * ordOp K R (cycle k)) (μ := volume + volume)
    generated pi isClopen_univ (fun Z m => ?_) (fun Z Z' m m' d => ?_) (fun Z m => ?_) Z m
  · have n : IsClopen (k • Z) := ⟨m.1.smul k, m.2.smul k⟩
    rw [v m, v n, ← ordOp_mul R (x _) (y _), ← ordOp_mul R (y _) (x _), sub_eq_zero]
    refine ordOp_congr R ((val_mem K n).mono fun i e => ?_)
    ext u v
    simp only [mask, mul_diagonal, diagonal_mul, cycle, of_apply]
    have := e k.int v
    rw [← smul_def, smul_mem_smul_set_iff] at this
    grind
  · rw [smul_set_union, h.union m m' d, h.union (m.const_smul k) (m'.const_smul k) (disjoint_smul_set.2 d)]; noncomm_ring
  · grw [Bop.rank_sub_le, Bop.rank_mul_le_right, Bop.rank_mul_le_left (e _), h.rank_eq m, h.rank_eq (m.const_smul k), measureReal_add_apply]
    simp [Measure.real]

end Odometer

variable (K) in
theorem Torus.exists_label [TatePeriod] {S : Set Site} (c : S.Countable) :
    ∃ L : Lam.Label K Clˣ Period Odometer, L.window = .univ ∧ Disjoint S L.allSites ∧ L.cut .univ = 1 := by
  obtain ⟨T, e, u, d, h, one, k⟩ := Odometer.exists_shift K c
  obtain ⟨R, r, o⟩ := exists_chart_one (K := K) (ι := fun i => Jet Clˣ (σ.N i)) poly_card_jet (.of_forall fun i => nonempty_jet (σ.N_pos i))
    (c.union T.countable_toSet)
  rw [disjoint_union_left] at r
  rw [← ordOp_eq_one] at o
  have a := LeafAction.isFn (P := Clˣ) (Γ := Period)
  let p (γ : Period) (z : Clˣ) := ordOp K R fun i => jetPull (σ.N i) (γ • ·) z
  have p1 (z) : p 1 z = 1 := by simp [p, o]
  have pm (γ δ z) : p δ z * p γ (δ • z) = p (γ * δ) z := by
    simp only [p, mul_smul, ← ordOp_mul R (ordinary_jetPull (a _) _) (ordinary_jetPull (a _) _), jetPull_comp (a δ) (a γ)]
  have x {x : Bop K} (h : x.On T) (γ z) : Commute x (p γ z) := h.commute_ordOp R r.2 _
  refine ⟨.of (Z₀ := univ) ⟨T, T.countable_toSet, R, o, r.2, e, ⟨one, h.inter, h.union, by simpa using @h.rank_eq⟩, h.sites, h.norm_le,
    fun γ z => p γ⁻¹ (γ • z) * u γ, by simp [p1], fun γ z Z m => ?_, fun γ δ z => ?_, fun γ => ?_⟩ isOpen_univ (by simp [isCompact_univ])
    univ_nonempty, rfl, d.union_right r.1, one⟩
  · rw [mul_assoc, (k γ).2.2 Z m, (x (h.sites _) ..).left_comm]
  · rw [(x (k γ).1 ..).mul_mul_mul_comm, _root_.mul_inv_rev, ← pm]; simp [one, mul_smul]
  · convert IsTame.const r.2 (k γ).1 (k γ).2.1 with z
    rw [← mul_assoc]; change p γ z * _ * _ = _; simp [pm, p1]

end SteinbergRankThree.Bundles
