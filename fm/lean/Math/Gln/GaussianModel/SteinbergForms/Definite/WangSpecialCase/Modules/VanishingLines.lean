import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Modules.PullbackOfLines
import Gln.GaussianModel.SteinbergForms.Minors.Nets.RootsAndLeaves
import Gln.GaussianModel.SteinbergForms.Minors.Nets.EdgeIdeal

noncomputable section
namespace SteinbergForms.Minors.Modules.TranslatedGraphModules
open Maass SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Picard SteinbergForms.Lam Filter Finset Definite.Wang
open Definite.Wang.Slide (moves pts)
open scoped NNReal
variable [Datum] {σ : Scale} {ι : Type}

variable (ι) in
structure Edge extends Minors.Edge ι where
  τ : ι → Slide

namespace Edge
variable (e : Edge ι) {g : ι → LeafGroup} {z : ι → Hs₂}

def graphTranslate (u : LeafGroup) : Gd := (e.τ e.b).h * LeafGroup.toTranslationGroup u * (e.τ e.a).h⁻¹

def V : Set Gd := e.graphTranslate '' e.U

protected def gap (g : ι → LeafGroup) (z : ι → Hs₂) : ℝ≥0 := e.toEdge.gap (moves e.τ g) (pts e.τ z)

theorem gap_le_one (g z) : e.gap g z ≤ 1 := e.toEdge.gap_le_one ..

theorem slid_shift_moves_eq (g : ι → LeafGroup) (γ : Γ) :
    e.graphTranslate (shift (moves e.τ g e.a) (moves e.τ g e.b) γ) = SteinbergForms.Lam.shift (g e.a) (g e.b) ((e.τ e.b).d * γ * (e.τ e.a).d⁻¹) := by
  simp [graphTranslate, shift, SteinbergForms.Lam.shift, moves, Slide.toGd_move_eq_inv_mul, mul_assoc]

theorem both_pts (z : ι → Hs₂) (γ : Γ) :
    both gap (γ • pts e.τ z e.a) (pts e.τ z e.b) = both gap (unitMat ((e.τ e.b).d * γ * (e.τ e.a).d⁻¹) • z e.a) (z e.b) :=
  Finset.sup_congr rfl fun j _ => (gap_smul (unitMat (e.τ e.b).d j) ..).symm.trans (by simp [pts, Slide.pt, SteinbergForms.Lam.smul_eq_unitMat, mul_smul, -SteinbergForms.Lam.gap_smul])

theorem exists_gap_eq (h : e.gap g z ≠ 1) : ∃ δ, SteinbergForms.Lam.shift (g e.a) (g e.b) δ ∈ e.V ∧ e.gap g z = both gap (unitMat δ • z e.a) (z e.b) :=
  have ⟨γ, p, h⟩ := e.toEdge.exists_gap_eq h
  ⟨_, ⟨_, p, e.slid_shift_moves_eq g γ⟩, h.trans (e.both_pts z γ)⟩

theorem gap_le {δ} (p : SteinbergForms.Lam.shift (g e.a) (g e.b) δ ∈ e.V) : e.gap g z ≤ both gap (unitMat δ • z e.a) (z e.b) := by
  obtain ⟨v, mem, eq⟩ := p
  obtain ⟨γ, x, y⟩ := exists_gamma (δ := (e.τ e.b).d⁻¹ * δ * (e.τ e.a).d) (g := moves e.τ g e.b * v * (moves e.τ g e.a)⁻¹) (by
    simp [eq_inv_mul_of_mul_eq (mul_inv_eq_iff_eq_mul.1 eq), SteinbergForms.Lam.shift, moves, Slide.toGd_move_eq_inv_mul, mul_assoc])
  refine (e.toEdge.gap_le (γ := γ) (by simpa [Minors.Edge.parts, shift, y, mul_assoc])).trans_eq ?_
  rw [both_pts, x]; simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]

variable [Fintype ι]

def graph : PiLine ι := Slide.line e.τ ⟨_, graph_mem e.toEdge⟩

theorem graph_ω (g z) : e.graph.ω g z = e.twist.ω g z * e.gap g z := by
  classical
  simp only [graph, Slide.line_ω, Slide.rel, degree_graph, ← e.twist_eq, Minors.Edge.graph_ω, mul_div_cancel_left₀ _ (e.twist_pos ..).ne', Edge.gap]

end Edge

variable [Fintype ι]

section

def basic : ι × Fin 2 ⊕ Edge ι → PiLine ι := Sum.elim (fun c => PiLine.canon c.1 c.2) (·.graph)

variable (ι) in
def admissible : AddSubmonoid (PiLine ι) where
  carrier := {μ | ∃ ν ∈ AddSubmonoid.closure (.range basic), ν.Below μ}
  zero_mem' := ⟨0, zero_mem _, .rfl⟩
  add_mem' := fun ⟨_, a, h⟩ ⟨_, b, k⟩ => ⟨_, add_mem a b, h.add k⟩

variable {μ ν : PiLine ι}

theorem admissible_of_below (h : ν.Below μ) : ν ∈ admissible ι → μ ∈ admissible ι := Exists.imp fun _ => And.imp_right (·.trans h)
theorem admissible_of_like (h : Line.Like μ ν) : ν ∈ admissible ι → μ ∈ admissible ι := admissible_of_below h.2
theorem sup_mem_admissible (e) : μ ∈ admissible ι → μ.sup ν e ∈ admissible ι := admissible_of_below (.of_le rfl fun _ _ => le_sup_left)
theorem basic_mem (c) : basic c ∈ admissible ι := ⟨_, AddSubmonoid.subset_closure ⟨c, rfl⟩, .rfl⟩
@[simp] theorem canon_mem (a j) : PiLine.canon a j ∈ admissible ι := basic_mem (.inl (a, j))
@[simp] theorem graph_mem (e : Edge ι) : e.graph ∈ admissible ι := basic_mem (.inr e)
@[simp] theorem twist_mem (e : Edge ι) : e.twist ∈ admissible ι := nsmul_mem (sum_mem fun _ _ => add_mem (canon_mem ..) (canon_mem ..)) _
@[simp] theorem const_mem (k) : Line.const _ _ _ k ∈ admissible ι := admissible_of_like (Line.like_const k) (zero_mem _)

variable (ι) in
theorem polar_eq : Line.polar (ι → LeafGroup) (piPolar ι) = peakDeg m • ∑ a, ∑ j, PiLine.canon a j := by
  ext : 3 <;> simp [-Fin.prod_univ_two, -Fin.sum_univ_two, ← Finset.prod_pow]

@[simp] theorem polar_mem : Line.polar _ (piPolar ι) ∈ admissible ι := polar_eq ι ▸ nsmul_mem (sum_mem fun _ _ => sum_mem fun _ _ => canon_mem ..) _

theorem exists_positive : μ ∈ admissible ι → ∃ π ∈ admissible ι, π.factor = μ.factor ∧ ∀ g z, 0 < π.ω g z := by
  rintro ⟨ν, h, e, -⟩; rw [← e]; clear e
  induction h using AddSubmonoid.closure_induction with
  | mem _ h =>
    obtain ⟨a | e, rfl⟩ := h
    exacts [⟨_, canon_mem a.1 a.2, rfl, by simp⟩, ⟨_, twist_mem e, rfl, e.twist_pos⟩]
  | zero => exact ⟨0, zero_mem _, rfl, by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨⟨_, a, e, p⟩, _, b, f, q⟩ := And.intro h k
    exact ⟨_, add_mem a b, by ext; simp [e, f], by simp [p, q]⟩

theorem admissible_closed : Relations.Closed (admissible ι) (piPolar ι) := ⟨polar_mem, admissible_of_below, exists_positive⟩

variable (ι) in
abbrev Lines : Type := admissible ι

end

variable (ι) in
def canonicalPowerProduct : (ι → Fin 2 → ℕ) →+ Lines ι where
  toFun k := ∑ a, ∑ j, k a j • ⟨_, canon_mem a j⟩
  map_zero' := by simp only [Pi.zero_apply, zero_nsmul, sum_const_zero]
  map_add' _ _ := by simp only [Pi.add_apply, add_nsmul, sum_add_distrib]

theorem canons_apply (k) : canonicalPowerProduct ι k = ∑ a, ∑ j, k a j • ⟨_, canon_mem a j⟩ := rfl

theorem coe_canons (k) : (canonicalPowerProduct ι k).1 = ∑ a, ∑ j, k a j • PiLine.canon a j := by
  simp only [canons_apply, AddSubmonoid.coe_finsetSum, AddSubmonoidClass.coe_nsmul]

theorem canons_ω (k g z) : (canonicalPowerProduct ι k).1.ω g z = ∏ a, ∏ j, canon (z a j) ^ k a j := by
  simp only [coe_canons, Line.sum_ω, Line.nsmul_ω, PiLine.canon_ω]

theorem canons_pos (k g z) : 0 < (canonicalPowerProduct ι k).1.ω g z := canons_ω k g z ▸ prod_pos fun _ _ => prod_pos fun _ _ => pow_pos (canon_pos _) _

theorem canons_single [DecidableEq ι] (a : ι) (k : Fin 2 → ℕ) : (canonicalPowerProduct ι (Pi.single a k)).1 = ∑ j, k j • PiLine.canon a j := by
  rw [coe_canons, Fintype.sum_eq_single a (by simp +contextual), Pi.single_eq_same]

theorem canons_peakDeg : (canonicalPowerProduct ι fun _ _ => peakDeg m).1 = .polar _ (piPolar ι) := by simp only [coe_canons, polar_eq, smul_sum]

theorem wide_canons {k : ι → Fin 2 → ℕ} (h : 1 ≤ k) : (canonicalPowerProduct ι k).1.Wide (piPolar ι) := by
  obtain ⟨k, rfl⟩ := exists_add_of_le h
  rw [map_add]
  exact Line.Wide.add_right ⟨peakDeg m, by unfold peakDeg; positivity, 0, by simp only [coe_canons, polar_eq, Pi.one_apply, one_nsmul, zero_add]⟩ _

theorem val_canonicalPowerProduct (k) : (canonicalPowerProduct ι k).1 = Minors.canonicalPowerProduct₂ ι k := by rw [coe_canons, Minors.coe_canons]

theorem Edge.twist_eq [DecidableEq ι] (e : Edge ι) : e.twist = canonicalPowerProduct ι (Pi.single e.a (fun _ => unitThicknessGraphCostWidth) + Pi.single e.b fun _ => unitThicknessGraphCostWidth) := by
  simp only [map_add, AddSubmonoid.coe_add, canons_single, Edge.twist, smul_add, smul_sum, sum_add_distrib]

theorem exists_canons (μ : Lines ι) : ∃ k, (canonicalPowerProduct ι k).1.factor = μ.1.factor := by
  classical
  obtain ⟨ν, h, e, -⟩ := μ.2
  rw [← e]; clear e
  induction h using AddSubmonoid.closure_induction with
  | mem _ h =>
    obtain ⟨a | e, rfl⟩ := h
    exacts [⟨Pi.single a.1 (Pi.single a.2 1), by simp [canons_single, Pi.single_apply, basic]⟩, ⟨_, (congrArg Line.factor e.twist_eq.symm :)⟩]
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ a b => obtain ⟨k, a⟩ := a; obtain ⟨l, b⟩ := b; exact ⟨k + l, by ext; simp [a, b]⟩

theorem eq_of_factor {k l : ι → Fin 2 → ℕ} (e : (canonicalPowerProduct ι k).1.factor = (canonicalPowerProduct ι l).1.factor) : k = l := Minors.eq_of_factor (by simpa only [val_canonicalPowerProduct] using e)

@[irreducible] def degree : Lines ι →+ ι → Fin 2 → ℕ := have h μ := (exists_canons (ι := ι) μ).choose_spec
  ⟨⟨fun μ => (exists_canons μ).choose, eq_of_factor (by rw [h, map_zero])⟩,
    fun μ ν => eq_of_factor (by rw [h]; ext; simp only [map_add, AddSubmonoid.coe_add, Line.add_factor, h])⟩

theorem canons_degree (μ : Lines ι) : (canonicalPowerProduct ι (degree μ)).1.factor = μ.1.factor := by rw [degree]; exact (exists_canons μ).choose_spec
theorem below_canons (μ : Lines ι) : μ.1.Below (canonicalPowerProduct ι (degree μ)) := Relations.below_of_pos (canons_degree μ).symm (canons_pos _)
theorem degree_eq {μ : Lines ι} {k} (e : μ.1.factor = (canonicalPowerProduct ι k).1.factor) : degree μ = k := eq_of_factor ((canons_degree μ).trans e)
theorem degree_congr {μ ν : Lines ι} (e : μ.1.factor = ν.1.factor) : degree μ = degree ν := degree_eq (e.trans (canons_degree ν).symm)
@[simp] theorem degree_canons (k) : degree (canonicalPowerProduct ι k) = k := degree_eq rfl

@[simp] theorem degree_canon [DecidableEq ι] (a : ι) (j) : degree ⟨_, canon_mem a j⟩ = Pi.single a (Pi.single j 1) :=
  degree_eq (by simp [canons_single, Pi.single_apply])

@[simp] theorem degree_graph [DecidableEq ι] (e : Edge ι) :
    degree ⟨_, graph_mem e⟩ = Pi.single e.a (fun _ => unitThicknessGraphCostWidth) + Pi.single e.b fun _ => unitThicknessGraphCostWidth := degree_eq (congrArg Line.factor e.twist_eq :)

@[simp] theorem degree_twist (e : Edge ι) : degree ⟨_, twist_mem e⟩ = degree ⟨_, graph_mem e⟩ := degree_congr rfl

theorem Degrees.same (μ : Lines ι) (w : ℝ) : (μ.1.cocycle (σ := σ) w).Same (.pi fun a => canonical (degree μ a · * w)) := fun γ =>
  (eventually_all.2 fun a => eventually_all.2 fun j => eventually_exponent_nat_mul (degree μ a j) w).mono fun i e => funext fun z => by
    simp only [Line.cocycle_toFun, ← canons_degree μ, coe_canons, Line.sum_factor, Line.nsmul_factor, PiLine.canon_factor, Cocycle.pi_toFun,
      canonical_toFun, e, ← prod_pow, ← pow_mul]

theorem canons_weight (k) (w : ℝ) : ∀ᶠ i : σ in σ.𝒰, (canonicalPowerProduct ι k).1.weight w i = piWeight (fun a => metric (k a · * w)) i :=
  (eventually_all.2 fun a => eventually_all.2 fun j => eventually_exponent_nat_mul (k a j) w).mono fun i e => by
    ext : 2; simp only [Line.weight, canons_ω, piWeight, metric, e, ← prod_pow, ← pow_mul]

variable (σ ι)

def cox : Cox (admissible ι) (Scalars σ ι) where
  sec μ :=
    { carrier := {f | ∀ w : Step, IsSect 0 μ.1 w (f w)}
      zero_mem' _ := .zero
      add_mem' a b w := (a w).add (b w)
      neg_mem' a w := (a w).neg }
  one_mem _ := .one
  mul_mem a b w := add_zero (0 : PiLine ι) ▸ (a w).mul (b w)
  ϖ w i _ _ := ℓ ^ expo w i
  ϖ_mem w := (IsPower.of_pow (ν := 0) (μ := (0 : PiLine ι)) SteinbergRankThree.Bundles.IsUnitFn.ell.1 (fun _ _ => rfl) (by simpa using inv_le_one_of_one_le₀ one_lt_ell.le)).1
  IsNet μ x := μ.1.Wide (piPolar ι) ∧ ∀ w : Step, IsNet μ.1 w (x · w)
  net_mem h c w := ((h.2 w).power c).1
  exists_net := ⟨⟨_, polar_mem⟩, fun μ => by
    have k := (Line.wide_polar (p := piPolar ι)).add_right μ.1
    choose n q h using k.exists_isNet σ
    exact ⟨n, fun c w => q w w.2 c, k, fun w => h w w.2⟩⟩
  generates {κ _ l n x} h := (eventually_ge_atTop (n + 1)).mono fun a le j s m => by
    classical
    obtain ⟨ν, k, e⟩ : ∃ ν : PiLine ι, ν.Wide (piPolar ι) ∧ (∑ i, a i • l i).1 = Fintype.card (Fin (n j)) • (l j).1 + ν := by
      obtain ⟨d, e⟩ : ∃ d, a j = n j + (d + 1) := Nat.exists_eq_add_of_lt (le j)
      exact ⟨_, ((h j).1.nsmul d.succ_ne_zero).add_right (∑ i ∈ .erase .univ j, a i • l i).1, by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), e, add_nsmul, add_assoc, Fintype.card_fin]; rfl⟩
    have e' : (∑ i, a i • l i + l j).1 = (Fintype.card (Fin (n j)) + 1) • (l j).1 + ν := by rw [AddSubmonoid.coe_add, e, succ_nsmul, add_right_comm]
    choose t p r using fun w : Step => ((h j).2 w).generate w.2 k (e' ▸ m w)
    refine ⟨fun c w => t w c, fun c w => e ▸ p w c, _, fun w => e' ▸ IsSect.trans (IsPower.of_pow (ν := 0) (μ := .const _ _ _ 1)
      SteinbergRankThree.Bundles.IsUnitFn.ell.2 (fun _ _ => rfl) (by simp)).1 (r w), ?_⟩
    ext w i g z; simp [mul_comm (t ..), mul_left_comm (ℓ ^ _ : Cl), NeZero.ne ℓ]

variable {ι} in
theorem exists_isNet {μ : Lines ι} (k : μ.1.Wide (piPolar ι)) : ∃ (n : ℕ) (x : Fin n → Scalars σ ι), (cox σ ι).IsNet μ x := by
  choose n q h using k.exists_isNet σ
  exact ⟨n, fun c w => q w w.2 c, k, fun w => h w w.2⟩

theorem same_of_degree {V W : ι → Width} (μ : Lines ι) {w : ℝ} (p : 0 ≤ V) (q : 0 ≤ w) (e : ∀ a j, W a j = V a j + degree μ a j * w) :
    (Cocycle.pi fun a => canonical (σ := σ) (W a)).Same ((Cocycle.pi fun a => canonical (V a)) * μ.1.cocycle w) := by
  obtain rfl := funext₂ e
  refine (Cocycle.Same.pi fun a => canonical_add (p a) fun j => mul_nonneg (degree μ a j).cast_nonneg q).trans ?_
  rw [Cocycle.pi_mul]; exact .mul (.refl _) (Degrees.same μ w).symm

variable {ι} (τ : ι → Slide)

theorem line_canon (a j) : Slide.line τ ⟨_, Minors.canon_mem a j⟩ = PiLine.canon a j := by
  classical
  have e : Minors.canonicalPowerProduct₂ ι (Pi.single a (Pi.single j 1)) = ⟨_, Minors.canon_mem a j⟩ :=
    Subtype.ext (by rw [Minors.canons_single]; simp [Pi.single_apply, -Fin.sum_univ_two])
  simpa only [e] using Slide.line_canons τ (Pi.single a (Pi.single j 1))

theorem line_zero : Slide.line τ 0 = 0 := by simpa using Slide.line_canons τ 0

theorem line_mem (μ) : Slide.line τ μ ∈ admissible ι := by
  obtain ⟨ν, h, l⟩ := μ.2
  refine admissible_of_below (Slide.line_below τ (μ := ⟨ν, ν, h, .rfl⟩) l) ?_
  clear l
  induction h using AddSubmonoid.closure_induction with
  | mem _ h =>
    obtain ⟨a | e, rfl⟩ := h
    exacts [(congrArg (· ∈ admissible ι) (line_canon τ a.1 a.2)).mpr (canon_mem ..), graph_mem ⟨e, τ⟩]
  | zero => exact (congrArg (· ∈ admissible ι) (line_zero τ)).mpr (zero_mem _)
  | add x y p q a b => exact (congrArg (· ∈ admissible ι) (Slide.line_add τ ⟨x, x, p, .rfl⟩ ⟨y, y, q, .rfl⟩)).mpr (add_mem a b)

def pull : Minors.Lines ι →+ Lines ι := ⟨⟨fun μ => ⟨_, line_mem τ μ⟩, Subtype.ext (line_zero τ)⟩, fun _ _ => Subtype.ext (Slide.line_add ..)⟩

theorem pull_canonicalPowerProduct (k) : pull τ (Minors.canonicalPowerProduct₂ ι k) = canonicalPowerProduct ι k := Subtype.ext ((Slide.line_canons τ k).trans (val_canonicalPowerProduct k).symm)

theorem pull_twist (e) : pull τ ⟨_, Minors.twist_mem e⟩ = ⟨_, twist_mem ⟨e, τ⟩⟩ := by
  classical
  rw [show (⟨_, Minors.twist_mem e⟩ : Minors.Lines ι) = _ from Subtype.ext e.twist_eq, pull_canonicalPowerProduct]; exact Subtype.ext (Edge.twist_eq ⟨e, τ⟩).symm

end SteinbergForms.Minors.Modules.TranslatedGraphModules
