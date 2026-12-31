import Gln.GaussianModel.SteinbergForms.Lamination.Cells.CellPoints
import Gln.GaussianModel.SteinbergForms.HalfSpace.GraphIdeals
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Relations.LocalWeightRelations

noncomputable section
namespace SteinbergForms.Minors
open Maass SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Picard SteinbergForms.Lam Set Filter Function Topology
open SteinbergRankThree.Bundles (IsUnitFn)
open scoped NNReal

export SteinbergForms.Lam (canon gap spread polarisation canonical metric canon_pos canon_ne_zero spread_pos spread_comm spread_triangle spread_smul
  one_le_spread height_le_spread gap_smul gap_le_one gap_comm chamber chamber_subset exists_smul_mem_chamber isMetric_metric isNef_metric
  keeps_metric metric_pos metric_add canonical_add Framing DisjointFramings)

variable [Datum] {B : ℝ≥0} {U : Set LeafGroup} {x y z : Hs₂} {Φ : Hs m → Hs m → ℝ≥0}

def both (Φ : Hs m → Hs m → ℝ≥0) (y z : Hs₂) : ℝ≥0 := Finset.univ.sup fun j => Φ (y j) (z j)

theorem both_eq (Φ y z) : both Φ y z = Φ (y 0) (z 0) ⊔ Φ (y 1) (z 1) := by simp [both, Finset.univ_fin2]
theorem both_le_iff : both Φ y z ≤ B ↔ ∀ j, Φ (y j) (z j) ≤ B := by simp only [both, Finset.sup_le_iff, Finset.mem_univ, true_imp_iff]
theorem le_both (Φ) (y z : Hs₂) (j) : Φ (y j) (z j) ≤ both Φ y z := both_le_iff.1 le_rfl j
theorem le_both_iff : B ≤ both Φ y z ↔ ∃ j, B ≤ Φ (y j) (z j) := by simp [both_eq]
theorem both_spread_comm (y z) : both spread y z = both spread z y := by simp only [both, spread_comm (y _)]

theorem both_spread_triangle (x y z) : both spread x z ≤ both spread x y * both spread y z :=
  both_le_iff.2 fun j => (spread_triangle _ (y j) _).trans (mul_le_mul' (le_both ..) (le_both ..))

theorem both_smul (h : ∀ (γ : GL (Fin (m + 1)) ℚ_[ℓ]) y z, Φ (γ • y) (γ • z) = Φ y z) (γ : Γ) (y z) : both Φ (γ • y) (γ • z) = both Φ y z := by
  simp only [both, smul_eq_unitMat, Pi.smul_apply', h]

@[simp] theorem both_spread_smul (γ : Γ) (y z) : both spread (γ • y) (γ • z) = both spread y z := both_smul spread_smul ..
@[simp] theorem both_gap_smul (γ : Γ) (y z) : both gap (γ • y) (γ • z) = both gap y z := both_smul gap_smul ..
@[simp] theorem both_gap_le_one (y z) : both gap y z ≤ 1 := both_le_iff.2 fun _ => gap_le_one ..

theorem exists_region_of_spread (B R) : ∃ R', ∀ y, ∀ z ∈ region Hs₂ R, both spread y z ≤ B → y ∈ region Hs₂ R' :=
  (pow_unbounded_of_one_lt (B * ℓ ^ R) one_lt_ell).imp fun _ l y z a b => mem_region_pi.2 fun j => mem_region_iff_height.2 <| by
    grw [height_le_spread (z j), spread_comm, both_le_iff.1 b j, mem_region_iff_height.1 (mem_region_pi.1 a j), l.le]

structure IsKernel (B : ℝ≥0) (Φ : Hs₂ → Hs₂ → ℝ≥0) : Prop where
  smul (γ : Γ) (y z : Hs₂) : Φ (γ • y) (γ • z) = Φ y z
  far {y z : Hs₂} : B ≤ both spread y z → Φ y z = 1

theorem isKernel_both (h : ∀ (γ : GL (Fin (m + 1)) ℚ_[ℓ]) y z, Φ (γ • y) (γ • z) = Φ y z) (one : ∀ y z, Φ y z ≤ 1)
    (l : ∀ y z, Φ y z < 1 → spread y z ≤ ℓ ^ 4) : IsKernel (ℓ ^ 5) (both Φ) := by
  refine ⟨both_smul h, fun {y z} far => (both_le_iff.2 fun _ => one ..).antisymm (le_both_iff.2 ((le_both_iff.1 far).imp fun j far => ?_))⟩
  exact not_lt.1 fun g => (far.trans (l _ _ g)).not_gt (pow_lt_pow_right₀ one_lt_ell (by norm_num))

theorem isKernel_gap : IsKernel (ℓ ^ 5) (both gap) := isKernel_both gap_smul gap_le_one fun _ _ => SteinbergForms.Lam.spread_le_of_gap

def shift (g g' : LeafGroup) (γ : Γ) : LeafGroup := g'⁻¹ * Γ.toGc γ * g

theorem groupInclusion_shift (g g' γ) : LeafGroup.toTranslationGroup (shift g g' γ) = SteinbergForms.Lam.shift g g' γ := by simp [shift, SteinbergForms.Lam.shift]
theorem shift_smul (α β γ : Γ) (g g') : shift (α • g) (β • g') (β * γ * α⁻¹) = shift g g' γ := by simp [shift, smul_G, mul_assoc]

abbrev Sparse (B : ℝ≥0) (U : Set LeafGroup) : Prop := SteinbergForms.Lam.Sparse B (LeafGroup.toTranslationGroup '' U)

theorem Sparse.mono {B' U'} (h : Sparse B U) (l : B' ≤ B) (s : U' ⊆ U) : Sparse B' U' :=
  fun a b _ p _ q o z => (h a b (image_mono s p) (image_mono s q) o z).imp fun _ => l.trans

theorem Sparse.shift (h : Sparse B U) (g g') : (shift g g' ⁻¹' U).Pairwise fun γ δ => ∀ z : Hs₂, B ≤ both spread (γ • z) (δ • z) :=
  fun γ p δ q o z => le_both_iff.2 (h (LeafGroup.toTranslationGroup g')⁻¹ (LeafGroup.toTranslationGroup g) (x := γ.1) ⟨_, p, groupInclusion_shift ..⟩ (y := δ.1) ⟨_, q, groupInclusion_shift ..⟩ (Subtype.coe_ne_coe.2 o) z)

theorem Sparse.eq (h : Sparse (B * B) U) {g g' γ δ} (p : Minors.shift g g' γ ∈ U) (q : Minors.shift g g' δ ∈ U) (a : both spread (γ • y) z < B)
    (b : both spread (δ • y) z < B) : γ = δ := by_contra fun o =>
  ((h.shift g g' p q o y).trans (both_spread_triangle _ z _)).not_gt (mul_lt_mul'' a (both_spread_comm .. ▸ b) zero_le zero_le)

theorem eventually_sparse (B) (u : LeafGroup) : ∀ᶠ U in (𝓝 u).smallSets, Sparse B U := by
  refine ((Continuous.tendsto' (f := fun g => LeafGroup.toTranslationGroup (u⁻¹ * g)) (by fun_prop) u 1 (by simp)).image_smallSets.eventually
    (SteinbergForms.Lam.eventually_sparse B)).mono fun U h => (h.translate (LeafGroup.toTranslationGroup u)⁻¹ 1).mono le_rfl ?_
  rintro _ ⟨g, p, rfl⟩; exact ⟨g, p, by simp⟩

@[irreducible] def unitThicknessGraphCostWidth : ℕ := (SteinbergForms.Lam.nef_graphs m (Fin 2)).choose

def graphSpread : ℝ≥0 := (SteinbergForms.Lam.nef_graphs m (Fin 2)).choose_spec.choose ⊔ ℓ ^ 5 * ℓ ^ 5

theorem Sparse.semiample (h : Sparse graphSpread U) {g g'} {S : Set Γ} (s : S ⊆ Minors.shift g g' ⁻¹' U) :
    IsSemiample fun z : Hs₂ × Hs₂ => (∏ j, canon (z.1 j) * canon (z.2 j)) ^ unitThicknessGraphCostWidth * ∏ᶠ γ ∈ S, both gap (γ • z.1) z.2 := by
  have inj : S.InjOn fun γ : Γ => unitMat γ.1 := fun γ p δ q e => by_contra fun o => by
    have l := le_sup_right.trans (h.shift _ _ (s p) (s q) o Classical.ofNonempty)
    simp only [smul_eq_unitMat, e, both_eq, SteinbergForms.Lam.spread_self, max_self, ← pow_add] at l
    exact l.not_gt (one_lt_pow₀ one_lt_ell (by simp))
  have := (SteinbergForms.Lam.nef_graphs m (Fin 2)).choose_spec.choose_spec ((fun γ : Γ => unitMat γ.1) '' S)
    (Set.Pairwise.image (((h.shift _ _).mono s).imp fun _ _ h z => le_both_iff.1 (le_sup_left.trans (h z)))) 1 fun _ => one_pos
  simp only [finprod_mem_image inj, Pi.one_apply, mul_one, pow_one, Finset.prod_pow] at this
  rw [unitThicknessGraphCostWidth]; exact this

variable (ι : Type) [Fintype ι]

structure Edge where
  (a b : ι)
  ne : a ≠ b
  U : Set LeafGroup
  measurable : MeasurableSet U
  bounded : IsCompact (closure U)
  sparse : Sparse graphSpread U

abbrev PiLine := Line (ι → Hs₂) (ι → Γ) (ι → LeafGroup)

abbrev piPolar : Polarisation (ι → Hs₂) (ι → Γ) := .pi fun _ => polarisation

variable {ι}

@[simps] protected def PiLine.canon (a : ι) (j : Fin 2) : PiLine ι where
  factor γ z := jacobian j (γ a) (z a)
  ω _ z := canon (z a j)
  unit _ := .pow (.inv ⟨(Hs.isFn_factor _).comp ((isFn_apply j).comp (isFn_apply (A := fun _ => Hs₂) a)),
    Hs.isFn_factor_inv ((isFn_apply j).comp (isFn_apply (A := fun _ => Hs₂) a)) _, by simp⟩) _
  factor_mul _ _ _ := jacobian_mul ..
  keeps γ _ z := SteinbergForms.Lam.canon_inv_smul j (γ a) (z a)
  step _ := .const _
  nef _ := (nef_canon_apply ⊥ j).semiample.comp (isFn_apply a)

namespace Edge
variable (e : Edge ι) {Φ : Hs₂ → Hs₂ → ℝ≥0} {g : ι → LeafGroup} {z : ι → Hs₂} {δ : Γ}

def parts (g : ι → LeafGroup) : Set Γ := shift (g e.a) (g e.b) ⁻¹' e.U

def prod (Φ : Hs₂ → Hs₂ → ℝ≥0) (g : ι → LeafGroup) (z : ι → Hs₂) : ℝ≥0 := ∏ᶠ γ ∈ e.parts g, Φ (γ • z e.a) (z e.b)

protected abbrev gap := e.prod (both gap)

omit [Fintype ι] in
theorem prod_smul (h : IsKernel B Φ) (γ : ι → Γ) (g z) : e.prod Φ (γ • g) (γ • z) = e.prod Φ g z := by
  refine (finprod_comp_equiv ((Equiv.mulLeft (γ e.b)).trans (.mulRight (γ e.a)⁻¹))).symm.trans (finprod_congr fun δ => ?_)
  simp only [parts, Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight, mem_preimage, Pi.smul_apply', shift_smul, mul_smul, inv_smul_smul, h.smul]

omit [Fintype ι] in
theorem exists_nearest (h : Sparse (B * B) e.U) (g : ι → LeafGroup) (z : ι → Hs₂) : ∃ δ, ∀ γ ∈ e.parts g, γ ≠ δ → B ≤ both spread (γ • z e.a) (z e.b) := by
  by_cases! c : ∀ γ ∈ e.parts g, B ≤ both spread (γ • z e.a) (z e.b)
  · exact ⟨1, fun γ p _ => c γ p⟩
  exact c.imp fun δ ⟨q, b⟩ γ p o => not_lt.1 fun a => o (h.eq p q a b)

omit [Fintype ι] in
open Classical in
theorem prod_eq (h : IsKernel B Φ) (k : ∀ γ ∈ e.parts g, γ ≠ δ → B ≤ both spread (γ • z e.a) (z e.b)) :
    e.prod Φ g z = if δ ∈ e.parts g then Φ (δ • z e.a) (z e.b) else 1 :=
  (finprod_eq_single (fun γ => ∏ᶠ _ : γ ∈ e.parts g, Φ (γ • z e.a) (z e.b)) δ fun γ o => finprod_eq_if.trans (ite_eq_right_iff.2 fun p => h.far (k γ p o))).trans finprod_eq_if

omit [Fintype ι] in
theorem gap_le_one (g z) : e.gap g z ≤ 1 := finprod_mem_induction (· ≤ 1) le_rfl (fun _ _ => mul_le_one') fun _ _ => both_gap_le_one ..

theorem measurableSet_parts (γ) : MeasurableSet {g : ι → LeafGroup | γ ∈ e.parts g} :=
  (((measurable_pi_apply e.b).inv.mul_const _).mul (measurable_pi_apply e.a)) e.measurable

theorem finite_parts {C : Set (ι → LeafGroup)} (c : IsCompact C) (B R) :
    ∃ s : Finset Γ, ∀ g ∈ C, ∀ z ∈ region (ι → Hs₂) R, ∀ γ ∈ e.parts g, both spread (γ • z e.a) (z e.b) ≤ B → γ ∈ s := by
  obtain ⟨R', h⟩ := exists_region_of_spread B R
  refine ⟨(SteinbergRankThree.Bundles.finite_moves (P := Hs₂) (Γ := Γ) (c.image (continuous_apply e.a)) ((c.image (continuous_apply e.b)).mul e.bounded) R R').toFinset,
    fun g x z y γ p l => (Finite.mem_toFinset _).2 ⟨⟨_, ⟨g, x, rfl⟩, _, ⟨g, x, rfl⟩, _, subset_closure p, ?_⟩, _, mem_region_pi.1 y e.a, h _ _ (mem_region_pi.1 y e.b) l⟩⟩
  simp [shift, smul_G, mul_assoc]

theorem isStep_prod (h : IsKernel B Φ) (R) : IsStep fun g (z : region (ι → Hs₂) R) => e.prod Φ g z := .of_locally fun C c => by
  classical
  obtain ⟨s, k⟩ := e.finite_parts c B R
  refine ⟨fun g => {γ | γ ∈ s ∧ γ ∈ e.parts g}, (IsStep.pi fun γ : s => isStep_mem (e.measurableSet_parts γ)).mono fun _ _ q =>
    Set.ext fun γ => and_congr_right fun p => iff_of_eq (congrFun q ⟨γ, p⟩), fun g p g' q same => funext fun z => finprod_congr fun γ => ?_⟩
  obtain l | l := le_total B (both spread (γ • z.1 e.a) (z.1 e.b))
  · simp [h.far l]
  have a := fun u => k g p z z.2 γ u l; have b := fun u => k g' q z z.2 γ u l; have := Set.ext_iff.1 same γ
  simp only [finprod_eq_if, mem_ofPred] at *; grind

def twist : PiLine ι := unitThicknessGraphCostWidth • ∑ j, (PiLine.canon e.a j + PiLine.canon e.b j)

theorem twist_pos (g z) : 0 < e.twist.ω g z := by simp [twist, pos_iff_ne_zero]

theorem semiample {S} (s : S ⊆ e.parts g) : IsSemiample fun z => e.twist.ω g z * ∏ᶠ γ ∈ S, both gap (γ • z e.a) (z e.b) := by
  simpa only [twist, Line.nsmul_ω, Line.sum_ω, Line.add_ω, PiLine.canon_ω] using
    (e.sparse.semiample s).comp (φ := fun z : ι → Hs₂ => (z e.a, z e.b)) (by is_fn)

@[simps] def graph : PiLine ι where
  __ := e.twist
  ω g z := e.twist.ω g z * e.gap g z
  keeps γ g z := by rw [← mul_assoc, Line.keeps, Edge.gap, e.prod_smul isKernel_gap]
  step R := (e.twist.step R).map₂ (e.isStep_prod isKernel_gap R) (· * ·)
  nef _ := e.semiample .rfl

end Edge

def basic : ι × Fin 2 ⊕ Edge ι → PiLine ι := Sum.elim (fun c => PiLine.canon c.1 c.2) Edge.graph

variable (ι) in
def admissible : AddSubmonoid (PiLine ι) where
  carrier := {μ | ∃ ν ∈ AddSubmonoid.closure (range basic), ν.Below μ}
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

end SteinbergForms.Minors
