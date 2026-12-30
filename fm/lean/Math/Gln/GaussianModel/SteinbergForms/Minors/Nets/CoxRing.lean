import Gln.GaussianModel.SteinbergForms.Minors.Nets.LaminationLines
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Defs

noncomputable section
namespace SteinbergForms.Minors
open Maass SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Picard SteinbergForms.Lam Filter Finset
open scoped NNReal
variable [Datum] {σ : Scale} {ι : Type} [Fintype ι]

variable (ι) in
def canonicalPowerProduct₂ : (ι → Fin 2 → ℕ) →+ Lines ι where
  toFun k := ∑ a, ∑ j, k a j • ⟨_, canon_mem a j⟩
  map_zero' := by simp only [Pi.zero_apply, zero_nsmul, sum_const_zero]
  map_add' _ _ := by simp only [Pi.add_apply, add_nsmul, sum_add_distrib]

theorem canons_apply (k) : canonicalPowerProduct₂ ι k = ∑ a, ∑ j, k a j • ⟨_, canon_mem a j⟩ := rfl

theorem coe_canons (k) : (canonicalPowerProduct₂ ι k).1 = ∑ a, ∑ j, k a j • PiLine.canon a j := by
  simp only [canons_apply, AddSubmonoid.coe_finsetSum, AddSubmonoidClass.coe_nsmul]

theorem canons_ω (k g z) : (canonicalPowerProduct₂ ι k).1.ω g z = ∏ a, ∏ j, canon (z a j) ^ k a j := by
  simp only [coe_canons, Line.sum_ω, Line.nsmul_ω, PiLine.canon_ω]

theorem canons_pos (k g z) : 0 < (canonicalPowerProduct₂ ι k).1.ω g z := canons_ω k g z ▸ prod_pos fun _ _ => prod_pos fun _ _ => pow_pos (canon_pos _) _

theorem canons_single [DecidableEq ι] (a : ι) (k : Fin 2 → ℕ) : (canonicalPowerProduct₂ ι (Pi.single a k)).1 = ∑ j, k j • PiLine.canon a j := by
  rw [coe_canons, Fintype.sum_eq_single a (by simp +contextual), Pi.single_eq_same]

theorem canons_peakDeg : (canonicalPowerProduct₂ ι fun _ _ => peakDeg m).1 = .polar _ (piPolar ι) := by simp only [coe_canons, polar_eq, smul_sum]

theorem wide_canons {k : ι → Fin 2 → ℕ} (h : 1 ≤ k) : (canonicalPowerProduct₂ ι k).1.Wide (piPolar ι) := by
  obtain ⟨k, rfl⟩ := exists_add_of_le h
  rw [map_add]
  exact Line.Wide.add_right ⟨peakDeg m, by unfold peakDeg; positivity, 0, by simp only [coe_canons, polar_eq, Pi.one_apply, one_nsmul, zero_add]⟩ _

theorem le_of_factor {k l : ι → Fin 2 → ℕ} (e : (canonicalPowerProduct₂ ι k).1.factor = (canonicalPowerProduct₂ ι l).1.factor) : k ≤ l := fun a j => by
  classical
  obtain ⟨C, h⟩ := (Relations.below_of_pos e (canons_pos l)).le
  obtain ⟨x, v⟩ := SteinbergForms.Lam.exists_vertex (m := m)
  obtain ⟨y, big⟩ : ∃ y : Hs m, 1 ⊔ C < canon y := by
    obtain ⟨N, big⟩ := pow_unbounded_of_one_lt (1 ⊔ C) (one_lt_pow₀ one_lt_ell (NeZero.ne m))
    obtain ⟨y, o, e, -⟩ := Hs.exists_orth (m := m) 0 0 (r := fun _ => ℓ ^ N) (by simp [NeZero.ne ℓ])
    exact ⟨y, big.trans_eq (by simp [o.canon_eq, Fin.prod_univ_castSucc, e, pow_right_comm _ N])⟩
  replace h := h 1 fun b i => if b = a ∧ i = j then y else x
  have e (k : ι → Fin 2 → ℕ) : ∏ b, ∏ i, canon (if b = a ∧ i = j then y else x) ^ k b i = canon y ^ k a j := by
    rw [Fintype.prod_eq_single a, Fintype.prod_eq_single j] <;> simp +contextual [SteinbergForms.Lam.canon_of_mem_region v, -Fin.forall_fin_two]
  rw [canons_ω, canons_ω, e, e] at h
  refine not_lt.1 fun lt => h.not_gt ((mul_lt_mul_of_pos_right (le_sup_right.trans_lt big) (pow_pos (canon_pos _) _)).trans_le ?_)
  rw [← pow_succ']; exact pow_le_pow_right₀ (le_sup_left.trans big.le) lt

theorem Edge.twist_eq [DecidableEq ι] (e : Edge ι) : e.twist = canonicalPowerProduct₂ ι (Pi.single e.a (fun _ => unitThicknessGraphCostWidth) + Pi.single e.b fun _ => unitThicknessGraphCostWidth) := by
  simp only [map_add, AddSubmonoid.coe_add, canons_single, Edge.twist, smul_add, smul_sum, sum_add_distrib]

theorem exists_canons (μ : Lines ι) : ∃ k, (canonicalPowerProduct₂ ι k).1.factor = μ.1.factor := by
  classical
  obtain ⟨ν, h, e, -⟩ := μ.2
  rw [← e]; clear e
  induction h using AddSubmonoid.closure_induction with
  | mem _ h =>
    obtain ⟨a | e, rfl⟩ := h
    exacts [⟨Pi.single a.1 (Pi.single a.2 1), by simp [canons_single, Pi.single_apply, basic]⟩, ⟨_, (congrArg Line.factor e.twist_eq.symm :)⟩]
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ a b => obtain ⟨k, a⟩ := a; obtain ⟨l, b⟩ := b; exact ⟨k + l, by ext; simp [a, b]⟩

theorem eq_of_factor {k l : ι → Fin 2 → ℕ} (e : (canonicalPowerProduct₂ ι k).1.factor = (canonicalPowerProduct₂ ι l).1.factor) : k = l := (le_of_factor e).antisymm (le_of_factor e.symm)

@[irreducible] def degree : Lines ι →+ ι → Fin 2 → ℕ := have h μ := (exists_canons (ι := ι) μ).choose_spec
  ⟨⟨fun μ => (exists_canons μ).choose, eq_of_factor (by rw [h, map_zero])⟩,
    fun μ ν => eq_of_factor (by rw [h]; ext; simp only [map_add, AddSubmonoid.coe_add, Line.add_factor, h])⟩

theorem canons_degree (μ : Lines ι) : (canonicalPowerProduct₂ ι (degree μ)).1.factor = μ.1.factor := by rw [degree]; exact (exists_canons μ).choose_spec
theorem below_canons (μ : Lines ι) : μ.1.Below (canonicalPowerProduct₂ ι (degree μ)) := Relations.below_of_pos (canons_degree μ).symm (canons_pos _)
theorem degree_eq {μ : Lines ι} {k} (e : μ.1.factor = (canonicalPowerProduct₂ ι k).1.factor) : degree μ = k := eq_of_factor ((canons_degree μ).trans e)
theorem degree_congr {μ ν : Lines ι} (e : μ.1.factor = ν.1.factor) : degree μ = degree ν := degree_eq (e.trans (canons_degree ν).symm)
@[simp] theorem degree_canons (k) : degree (canonicalPowerProduct₂ ι k) = k := degree_eq rfl

@[simp] theorem degree_canon [DecidableEq ι] (a : ι) (j) : degree ⟨_, canon_mem a j⟩ = Pi.single a (Pi.single j 1) :=
  degree_eq (by simp [canons_single, Pi.single_apply])

@[simp] theorem degree_graph [DecidableEq ι] (e : Edge ι) :
    degree ⟨_, graph_mem e⟩ = Pi.single e.a (fun _ => unitThicknessGraphCostWidth) + Pi.single e.b fun _ => unitThicknessGraphCostWidth := degree_eq (congrArg Line.factor e.twist_eq :)

@[simp] theorem degree_twist (e : Edge ι) : degree ⟨_, twist_mem e⟩ = degree ⟨_, graph_mem e⟩ := degree_congr rfl

theorem Degrees.same (μ : Lines ι) (w : ℝ) : (μ.1.cocycle (σ := σ) w).Same (.pi fun a => canonical (degree μ a · * w)) := fun γ =>
  (eventually_all.2 fun a => eventually_all.2 fun j => eventually_exponent_nat_mul (degree μ a j) w).mono fun i e => funext fun z => by
    simp only [Line.cocycle_toFun, ← canons_degree μ, coe_canons, Line.sum_factor, Line.nsmul_factor, PiLine.canon_factor, Cocycle.pi_toFun,
      canonical_toFun, e, ← prod_pow, ← pow_mul]

theorem canons_weight (k) (w : ℝ) : ∀ᶠ i : σ in σ.𝒰, (canonicalPowerProduct₂ ι k).1.weight w i = piWeight (fun a => metric (k a · * w)) i :=
  (eventually_all.2 fun a => eventually_all.2 fun j => eventually_exponent_nat_mul (k a j) w).mono fun i e => by
    ext : 2; simp only [Line.weight, canons_ω, piWeight, metric, e, ← prod_pow, ← pow_mul]

variable (σ ι)

abbrev Step : Type := {w : ℝ // 0 < w}

abbrev Scalars : Type := Step → σ → (ι → LeafGroup) → (ι → Hs₂) → Cl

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

end SteinbergForms.Minors
