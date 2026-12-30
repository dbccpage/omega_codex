import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Matrix Complex MeasureTheory Topology
open scoped Classical

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Slicing
open RamanujanSelberg (G Pl Ad lie uni blockScalarDiagonal Blk InfAt)
open AutomorphicRepresentation (InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion SmFin UnitaryMatrices height rt AtInf)
open FlathDecomposition (realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsUnitary IsSmooth)
open GeneralLinearForms.Main.Top (adelic_analysis_basis_statement)
open GeneralLinearForms.RankinSelbergDefinitions (IsIntegralAdele₂ pinf infiniteInclusion)

section
variable {A B : Type} [CommRing A] [CommRing B] {n i : ℕ}

theorem diagonal_eq_scalar₂ (z : Aˣ) : blockScalarDiagonal n z = GeneralLinearGroup.scalar (Fin n) z := Units.ext (by simp [blockScalarDiagonal])

theorem map_uni (f : A →+* B) (x : Blk n i → A) : GeneralLinearGroup.map f (uni x) = uni fun p => f (x p) := by
  ext a b
  simp only [uni, RamanujanSelberg.blk, GeneralLinearGroup.map_apply, Matrix.add_apply, of_apply, map_add, Matrix.one_apply]
  split_ifs <;> simp

theorem uni_zero : uni (0 : Blk n i → A) = 1 := by
  ext a b
  simp [uni, RamanujanSelberg.blk]

theorem continuous_uni [TopologicalSpace A] [IsTopologicalRing A] : Continuous (uni : (Blk n i → A) → _) := by
  have : Continuous (RamanujanSelberg.blk : (Blk n i → A) → _) := continuous_matrix fun a b => by
    simp only [RamanujanSelberg.blk, of_apply]
    split_ifs
    exacts [continuous_apply _, continuous_const]
  exact Units.continuous_iff.2 ⟨continuous_const.add this, continuous_const.sub this⟩

theorem continuous_scalar [TopologicalSpace A] : Continuous (GeneralLinearGroup.scalar (Fin n) : Aˣ → _) :=
  Continuous.units_map _ (continuous_pi fun _ => continuous_id).matrix_diagonal

def congr (n : ℕ) (I : NonUnitalSubring A) : Subgroup (GL (Fin n) A) where
  carrier := {y | ∀ a b, (y.val - 1) a b ∈ I ∧ (y⁻¹.val - 1) a b ∈ I}
  one_mem' a b := by simp
  inv_mem' h a b := (h a b).symm
  mul_mem' {y z} hy hz a b := by
    have key (p q : Matrix (Fin n) (Fin n) A) (hp : ∀ a b, (p - 1) a b ∈ I) (hq : ∀ a b, (q - 1) a b ∈ I) : (p * q - 1) a b ∈ I := by
      rw [show p * q - 1 = (p - 1) * (q - 1) + (p - 1) + (q - 1) by noncomm_ring, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply]
      exact add_mem (add_mem (sum_mem fun c _ => mul_mem (hp a c) (hq c b)) (hp a b)) (hq a b)
    rw [_root_.mul_inv_rev]
    exact ⟨key _ _ (fun a b => (hy a b).1) fun a b => (hz a b).1, key _ _ (fun a b => (hz a b).2) fun a b => (hy a b).2⟩
end

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem one_le_height (g : GL (Fin n) (InfiniteAdeleSpace F)) : 1 ≤ height g := le_add_of_nonneg_right (by positivity)

theorem height_mul (g h : GL (Fin n) (InfiniteAdeleSpace F)) : height (g * h) ≤ height g * height h := by
  let s (p : Matrix (Fin n) (Fin n) (InfiniteAdeleSpace F)) : ℝ := ∑ a, ∑ b, ‖p a b‖
  have s0 (p) : 0 ≤ s p := by positivity
  have key (p q) : s (p * q) ≤ s p * s q := by
    simp only [s]
    rw [Finset.sum_mul, Finset.sum_comm (f := fun a b => ‖q a b‖)]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
    exact Finset.single_le_sum (f := fun a => ‖q a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ c)
  have e (x : GL (Fin n) (InfiniteAdeleSpace F)) : height x = 1 + (s x.val + s x⁻¹.val) := by simp only [height, s, Finset.sum_add_distrib]
  rw [e, e, e, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
  nlinarith [key g.val h.val, key h⁻¹.val g⁻¹.val, s0 g.val, s0 h.val, s0 g⁻¹.val, s0 h⁻¹.val, mul_nonneg (s0 g.val) (s0 h⁻¹.val), mul_nonneg (s0 g⁻¹.val) (s0 h.val)]

theorem growth_left {χ : GL (Fin n) (InfiniteAdeleSpace F) → ℂ} (h : ∃ (C : ℝ) (m : ℕ), ∀ g, ‖χ g‖ ≤ C * height g ^ m) (x) : ∃ (C : ℝ) (m : ℕ), ∀ g, ‖χ (x * g)‖ ≤ C * height g ^ m := by
  obtain ⟨C, m, h⟩ := h
  refine ⟨|C| * height x ^ m, m, fun g => (h _).trans ?_⟩
  have := one_le_height (x * g)
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by linarith) (height_mul x g) m) (by positivity) (abs_nonneg C)

def finiteAdeleProjection : Ad F →+* FiniteAdeleRingOf F := RingHom.snd _ _
def finPart : G F n →* GL (Fin n) (FiniteAdeleRingOf F) := GeneralLinearGroup.map finiteAdeleProjection
def ratF : GL (Fin n) F →* GL (Fin n) (FiniteAdeleRingOf F) := GeneralLinearGroup.map (algebraMap F (FiniteAdeleRingOf F))

theorem continuous_finiteProjection₃ : Continuous (finiteAdeleProjection (F := F)) := continuous_snd
theorem continuous_finPart : Continuous (finPart : G F n → _) := Continuous.units_map _ (continuous_id.matrix_map continuous_finiteProjection₃)

theorem finPart_jAf (y : GL (Fin n) (FiniteAdeleRingOf F)) : finPart (finiteAdelicInclusion y) = y := by
  ext a b : 2
  show finiteAdeleProjection ((1 : Matrix (Fin n) (Fin n) (Ad F)) a b + _) = _
  rw [map_add]
  show _ + (y.val - 1) a b = _
  simp only [Matrix.one_apply, Matrix.sub_apply]
  split_ifs <;> simp

theorem finPart_jArch (h : GL (Fin n) (InfiniteAdeleSpace F)) : finPart (jArch h) = 1 := by
  ext a b : 2
  show finiteAdeleProjection ((1 : Matrix (Fin n) (Fin n) (Ad F)) a b + _) = _
  rw [map_add]
  show _ + 0 = _
  simp only [Matrix.one_apply, Units.val_one]
  split_ifs <;> simp

theorem finPart_rat (γ : GL (Fin n) F) : finPart (GeneralLinearGroup.map (algebraMap F (Ad F)) γ) = ratF γ := rfl

section
variable (B : Basic F n)
include B
theorem infPart_jArch (h : GL (Fin n) (InfiniteAdeleSpace F)) : infPart (jArch h) = h := by simpa using (B.parts.2.1 h 1).1
theorem infPart_jAf (y : GL (Fin n) (FiniteAdeleRingOf F)) : infPart (finiteAdelicInclusion y) = 1 := by simpa using (B.parts.2.1 1 y).1
theorem parts (g : G F n) : jArch (infPart g) * finiteAdelicInclusion (finPart g) = g := by
  obtain ⟨y, hy⟩ := B.parts.1 g
  have := congrArg finPart hy
  rw [map_mul, finPart_jArch, finPart_jAf, one_mul] at this
  rw [this, ← hy]
theorem infPart_rat (γ : GL (Fin n) F) : infPart (GeneralLinearGroup.map (algebraMap F (Ad F)) γ) = arch γ := by
  rw [B.parts.2.2.1]
  exact (B.parts.2.1 _ _).1
theorem slice_parts (φ : G F n → ℂ) (g) : slice φ (finPart g) (infPart g) = φ g := congrArg φ (parts B g)
theorem parts_mul (x : G F n) (g y) : x * (jArch g * finiteAdelicInclusion y) = jArch (infPart x * g) * finiteAdelicInclusion (finPart x * y) := by
  rw [← parts B (x * _)]
  simp only [map_mul, infPart_jArch B, infPart_jAf B, finPart_jArch, finPart_jAf, one_mul, mul_one]
theorem slice_left {φ : G F n → ℂ} (h : Invariant φ) (σ y g) : slice φ (ratF σ * y) (arch σ * g) = slice φ y g := by
  rw [slice, ← infPart_rat B, ← finPart_rat, ← parts_mul B]
  exact h σ _
end

def mult (F : Type) [Field F] [NumberField F] (N : ℕ) : NonUnitalSubring (FiniteAdeleRingOf F) where
  carrier := {x | ∃ o : FiniteAdeleRingOf F, (∀ v, o v ∈ v.adicCompletionIntegers F) ∧ x = N * o}
  zero_mem' := ⟨0, fun _ => zero_mem _, (mul_zero _).symm⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, fun v => add_mem (hx v) (hy v), (mul_add ..).symm⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, fun v => neg_mem (hx v), (mul_neg ..).symm⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * (N • y), fun v => mul_mem (hx v) (nsmul_mem (hy v) N), by rw [nsmul_eq_mul, mul_assoc]⟩

theorem isIntegralAdele_iff₂ (x : Ad F) : IsIntegralAdele₂ x ↔ ∀ v, finiteAdeleProjection x v ∈ v.adicCompletionIntegers F := forall_congr' fun v => ((adelic_analysis_basis_statement F).nrm v _).1

def finiteAdeleIncl (x : FiniteAdeleRingOf F) : Ad F := (0, x)

theorem mem_mult {N : ℕ} (hN : N ≠ 0) (x : FiniteAdeleRingOf F) : x ∈ mult F N ↔ IsIntegralAdele₂ (finiteAdeleIncl (algebraMap F _ (N : F)⁻¹ * x)) := by
  have e : (N : FiniteAdeleRingOf F) * algebraMap F _ (N : F)⁻¹ = 1 := by rw [← map_natCast (algebraMap F (FiniteAdeleRingOf F)), ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN), map_one]
  rw [isIntegralAdele_iff₂]
  refine ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨o, ho, rfl⟩
    rw [← mul_assoc, mul_comm _ (N : FiniteAdeleRingOf F), e, one_mul]
    exact ho
  · show x = N * (_ * x)
    rw [← mul_assoc, e, one_mul]

theorem isOpen_mult {N : ℕ} (hN : N ≠ 0) : IsOpen (mult F N : Set (FiniteAdeleRingOf F)) := by
  have c : Continuous fun x : FiniteAdeleRingOf F => finiteAdeleIncl (algebraMap F _ (N : F)⁻¹ * x) := continuous_const.prodMk (continuous_const.mul continuous_id)
  convert (adelic_analysis_basis_statement F).opn.isOpen.preimage c
  exact Set.ext (mem_mult hN)

theorem rat_mem_mult {N : ℕ} (hN : N ≠ 0) (x : F) : algebraMap F (FiniteAdeleRingOf F) x ∈ mult F N ↔ ∃ o : 𝓞 F, x = N * o := by
  rw [mem_mult hN, ← map_mul]
  refine Iff.trans ((adelic_analysis_basis_statement F).alg ((N : F)⁻¹ * x)).2.2 (exists_congr fun o => ?_)
  rw [eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 hN), eq_comm]

theorem exists_mult {U : Set (FiniteAdeleRingOf F)} (hU : U ∈ 𝓝 0) : ∃ N ≠ 0, (mult F N : Set (FiniteAdeleRingOf F)) ⊆ U := by
  obtain ⟨ε, N, ε0, N0, h⟩ := (adelic_analysis_basis_statement F).nhd (finiteAdeleProjection ⁻¹' U) (continuous_finiteProjection₃.continuousAt (by rwa [map_zero]))
  refine ⟨N, N0, ?_⟩
  rintro _ ⟨o, ho, rfl⟩
  have := h (finiteAdeleIncl o) ⟨by
    rw [show pinf (finiteAdeleIncl o) = 0 from map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace F), norm_zero]
    exact ε0.le, (isIntegralAdele_iff₂ _).2 ho⟩
  rwa [Set.mem_preimage, map_mul, map_natCast] at this

variable (F n) in
def K (N : ℕ) : Subgroup (GL (Fin n) (FiniteAdeleRingOf F)) := congr n (mult F N)

theorem isOpen_K {N : ℕ} (hN : N ≠ 0) : IsOpen (K F n N : Set (GL (Fin n) (FiniteAdeleRingOf F))) := by
  have e : (K F n N : Set (GL (Fin n) (FiniteAdeleRingOf F))) = ⋂ a, ⋂ b, (fun y => (y.val - 1) a b) ⁻¹' mult F N ∩ (fun y => (y⁻¹.val - 1) a b) ⁻¹' mult F N := by
    ext y
    simp only [Set.mem_iInter]
    rfl
  rw [e]
  exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ((isOpen_mult hN).preimage ((Units.continuous_val.sub continuous_const).matrix_elem a b)).inter
    ((isOpen_mult hN).preimage ((Units.continuous_coe_inv.sub continuous_const).matrix_elem a b))

theorem exists_K {U : Set (GL (Fin n) (FiniteAdeleRingOf F))} (hU : U ∈ 𝓝 1) : ∃ N ≠ 0, (K F n N : Set (GL (Fin n) (FiniteAdeleRingOf F))) ⊆ U := by
  rw [Units.isEmbedding_embedProduct.isInducing.nhds_eq_comap] at hU
  obtain ⟨V, hV, hU⟩ := hU
  let f (x : (Fin n × Fin n) ⊕ (Fin n × Fin n) → FiniteAdeleRingOf F) : Matrix (Fin n) (Fin n) (FiniteAdeleRingOf F) × (Matrix (Fin n) (Fin n) (FiniteAdeleRingOf F))ᵐᵒᵖ :=
    (1 + of fun a b => x (.inl (a, b)), MulOpposite.op (1 + of fun a b => x (.inr (a, b))))
  have c : Continuous f := .prodMk (continuous_const.add (continuous_matrix fun a b => continuous_apply (Sum.inl (a, b))))
    (MulOpposite.continuous_op.comp (continuous_const.add (continuous_matrix fun a b => continuous_apply (Sum.inr (a, b)))))
  have h : f ⁻¹' V ∈ 𝓝 0 := c.continuousAt (by
    rwa [show f 0 = Units.embedProduct _ 1 from Prod.ext (add_zero _) (congrArg MulOpposite.op (add_zero _))])
  rw [nhds_pi, mem_pi] at h
  obtain ⟨I, -, t, ht, h⟩ := h
  obtain ⟨N, N0, hN⟩ := exists_mult (iInter_mem.2 ht)
  refine ⟨N, N0, fun y hy => hU ?_⟩
  have := h (a := Sum.elim (fun p => (y.val - 1) p.1 p.2) fun p => (y⁻¹.val - 1) p.1 p.2) fun p _ => Set.mem_iInter.1 (hN (by
    rcases p with p | p
    exacts [(hy _ _).1, (hy _ _).2])) p
  rwa [Set.mem_preimage, show f _ = Units.embedProduct _ y from Prod.ext (add_sub_cancel _ _) (congrArg MulOpposite.op (add_sub_cancel _ _))] at this

theorem uni_mem {N i : ℕ} {x : Blk n i → FiniteAdeleRingOf F} (h : ∀ p, x p ∈ mult F N) : uni x ∈ K F n N := fun a b => by
  have : RamanujanSelberg.blk x a b ∈ mult F N := by
    simp only [RamanujanSelberg.blk, of_apply]
    split_ifs
    exacts [h _, zero_mem _]
  constructor
  · rwa [show (uni x).val - 1 = RamanujanSelberg.blk x from add_sub_cancel_left _ _]
  · rw [show (uni x)⁻¹.val - 1 = -RamanujanSelberg.blk x from sub_sub_cancel_left _ _]
    exact neg_mem this

theorem ratF_mem {N : ℕ} (hN : N ≠ 0) (γ : GL (Fin n) F) : ratF γ ∈ K F n N ↔ ∀ a b, (∃ o : 𝓞 F, (γ.val - 1) a b = N * o) ∧ ∃ o : 𝓞 F, (γ⁻¹.val - 1) a b = N * o := by
  have e (γ : GL (Fin n) F) (a b) : ((ratF γ).val - 1) a b = algebraMap F _ ((γ.val - 1) a b) := by
    simp only [ratF, Matrix.sub_apply, GeneralLinearGroup.map_apply, map_sub, Matrix.one_apply]
    split_ifs <;> simp
  refine forall₂_congr fun a b => ?_
  rw [← map_inv, e, e, rat_mem_mult hN, rat_mem_mult hN]

theorem ratF_mem' {N : ℕ} (hN : N ≠ 0) (γ : GL (Fin n) (𝓞 F)) (h : ∀ a b, (N : 𝓞 F) ∣ (γ.val - 1) a b) : ratF (GeneralLinearGroup.map (algebraMap (𝓞 F) F) γ) ∈ K F n N := by
  have e (γ : GL (Fin n) (𝓞 F)) (a b) (h : (N : 𝓞 F) ∣ (γ.val - 1) a b) : ∃ o : 𝓞 F, ((GeneralLinearGroup.map (algebraMap (𝓞 F) F) γ).val - 1) a b = N * o := by
    obtain ⟨o, ho⟩ := h
    refine ⟨o, Eq.trans ?_ ((congrArg (algebraMap (𝓞 F) F) ho).trans (by rw [map_mul, map_natCast]))⟩
    simp only [Matrix.sub_apply, GeneralLinearGroup.map_apply, map_sub, Matrix.one_apply]
    split_ifs <;> simp
  refine (ratF_mem hN _).2 fun a b => ⟨e _ _ _ (h a b), ?_⟩
  rw [← map_inv]
  refine e _ _ _ ?_
  rw [show γ⁻¹.val - 1 = -(γ⁻¹.val * (γ.val - 1)) by rw [mul_sub, Units.inv_mul, mul_one, neg_sub], Matrix.neg_apply, Matrix.mul_apply]
  exact dvd_neg.2 (Finset.dvd_sum fun c _ => (h c b).mul_left _)

omit [NumberField F] in
theorem lift_matrix {N : ℕ} {p : Matrix (Fin n) (Fin n) F} (h : ∀ a b, ∃ o : 𝓞 F, (p - 1) a b = N * o) :
    ∃ q : Matrix (Fin n) (Fin n) (𝓞 F), (algebraMap (𝓞 F) F).mapMatrix q = p ∧ ∀ a b, (N : 𝓞 F) ∣ (q - 1) a b := by
  choose o ho using h
  refine ⟨1 + of fun a b => N * o a b, ?_, fun a b => ⟨o a b, by rw [add_sub_cancel_left, of_apply]⟩⟩
  rw [map_add, map_one, ← eq_sub_iff_add_eq']
  ext a b
  rw [ho]
  simp

theorem Γ_mem {N : ℕ} (hN : N ≠ 0) {γ : GL (Fin n) F} (h : γ ∈ Γ N) : ratF γ ∈ K F n N := by
  obtain ⟨q, hq, hd⟩ := lift_matrix h.2
  have : q.det = 1 := RingOfIntegers.coe_injective (by rw [RingHom.map_det, hq, map_one]; exact h.1)
  convert ratF_mem' hN (GeneralLinearGroup.mk'' q (this ▸ isUnit_one)) hd
  exact Units.ext hq.symm

def stab (φ : G F n → ℂ) : Subgroup (GL (Fin n) (FiniteAdeleRingOf F)) where
  carrier := {y | rt (finiteAdelicInclusion y) φ = φ}
  one_mem' := funext fun g => by simp [rt]
  mul_mem' {y z} hy hz := funext fun g => by
    rw [← congrFun hy g, rt, rt, map_mul, ← mul_assoc]
    exact congrFun hz _
  inv_mem' {y} hy := funext fun g => by
    rw [rt, ← congrFun hy _, rt, map_inv, inv_mul_cancel_right]

theorem openLevel_iff (φ : G F n → ℂ) : OpenLevel φ ↔ ∀ᶠ y in 𝓝 1, y ∈ stab φ :=
  ⟨fun h => h.mem_nhds (one_mem (stab φ)), (stab φ).isOpen_of_mem_nhds⟩

theorem exists_level {φ : G F n → ℂ} (h : OpenLevel φ) (y) : ∃ N ≠ 0, ∀ κ ∈ K F n N, slice φ (κ * y) = slice φ y := by
  have c : Continuous fun κ => y⁻¹ * κ * y := by fun_prop
  obtain ⟨N, N0, hN⟩ := exists_K ((h.preimage c).mem_nhds (show y⁻¹ * 1 * y ∈ stab φ by simp))
  refine ⟨N, N0, fun κ hκ => funext fun g => ?_⟩
  have : φ (jArch g * finiteAdelicInclusion y * finiteAdelicInclusion (y⁻¹ * κ * y)) = _ := congrFun (hN hκ) (jArch g * finiteAdelicInclusion y)
  rwa [mul_assoc, ← map_mul, mul_assoc, mul_inv_cancel_left] at this

end MainClauses.ArithmeticGeometry.Congruence.Slicing
