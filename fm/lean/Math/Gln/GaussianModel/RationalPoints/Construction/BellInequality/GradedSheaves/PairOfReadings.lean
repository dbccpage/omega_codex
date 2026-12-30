import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Tensor
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.FactorTests
import Gln.GaussianModel.RationalPoints.Construction.Reading.Product
import Gln.GaussianModel.RationalPoints.Construction.Reading.CoordinateCombinations
import Gln.GaussianModel.Foundations.Galois.Label.IndependentProducts

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub MeasureTheory Galois Poincare
variable {Z : Flow} {S : Zeros.Spectrum Z} {k : Type} [Field k] [Ground k] [Uncountable k] {ι σ E E₁ E₂ Ω Ω' : Type} [Finite ι] [Fintype σ]
  [MeasurableSpace Ω] [MeasurableSpace Ω'] [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E]
  [AddCommGroup E₁] [Module ℝ E₁] [ShiftRightModule S E₁] [AddCommGroup E₂] [Module ℝ E₂] [ShiftRightModule S E₂]
  {K K₁ K₂ : Lin} [Ranked K] [Complete K] [Module k K.M] [Linear k K] [Ranked K₁] [Module k K₁.M] [Linear k K₁] [Ranked K₂] [Module k K₂.M] [Linear k K₂]
  {F : FlatSheaf k (Fin 2 → E) K} {F₁ : FlatSheaf k (Fin 2 → E₁) K₁} {F₂ : FlatSheaf k (Fin 2 → E₂) K₂}

namespace FlatSheafReading
variable {z : FlatSheafReading σ F} {u : E} {g : Label K (Matrix σ σ ℂ)}

theorem invariant_joint {w : Label K (Ω × Ω')} (a : ∀ B, z.Invariant (w.map Prod.fst measurable_fst B)) (b : ∀ B, z.Invariant (w.map Prod.snd measurable_snd B))
    (B) : z.Invariant (w B) := by
  refine w.induction₂ w prod_generate (fun a _ => z.Invariant a) (z.closed_invariant.preimage continuous_fst) .bot .top .sup .inf ?_ B
  rintro _ (⟨V, m, rfl⟩ | ⟨V, m, rfl⟩)
  exacts [⟨w.map_apply m ▸ a V, w.map_apply m.compl ▸ a Vᶜ⟩, ⟨w.map_apply m ▸ b V, w.map_apply m.compl ▸ b Vᶜ⟩]

theorem Labelled.commute_invariant (h : z.Labelled u g) {w : Label K Ω} (i : ∀ B, z.Invariant (w B)) : w.Commute g := by
  classical
  have e : (g.map fun m a => rowHeight a m).map polar = g := by
    rw [Label.map_map]; exact (Label.map_eq_of_ae (k := measurable_id) (h.2.mono fun _ p => polar_rowHeight p.1)).trans g.map_id
  rw [← e]
  refine Label.Commute.map_right (Label.in_of_generators _ MeasurableSpace.pi_eq_generateFrom_projections w.closed_inv ?_)
  rintro _ ⟨a, V, m, rfl⟩
  have key {V} (m : MeasurableSet V) : w.Inv (g.map (fun m a => rowHeight a m) (by fun_prop) (Function.eval a ⁻¹' V)) := by
    have := (h.scale a).commute h.invariant_map (fun _ => rfl) i V
    rw [Label.map_apply _ m] at this; rwa [Label.map_apply _ (measurable_pi_apply a m)]
  exact ⟨key m, key m.compl⟩

abbrev heights (g : Label K₁ (Matrix Unit Unit ℂ)) : Label K₁ ℝ := g.map fun m => (m () ()).re

theorem Labelled.map_entry [DecidableEq σ] (h : z.Labelled u g) {y₁ : FlatSheafReading Unit F₁} {π₁ : E →+ E₁} {g₁ f₁ f₂ l r j} (h₁ : y₁.Labelled (π₁ u) g₁)
    (p : F.IsProduct F₁ F₂ f₁ f₂ l r) (e₁ : ∀ x i, f₁ x i = π₁ (x i)) (i : ∀ {G}, y₁.Invariant G → z.Invariant (l G)) (e : z.Extends y₁ l fun _ => j) :
    g.map (fun m => (m j j).re) = (heights g₁).image l := by
  have := p.scalars_left
  have s := h₁.scale_left (y := z) p e₁ i (e.point 1 0 (a := 1) (b := Pi.single j 1) (by simp [M.row, Pi.single_apply]) .pencil)
  have := (h.scale _).label_unique (η' := (g₁.map (rowHeight 1)).image l) h.invariant_map (fun _ => i (h₁.invariant_map _)) (fun _ => rfl)
    (congrFun (s.unique (h.scale _)))
  convert this using 3 <;> simp [funext_iff, rowHeight, Pi.single_apply, apply_ite, ite_mul]

end FlatSheafReading

structure Factored (F : FlatSheaf k (Fin 2 → E) K) (y₁ : FlatSheafReading Unit F₁) (y₂ : FlatSheafReading Unit F₂) (l : Emb K₁ K) (r : Emb K₂ K) (u : E)
    (η₁ : Label K₁ ℝ) (η₂ : Label K₂ ℝ) (b : Label K₂ Prop) where
  z : FlatSheafReading (Fin 2) F
  J : Label K (Matrix (Fin 2) (Fin 2) ℂ × Prop)
  product : ∃ f₁ f₂, F.IsProduct F₁ F₂ f₁ f₂ l r
  left : z.Extends y₁ l fun _ => 0
  right : z.Extends y₂ r fun _ => 1
  labelled : z.Labelled u (J.map Prod.fst)
  invariant (B) : z.Invariant (J B)
  event : J.map Prod.snd = b.image r
  fst : J.map (fun m => (m.1 0 0).re) = η₁.image l
  snd : J.map (fun m => (m.1 1 1).re) = η₂.image r

variable {y₁ : FlatSheafReading Unit F₁} {y₂ : FlatSheafReading Unit F₂} {l : Emb K₁ K} {r : Emb K₂ K} {u : E} {η₁ : Label K₁ ℝ} {η₂ : Label K₂ ℝ} {b : Label K₂ Prop}

namespace Factored
local instance : StandardBorelSpace (Matrix σ σ ℂ) := inferInstanceAs (StandardBorelSpace (σ → σ → ℂ))

section
variable {f₁ f₂} (p : F.IsProduct F₁ F₂ f₁ f₂ l r) {z : FlatSheafReading (Fin 2) F} (x₁ : z.Extends y₁ l fun _ => 0) (x₂ : z.Extends y₂ r fun _ => 1)
include p x₁ x₂

theorem invariant_left {G} (h : y₁.Invariant G) : z.Invariant (l G) :=
  h.left p fun H => Prod.forall.2 fun i => Fin.forall_fin_two.2 ⟨.inl ⟨(i, ()), x₁ H i ()⟩, .inr ⟨_, x₂ H i ()⟩⟩

theorem invariant_right {G} (h : y₂.Invariant G) : z.Invariant (r G) :=
  h.left p.symm fun H => Prod.forall.2 fun i => Fin.forall_fin_two.2 ⟨.inr ⟨_, x₁ H i ()⟩, .inl ⟨(i, ()), x₂ H i ()⟩⟩

def of {π₁ : E →+ E₁} {π₂ : E →+ E₂} {g₁ g₂} (h₁ : y₁.Labelled (π₁ u) g₁) (h₂ : y₂.Labelled (π₂ u) g₂) (e₁ : ∀ x i, f₁ x i = π₁ (x i))
    (e₂ : ∀ x i, f₂ x i = π₂ (x i)) {J : Label K (_ × Prop)} (h : z.Labelled u (J.map Prod.fst)) (i : ∀ B, y₂.Invariant (b B)) (e : J.map Prod.snd = b.image r) :
    Factored F y₁ y₂ l r u (FlatSheafReading.heights g₁) (FlatSheafReading.heights g₂) b :=
  ⟨z, J, ⟨_, _, p⟩, x₁, x₂, h, FlatSheafReading.invariant_joint h.invariant fun B => e ▸ invariant_right p x₁ x₂ (i B), e,
    by simpa using h.map_entry h₁ p e₁ (invariant_left p x₁ x₂) x₁, by simpa using h.map_entry h₂ p.symm e₂ (invariant_right p x₁ x₂) x₂⟩

end

theorem nonempty [FiniteDimensional ℝ E] [S.Growth] {f₁ f₂} (p : F.IsProduct F₁ F₂ f₁ f₂ l r) (flat : F.IsFlat) {π₁ : E →+ E₁} {π₂ : E →+ E₂} {g₁ g₂}
    (h₁ : y₁.Labelled (π₁ u) g₁) (h₂ : y₂.Labelled (π₂ u) g₂) (e₁ : ∀ x i, f₁ x i = π₁ (x i)) (e₂ : ∀ x i, f₂ x i = π₂ (x i)) (i : ∀ B, y₂.Invariant (b B)) :
    Nonempty (Factored F y₁ y₂ l r u (FlatSheafReading.heights g₁) (FlatSheafReading.heights g₂) b) := by
  obtain ⟨y, g, h, a₁, a₂, -⟩ := h₁.exists_prod h₂ flat p e₁ e₂
  let e : Fin 2 → Unit ⊕ Unit := ![.inl (), .inr ()]
  obtain ⟨_, h⟩ := h.rows (.of fun j => Pi.single (e j) 1)
  have x (H i j) : ((y.rows (.of fun j => Pi.single (e j) 1)).div H fun p => line (p (i, j))) = y.div H fun p => line (p (i, e j)) :=
    by rw [FlatSheafReading.rows, Divisible.map_div, LPoint.map_apply _ _ (Subbundle.line.comp _)]; simp [M.row, Pi.single_apply, -Fintype.sum_sum_type]
  have x₁ : FlatSheafReading.Extends _ y₁ l fun _ => (0 : Fin 2) := fun H i _ => (x H i 0).trans (a₁ H i ())
  have x₂ : FlatSheafReading.Extends _ y₂ r fun _ => (1 : Fin 2) := fun H i _ => (x H i 1).trans (a₂ H i ())
  obtain ⟨J, a, c⟩ := (h.commute_invariant (w := b.image r) fun B => invariant_right p x₁ x₂ (i B)).symm.exists_pair
  exact ⟨.of p x₁ x₂ h₁ h₂ e₁ e₂ (a ▸ h) i c⟩

abbrev Space := (Matrix (Fin 2) (Fin 2) ℂ × Prop) × Chern

def Space.event (C : ℝ) : Set Space := {ω | ω.1.2} ∩ {ω | (ω.1.1 1 1).re ≤ C}

theorem Space.measurable_event (C) : MeasurableSet (Space.event C) :=
  .inter (measurableSet_setOfPred.2 (by fun_prop)) (measurableSet_le (by fun_prop) (by fun_prop))

variable (A : Factored F y₁ y₂ l r u η₁ η₂ b)

theorem integral_first (C : ℝ) : let B : Set (Matrix _ _ ℂ × Prop) := {m | m.2} ∩ {m | (m.1 1 1).re ≤ C}
    ∫ m in B, (m.1 0 0).re ∂A.J.law = (∫ t, t ∂η₁.law) * rk (b {p | p} ⊓ η₂ (.Iic C)) ∧ A.J.law.real B = rk (b {p | p} ⊓ η₂ (.Iic C)) := by
  intro B
  have m₁ : MeasurableSet {m : Matrix (Fin 2) (Fin 2) ℂ × Prop | m.2} := measurableSet_setOfPred.2 (by fun_prop)
  have m₂ : MeasurableSet {m : Matrix (Fin 2) (Fin 2) ℂ × Prop | (m.1 1 1).re ≤ C} := measurableSet_le (by fun_prop) (by fun_prop)
  have c : Measurable fun m : Matrix (Fin 2) (Fin 2) ℂ × Prop => (m.1 0 0).re := by fun_prop
  have e : A.J B = r (b {p | p} ⊓ η₂ (.Iic C)) := by
    rw [A.J.inter m₁ m₂, Hom.map_inf]
    exact congrArg₂ _ ((A.J.map_apply .of_discrete).symm.trans congr($(A.event) {p | p})) ((A.J.map_apply measurableSet_Iic).symm.trans congr($(A.snd) (.Iic C)))
  have n : A.J.law.real B = rk (b {p | p} ⊓ η₂ (.Iic C)) := by rw [← r.rk_eq, ← e, A.J.rk_eq (m₁.inter m₂)]
  have : (A.J.law.restrict B).map (fun m => (m.1 0 0).re) = A.J.law B • η₁.law := Measure.ext fun V m => by
    rw [Measure.map_apply c m, Measure.restrict_apply (c m), Measure.smul_apply, smul_eq_mul, mul_comm,
      ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness), ENNReal.toReal_mul]
    simp only [← measureReal_def]
    rw [n, ← η₁.rk_eq m, ← A.J.rk_eq ((c m).inter (m₁.inter m₂)), A.J.inter (c m) (m₁.inter m₂), e, ← A.J.map_apply (m := c) m, A.fst]
    exact A.product.choose_spec.choose_spec.rk_events ..
  refine ⟨(integral_map c.aemeasurable aestronglyMeasurable_id).symm.trans ?_, n⟩
  rw [this, integral_smul_measure, ← n, mul_comm]; rfl

structure Joint (g : Label K₁ Chern) where
  Λ : Label K Space
  fst : Λ.map Prod.fst = A.J
  snd : Λ.map Prod.snd = g.image l
  invariant (B) : A.z.Invariant (Λ B)

theorem nonempty_joint {g : Label K₁ Chern} (c : ∀ X : K.Sub Unit, (g.image l).Inv X) (i : ∀ B, A.z.Invariant (g.image l B)) : Nonempty (A.Joint g) :=
  let ⟨Λ, a, b⟩ := (Label.Commute.symm (u := g.image l) (v := A.J) fun _ => c _).exists_pair
  ⟨Λ, a, b, FlatSheafReading.invariant_joint (a ▸ A.invariant) (b ▸ i)⟩

namespace Joint
variable {A} {g : Label K₁ Chern} (j : A.Joint g) {e : S.N} (flat : F.IsFlat) (mul : Probe.mul u e = u) {N : Submodule ℝ S.N} [IsProbeSpace N] (mem : e ∈ N)
  (G : F.AllSections (Pi.single 0 u) N) {V : Set ℝ} {B : Set Chern} (C : ℝ)

theorem height₁ : j.Λ.map (fun ω => (ω.1.1 0 0).re) = η₁.image l := by simp [← A.fst, ← j.fst]
theorem height₂ : j.Λ.map (fun ω => (ω.1.1 1 1).re) = η₂.image r := by simp [← A.snd, ← j.fst]
theorem apply₁ (m : MeasurableSet V) : j.Λ {ω | (ω.1.1 0 0).re ∈ V} = l (η₁ V) := (j.Λ.map_apply m).symm.trans congr($(j.height₁) V)
theorem apply₂ (m : MeasurableSet V) : j.Λ {ω | (ω.1.1 1 1).re ∈ V} = r (η₂ V) := (j.Λ.map_apply m).symm.trans congr($(j.height₂) V)
theorem apply_chern (m : MeasurableSet B) : j.Λ (Prod.snd ⁻¹' B) = l (g B) := (j.Λ.map_apply m).symm.trans congr($(j.snd) B)

theorem apply_event : j.Λ (Space.event C) = r (b {p | p} ⊓ η₂ (.Iic C)) := by
  have : j.Λ.map (·.1.2) = b.image r := by simp [← A.event, ← j.fst]
  rw [Space.event, j.Λ.inter (measurableSet_setOfPred.2 (by fun_prop)) (measurableSet_le (by fun_prop) (by fun_prop)), Hom.map_inf]
  exact congrArg₂ _ ((j.Λ.map_apply .of_discrete).symm.trans congr($this {p | p})) (j.apply₂ measurableSet_Iic)

open FlatSheaf.IsProduct in
@[reducible] def pair (i₁ : ∀ V, y₁.Invariant (η₁ V)) (i₂ : ∀ V, y₂.Invariant (η₂ V)) : Pair F e Space where
  flat := flat
  z := A.z
  u := u
  mul_u := mul
  N := N
  mem := mem
  sections := G
  Λ := j.Λ
  invariant := j.invariant
  gram ω := ω.1.1
  measurable := by fun_prop
  labelled := by simpa [← j.fst] using A.labelled
  apart := let ⟨_, _, p⟩ := A.product
    ⟨![factor F₁ l, factor F₂ r], p.independent_factors, Fin.forall_fin_two.2
      ⟨⟨fun H i => ⟨_, y₁.fin_line H (i, ()), (A.left H i ()).symm⟩, fun V m => ⟨_, fun x => ((i₁ V).neutral x).1, (j.apply₁ m).symm⟩⟩,
        fun H i => ⟨_, y₂.fin_line H (i, ()), (A.right H i ()).symm⟩, fun V m => ⟨_, fun x => ((i₂ V).neutral x).1, (j.apply₂ m).symm⟩⟩⟩

def law : Measure ℝ := (j.Λ.law.restrict (Space.event C)).map fun ω => (ω.1.1 1 1).re

instance : IsFiniteMeasure (j.law C) := Measure.isFiniteMeasure_map ..

theorem law_apply (m : MeasurableSet V) : (j.law C).real V = rk (η₂ V ⊓ (b {p | p} ⊓ η₂ (.Iic C))) := by
  have k : Measurable fun ω : Space => (ω.1.1 1 1).re := by fun_prop
  rw [law, map_measureReal_apply k m, measureReal_restrict_apply (k m), ← j.Λ.rk_eq ((k m).inter (Space.measurable_event C))]
  change rk (j.Λ _) = _
  rw [j.Λ.inter (k m) (Space.measurable_event C), j.apply_event, Set.preimage, j.apply₂ m, ← Hom.map_inf, r.rk_eq]

theorem hasLaw (i₁ i₂) {ν : Measure ℝ} [IsFiniteMeasure ν] (h : ∀ V, MeasurableSet V → ν.real V = rk (η₂ V ⊓ (b {p | p} ⊓ η₂ (.Iic C)))) :
    (j.pair flat mul mem G i₁ i₂).HasLaw (Space.event C) Prod.snd g.law ν := by
  have k : Measurable fun ω : Space => (ω.1.1 1 1).re := by fun_prop
  have c := Space.measurable_event C
  refine ⟨c, measurable_snd, ⟨C, Set.forall_mem_image.2 fun _ m => m.2⟩, ‹_›, (Measure.prod_eq fun B V m n => ?_).symm⟩
  change (j.Λ.law.restrict _).map (fun ω => (ω.2, (ω.1.1 1 1).re)) _ = _
  rw [Measure.map_apply (by fun_prop) (m.prod n), Measure.restrict_apply' c, Set.mk_preimage_prod, Set.inter_assoc,
    ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness), ENNReal.toReal_mul]
  simp only [← measureReal_def]
  rw [h V n, ← g.rk_eq m, ← j.Λ.rk_eq ((measurable_snd m).inter ((k n).inter c))]
  change rk (j.Λ _) = _
  rw [j.Λ.inter (measurable_snd m) ((k n).inter c), j.Λ.inter (k n) c, j.apply_event, j.apply_chern m, Set.preimage, j.apply₂ n, ← Hom.map_inf]
  exact A.product.choose_spec.choose_spec.rk_events ..

theorem sheaf_eq (i₁ i₂ H) (m : MeasurableSet B) {P : _ → Submodule k (ι → k)} {T} (p : Subbundle P) (t : Subbundle T) :
    (j.pair flat mul mem G i₁ i₂).sheaf (Space.event C ∩ Prod.snd ⁻¹' B) H P T =
      (l (y₁.pull H P ⊓ (g B).pow ι)).tens (r (y₂.pull 1 T ⊓ (b {p | p} ⊓ η₂ (.Iic C)).pow _)) := by
  obtain ⟨_, _, _, _, -⟩ := A.product
  have a : (A.z.div H fun p => P fun i => p (i, 0)) = l (y₁.pull H P) := A.left.apply H (p.comp fun p i => p (i, ()))
  have c : (A.z.div 1 fun p => T fun i => p (i, 1)) = r (y₂.pull 1 T) := A.right.apply 1 (t.comp fun p i => p (i, ()))
  simp only [Pair.sheaf, a, c, j.Λ.inter (Space.measurable_event C) (measurable_snd m), j.apply_event, j.apply_chern m]
  generalize b _ ⊓ _ = X
  simp only [Hom.map_inf, Lax.map_pow, tens, left_inf, right_inf, pow_left, pow_right, pow_inf]; order

end Joint
end Factored
end GaussianFoundations.Points.Construction
