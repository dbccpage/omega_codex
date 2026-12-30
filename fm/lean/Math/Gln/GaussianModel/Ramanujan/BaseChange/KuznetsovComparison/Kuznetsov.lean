import Gln.GaussianModel.Ramanujan.BaseChange.KuznetsovComparison.ChangeOfAlgebra
import Gln.GaussianModel.Ramanujan.BaseChange.KuznetsovComparison.Unfolding
import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Compare
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
variable {n : ℕ} {E R : Type} [Field E] [NumberField E] [CommRing R] {u : Place E} {a : E} {F : GA n E → ℂ}

theorem move_pairs (y : Twice n → R) (X) : move (upper (pairs 0 y)).1 X = (lower fun p => y (.inr p)).1 * X * (upper fun p => y (.inl p)).1 := by
  rw [move_zero, coe_lower]
  refine congr($(?_)ᵀ * _ * $(?_)) <;> ext <;> simp only [Matrix.map_apply, upper_apply] <;> split_ifs <;>
    simp [pairs_apply, first, pair, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

def mirror : Equiv.Perm (Above n) := Function.Involutive.toPerm (fun p => ⟨(p.1.2.rev, p.1.1.rev), Fin.rev_lt_rev.2 p.2⟩) fun _ => by simp

theorem long_lower (y : Above n → R) : long * lower y = (upper fun p => y (mirror p)) * long := by
  ext i j : 2
  rw [Units.val_mul, Units.val_mul, long_mul, mul_long]
  simp [coe_lower, upper_apply, mirror, Fin.lt_rev_iff (i := j), ← Fin.rev_eq_iff (i := j), eq_comm (a := i)]

theorem simple_mirror (y : Above n → R) : (simple fun p => y (mirror p)) = simple y :=
  Finset.sum_equiv mirror (fun p => by simp [mirror]; omega) fun _ _ => rfl

theorem map_point (y : Twice n → E) (t : Fin n → Eˣ) :
    global (point (y, t)) = point (rat y, fun i => GaussianFoundations.Ideles.diag (t i)) := Units.ext <| by
  rw [coe_point]; exact (congrArg (Matrix.map · _) (coe_point _)).trans (map_form (algebraMap E (Adele E)) ..)

theorem long_point (y : Twice n → R) (t) :
    long * point (y, t) = (upper fun p => y (.inr (mirror p))) * (long * point (0, t)) * upper fun p => y (.inl p) := by
  simp [point, ← mul_assoc, long_lower, ← Pi.zero_def]

def term (a : E) (F : GA n E → ℂ) (g : GA n E) (y : (Above n → Adele E) × (Above n → Adele E)) : ℂ :=
  F (upper y.2 * g * upper y.1) * adeleClassCharacter a (-simple y.2) * adeleClassCharacter a (-simple y.1)

theorem continuous_term (c : Continuous F) (g) : Continuous (term a F g) :=
  have w : Continuous fun y : Above n → Adele E => adeleClassCharacter a (-simple y) := continuous_additiveCharacter₆.comp continuous_simple.neg
  have k : Continuous (upper : _ → GA n E) := continuous_upper
  ((c.comp ((k.snd'.mul_const g).mul k.fst')).mul w.snd').mul w.fst'

theorem finite_term (k : HasCompactSupport F) {K} (k' : IsCompact K) : {γ | ∃ y ∈ K, term a F (global γ) y ≠ 0}.Finite :=
  (finite_global ((k'.prod k).image (f := fun p => (upper p.1.2)⁻¹ * p.2 * (upper p.1.1)⁻¹) (by fun_prop))).subset fun γ ⟨y, m, h⟩ =>
    ⟨(y, _), ⟨m, subset_closure (left_ne_zero_of_mul (left_ne_zero_of_mul h))⟩, by simp only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left]⟩

def halves (R : Type) : (Twice n → R) ≃ (Above n → R) × (Above n → R) :=
  (Equiv.sumArrowEquivProdArrow ..).trans (.prodCongr (.refl _) (.arrowCongr mirror.symm (.refl _)))

theorem halves_mul (y : Twice n → R) (g : GL (Fin n) R) :
    upper (halves R y).2 * g * upper (halves R y).1 = long * ((lower fun p => y (.inr p)) * (long * g) * upper fun p => y (.inl p)) := by
  rw [← mul_assoc, ← mul_assoc, long_lower, mul_assoc _ long, long_long_mul]; rfl

theorem cell_sides {S : Type} [CommRing S] (f : R →+* S) (y : Twice n → R) (g : GL (Fin n) R) :
    Cell 0 (((lower fun p => y (.inr p)) * g * upper fun p => y (.inl p)).1.map f) ↔ Cell 0 (g.1.map f) := by
  rw [Units.val_mul, Units.val_mul, ← move_pairs, map_move_upper f (map_zero _), cell_move]

theorem integrable_ae {Y : Type} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ] {K : Set Y}
    (k : IsCompact K) (ae : ∀ᵐ y ∂μ, y ∈ K) {f : Y → ℂ} (c : Continuous f) : Integrable f μ :=
  Measure.restrict_eq_self_of_ae_mem ae ▸ c.continuousOn.integrableOn_compact k

variable {Φ : Matrix (Fin n) (Fin n) (Adele E) → ℂ} (e : ∀ g : GA n E, F (long * g) = Φ g.1)
include e

theorem exists_point (o : ∀ X, Φ X ≠ 0 → Cell 0 (X.map (ev u))) {γ y} (h : term a F (global γ) y ≠ 0) : ∃ p, point p = long * γ := by
  have h := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  obtain ⟨y, rfl⟩ := (halves _).surjective y
  rw [halves_mul, e] at h
  have h := o _ h
  rw [cell_sides, ← map_long (algebraMap E (Adele E)), ← map_mul, ← map_zero (algebraMap E (Loc u))] at h
  have x : (global (long * γ)).1.map (ev u) = (long * γ).1.map (algebraMap E (Loc u)) := Matrix.ext fun i j => ev_algebraMap u _
  rw [x, cell_map, ← mem_range_chart] at h
  exact h.imp fun p x => Units.ext ((coe_point p).trans x)

theorem integral_term (t : Fin n → Eˣ) : ∫ y, term a F (long * point (0, fun i => GaussianFoundations.Ideles.diag (t i))) y ∂volume.prod volume = total a 0 Φ t := by
  have m := ((MeasurePreserving.id volume).prod (volume_preserving_arrowCongr' mirror.symm (.refl (Adele E)) (.id _))).comp
    (volume_measurePreserving_sumPiEquivProdPi fun _ : Twice n => Adele E)
  rw [← m.integral_comp ((MeasurableEmbedding.id.prodMap (MeasurableEquiv.measurableEmbedding _)).comp (MeasurableEquiv.measurableEmbedding _))]
  refine congrArg _ (funext fun y => ?_)
  change F ((upper fun p => y (.inr (mirror p))) * _ * upper fun p => y (.inl p)) * adeleClassCharacter a (-simple fun p => y (.inr (mirror p))) *
    adeleClassCharacter a (-simple fun p => y (.inl p)) = _
  rw [← long_point, e, coe_point, simple_mirror fun p => y (.inr p), mul_assoc, ← AddChar.map_add_eq_mul, ← neg_add_rev, simple, simple,
    ← Finset.sum_add_distrib, orbit, map_zero]
  rfl

theorem kuznetsov (c : Continuous F) (k : HasCompactSupport F) (o : ∀ X, Φ X ≠ 0 → Cell 0 (X.map (ev u))) :
    whittaker a (poincare a F) 1 = ∑' t, total a 0 Φ t := by
  have := countable E
  obtain ⟨K, k', ae⟩ := cell_compact n E
  replace ae : ∀ᵐ y ∂(cell E (Above n)).prod (cell E (Above n)), y ∈ K ×ˢ K :=
    (Measure.quasiMeasurePreserving_fst.ae ae).and (Measure.quasiMeasurePreserving_snd.ae ae)
  have i (γ) := integrable_ae (k'.prod k') ae (continuous_term (a := a) c (global γ))
  have fin := finite_term (a := a) k (k'.prod k')
  trans ∫ y, ∑' γ, term a F (global γ) y ∂(cell E (Above n)).prod (cell E (Above n))
  · rw [integral_prod _ (integrable_finite i ae fin)]
    simp only [whittaker, poincare_eq c k, mul_one, term, tsum_mul_right, integral_mul_const]
  simp only [← integral_term e]
  refine integral_unfold (Γ := (Above n → E) × (Above n → E)) (τ := fun γ => Prod.map (umul (rat γ.1)) (umul · (rat γ.2)))
    (fun γ => (unipotentMulLeft _).measurableEmbedding.prodMap (unipotentMulRight _).measurableEmbedding) ?_ i ae fin
    (fun p => long * point ((halves E).symm p.2, p.1)) (fun p q h => ?_) (fun γ y h => ?_) fun t γ y => ?_
  · nth_rw 1 [← sum_cell_left, ← sum_cell_right, Measure.prod_sum]
    exact congrArg _ (funext fun γ => (Measure.map_prod_map _ _ (measurePreserving_unipotentMul_left _).measurable (measurePreserving_unipotentMul_right _).measurable).symm)
  · have := congrArg Units.val (mul_left_cancel h)
    rw [coe_point, coe_point] at this
    have := chart_injective _ this
    exact Prod.ext congr($this.2) ((halves E).symm.injective congr($this.1))
  · obtain ⟨p, x⟩ := exists_point e o h
    exact ⟨(p.2, halves E p.1), by simp [x]⟩
  obtain ⟨γ, rfl⟩ := (halves _).surjective γ
  simp only [term, Equiv.symm_apply_apply, map_mul, map_long, map_point, Prod.map, upper_unipotentMul, Series.addChar_neg_simple_rat_mul, Series.waveRightInvariant]
  rw [long_point]; simp only [mul_assoc]; rfl

end RamanujanBound.Change.Compare
