import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.TorusConjugation
import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.UnipotentDomain
import Gln.GaussianModel.Ramanujan.BaseChange.LocalHaarMeasure
import Gln.GaussianModel.Ramanujan.Automorphic.Generic.WhittakerCoefficient
import Mathlib.Probability.Independence.Basic

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Whittaker
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix
variable {n : ℕ} {E ι κ R : Type} [Field E] [NumberField E] [Fintype ι] [Fintype κ] [CommRing R]

theorem preserving_comp {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {e : κ → ι} (i : e.Injective) :
    MeasurePreserving (· ∘ e) (.pi fun _ => μ) (.pi fun _ => μ) :=
  ⟨by fun_prop, (((ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι => μ) fun _ => aemeasurable_id).precomp i).map_fun_eq_pi_map
    fun _ => (measurable_pi_apply _).aemeasurable).trans (congrArg _ (funext fun k => (measurePreserving_eval _ (e k)).map_eq))⟩

def stretch (t : Fin n → Eˣ) : (Above n → Adele E) ≃ᵐ (Above n → Adele E) :=
  .piCongrRight fun p => (Homeomorph.smul (GaussianFoundations.Ideles.diag (t p.1.1 / t p.1.2))).toMeasurableEquiv

theorem stretch_apply (t : Fin n → Eˣ) (y p) : stretch t y p = algebraMap E _ (t p.1.1 / t p.1.2 : Eˣ) * y p := rfl

theorem upper_stretch (t : Fin n → Eˣ) (y) : upper (stretch t y) * global (Lat.torus t) = global (Lat.torus t) * upper y := by
  have : (global (Lat.torus t)).1 = diagonal fun i => algebraMap E (Adele E) (t i) := diagonal_map (map_zero _)
  ext i j
  simp only [Units.val_mul, this, diagonal_mul, mul_diagonal, upper_apply, stretch_apply]
  split_ifs
  · rw [mul_right_comm, ← map_mul]; simp
  all_goals simp [*]

open Series in
theorem integral_stretch {f : (Above n → Adele E) → ℂ} (p : ∀ γ y, f (umul (rat γ) y) = f y) (t) :
    ∫ y, f (stretch t y) ∂cell E (Above n) = ∫ y, f y ∂cell E (Above n) := by
  have m (s : Eˣ) : MeasurePreserving (Homeomorph.smul (α := Adele E) (GaussianFoundations.Ideles.diag s)).toMeasurableEquiv := ⟨MeasurableEquiv.measurable _, Measure.ext fun t _ => by
    rw [MeasurableEquiv.map_apply]
    exact (congrArg volume (Set.preimage_smul (GaussianFoundations.Ideles.diag s) t)).trans (by rw [← map_inv, volume_smul, inorm_diag]; simp)⟩
  replace m : MeasurePreserving (stretch t) := volume_preserving_pi fun _ => m _
  have d : IsFundamentalDomain (Uni n E) (stretch t '' tile n E) := tile_left.image_of_equiv (stretch t).toEquiv m.symm.quasiMeasurePreserving
    (MulAction.toPerm (β := Above n → E) fun p : Above n => t p.1.1 / t p.1.2).symm fun γ y => by
      have (x : Above n → Adele E) : stretch t (umul x y) = umul (stretch t x) (stretch t y) := upper_injective (mul_right_cancel (b := global (Lat.torus t)) (by
        rw [upper_stretch, upper_unipotentMul, upper_unipotentMul, mul_assoc, upper_stretch, ← mul_assoc, ← mul_assoc, upper_stretch]))
      refine (this _).trans (congrArg (umul · _) (funext fun p => ?_))
      exact (map_mul (algebraMap E (Adele E)) ..).symm.trans (congrArg _ (Units.mul_inv_cancel_left ..))
  rw [cell_eq, ← m.setIntegral_image_emb (stretch t).measurableEmbedding]
  exact d.setIntegral_eq tile_left p

def tail (k : ℕ) (y : Above n → R) (p : Above n) : R := if k < p.1.2 then y p else 0

def splice (k : Fin n) (p : Above n) : Fin n ⊕ Above n := if p.1.2 = k then .inl p.1.1 else .inr p

variable {k l : Fin n}

theorem upper_tail (e : l.1 + 1 = k) (x : Fin n → R) (y) : upper (tail l (Sum.elim x y ∘ splice k)) = upper (tail k y) * column k x := by
  have : (upper (tail k y)).1 *ᵥ cut k x = 1 *ᵥ cut k x := funext fun i => by
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [upper_apply, tail, cut, Matrix.one_apply]; grind
  ext i j
  rw [Units.val_mul, column_val, mul_add, mul_one, mul_vecMulVec, this, one_mulVec]
  simp only [Matrix.add_apply, vecMulVec_apply, upper_apply, tail, cut, Pi.single_apply, Function.comp, splice, apply_ite (Sum.elim x y), Sum.elim_inl, Sum.elim_inr]
  grind

theorem simple_tail (e : l.1 + 1 = k) {c c' : ℕ → R} (h : ∀ j ≠ k.1, c' j = c j) (x : Fin n → R) (y) :
    simple (fun p => c' p.1.2 * tail l (Sum.elim x y ∘ splice k) p) = c' k * x l + simple fun p => c p.1.2 * tail k y p := by
  rw [← simple_unipotent e fun i _ => c' k * x i]
  simp only [simple, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p m => ?_
  have := (Finset.mem_filter.1 m).2
  simp only [entries, unipotent_apply, tail, Function.comp, splice, apply_ite (Sum.elim x y), Sum.elim_inl, Sum.elim_inr]
  grind

theorem exists_stage {φ : GA (n + 1) E → ℂ} (u : IsCuspForm φ) (k : Fin (n + 1)) : ∃ c : ℕ → Eˣ,
    Stage φ k fun g => ∫ y, φ (upper (tail k y) * g) * psi (-simple fun p => algebraMap E _ (c p.1.2) * tail k y p) ∂cell E (Above (n + 1)) := by
  induction k using Fin.reverseInduction with
  | last =>
    have (y : Above (n + 1) → Adele E) : tail n y = 0 := funext fun p => ite_eq_right (by omega)
    have s : Stage φ n φ := ⟨u.ne_zero, u.continuous, u.bounded, fun _ _ _ h => h, fun γ _ _ _ _ => u.left γ,
      fun r p l => (isCuspidal_iff u.continuous u.left).1 u.cuspidal r p (Nat.lt_succ_of_le l), by grind⟩
    exact ⟨1, by simpa [this, simple] using s⟩
  | cast k ih =>
    obtain ⟨c, s⟩ := ih
    obtain ⟨a, ne, s⟩ := s.step (l := k.castSucc) rfl
    let c' := Function.update c k.succ (.mk0 a ne)
    refine ⟨c', (congrArg _ (funext fun g => ?_)).mpr s⟩
    have t : Continuous (tail (n := n + 1) (R := Adele E) k.castSucc) := continuous_pi fun p => by unfold tail; split_ifs <;> fun_prop
    have i := integrable_cell ((u.continuous.comp' ((continuous_upper.comp' t).mul_const g)).fun_mul (continuous_coe_psi.comp'
      (continuous_simple.comp' (continuous_pi fun p => ((continuous_apply p).comp' t).const_mul (algebraMap E _ (c' p.1.2)))).fun_neg))
    have m : MeasurePreserving (fun p => Sum.elim p.1 p.2 ∘ splice k.succ) ((cell E _).prod (cell E _)) (cell E _) := by
      convert (preserving_comp (volume.restrict (domain E)) (e := splice k.succ) fun p q => by simp only [splice]; grind).comp
        (measurePreserving_sumPiEquivProdPi_symm _) using 1
      rfl
    rw [← m.map_eq, integral_map m.aemeasurable (m.map_eq.symm ▸ i.1)]
    refine (integral_prod _ (m.integrable_comp_of_integrable i)).trans (congrArg _ (funext fun x => ?_))
    rw [m.map_eq, ← integral_mul_const]
    refine congrArg _ (funext fun y => ?_)
    rw [Function.comp_apply, upper_tail (l := k.castSucc) rfl, simple_tail (l := k.castSucc) (c := fun j => algebraMap E _ (c j))
      (c' := fun j => algebraMap E _ (c' j)) rfl (by simp +contextual [c']), neg_add_rev, coe_psi_add, mul_assoc, mul_assoc]
    simp [c', dotProduct, Pi.single_apply, apply_ite (algebraMap E (Adele E))]

theorem whittaker_ne [NeZero n] {φ : GA n E → ℂ} (u : IsCuspForm φ) {a : E} (ne : a ≠ 0) : whittaker a φ ≠ 0 := fun z => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 (NeZero.pos n)
  obtain ⟨c, s⟩ := exists_stage u 0
  let t (j : Fin (n + 1)) := ∏ m ∈ .range (j + 1), Units.mk0 a ne / c m
  have (y : Above (n + 1) → Adele E) : tail (0 : Fin (n + 1)) y = y := funext fun p => ite_eq_left (Nat.zero_lt_of_lt p.2)
  refine s.ne_zero (funext fun g => .trans ?_ (congrFun z (global (Lat.torus t) * g)))
  refine .trans (congrArg _ (funext fun y => ?_)) (integral_stretch (fun γ y => ?_) t)
  · rw [this, ← mul_assoc, upper_stretch, mul_assoc, u.left, adeleClassCharacter_apply, mul_neg, simple, simple, Finset.mul_sum]
    congr 4
    refine Finset.sum_congr rfl fun p m => ?_
    rw [stretch_apply, ← mul_assoc, ← map_mul]
    simp only [t, ← (Finset.mem_filter.1 m).2, Finset.prod_range_succ _ (_ + 1), div_mul_cancel_left]
    simp [mul_div_cancel₀ _ ne, -map_div₀]
  · rw [upper_unipotentMul, mul_assoc, ← global_upper, u.left, simple_unipotentMul, simple_rat, neg_add, AddChar.map_add_eq_mul, ← map_neg, addChar_algebraMap_eq_one, one_mul]

end RamanujanBound.Change.Whittaker
