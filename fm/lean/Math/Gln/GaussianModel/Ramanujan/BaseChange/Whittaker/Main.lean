import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.NormsToLattices
import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.Bruhat
import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.GlobalCoefficient
import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.WhittakerRepresentation

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open Whittaker (isWhittakerEquivariant_rep dual norm_unif)
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {a : E} {ψ : AddChar (Loc v) ℂ} {W : GL (Fin n) (Loc v) → ℂ}

theorem IsWhittaker.eq_zero (w : IsWhittaker ψ W) (s : SelfDual ψ) (z : ∀ h m, atOne (v.adicCompletionIntegers E) h m W = 0) : W = 0 :=
  funext fun g => (w.spherical.rep g).symm.trans (congrFun ((isWhittakerEquivariant_rep w).eq_zero (dual s) fun h m => by simpa [atOne_apply] using z h (-m)) _)

theorem IsWhittaker.eq_zero_of_deep (w : IsWhittaker ψ W) (s : SelfDual ψ)
    (fin : FiniteDimensional ℂ (Submodule.span ℂ (.range fun (h : Hecke n) g => atOne (v.adicCompletionIntegers E) h 0 fun x => W (g * x))))
    {ε : ℝ} (p : 0 < ε) (z : ∀ t, Deep ε t → W (Lat.torus t) = 0) : W = 0 := by
  have lt := inv_lt_one_of_one_lt₀ (one_lt_pnorm' v)
  have pos := inv_pos.2 (pnorm_pos v)
  obtain ⟨N, l⟩ := exists_pow_lt_of_lt_one p lt
  refine funext fun g => (w.spherical.rep g).symm.trans (congrFun ((isWhittakerEquivariant_rep w).eq_zero_of_deep (dual s) ?_ (N := N) fun μ d =>
    (w.spherical.rep _).trans (z _ fun i j q => ?_)) _)
  · refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ (.range fun (h : Hecke n) g => atOne (v.adicCompletionIntegers E) h 0 fun x => W (g * x))).map
      (LinearMap.funLeft ℂ ℂ Lat.rep)) (Submodule.span_le.2 (Set.range_subset_iff.2 fun h => ⟨_, Submodule.subset_span ⟨h, rfl⟩, funext fun A => ?_⟩))
    simp [w.spherical.atOne_eq]
  · simp only [Units.val_zpow_eq_zpow_val, norm_zpow, norm_unif]
    grw [← l, ← zpow_natCast, ← zpow_add₀ pos.ne']
    exact zpow_le_zpow_right_of_le_one₀ pos lt.le (by linarith [d i j q])

theorem exists_whittaker_ne [NeZero n] {φ : GA n E → ℂ} {α} (c : IsCuspForm φ) (s : HasSatake v φ α) (ne : a ≠ 0) (d : SelfDual (localAdditiveCharacter₂ a v)) :
    ∃ g, comp v g = 1 ∧ whittaker a φ g ≠ 0 := by
  by_contra! z
  refine Whittaker.whittaker_ne c ne (funext fun g => ?_)
  obtain ⟨g, x, e, rfl⟩ : ∃ g' x, comp v g' = 1 ∧ g' * matrixAt v x = g := ⟨g * (matrixAt v (comp v g))⁻¹, comp v g, by simp⟩
  have w : IsWhittaker (localAdditiveCharacter₂ a v) fun x => whittaker a φ (g * matrixAt v x) := ⟨fun y x => by
    have : matrixAt v (upper y) = upper fun p => adeleAt v (y p) := by
      refine Units.ext (Matrix.ext fun i j => ?_)
      rw [matrixAt_apply]
      obtain l | rfl | l := lt_trichotomy i j
      exacts [by simp [upper_apply, l, l.ne], by simp, by simp [upper_of_lt _ l, l.ne']]
    rw [map_mul, (commute_matrixAt e _).left_comm, this, whittaker_upper c.left, waveAt_apply, simple, simple, map_sum (adeleAt v)],
    spherical_iff.1 (fun k m g => by simp only [whittaker, ← mul_assoc, s.1 k m]) g⟩
  have eig (h) : act _ h (fun A : LatAt n v => whittaker a φ (g * matrixAt v A.rep)) = value α h • fun A => whittaker a φ (g * matrixAt v A.rep) := funext fun A => by
    obtain ⟨t, k, p, -⟩ := exists_sum h 0 (v.adicCompletionIntegers E) (Loc v)
    have := w.spherical.atOne_eq (h := h) (m := 0) A.rep
    rw [Lat.rep_smul, neg_zero, Lat.scale_zero] at this
    rw [← this, p]
    simp only [Pi.smul_apply, smul_eq_mul, whittaker, ← integral_const_mul]
    rw [← integral_finsetSum _ fun x _ => (integrable_cell ((c.continuous.comp' (continuous_upper.mul_const _)).fun_mul
      (continuous_additiveCharacter₆.comp' continuous_simple.fun_neg))).const_mul _]
    have (g : GA n E) := (p _).symm.trans (congrFun (hecke_satake (h := h) s) g)
    simp only [map_mul, ← mul_assoc, ← Finset.sum_mul, this, Pi.smul_apply, smul_eq_mul]
  refine congrFun (w.eq_zero d fun h m => ?_) x
  rw [atOne_apply, eig]
  refine mul_eq_zero_of_right _ ?_
  have (m : ℤ) := congrFun (eig (gen n n)) ((Lat.std _ _ n).scale m)
  simp only [act_gen, step_apply, Lat.down_top, Finset.sum_singleton, Nat.sub_self, mul_zero, pow_zero, inv_one, one_mul, Lat.scale_scale, value_gen, esym_last,
    Pi.smul_apply] at this
  induction -m using Int.induction_on with
  | zero => simpa [z g e] using w.spherical.rep 1
  | succ m ih => exact (this _).trans (mul_eq_zero_of_right _ ih)
  | pred m ih => exact eq_zero_of_ne_zero_of_mul_left_eq_zero (Finset.prod_ne_zero_iff.2 fun i _ => satake_ne_zero c s i) ((this _).symm.trans (by simpa using ih))

end RamanujanBound.Change
