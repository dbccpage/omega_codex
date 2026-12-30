import Gln.Reciprocity.AllWeights.Schemes.IntegralModels.ProjectiveModel
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.IntegralCohomologyFunctor
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.DirectImage
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.GysinClasses
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.BaerLinearForms
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.AdicCohomology

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

theorem cohomology_finite_of_smooth_proper {κ : Type} [Field κ] [IsAlgClosed κ] [CharZero κ] {X : Scheme.{0}} {f : X ⟶ UnitarySimilitudeShimura.Sp κ} {d : ℕ} (h : UnitarySimilitudeShimura.SP d f) :
    EtaleCohomologyTheory.AllFin p X := by
  have hl : (p : κ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  intro n i
  cases n with
  | zero =>
    have := EtaleCohomologyTheory.TorsionEtaleCohomology.sub_zero (l := p) (X := X) i
    exact _root_.Finite.of_subsingleton
  | succ n =>
    have := (EtaleCohomologyTheory.good_of_smoothProper (l := p) hl.isUnit h n).finite hl (i : ℤ)
    exact _root_.Finite.of_equiv _ (EtaleCohomologyTheory.levelCohomologyEquiv (l := p) X (n + 1) i).symm.toEquiv

theorem IsModel.sp {d N : ℕ} {X : Scheme.{0}} {f : X ⟶ Spec (.of ℤ_[p])} (h : IsModel d N f) {κ : Type} [CommRing κ] {φ : ℤ_[p] →+* κ}
    (j : ℚ_[p] →+* κ) (hj : j.comp (algebraMap ℤ_[p] ℚ_[p]) = φ) : UnitarySimilitudeShimura.SP d (pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ φ)) := by
  obtain ⟨e, _, he⟩ := h.closed
  have hp : EtaleCohomologyTheory.IsProj f := ⟨N, e, inferInstance, he⟩
  exact ⟨(smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback (isPullback_along (f := f) hj) h.smooth,
    EtaleCohomologyTheory.IsProj.bc hp φ (IsPullback.of_hasPullback f (UnitarySimilitudeShimura.spectrumMap₂ φ))⟩

theorem val_smul {H : Type} [AddCommGroup H] [Module ℤ_[p] H] {n : ℕ} (h : H) (kill : (p : ℤ_[p]) ^ n • h = 0) (a : ℕ) :
    (a : ZMod (p ^ n)).val • h = (a : ℤ_[p]) • h := by
  rw [Nat.cast_smul_eq_nsmul, ZMod.val_natCast]
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at kill
  conv_rhs => rw [← Nat.mod_add_div' a (p ^ n), add_smul, mul_smul, kill, smul_zero, add_zero]

theorem exists_dual {κ : Type} [Field κ] [IsAlgClosed κ] [CharZero κ] {X P : Scheme.{0}} {π : P ⟶ UnitarySimilitudeShimura.Sp κ} {N : ℕ} (sp : UnitarySimilitudeShimura.SP N π)
    [ConnectedSpace P] (ι : X ⟶ P) [IsClosedImmersion ι] (fin : EtaleCohomologyTheory.AllFin p X) {i r : ℕ} (x : Fin r → EtaleCohomologyTheory.IntegralAdicCohomology p X i)
    (li : LinearIndependent ℤ_[p] x) : ∃ m : ℕ, ∀ (n : ℕ) (h : PerfectRingCohomology.EtaleCohomologyModPower p P (N + N) n) (a : Fin r),
      ∃ (j : ℕ) (hij : i + j = N + N) (y : Fin r → Ext (EtaleCohomologyTheory.one ℤ_[p] P) (DirectImageZModPow p ι n) i) (v : Ext (DirectImageZModPow p ι n) (cZ p P n) j),
        (∀ l, restrictDirectImageClass ι n (y l) = (x l).1 n) ∧ ∀ l, (y l).comp v hij = (if l = a then (p : ℤ_[p]) ^ m else 0) • h := by
  have := fin.fg i
  obtain ⟨m, hm⟩ := exists_forms (H := fun n => EtaleCohomologyTheory.TorsionEtaleCohomology p X n i) (fun n => AddMonoidHom.mk' (fun z : EtaleCohomologyTheory.IntegralAdicCohomology p X i => z.1 n) fun _ _ => rfl)
    (fun n y => by rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]; exact EtaleCohomologyTheory.TorsionEtaleCohomology.pow_smul n i y) (fin.ker i) x li
  refine ⟨m, fun n h a => ?_⟩
  have zero (n : ℕ) : restrictDirectImageClass (p := p) ι n (i := i) 0 = 0 := map_zero (AddMonoidHom.mk' _ (restrictDirectImageClass_add ι n))
  have hi : i ≤ N + N := not_lt.1 fun hi => li.ne_zero a (Subtype.ext (funext fun n => by
    obtain ⟨B', ⟨e⟩⟩ := exists_directImage_iso_restrictScalars (p := p) ι n
    obtain ⟨y, hy⟩ := restrictDirectImageClass_surjective ι n i ((x a).1 n)
    exact hy.symm.trans ((congrArg _ (eq_zero_of_lt sp e hi y)).trans (zero n))))
  obtain ⟨j, hij⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨B', ⟨e⟩⟩ := exists_directImage_iso_restrictScalars (p := p) ι n
  obtain ⟨l, hl⟩ := hm n a
  obtain ⟨v, hv⟩ := exists_gysin sp e hij.symm (l.comp (AddMonoidHom.mk' _ (restrictDirectImageClass_add ι n))) h
  choose y hy using fun b => restrictDirectImageClass_surjective ι n i ((x b).1 n)
  refine ⟨j, hij.symm, y, v, hy, fun b => (hv (y b)).trans ?_⟩
  have e1 : l.comp (AddMonoidHom.mk' _ (restrictDirectImageClass_add ι n)) (y b) = ((if b = a then p ^ m else 0 : ℕ) : ZMod (p ^ n)) :=
    (congrArg l (hy b)).trans ((hl b).trans (by split_ifs <;> simp))
  rw [e1, val_smul h (EtaleCohomologyTheory.TorsionEtaleCohomology.pow_smul n _ h)]
  split_ifs <;> simp

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
