import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.LocallyConstantFunctions
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.ComparisonMap
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.SectionExtension

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.ClosedImmersionTensor

variable {p : ℕ} [Fact p.Prime] {k n : ℕ}

theorem mk_eq_zero (c : PerfectTestObject p) (w : WittVector p c.T) : AA.mk c k n w = 0 ↔ w ∈ WittIdealKerThetaPowSupPPow c k n := Ideal.Quotient.eq_zero_iff_mem

theorem locallyConstantToPeriod_one (c : PerfectTestObject p) : lcA c k n (LocallyConstant.const _ 1) = 1 := by
  have h : ((p ^ n : ℕ) : AA c k n) = 0 := by
    rw [← map_natCast (AA.mk c k n), mk_eq_zero, Nat.cast_pow]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  exact (PerfectTestObject.lc_eq fun _ => PerfectTestObject.Near.refl _).trans (cast_val_one h)

variable {h : PerfectTestObject p ⥤ Type} {E : Fab h.Elements} {c c' : h.Elements}

theorem constantToPeriodSheaf_one (c : h.Elements) :
    ((uA h k n).app c).hom (ULift.up (LocallyConstant.const (PrimeSpectrum c.1.A) (1 : ZMod (p ^ n)))) = ULift.up (1 : AA c.1 k n) :=
  congrArg ULift.up (locallyConstantToPeriod_one c.1)

theorem van (hk : 0 < k) {ε : c.1.T} (i : IsIdempotentElem ε) {m : E.obj c}
    (hm : ∀ (d : h.Elements) (v : c ⟶ d), v.1.g (c.1.sh ε) = 1 → (E.map v).hom m = 0) :
    Van (WittModKerThetaPowOver h k) E (WittModKerThetaPow.mk c.1 k (WittVector.teichmuller p ε)) m :=
  ⟨(i.map (WittVector.teichmuller p)).map (WittModKerThetaPow.mk c.1 k),
    fun d v hv => hm d v ((WittModKerThetaPow.map_eq_one hk v.1 i).2.2 ((WittModKerThetaPow.map_eq_one hk v.1 i).1.1 hv))⟩

theorem bijective_tensor_periodRing_map (hk : 0 < k) (𝒯 : Tens (WittModKerThetaPowOver h k)) (u : c ⟶ c') (o : E.obj c) {N : AddCommGrpCat.{1}}
    (l : (𝒯.T.obj E).obj c' ⟶ N) (s : AA c'.1 k n → N) (s₁ : ∀ x, s x = 0 → x = 0) (s₂ : Function.Surjective s)
    (hl : ∀ a : (WittModKerThetaPow p k).obj c'.1, l.hom (𝒯.tm E c' a ((E.map u).hom o)) = s (toPeriodQuotient c'.1 k n a))
    (loc : ∀ (m : E.obj c) (q : PrimeSpectrum c.1.A), ∃ ε ∈ (c.1.ult q).U, IsIdempotentElem ε ∧ ∃ j : ℕ,
      ∀ (d : h.Elements) (v : c ⟶ d), v.1.g (c.1.sh ε) = 1 → (E.map v).hom (m - j • o) = 0)
    (kill : p ^ n • o = 0) (surj : Function.Surjective u.1.f.f)
    (ker : ∀ w : WittVector p c.1.T, WittVector.map u.1.f.f w ∈ WittIdealKerThetaPowSupPPow c'.1 k n → ∃ ε : c.1.T, IsIdempotentElem ε ∧
      (∀ (d : h.Elements) (v : c ⟶ d), v.1.g (c.1.sh ε) = 1 → (E.map v).hom o = 0) ∧
      (1 - WittVector.teichmuller p ε) * w ∈ WittIdealKerThetaPowSupPPow c.1 k n) :
    Function.Bijective ((𝒯.T.obj E).map u ≫ l) := by
  have ev : ∀ w, toPeriodQuotient c'.1 k n (((WittModKerThetaPow p k).map u.1).hom (WittModKerThetaPow.mk c.1 k w)) = AA.mk c'.1 k n (WittVector.map u.1.f.f w) := fun _ => rfl
  refine bijective 𝒯 E u o l (fun a => s (toPeriodQuotient c'.1 k n (((WittModKerThetaPow p k).map u.1).hom a))) (fun a => hl _) (fun m => ?_) (fun y => ?_)
    fun a ha => ?_
  · refine exists_tmul_one_eq_tmul_generator 𝒯 E (WittVector.teichmuller p) (WittModKerThetaPow.mk c.1 k) (WittVector.teichmuller_zero p) (fun _ _ a b => c.1.tm_add_one_sub_mul_of_isIdempotentElem a b)
      (fun q => (c.1.ult q).U) c.1.ind m o fun q => ?_
    obtain ⟨ε, a, i, j, v⟩ := loc m q
    exact ⟨ε, a, j, van hk i v⟩
  · obtain ⟨x, rfl⟩ := s₂ y
    obtain ⟨x, rfl⟩ := (Ideal.Quotient.mk_surjective : Function.Surjective (AA.mk c'.1 k n)) x
    obtain ⟨w, rfl⟩ := WittVector.map_surjective (p := p) u.1.f.f surj x
    exact ⟨WittModKerThetaPow.mk c.1 k w, congrArg s (ev w)⟩
  · obtain ⟨w, rfl⟩ := (Ideal.Quotient.mk_surjective : Function.Surjective (WittModKerThetaPow.mk c.1 k)) a
    obtain ⟨ε, i, v, hw⟩ := ker w ((mk_eq_zero _ _).1 ((ev w).symm.trans (s₁ _ ha)))
    obtain ⟨b, hb⟩ := decomp (WittModKerThetaPow.mk c.1 k) (I := RingHom.ker c.1.θ ^ k) (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.2 hx) hw
    exact ⟨_, b, p ^ n, van hk i v, kill, hb⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.ClosedImmersionTensor
