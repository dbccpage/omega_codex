import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AbstractStep
import Gln.Reciprocity.RegularWeight.Families.Patching.AdicCompletenessLocalBase
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.FullSupport
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.PointHeight
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.EndPoint
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.SquareZeroDerivations
import Gln.Reciprocity.RegularWeight.Families.Patching.ChainMapCohomology
section

noncomputable section
namespace ChangeOfWeight.TorsionFreeModuleFiniteness

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ]

def zeroProfiniteModule₂ : ProfiniteCoefficientModule A Δ where
  X := PUnit
  act := 1
  F _ := ⊤
  anti _ _ _ := le_rfl
  stab _ _ _ _ := Submodule.mem_top
  fin _ := inferInstance

def zeroIn (N : ProfiniteCoefficientModule A Δ) : ProfiniteCoefficientModule.Hom (zeroProfiniteModule₂ : ProfiniteCoefficientModule A Δ) N :=
  ⟨0, fun _ _ => by simp, fun _ => ⟨0, fun _ _ => by simp⟩⟩

def idH (N : ProfiniteCoefficientModule A Δ) : ProfiniteCoefficientModule.Hom N N :=
  ⟨LinearMap.id, fun _ _ => rfl, fun i => ⟨i, fun _ hv => hv⟩⟩

theorem shortExact_zero_id (N : ProfiniteCoefficientModule A Δ) : ProfiniteCoefficientModule.Ses (zeroIn N) (idH N) := by
  refine ⟨fun a b _ => Subsingleton.elim (α := PUnit) a b, Function.surjective_id, ?_, fun _ => ⟨0, fun _ _ => trivial⟩,
    fun i => ⟨i, fun w hw => ⟨w, hw, rfl⟩⟩⟩
  ext x
  simp [zeroIn, idH]

theorem finDat_of {Tp : Type} [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p : ℕ)
    (N : ProfiniteCoefficientModule A Δ) (ϖ : A) (h e : ℕ) (hN : Module.Finite A N.X) (he : 0 < e) (hu : ∃ v : Aˣ, u = ϖ ^ h * v)
    (hp : ∃ w : Aˣ, ((p : ℕ) : A) = ϖ ^ e * w) (ht : ∀ x : N.X, ϖ • x = 0 → x = 0) : FinDat 𝔇 t u p N := by
  refine ⟨zeroProfiniteModule₂, N, zeroIn N, idH N, ϖ, h + 1, h, e, fun _ => 0, shortExact_zero_id N, hN, Nat.lt_succ_self h, he, hu, ht,
    hp, ?_, ?_, ?_, ?_, ?_⟩
  · intro k k' g _ _
    ext x
    simp
  · simp
  · intro _ _
    rfl
  · intro δ _
    ext x
    simp [zeroIn]
  · intro i
    exact ⟨0, fun _ _ _ => by simp⟩
end

end ChangeOfWeight.TorsionFreeModuleFiniteness
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

namespace ChangeOfWeight.LocalDimensionBounds
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem lNonunit (A : CompleteNoetherianLocalAlgebra E) (q : Ideal A.R) (hq : q.IsPrime) :
    ¬ IsUnit ((l : A.R ⧸ q)) := by
  rintro ⟨u, hu⟩
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : A.R ⧸ q)
  have h1 : (l : A.R) * b - 1 ∈ q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_natCast, hb, map_one, ← hu,
      Units.mul_inv, sub_self]
  have h2 := le_maximalIdeal hq.ne_top h1
  have h3 : (l : A.R) * b ∈ maximalIdeal A.R := Ideal.mul_mem_right _ _ (PolarisedDeformation.ca1.lam_le PolarisedDeformation.ca1.l_lam)
  exact (maximalIdeal.isMaximal A.R).ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using sub_mem h3 h2))

theorem htSucc (A : CompleteNoetherianLocalAlgebra E) (q : Ideal A.R) (hq : q.IsPrime) (p : Ideal (A.R ⧸ q)) (hp : p.IsPrime)
    (hl : ((l : A.R ⧸ q)) ∉ p) : (p.height : WithBot ℕ∞) + 1 ≤ quotientKrullDim A q := by
  have : Nontrivial (A.R ⧸ q) := Ideal.Quotient.nontrivial_iff.2 hq.ne_top
  have : IsLocalRing (A.R ⧸ q) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
  have hlt : p < maximalIdeal (A.R ⧸ q) :=
    lt_of_le_of_ne (le_maximalIdeal hp.ne_top) fun e => hl (e ▸ (by
      rw [mem_maximalIdeal, mem_nonunits_iff]; exact lNonunit A q hq))
  have h := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have h2 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A.R ⧸ q)
  rw [quotientKrullDim, ← h2]
  exact_mod_cast h

theorem castAux (k : ℕ∞) (n : ℕ) (h : (k : WithBot ℕ∞) + 1 ≤ n) :
    1 ≤ n ∧ (k : WithBot ℕ∞) ≤ ((n - 1 : ℕ) : WithBot ℕ∞) := by
  induction k using ENat.recTopCoe with
  | top =>
    exfalso
    have h' : ((⊤ + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞) := by exact_mod_cast h
    rw [WithBot.coe_le_coe] at h'
    simp at h'
  | coe k =>
    have : k + 1 ≤ n := by exact_mod_cast h
    refine ⟨by omega, ?_⟩
    show ((k : ℕ∞) : WithBot ℕ∞) ≤ (((n - 1 : ℕ) : ℕ∞) : WithBot ℕ∞)
    exact WithBot.coe_le_coe.2 (by exact_mod_cast (show k ≤ n - 1 by omega))

theorem castLe (k : ℕ∞) (m : ℕ) (h : (m : ℕ∞) ≤ k) : (m : WithBot ℕ∞) ≤ k := by
  induction k using ENat.recTopCoe with
  | top => simp
  | coe k => exact_mod_cast h

theorem dimBounds (fd : FiniteDimensional ℚ_[l] E) (A : CompleteNoetherianLocalAlgebra E) (q : Ideal A.R) (hq : q.IsPrime)
    (hl : (l : A.R) ∉ q) :
    ringKrullDim (Localization.Away ((l : A.R ⧸ q))) + 1 = quotientKrullDim A q := by
  set lb : A.R ⧸ q := (l : A.R ⧸ q) with hlb
  have hlbq : Ideal.Quotient.mk q (l : A.R) = lb := by rw [hlb, map_natCast]
  have hlb0 : lb ∉ (⊥ : Ideal (A.R ⧸ q)) := by
    rw [Ideal.mem_bot, ← hlbq, Ideal.Quotient.eq_zero_iff_mem]; exact hl
  have : IsDomain (A.R ⧸ q) := Ideal.Quotient.isDomain q
  have hbot : (⊥ : Ideal (A.R ⧸ q)).IsPrime := Ideal.isPrime_bot
  obtain ⟨n, hn⟩ := PolarisedDeformation.ca1.exists_nat_eq_kd_of_ne_top hq.ne_top
  have hn1 : 1 ≤ n := by
    have h := htSucc A q hq ⊥ hbot hlb0
    rw [hn] at h
    exact (castAux _ n h).1
  have hup : ringKrullDim (Localization.Away lb) ≤ ((n - 1 : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_le_iff_height_le]
    intro P hP
    rw [← IsLocalization.height_under (Submonoid.powers lb) P]
    have hp : (P.under (A.R ⧸ q)).IsPrime := Ideal.IsPrime.under _ _
    have hnot : lb ∉ P.under (A.R ⧸ q) := fun h => hP.ne_top (Ideal.eq_top_of_isUnit_mem _
      (show algebraMap _ (Localization.Away lb) lb ∈ P from h) (IsLocalization.Away.algebraMap_isUnit lb))
    have h := htSucc A q hq _ hp hnot
    rw [hn] at h
    exact (castAux _ n h).2
  obtain ⟨y, hy⟩ := ptUnder fd A q hq hl
  have : (RingHom.ker y).IsPrime := RingHom.ker_isPrime y
  have hp : ((RingHom.ker y).map (Ideal.Quotient.mk q)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have hnot : lb ∉ (RingHom.ker y).map (Ideal.Quotient.mk q) := by
    intro h
    obtain ⟨x, hx, hxe⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h
    have h1 : x - (l : A.R) ∈ q := Ideal.Quotient.eq.1 (hxe.trans hlbq.symm)
    exact PolarisedDeformation.ca1.l_not (A := A) (P := RingHom.ker y) (y := y) (by simp only [V, Set.mem_ofPred_eq]; exact le_refl _)
      (by simpa using sub_mem hx (hy h1))
  have hht := (FramedDeformation.htPt_holds l E A q y (n - 1) fd hq hy).1
    (by rw [hn]; exact_mod_cast (show n - 1 + 1 ≤ n by omega))
  have hdisj : Disjoint (Submonoid.powers lb : Set (A.R ⧸ q))
      ((RingHom.ker y).map (Ideal.Quotient.mk q) : Set (A.R ⧸ q)) :=
    Set.disjoint_left.2 fun x hx' hx => by
      obtain ⟨k, rfl⟩ := hx'
      exact hnot (hp.mem_of_pow_mem k hx)
  have hP := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers lb)
    (Localization.Away lb) _ hp hdisj
  have h1 := IsLocalization.height_map_of_disjoint (S := Localization.Away lb)
    (Submonoid.powers lb) _ hdisj
  have h2 := Ideal.height_le_ringKrullDim_of_isPrime
    (I := ((RingHom.ker y).map (Ideal.Quotient.mk q)).map (algebraMap _ (Localization.Away lb)))
  rw [h1] at h2
  have hlow : ((n - 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Localization.Away lb) :=
    le_trans (castLe _ _ hht) h2
  rw [le_antisymm hup hlow, hn]
  norm_cast
  omega

end ChangeOfWeight.LocalDimensionBounds

theorem ChangeOfWeight.dimLocHolds : ChangeOfWeight.T.DimLoc := fun _ _ _ A q fd hq hl => ChangeOfWeight.LocalDimensionBounds.dimBounds fd A q hq hl

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation

namespace ChangeOfWeight

theorem pushExHolds : ChangeOfWeight.T.PushEx := by
  intro l _ E R₀ R R₁ f g fd
  obtain ⟨P, f', g', hc, hu⟩ := SquareZeroExtensionPoint.push_ex R₀ R R₁ f g fd
  exact ⟨P, f', g', hc, hu, fun Λ _ _ _ x β G h => SquareZeroExtensionPoint.qPrj_derivationsAlong_transfer hc hu β G h⟩

end ChangeOfWeight

end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalLengthVanishing

theorem localLength_eq_zero_of_smul_eq_smul {T : Type} [CommRing T] (m : Ideal T) [m.IsPrime] (M : Type) [AddCommGroup M]
    [Module T M] [Module.Finite T M] (η : T) (hη : η ∈ m)
    (h : ∀ w : M, ∃ s : T, s ∉ m ∧ ∃ y : M, s • w = η • y) : lgP m M = 0 := by
  unfold lgP
  rw [Module.length_eq_zero_iff]
  have : Module.Finite (Localization.AtPrime m) (LocalizedModule m.primeCompl M) :=
    Module.Finite.of_isLocalizedModule m.primeCompl (LocalizedModule.mkLinearMap m.primeCompl M)
  have hle : (⊤ : Submodule (Localization.AtPrime m) (LocalizedModule m.primeCompl M)) ≤
      IsLocalRing.maximalIdeal (Localization.AtPrime m) • ⊤ := by
    intro x _
    induction x using LocalizedModule.induction_on with
    | h w t =>
      obtain ⟨s, hs, y, hy⟩ := h w
      have e : LocalizedModule.mk w t = (Localization.mk η (⟨s, hs⟩ * t) : Localization.AtPrime m) •
          LocalizedModule.mk y (1 : m.primeCompl) := by
        rw [LocalizedModule.mk_smul_mk, mul_one, ← hy]
        exact (LocalizedModule.mk_cancel_common_left (⟨s, hs⟩ : m.primeCompl) t w).symm
      rw [e]
      apply Submodule.smul_mem_smul _ Submodule.mem_top
      have e2 : (Localization.mk η (⟨s, hs⟩ * t) : Localization.AtPrime m) =
          algebraMap T (Localization.AtPrime m) η * Localization.mk 1 (⟨s, hs⟩ * t) := by
        rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul]
      rw [e2]
      exact Ideal.mul_mem_right _ _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime m) m η).mpr hη)
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (Module.Finite.fg_top) hle
    (IsLocalRing.maximalIdeal_le_jacobson _)
  exact subsingleton_of_forall_eq 0 fun x => by
    have : x ∈ (⊤ : Submodule (Localization.AtPrime m) (LocalizedModule m.primeCompl M)) := trivial
    rw [hbot] at this
    exact (Submodule.mem_bot _).mp this

theorem localLength_eq_zero_of_subsingleton {T : Type} [CommRing T] (m : Ideal T) [m.IsPrime] (M : Type) [AddCommGroup M]
    [Module T M] [Subsingleton M] : lgP m M = 0 := by
  unfold lgP
  rw [Module.length_eq_zero_iff]
  refine ⟨fun a b => ?_⟩
  induction a using LocalizedModule.induction_on with
  | h x s =>
    induction b using LocalizedModule.induction_on with
    | h y t =>
      rw [Subsingleton.elim x 0, Subsingleton.elim y 0, LocalizedModule.zero_mk, LocalizedModule.zero_mk]

theorem exists_smul_eq_eta_smul_of_vanishing {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (η : T) (a c : Ob) (m : Ideal T)
    [m.IsPrime] (hs : 𝒦.SesX η a c) (hc : ∀ j, lgP m (𝒦.K j c) = 0) (j : ℕ) (w : 𝒦.K j a) :
    ∃ s : T, s ∉ m ∧ ∃ y : 𝒦.K j a, s • w = η • y := by
  obtain ⟨L, hL⟩ := 𝒦.longExact_of_sesMul η a c hs
  obtain ⟨u, u', u'', hu⟩ := hL j
  have hsub : Subsingleton (LocalizedModule m.primeCompl (𝒦.K j c)) :=
    Module.length_eq_zero_iff.mp (hc j)
  have hz : LocalizedModule.mkLinearMap m.primeCompl _ (u'' (L.f (3 * j + 1) (u'.symm w))) = 0 :=
    Subsingleton.elim _ _
  obtain ⟨⟨s, hs'⟩, hsz⟩ :=
    (IsLocalizedModule.eq_zero_iff m.primeCompl (LocalizedModule.mkLinearMap m.primeCompl _)).mp hz
  have hk : s • u'.symm w ∈ LinearMap.ker (L.f (3 * j + 1)) := by
    rw [LinearMap.mem_ker, map_smul]
    apply u''.injective
    rw [map_smul, map_zero]
    exact hsz
  rw [← L.ex (3 * j)] at hk
  obtain ⟨v, hv⟩ := hk
  refine ⟨s, hs', u v, ?_⟩
  rw [← hu v, hv, map_smul, u'.apply_symm_apply]

end LocalLengthVanishing
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalLengthVanishing

theorem oneGood0 : T.OneGood := by
  intro T _ Ob 𝒦 V m δ hO
  obtain ⟨ξ, hξ, hle, hd, hF, j, hj, hu⟩ := hO
  refine ⟨ξ, hξ, hle, hd, hF, ?_⟩
  have hjD : j ≤ 𝒦.D := by
    by_contra hlt
    have : Subsingleton (𝒦.K j V) := 𝒦.top j V (by omega)
    exact hj (localLength_eq_zero_of_subsingleton ξ _)
  unfold DeltaFunctor.chi alternatingLength
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
  · have h1 : (lgP ξ (𝒦.K j V)).toNat ≠ 0 := by
      rw [Ne, ENat.toNat_eq_zero]
      exact fun h => h.elim hj (hF j).ne
    have h2 : ((-1 : ℤ) ^ j) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_ne_zero h2 (by exact_mod_cast h1)
  · intro k _ hk
    have h0 : lgP ξ (𝒦.K k V) = 0 := by
      by_contra hne
      exact hk (hu k hne)
    simp [h0]

theorem endN0 : T.EndN := by
  intro T _ Ob 𝒦 I h V η m _ hF hS hη h0
  have key : ∀ i, i ≤ h → 𝒦.Sup m (V i) := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih =>
      intro hi
      by_contra hn
      have hc : ∀ j, lgP m (𝒦.K j (V (i + 1))) = 0 := fun j => by
        by_contra hne
        exact hn ⟨j, hne⟩
      obtain ⟨j, hj⟩ := ih (by omega)
      apply hj
      have : Module.Finite T (𝒦.K j (V i)) := ((hF i).2 j).1
      exact localLength_eq_zero_of_smul_eq_smul m _ (η i) (hη i (by omega)) (exists_smul_eq_eta_smul_of_vanishing 𝒦 (η i) _ _ m (hS i (by omega)) hc j)
  exact key h le_rfl

end LocalLengthVanishing

theorem oneGoodHolds (_h : T.LongExactEulerVanishing) : T.OneGood := LocalLengthVanishing.oneGood0

theorem endNHolds (_h1 : T.LongExactEulerVanishing) (_h2 : T.LongExactTwoOutOfThree) : T.EndN := LocalLengthVanishing.endN0

end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalizedSupportMonotone

theorem loc_zero {T : Type} [CommRing T] {M : Type} [AddCommGroup M] [Module T M] (P Q : Ideal T)
    [P.IsPrime] [Q.IsPrime] (hPQ : P ≤ Q) (h : Subsingleton (LocalizedModule Q.primeCompl M))
    (x : LocalizedModule P.primeCompl M) : x = 0 := by
  induction x using LocalizedModule.induction_on with
  | h m s =>
    have e : LocalizedModule.mk m (1 : Q.primeCompl) = LocalizedModule.mk 0 1 := Subsingleton.elim _ _
    obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.1 e
    have hu' : (u : T) • m = 0 := by
      have := hu; simp only [one_smul, smul_zero] at this; exact this
    have huP : (u : T) ∈ P.primeCompl := fun h' => u.2 (hPQ h')
    rw [← LocalizedModule.zero_mk s]
    refine LocalizedModule.mk_eq.2 ⟨⟨u, huP⟩, ?_⟩
    rw [smul_zero, smul_zero, Submonoid.smul_def, Submonoid.smul_def, smul_comm, hu', smul_zero]

theorem sup_mono {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (P Q : Ideal T) [P.IsPrime] [Q.IsPrime]
    (hPQ : P ≤ Q) (a : Ob) (h : 𝒦.Sup P a) : 𝒦.Sup Q a := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j, fun h0 => hj ?_⟩
  unfold lgP at h0 ⊢
  rw [Module.length_eq_zero_iff] at h0 ⊢
  exact ⟨fun x y => by rw [loc_zero P Q hPQ h0 x, loc_zero P Q hPQ h0 y]⟩

end LocalizedSupportMonotone
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CohomologyPowerIso

open OrderDual

section
variable {R : Type} [CommRing R] {R0 : Set R} {yv : R} {SY S0 : Pk.ModuleInverseSystem R ℕᵒᵈ}
  {C0 : ∀ ℓ : ℕ, SY.X (toDual ℓ) →ₗ[R] S0.X (toDual ℓ)} {cf : ∀ ℓ : ℕ, SY.X (toDual ℓ) →+ (ℕ → S0.X (toDual ℓ))}

theorem abs_iso (hA : AxSet R0 yv SY S0 C0 cf) : ∃ Φ : SY.lim ≃+ (ℕ → S0.lim),
    (∀ g ∈ R0, ∀ w m, Φ (g • w) m = g • Φ w m) ∧ ∀ w, Φ (yv • w) = shSeq (Φ w) := by
  obtain ⟨σ, hσg, hσc⟩ := sec_exists hA
  let E := AddEquiv.ofBijective (tIhom hA σ hσg hσc) ⟨limitSeriesSumHom_injective hA σ hσg hσc, limitSeriesSumHom_surjective hA σ hσg hσc⟩
  have hE : ∀ x, E x = limitSeriesSum hA σ hσc x := fun x => rfl
  refine ⟨E.symm, fun g hg w m => ?_, fun w => ?_⟩
  · have : E.symm (g • w) = g • E.symm w := by
      apply E.injective
      rw [AddEquiv.apply_symm_apply, hE, limitSeriesSum_smul hA σ hσg hσc g hg, ← hE, AddEquiv.apply_symm_apply]
    rw [this]
    rfl
  · apply E.injective
    rw [AddEquiv.apply_symm_apply, hE, limitSeriesSum_shift hA σ hσg hσc, ← hE, AddEquiv.apply_symm_apply]
end

end CohomologyPowerIso
end ChangeOfWeight
end
end
section

namespace ChangeOfWeight.TorsionFreeFinitenessDatum
open KilledUltraproductFinite
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U)

theorem exists_bounded_index_ideal_smul_eq_zero (a : FiniteCoefficientModule A Δ) (D : ℕ) : ∃ (c : ℕ) (𝔨 : ∀ n, Ideal (𝔇.H n)),
    (∀ n, Finite (𝔇.H n ⧸ 𝔨 n) ∧ Nat.card (𝔇.H n ⧸ 𝔨 n) ≤ c) ∧
    ∀ f : ∀ n, 𝔇.H n, (∀ᶠ n in (U : Filter ℕ), f n ∈ 𝔨 n) →
      ∀ j : Fin (D + 1), ∀ v : CohomologyUltraproduct 𝔇 a j.val, f • v = 0 := by
  classical
  obtain ⟨cb, hcb⟩ := 𝔇.bnd a
  let good : ℕ → Prop := fun n => ∀ j, Finite ((𝔇.D n a).H j) ∧ Nat.card ((𝔇.D n a).H j) ≤ cb j
  let ρ : ∀ n, 𝔇.H n →+* (∀ j : Fin (D + 1), Module.End (𝔇.H n) ((𝔇.D n a).H j.val)) :=
    fun n => Pi.ringHom fun j => algebraMap _ _
  let 𝔨 : ∀ n, Ideal (𝔇.H n) := fun n => if good n then RingHom.ker (ρ n) else ⊤
  have hC : 1 ≤ ∏ j : Fin (D + 1), (cb j + 1) ^ (cb j + 1) :=
    Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => by positivity)
  refine ⟨∏ j : Fin (D + 1), (cb j + 1) ^ (cb j + 1), 𝔨, fun n => ?_, fun f hf j v => ?_⟩
  · by_cases hn : good n
    · have e𝔨 : 𝔨 n = RingHom.ker (ρ n) := if_pos hn
      rw [e𝔨]
      have : ∀ j : Fin (D + 1), Finite ((𝔇.D n a).H j.val) := fun j => (hn j).1
      let ι' : 𝔇.H n ⧸ RingHom.ker (ρ n) → ∀ j : Fin (D + 1), (𝔇.D n a).H j.val → (𝔇.D n a).H j.val :=
        fun z j => ⇑(RingHom.kerLift (ρ n) z j)
      have hinj : Function.Injective ι' := fun z z' h => RingHom.kerLift_injective _
        (funext fun j => LinearMap.ext fun v => congrFun (congrFun h j) v)
      refine ⟨Finite.of_injective ι' hinj, (Nat.card_le_card_of_injective ι' hinj).trans ?_⟩
      rw [Nat.card_pi]
      refine Finset.prod_le_prod' fun j _ => ?_
      rw [Nat.card_fun]
      have h1 := (hn j).2
      have h2 : 1 ≤ Nat.card ((𝔇.D n a).H j.val) := Nat.one_le_iff_ne_zero.2 (Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩)
      calc Nat.card ((𝔇.D n a).H j.val) ^ Nat.card ((𝔇.D n a).H j.val)
          ≤ (cb j + 1) ^ Nat.card ((𝔇.D n a).H j.val) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (cb j + 1) ^ (cb j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    · have e𝔨 : 𝔨 n = ⊤ := if_neg hn
      rw [e𝔨]
      have : Subsingleton (𝔇.H n ⧸ (⊤ : Ideal (𝔇.H n))) := Ideal.Quotient.subsingleton_iff.2 rfl
      exact ⟨inferInstance, (Finite.card_le_one_iff_subsingleton.2 inferInstance).trans hC⟩
  · induction v using Submodule.Quotient.induction_on with
    | H w =>
      rw [← Submodule.Quotient.mk_smul, mk_eq_zero_iff]
      filter_upwards [hf, hcb] with n h1 h2
      have e𝔨 : 𝔨 n = RingHom.ker (ρ n) := if_pos h2
      rw [e𝔨, RingHom.mem_ker] at h1
      have := congrFun h1 j
      have h3 := LinearMap.congr_fun this (w n)
      change f n • w n = 0
      rw [← Module.algebraMap_end_apply (𝔇.H n) (𝔇.H n)]
      exact h3

end ChangeOfWeight.TorsionFreeFinitenessDatum
end
