import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.PeriodicComplexes.Coinvariants
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.PeriodicComplexes.CoinducedModules
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.BigOperators
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.EulerLengths
import Mathlib
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AbstractStep
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.FreeComplexes
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.PowerSeriesTensor
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.LocalizationQuotient
section

namespace ChangeOfWeight.CommutingOperatorCoinvariants

section
variable {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] {M : ℕ} {Y : Type} [AddCommGroup Y]
  {V : Type} [AddCommGroup V] [Module R V]

theorem coind_shift (δ : ι → R) (r : ((ι → ZMod M) → Y) →+ V)
    (hr : ∀ l (y : (ι → ZMod M) → Y), r (fun e => y (e - Pi.single l 1)) = δ l • r y) (l : ι) (i : ℕ)
    (y : (ι → ZMod M) → Y) : r (fun e => y (e - i • Pi.single l 1)) = δ l ^ i • r y := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_smul, ← ih, ← hr]
    congr 1
    funext e
    rw [succ_nsmul', sub_add_eq_sub_sub]

theorem coind_good [NeZero M] (w δ : ι → R) (i : V →+ ((ι → ZMod M) → Y)) (r : ((ι → ZMod M) → Y) →+ V)
    (hri : ∀ v, r (i v) = v) (hi : ∀ l v e, i (δ l • v) e = i v (e - Pi.single l 1))
    (hr : ∀ l (y : (ι → ZMod M) → Y), r (fun e => y (e - Pi.single l 1)) = δ l • r y)
    (hwd : ∀ k (v : V), w k • v = δ k • v) : firstHomologyVanishesAll w M V := by
  have hpow : ∀ l (m : ℕ) (v : V), w l ^ m • v = δ l ^ m • v := by
    intro l m
    induction m with
    | zero => simp
    | succ m ih => intro v; rw [pow_succ', mul_smul, ih, hwd, ← mul_smul, ← pow_succ']
  have hsub : ∀ l (v : V) e, i ((w l - 1) • v) e = i v (e - Pi.single l 1) - i v e := by
    intro l v e
    rw [sub_smul, one_smul, hwd, map_sub, Pi.sub_apply, hi]
  intro S l hl x hx
  obtain ⟨b, hb⟩ := hx
  have hb' : ∀ e, i x (e - Pi.single l 1) - i x e =
      ∑ k ∈ S, (i (b k) (e - Pi.single k 1) - i (b k) e) := by
    intro e
    rw [← hsub, hb, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => hsub k (b k) e
  obtain ⟨c', b', hc⟩ := coord_good l S hl (i x) (fun k => i (b k)) hb'
  refine ⟨r c', fun k => r (b' k), ?_⟩
  have h1 : geometricNormElement w M l • r c' = r (∑ m ∈ Finset.range M, fun e => c' (e - m • Pi.single l 1)) := by
    rw [geometricNormElement, Finset.sum_smul, map_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [hpow, coind_shift δ r hr]
  have h2 : ∀ k, (w k - 1) • r (b' k) = r (fun e => b' k (e - Pi.single k 1) - b' k e) := by
    intro k
    rw [sub_smul, one_smul, hwd, ← hr, ← map_sub]
    rfl
  rw [h1, Finset.sum_congr rfl fun k _ => h2 k, ← map_sum, ← hri x, ← map_sub]
  congr 1
  funext e
  simp only [Pi.sub_apply, Finset.sum_apply]
  exact hc e

end
end ChangeOfWeight.CommutingOperatorCoinvariants
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalLengthAdditivity

theorem lgP_add_of_exact {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] {A B C : Type}
    [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B] [AddCommGroup C] [Module T C]
    (i : A →ₗ[T] B) (p : B →ₗ[T] C) (hi : Function.Injective i) (hp : Function.Surjective p)
    (ex : Function.Exact i p) : lgP 𝔭 B = lgP 𝔭 A + lgP 𝔭 C := by
  unfold lgP
  exact Module.length_eq_add_of_exact
    ((IsLocalizedModule.map 𝔭.primeCompl (LocalizedModule.mkLinearMap 𝔭.primeCompl A)
      (LocalizedModule.mkLinearMap 𝔭.primeCompl B) i).extendScalarsOfIsLocalization
        𝔭.primeCompl (Localization.AtPrime 𝔭))
    ((IsLocalizedModule.map 𝔭.primeCompl (LocalizedModule.mkLinearMap 𝔭.primeCompl B)
      (LocalizedModule.mkLinearMap 𝔭.primeCompl C) p).extendScalarsOfIsLocalization
        𝔭.primeCompl (Localization.AtPrime 𝔭))
    (IsLocalizedModule.map_injective _ _ _ i hi)
    (IsLocalizedModule.map_surjective _ _ _ p hp)
    (LocalizedModule.map_exact _ i p ex)

theorem localLength_congr {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] {M N : Type} [AddCommGroup M]
    [Module T M] [AddCommGroup N] [Module T N] (e : M ≃ₗ[T] N) : lgP 𝔭 M = lgP 𝔭 N := by
  unfold lgP
  exact (IsLocalizedModule.mapEquiv 𝔭.primeCompl (LocalizedModule.mkLinearMap 𝔭.primeCompl M)
    (LocalizedModule.mkLinearMap 𝔭.primeCompl N) (Localization.AtPrime 𝔭) e).length_eq

theorem lgP_eq_zero_iff_forall_smul {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] (M : Type) [AddCommGroup M]
    [Module T M] : lgP 𝔭 M = 0 ↔ ∀ m : M, ∃ r ∈ 𝔭.primeCompl, r • m = 0 := by
  unfold lgP
  rw [Module.length_eq_zero_iff, LocalizedModule.subsingleton_iff]

theorem localLength_eq_zero_of_smul_eq_zero {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] (M : Type) [AddCommGroup M]
    [Module T M] (a : T) (ha : a ∉ 𝔭) (h : ∀ v : M, a • v = 0) : lgP 𝔭 M = 0 :=
  (lgP_eq_zero_iff_forall_smul 𝔭 M).2 fun m => ⟨a, ha, h m⟩

theorem lgP_eq_zero_of_forall_eq_zero {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] (M : Type) [AddCommGroup M]
    [Module T M] (h : ∀ v : M, v = 0) : lgP 𝔭 M = 0 :=
  (lgP_eq_zero_iff_forall_smul 𝔭 M).2 fun m => ⟨1, 𝔭.primeCompl.one_mem, by rw [one_smul]; exact h m⟩

theorem memQuo {T : Type} [CommRing T] (x : T) {M : Type} [AddCommGroup M] [Module T M] (m : M) :
    m ∈ (Ideal.span {x} • ⊤ : Submodule T M) ↔ ∃ n : M, x • n = m := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp

theorem killQuo {T : Type} [CommRing T] (x a : T) {M : Type} [AddCommGroup M] [Module T M]
    (h : ∀ v : M, a • v = 0) (v : Quo x M) : a • v = 0 := by
  induction v using Submodule.Quotient.induction_on with
  | H m => rw [← Submodule.Quotient.mk_smul, h m, Submodule.Quotient.mk_zero]

theorem killTor {T : Type} [CommRing T] (x a : T) {M : Type} [AddCommGroup M] [Module T M]
    (h : ∀ v : M, a • v = 0) (v : Tor x M) : a • v = 0 :=
  Subtype.ext (h v.1)

end LocalLengthAdditivity
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalLengthAdditivity

theorem lgP_eq_quo_add_tor_of_shortExact {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] (x : T) {M C M' : Type}
    [AddCommGroup M] [Module T M] [AddCommGroup C] [Module T C] [AddCommGroup M'] [Module T M']
    (g : M →ₗ[T] C) (h : C →ₗ[T] M') (hg : ∀ m, g m = 0 ↔ ∃ n : M, x • n = m)
    (hgh : ∀ c, h c = 0 ↔ ∃ m, g m = c) (hh : ∀ m' : M', x • m' = 0 ↔ ∃ c, h c = m') :
    lgP 𝔭 C = lgP 𝔭 (Quo x M) + lgP 𝔭 (Tor x M') := by
  have hle : (Ideal.span {x} • ⊤ : Submodule T M) ≤ LinearMap.ker g := by
    intro m hm
    rw [LinearMap.mem_ker, hg]
    exact (memQuo x m).1 hm
  let gq : Quo x M →ₗ[T] C := (Ideal.span {x} • ⊤ : Submodule T M).liftQ g hle
  have hmem : ∀ c, h c ∈ LinearMap.ker (LinearMap.lsmul T M' x) := by
    intro c
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply, hh]
    exact ⟨c, rfl⟩
  let ht : C →ₗ[T] Tor x M' := LinearMap.codRestrict _ h hmem
  have hti : ∀ c, (ht c : M') = h c := fun c => rfl
  refine lgP_add_of_exact 𝔭 gq ht ?_ ?_ ?_
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    induction v using Submodule.Quotient.induction_on with
    | H m =>
      rw [LinearMap.mem_ker] at hv
      change g m = 0 at hv
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, memQuo]
      exact (hg m).1 hv
  · rintro ⟨m', hm'⟩
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply, hh] at hm'
    obtain ⟨c, hc⟩ := hm'
    exact ⟨c, Subtype.ext (by rw [hti, hc])⟩
  · intro c
    constructor
    · intro hc
      have : h c = 0 := by rw [← hti, hc]; rfl
      obtain ⟨m, hm⟩ := (hgh c).1 this
      exact ⟨Submodule.Quotient.mk m, hm⟩
    · rintro ⟨v, hv⟩
      induction v using Submodule.Quotient.induction_on with
      | H m =>
        change g m = c at hv
        exact Subtype.ext (by rw [hti, (hgh c).2 ⟨m, hv⟩]; rfl)

end LocalLengthAdditivity
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalLengthAdditivity

theorem lgP_deltaFunctor_eq_quo_add_tor {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (𝔭 : Ideal T) [𝔭.IsPrime]
    (x : T) (a c : Ob) (hs : 𝒦.SesX x a c) :
    (∀ j, lgP 𝔭 (𝒦.K j c) = lgP 𝔭 (Quo x (𝒦.K j a)) + lgP 𝔭 (Tor x (𝒦.K (j + 1) a))) ∧
      lgP 𝔭 (Tor x (𝒦.K 0 a)) = 0 := by
  obtain ⟨L, hL⟩ := 𝒦.longExact_of_sesMul x a c hs
  constructor
  · intro j
    obtain ⟨u, u', u'', hu⟩ := hL j
    obtain ⟨v, v', v'', hv⟩ := hL (j + 1)
    have e0 : LinearMap.range (L.f (3 * j)) = LinearMap.ker (L.f (3 * j + 1)) := L.ex (3 * j)
    have e1 : LinearMap.range (L.f (3 * j + 1)) = LinearMap.ker (L.f (3 * j + 2)) := L.ex (3 * j + 1)
    have e2 : LinearMap.range (L.f (3 * j + 2)) = LinearMap.ker (L.f (3 * (j + 1))) :=
      L.ex (3 * j + 2)
    rw [← localLength_congr 𝔭 u'']
    refine lgP_eq_quo_add_tor_of_shortExact 𝔭 x ((L.f (3 * j + 1)).comp u'.symm.toLinearMap)
      (v.toLinearMap.comp (L.f (3 * j + 2))) ?_ ?_ ?_
    · intro m
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [← LinearMap.mem_ker, ← e0]
      constructor
      · rintro ⟨w, hw⟩
        refine ⟨u w, ?_⟩
        rw [← hu w, hw, LinearEquiv.apply_symm_apply]
      · rintro ⟨n, rfl⟩
        refine ⟨u.symm n, ?_⟩
        apply u'.injective
        rw [hu, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    · intro c
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [LinearEquiv.map_eq_zero_iff, ← LinearMap.mem_ker, ← e1]
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨u' y, by rw [LinearEquiv.symm_apply_apply]⟩
      · rintro ⟨m, rfl⟩
        exact ⟨_, rfl⟩
    · intro m'
      have hx : x • m' = v' (L.f (3 * (j + 1)) (v.symm m')) := by
        rw [hv, LinearEquiv.apply_symm_apply]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [hx, LinearEquiv.map_eq_zero_iff, ← LinearMap.mem_ker, ← e2]
      constructor
      · rintro ⟨c, hc⟩
        exact ⟨c, by rw [hc, LinearEquiv.apply_symm_apply]⟩
      · rintro ⟨c, rfl⟩
        exact ⟨c, by rw [LinearEquiv.symm_apply_apply]⟩
  · obtain ⟨u, u', u'', hu⟩ := hL 0
    refine lgP_eq_zero_of_forall_eq_zero 𝔭 _ ?_
    rintro ⟨m, hm⟩
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply] at hm
    have h3 : L.f (3 * 0) (u.symm m) = 0 := by
      apply u'.injective
      rw [hu, LinearEquiv.apply_symm_apply, hm, map_zero]
    have h0 : L.f 0 (u.symm m) = 0 := h3
    have hm0 : u.symm m = 0 := L.inj (by rw [h0, map_zero])
    exact Subtype.ext (by simpa using hm0)

end LocalLengthAdditivity
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalLengthAdditivity

theorem dimStep {T : Type} [CommRing T] (P ξ : Ideal T) [hP : P.IsPrime] [ξ.IsPrime] (h : P < ξ) :
    ringKrullDim (T ⧸ ξ) + 1 ≤ ringKrullDim (T ⧸ P) := by
  have hne : Nonempty (PrimeSpectrum.zeroLocus (R := T) ξ) :=
    ⟨⟨⟨ξ, inferInstance⟩, fun _ hx => hx⟩⟩
  have hne' : Nonempty (PrimeSpectrum.zeroLocus (R := T) P) :=
    ⟨⟨⟨P, hP⟩, fun _ hx => hx⟩⟩
  rw [ringKrullDim_quotient, ringKrullDim_quotient, Order.krullDim_eq_iSup_length,
    Order.krullDim_eq_iSup_length, ← WithBot.coe_one, ← WithBot.coe_add,
    ENat.iSup_add, WithBot.coe_le_coe, iSup_le_iff]
  intro l
  let f : PrimeSpectrum.zeroLocus (R := T) ξ → PrimeSpectrum.zeroLocus (R := T) P :=
    fun a => ⟨a.1, fun _ hy => a.2 (h.le hy)⟩
  let p' : PrimeSpectrum.zeroLocus (R := T) P := ⟨⟨P, hP⟩, fun _ hy => hy⟩
  have hp' : p' < f l.head := by
    change P < l.head.1.asIdeal
    exact lt_of_lt_of_le h (fun _ hy => l.head.2 hy)
  let l' := l.map f (fun _ _ hab => hab)
  have hp2 : p' < l'.head := hp'
  have hlen : l'.length = l.length := rfl
  refine le_trans ?_ (le_iSup _ (l'.cons p' hp2))
  rw [RelSeries.cons_length, hlen]
  norm_cast

theorem altId (e q t : ℕ → ℤ) (n : ℕ) (h : ∀ j, e j = q j + t (j + 1)) (h0 : t 0 = 0)
    (hn : t n = 0) :
    ∑ j ∈ Finset.range n, (-1 : ℤ) ^ j * e j = ∑ j ∈ Finset.range n, (-1 : ℤ) ^ j * (q j - t j) := by
  have key : ∑ j ∈ Finset.range n, ((-1 : ℤ) ^ j * t j - (-1 : ℤ) ^ (j + 1) * t (j + 1)) =
      (-1 : ℤ) ^ 0 * t 0 - (-1 : ℤ) ^ n * t n :=
    Finset.sum_range_sub' (fun j => (-1 : ℤ) ^ j * t j) n
  rw [h0, hn, mul_zero, mul_zero, sub_zero] at key
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← key]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h j, pow_succ]
  ring

end LocalLengthAdditivity
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight

theorem stepAHolds (h1 : ChangeOfWeight.T.LongExactEulerVanishing) (h2 : ChangeOfWeight.T.LongExactTwoOutOfThree) (h3 : ChangeOfWeight.T.HerbrandQuotientDimOne) (h4 : ChangeOfWeight.T.EulerLengthAdditivity) :
    ChangeOfWeight.T.WeightStepPrimeLift := by
  intro T _ Ob 𝒦 I D D₀ V₀ x₀ m₀ _ δ hFI hS hK hCl hG
  obtain ⟨ξ, hξ, hξm, hdim, hfinV, hchiV⟩ := hG
  have hE : ∀ j, lgP ξ (𝒦.K j D₀) = lgP ξ (𝒦.K j V₀) := hCl ξ hξ hξm
  have hfin0 : ∀ j, lgP ξ (𝒦.K j D₀) < ⊤ := fun j => (hE j) ▸ hfinV j
  have hchi0 : 𝒦.chi ξ D₀ ≠ 0 := by
    have : 𝒦.chi ξ D₀ = 𝒦.chi ξ V₀ := by simp only [DeltaFunctor.chi, alternatingLength, hE]
    rw [this]
    exact hchiV
  have hvan : (∀ j, lgP ξ (𝒦.K j D₀) = 0) → False := fun h =>
    hchi0 (by simp [DeltaFunctor.chi, alternatingLength, h])
  have hx : x₀ ∈ ξ := by
    by_contra hx
    exact hvan fun j => LocalLengthAdditivity.localLength_eq_zero_of_smul_eq_zero ξ _ x₀ hx (hK j)
  obtain ⟨hL, hT0⟩ := LocalLengthAdditivity.lgP_deltaFunctor_eq_quo_add_tor 𝒦 ξ x₀ D D₀ hS
  have hIξ : I ≤ ξ := by
    intro a ha
    by_contra haξ
    apply hvan
    intro j
    rw [hL j, LocalLengthAdditivity.localLength_eq_zero_of_smul_eq_zero ξ _ a haξ (LocalLengthAdditivity.killQuo x₀ a ((hFI.2 j).2 a ha)),
      LocalLengthAdditivity.localLength_eq_zero_of_smul_eq_zero ξ _ a haξ (LocalLengthAdditivity.killTor x₀ a ((hFI.2 (j + 1)).2 a ha)), add_zero]
  have hQ : ∀ j, lgP ξ (Quo x₀ (𝒦.K j D)) < ⊤ := fun j =>
    lt_of_le_of_lt (by rw [hL j]; exact le_self_add) (hfin0 j)
  have hTr : ∀ j, lgP ξ (Tor x₀ (𝒦.K (j + 1) D)) < ⊤ := fun j =>
    lt_of_le_of_lt (by rw [hL j]; exact le_add_self) (hfin0 j)
  have hTr' : ∀ j, lgP ξ (Tor x₀ (𝒦.K j D)) < ⊤ := by
    intro j
    cases j with
    | zero => rw [hT0]; simp
    | succ j => exact hTr j
  have htop : lgP ξ (Tor x₀ (𝒦.K (𝒦.D + 1) D)) = 0 := by
    have := 𝒦.top (𝒦.D + 1) D (Nat.lt_succ_self _)
    exact LocalLengthAdditivity.lgP_eq_zero_of_forall_eq_zero ξ _ (fun v => Subtype.ext (Subsingleton.elim _ _))
  have hq : (∑ j ∈ Finset.range (𝒦.D + 1), (-1 : ℤ) ^ j *
      (((lgP ξ (Quo x₀ (𝒦.K j D))).toNat : ℤ) - ((lgP ξ (Tor x₀ (𝒦.K j D))).toNat : ℤ))) ≠ 0 := by
    have hid := LocalLengthAdditivity.altId (fun j => ((lgP ξ (𝒦.K j D₀)).toNat : ℤ))
      (fun j => ((lgP ξ (Quo x₀ (𝒦.K j D))).toNat : ℤ))
      (fun j => ((lgP ξ (Tor x₀ (𝒦.K j D))).toNat : ℤ)) (𝒦.D + 1) ?_ ?_ ?_
    · intro h0
      exact hchi0 (hid.trans h0)
    · intro j
      rw [hL j, ENat.toNat_add (hQ j).ne (hTr j).ne]
      push_cast
      rfl
    · simp [hT0]
    · simp [htop]
  have H := h3 T I x₀ ξ 𝒦.D (fun j => 𝒦.K j D) hFI.1 hIξ hx (fun j => hFI.2 j)
    (fun j => ⟨hQ j, hTr' j⟩)
  obtain ⟨P, hP, ⟨-, -, hPξ, hxP, -⟩, hfinP, hchiP⟩ := H.1 hq
  refine ⟨P, hP, hPξ.trans hξm, hxP, hfinP, hchiP, ?_⟩
  have hlt : P < ξ := lt_of_le_of_ne hPξ (fun e => hxP (by rw [e]; exact hx))
  calc (((δ + 1 : ℕ) : WithBot ℕ∞)) = (δ : WithBot ℕ∞) + 1 := by push_cast; rfl
    _ ≤ ringKrullDim (T ⧸ ξ) + 1 := by gcongr
    _ ≤ ringKrullDim (T ⧸ P) := LocalLengthAdditivity.dimStep P ξ hlt

end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight.LocalLengthQuotient
open Function DerivedPatching.ModuleLengths

theorem dimStep {T : Type} [CommRing T] (r ξ : Ideal T) [r.IsPrime] [ξ.IsPrime] (hle : r ≤ ξ) (a : T)
    (ha : a ∈ ξ) (hna : a ∉ r) : ringKrullDim (T ⧸ ξ) + 1 ≤ ringKrullDim (T ⧸ r) := by
  refine ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle) (r := Ideal.Quotient.mk r a) ?_ ?_
  · exact mem_nonZeroDivisors_of_ne_zero (fun h => hna (Ideal.Quotient.eq_zero_iff_mem.1 h))
  · rw [Ideal.Quotient.factor_mk]; exact Ideal.Quotient.eq_zero_iff_mem.2 ha

theorem lengthAtPrime_eq_len {T : Type} [CommRing T] (P : Ideal T) [hP : P.IsPrime] (M : Type) [AddCommGroup M]
    [Module T M] : lgP P M = len ⟨P, hP⟩ M := rfl

theorem memOfKill {T : Type} [CommRing T] (P : Ideal T) [P.IsPrime] (M : Type) [AddCommGroup M]
    [Module T M] (a : T) (ha : ∀ v : M, a • v = 0) (h : lgP P M ≠ 0) : a ∈ P := by
  by_contra hn
  apply h
  unfold lgP
  rw [Module.length_eq_zero_iff, LocalizedModule.subsingleton_iff]
  intro m
  exact ⟨a, hn, ha m⟩

theorem quoEquiv {T : Type} [CommRing T] (I : Ideal T) (p : Ideal (T ⧸ I)) :
    Nonempty ((T ⧸ p.comap (Ideal.Quotient.mk I)) ≃ₗ[T] ((T ⧸ I) ⧸ p)) := by
  let φ : T →ₗ[T] (T ⧸ I) ⧸ p := Algebra.linearMap T ((T ⧸ I) ⧸ p)
  have hs : Surjective φ := fun y => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨w, rfl⟩
  have hk : LinearMap.ker φ = p.comap (Ideal.Quotient.mk I) := by
    ext t
    simp only [LinearMap.mem_ker, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem
  exact ⟨(Submodule.quotEquivOfEq _ _ hk.symm).trans (φ.quotKerEquivOfSurjective hs)⟩

theorem finite_module_induction_of_annihilated {T : Type} [CommRing T] (I : Ideal T) (hI : IsNoetherianRing (T ⧸ I))
    {motive : (N : Type) → [AddCommGroup N] → [Module T N] → Prop}
    (sub : ∀ (N : Type) [AddCommGroup N] [Module T N] [Subsingleton N], motive N)
    (quo : ∀ (N : Type) [AddCommGroup N] [Module T N] (P : Ideal T), P.IsPrime → I ≤ P →
      (N ≃ₗ[T] T ⧸ P) → motive N)
    (ex : ∀ (N₁ N₂ N₃ : Type) [AddCommGroup N₁] [Module T N₁] [AddCommGroup N₂] [Module T N₂]
      [AddCommGroup N₃] [Module T N₃] (f : N₁ →ₗ[T] N₂) (g : N₂ →ₗ[T] N₃),
      Injective f → Surjective g → Exact f g → motive N₁ → motive N₃ → motive N₂)
    (M : Type) [AddCommGroup M] [Module T M] (hM : Module.Finite T M)
    (hk : ∀ a ∈ I, ∀ v : M, a • v = 0) : motive M := by
  letI : Module (T ⧸ I) M := Module.IsTorsionBySet.module (I := I) (fun v a => hk a.1 a.2 v)
  haveI : IsScalarTower T (T ⧸ I) M := IsScalarTower.of_algebraMap_smul fun t v => rfl
  haveI : Module.Finite (T ⧸ I) M := Module.Finite.of_restrictScalars_finite T (T ⧸ I) M
  suffices H : ∀ (N : Type) [AddCommGroup N] [Module (T ⧸ I) N] [Module.Finite (T ⧸ I) N]
      [Module T N] [IsScalarTower T (T ⧸ I) N], motive N from H M
  intro N _ _ hN
  induction hN using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime with
  | subsingleton N => intro _ _; exact sub N
  | quotient N p e =>
    intro _ _
    obtain ⟨e'⟩ := quoEquiv I p.1
    haveI := p.2
    refine quo N _ (Ideal.comap_isPrime _ _) (fun t ht => ?_) ((e.restrictScalars T).trans e'.symm)
    simp [Ideal.Quotient.eq_zero_iff_mem.2 ht, Submodule.zero_mem]
  | exact N₁ N₂ N₃ f g hf hg h h1 h3 =>
    intro _ _
    letI : Module T N₁ := Module.compHom N₁ (algebraMap T (T ⧸ I))
    haveI : IsScalarTower T (T ⧸ I) N₁ := IsScalarTower.of_algebraMap_smul fun t v => rfl
    letI : Module T N₃ := Module.compHom N₃ (algebraMap T (T ⧸ I))
    haveI : IsScalarTower T (T ⧸ I) N₃ := IsScalarTower.of_algebraMap_smul fun t v => rfl
    exact ex N₁ N₂ N₃ (f.restrictScalars T) (g.restrictScalars T) hf hg h h1 h3

theorem lenFin {T : Type} [CommRing T] (I : Ideal T) (hI : IsNoetherianRing (T ⧸ I)) (q : PrimeSpectrum T)
    (L : Type) [AddCommGroup L] [Module T L] (hL : Module.Finite T L) (hk : ∀ a ∈ I, ∀ v : L, a • v = 0) :
    (∀ r ∈ Module.support T L, r ≤ q → r = q) → len q L ≠ ⊤ := by
  refine finite_module_induction_of_annihilated I hI (motive := fun N _ _ => (∀ r ∈ Module.support T N, r ≤ q → r = q) → len q N ≠ ⊤)
    ?_ ?_ ?_ L hL hk
  · intro N _ _ _ _; rw [len_zero.2 (by simp [Module.support_eq_empty])]; simp
  · intro N _ _ P hP _ e h
    let r : PrimeSpectrum T := ⟨P, hP⟩
    by_cases hr : r ≤ q
    · exact len_quot (h r ((supp_quot (r := r) e).2 le_rfl) hr ▸ e)
    · rw [len_zero.2 (mt (supp_quot (r := r) e).1 hr)]; simp
  · intro N₁ N₂ N₃ _ _ _ _ _ _ f g hf hg h h1 h3 H
    rw [Module.support_of_exact h hf hg] at H
    rw [len_add f g hf hg h]
    exact WithTop.add_ne_top.2 ⟨h1 fun r hr => H r (.inl hr), h3 fun r hr => H r (.inr hr)⟩

end ChangeOfWeight.LocalLengthQuotient
end
end
section

noncomputable section
namespace ChangeOfWeight.LocalLengthQuotient
open Function DerivedPatching.ModuleLengths

theorem quoEqv {T : Type} [CommRing T] {A B K : Type} [AddCommGroup A] [Module T A] [AddCommGroup B]
    [Module T B] [AddCommGroup K] [Module T K] (g : B →ₗ[T] A) (u : B ≃ₗ[T] K) (u' : A ≃ₗ[T] K) (x : T)
    (h : ∀ v, u' (g v) = x • u v) : Nonempty ((A ⧸ LinearMap.range g) ≃ₗ[T] Quo x K) := by
  refine ⟨Submodule.Quotient.equiv _ _ u' ?_⟩
  ext m
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_map]
  constructor
  · rintro ⟨y, ⟨v, rfl⟩, rfl⟩
    exact ⟨u v, Submodule.mem_top, (h v).symm⟩
  · rintro ⟨b, -, rfl⟩
    exact ⟨g (u.symm b), ⟨_, rfl⟩, by rw [LinearEquiv.coe_coe, h, LinearEquiv.apply_symm_apply]⟩

theorem torEqv {T : Type} [CommRing T] {A B K : Type} [AddCommGroup A] [Module T A] [AddCommGroup B]
    [Module T B] [AddCommGroup K] [Module T K] (g : A →ₗ[T] B) (w : A ≃ₗ[T] K) (w' : B ≃ₗ[T] K) (x : T)
    (h : ∀ v, w' (g v) = x • w v) : Nonempty (LinearMap.ker g ≃ₗ[T] Tor x K) := by
  refine ⟨w.ofSubmodules _ _ ?_⟩
  ext m
  rw [Submodule.mem_map, LinearMap.mem_ker, LinearMap.lsmul_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [LinearMap.mem_ker] at hy
    rw [LinearEquiv.coe_coe, ← h, hy, map_zero]
  · intro hm
    refine ⟨w.symm m, ?_, by simp⟩
    rw [LinearMap.mem_ker]
    apply w'.injective
    rw [h, LinearEquiv.apply_symm_apply, hm, map_zero]

theorem lgP_longExact_eq_quo_add_tor {T : Type} [CommRing T] (𝔭 : Ideal T) [h𝔭 : 𝔭.IsPrime] (L : LongExactSequence₂ T) (k : ℕ) (x : T)
    {K K' : Type} [AddCommGroup K] [Module T K] [AddCommGroup K'] [Module T K']
    (u : L.X k ≃ₗ[T] K) (u' : L.X (k + 1) ≃ₗ[T] K) (h : ∀ v, u' (L.f k v) = x • u v)
    (w : L.X (k + 2 + 1) ≃ₗ[T] K') (w' : L.X (k + 2 + 1 + 1) ≃ₗ[T] K')
    (h' : ∀ v, w' (L.f (k + 2 + 1) v) = x • w v) :
    lgP 𝔭 (L.X (k + 2)) = lgP 𝔭 (Quo x K) + lgP 𝔭 (Tor x K') := by
  have ex : Exact (L.f (k + 1)) (L.f (k + 2)) := LinearMap.exact_iff.2 (L.ex (k + 1)).symm
  have e1 := len_ex (p := ⟨𝔭, h𝔭⟩) ex
  obtain ⟨q1⟩ := quoEqv (L.f k) u u' x h
  obtain ⟨q2⟩ := torEqv (L.f (k + 2 + 1)) w w' x h'
  have q1' : LinearMap.range (L.f (k + 1)) ≃ₗ[T] Quo x K :=
    ((L.f (k + 1)).quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ (L.ex k).symm)).trans q1
  have q2' : LinearMap.range (L.f (k + 2)) ≃ₗ[T] Tor x K' := (LinearEquiv.ofEq _ _ (L.ex (k + 2))).trans q2
  show len ⟨𝔭, h𝔭⟩ (L.X (k + 2)) = len ⟨𝔭, h𝔭⟩ (Quo x K) + len ⟨𝔭, h𝔭⟩ (Tor x K')
  rw [e1, len_eqv q1', len_eqv q2']

theorem torZero {T : Type} [CommRing T] (𝔭 : Ideal T) [h𝔭 : 𝔭.IsPrime] (L : LongExactSequence₂ T) (x : T) {K : Type}
    [AddCommGroup K] [Module T K] (u : L.X 0 ≃ₗ[T] K) (u' : L.X (0 + 1) ≃ₗ[T] K)
    (h : ∀ v, u' (L.f 0 v) = x • u v) : lgP 𝔭 (Tor x K) = 0 := by
  have : Subsingleton (Tor x K) := by
    refine subsingleton_of_forall_eq 0 fun m => Subtype.ext ?_
    have hm : x • (m : K) = 0 := by
      have := m.2
      rw [LinearMap.mem_ker, LinearMap.lsmul_apply] at this
      exact this
    have h0 : L.f 0 (u.symm m) = 0 := u'.injective (by rw [h, LinearEquiv.apply_symm_apply, hm, map_zero])
    have h1 : u.symm m = 0 := L.inj (h0.trans (map_zero _).symm)
    simpa using congrArg u h1
  show len ⟨𝔭, h𝔭⟩ (Tor x K) = 0
  exact len_zero.2 (by simp [Module.support_eq_empty])

end ChangeOfWeight.LocalLengthQuotient
end
end
section

noncomputable section
namespace ChangeOfWeight.LocalLengthQuotient
open Function DerivedPatching.ModuleLengths

theorem deltaFunctor_length_quo_add_tor {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (ξ : Ideal T) [hξ : ξ.IsPrime]
    (x : T) (D D₁ : Ob) (hS : 𝒦.SesX x D D₁) :
    (∀ j, lgP ξ (𝒦.K j D₁) = lgP ξ (Quo x (𝒦.K j D)) + lgP ξ (Tor x (𝒦.K (j + 1) D))) ∧
      lgP ξ (Tor x (𝒦.K 0 D)) = 0 := by
  obtain ⟨L, hL⟩ := 𝒦.longExact_of_sesMul x D D₁ hS
  refine ⟨fun j => ?_, ?_⟩
  · obtain ⟨u, u', u'', hu⟩ := hL j
    obtain ⟨w, w', -, hw⟩ := hL (j + 1)
    have := lgP_longExact_eq_quo_add_tor ξ L (3 * j) x u u' hu w w' hw
    exact Eq.trans (len_eqv (p := ⟨ξ, hξ⟩) u'').symm this
  · obtain ⟨u, u', -, hu⟩ := hL 0
    exact torZero ξ L x u u' hu

theorem alternating_sum_telescope (Q t : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (-1 : ℤ) ^ j * (Q j + t (j + 1)) =
      ∑ j ∈ Finset.range n, (-1 : ℤ) ^ j * (Q j - t j) + t 0 - (-1 : ℤ) ^ n * t n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ]
    ring

theorem chiEq {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (ξ : Ideal T) [hξ : ξ.IsPrime]
    (x : T) (D D₁ : Ob) (hS : 𝒦.SesX x D D₁) (hfin : 𝒦.Fin ξ D₁) :
    (∀ j, lgP ξ (Quo x (𝒦.K j D)) < ⊤ ∧ lgP ξ (Tor x (𝒦.K j D)) < ⊤) ∧
      𝒦.chi ξ D₁ = ∑ j ∈ Finset.range (𝒦.D + 1), (-1 : ℤ) ^ j *
        (((lgP ξ (Quo x (𝒦.K j D))).toNat : ℤ) - ((lgP ξ (Tor x (𝒦.K j D))).toNat : ℤ)) := by
  obtain ⟨hq, h0⟩ := deltaFunctor_length_quo_add_tor 𝒦 ξ x D D₁ hS
  have fq : ∀ j, lgP ξ (Quo x (𝒦.K j D)) < ⊤ ∧ lgP ξ (Tor x (𝒦.K (j + 1) D)) < ⊤ := fun j => by
    have := hfin j
    rw [hq j] at this
    exact ⟨lt_of_le_of_lt le_self_add this, lt_of_le_of_lt le_add_self this⟩
  refine ⟨fun j => ⟨(fq j).1, ?_⟩, ?_⟩
  · cases j with
    | zero => rw [h0]; exact ENat.coe_lt_top 0
    | succ i => exact (fq i).2
  · have htop : lgP ξ (Tor x (𝒦.K (𝒦.D + 1) D)) = 0 := by
      have := 𝒦.top (𝒦.D + 1) D (Nat.lt_succ_self _)
      show len ⟨ξ, hξ⟩ _ = 0
      exact len_zero.2 (by simp [Module.support_eq_empty])
    have e : ∀ j, ((lgP ξ (𝒦.K j D₁)).toNat : ℤ) = ((lgP ξ (Quo x (𝒦.K j D))).toNat : ℤ) +
        ((lgP ξ (Tor x (𝒦.K (j + 1) D))).toNat : ℤ) := fun j => by
      rw [hq j, ENat.toNat_add (fq j).1.ne (fq j).2.ne]
      push_cast
      ring
    unfold DeltaFunctor.chi alternatingLength
    simp only [e]
    refine (alternating_sum_telescope (fun j => ((lgP ξ (Quo x (𝒦.K j D))).toNat : ℤ))
      (fun j => ((lgP ξ (Tor x (𝒦.K j D))).toNat : ℤ)) (𝒦.D + 1)).trans ?_
    simp only [h0, htop]
    simp

end ChangeOfWeight.LocalLengthQuotient
end
end
section

noncomputable section
namespace ChangeOfWeight.LocalLengthQuotient
open Function DerivedPatching.ModuleLengths

theorem dimCancel (d : WithBot ℕ∞) (hd : d ≠ ⊥) (δ : ℕ) (h : ((δ + 1 : ℕ) : WithBot ℕ∞) ≤ d + 1) :
    (δ : WithBot ℕ∞) ≤ d := by
  obtain ⟨n, rfl⟩ := WithBot.ne_bot_iff_exists.1 hd
  induction n using ENat.recTopCoe with
  | top => exact WithBot.coe_le_coe.2 le_top
  | coe m =>
    have h1 : δ + 1 ≤ m + 1 := by exact_mod_cast h
    have h2 : δ ≤ m := by omega
    exact_mod_cast h2

theorem dimNe {T : Type} [CommRing T] (ξ : Ideal T) [ξ.IsPrime] : ringKrullDim (T ⧸ ξ) ≠ ⊥ := by
  have : Nontrivial (T ⧸ ξ) := Ideal.Quotient.nontrivial_iff.2 (Ideal.IsPrime.ne_top ‹_›)
  exact ne_bot_of_le_ne_bot (by simp) ringKrullDim_nonneg_of_nontrivial

theorem noSucc (δ : ℕ) (h : (δ : WithBot ℕ∞) + 1 ≤ δ) : False := by
  have : ((δ + 1 : ℕ) : WithBot ℕ∞) ≤ (δ : ℕ) := by exact_mod_cast h
  have : δ + 1 ≤ δ := by exact_mod_cast this
  omega

theorem supLe {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (I : Ideal T) (D : Ob)
    (Z : Ideal T) [Z.IsPrime] (hF : IsFiniteKilledBy 𝒦 I D) (hc : 𝒦.chi Z D ≠ 0) : I ≤ Z := by
  have : ∃ j, lgP Z (𝒦.K j D) ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hc
    unfold DeltaFunctor.chi alternatingLength
    simp [hn]
  obtain ⟨j, hj⟩ := this
  intro a ha
  exact memOfKill Z _ a (fun v => (hF.2 j).2 a ha v) hj

theorem finite_length_of_fibre_ringKrullDim_le {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (I : Ideal T) (D₁ V₁ : Ob) (x₁ : T)
    (m₁ ξ : Ideal T) [hξ : ξ.IsPrime] (δ : ℕ) (hF : IsFiniteKilledBy 𝒦 I D₁) (hK : Kills 𝒦 x₁ D₁)
    (hCl : ClAt 𝒦 D₁ V₁ m₁) (hξm : ξ ≤ m₁) (hξd : (δ : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ ξ))
    (exists_place_above₆ : ∀ (P : Ideal T) (_ : P.IsPrime), P ≤ m₁ → x₁ ∈ P → 𝒦.Sup P V₁ →
      ringKrullDim (T ⧸ P) ≤ (δ : WithBot ℕ∞)) : 𝒦.Fin ξ D₁ := by
  intro j
  refine lt_top_iff_ne_top.2 (lenFin I hF.1 ⟨ξ, hξ⟩ (𝒦.K j D₁) (hF.2 j).1 (hF.2 j).2 ?_)
  intro r hr hrq0
  have hrq : r.1 ≤ ξ := hrq0
  by_contra hne
  have hlt : r.1 < ξ := lt_of_le_of_ne hrq (fun e => hne (PrimeSpectrum.ext e))
  have hl : lgP r.1 (𝒦.K j D₁) ≠ 0 := fun e => (len_zero.1 e) hr
  have hx : x₁ ∈ r.1 := memOfKill r.1 _ x₁ (hK j) hl
  obtain ⟨a, haξ, har⟩ := SetLike.exists_of_lt hlt
  have hd := dimStep r.1 ξ hrq a haξ har
  have hsup : 𝒦.Sup r.1 V₁ := ⟨j, by rw [← hCl r.1 r.2 (hrq.trans hξm) j]; exact hl⟩
  have hb := exists_place_above₆ r.1 r.2 (hrq.trans hξm) hx hsup
  exact noSucc δ (((add_le_add hξd (le_refl 1)).trans hd).trans hb)

end ChangeOfWeight.LocalLengthQuotient
end
end
section

noncomputable section
namespace ChangeOfWeight

theorem stepBHolds (h1 : ChangeOfWeight.T.LongExactEulerVanishing) (h2 : ChangeOfWeight.T.LongExactTwoOutOfThree) (h3 : ChangeOfWeight.T.HerbrandQuotientDimOne) (h4 : ChangeOfWeight.T.EulerLengthAdditivity) :
    ChangeOfWeight.T.WeightStepSpecialization := by
  intro T _ Ob 𝒦 I D D₁ V₁ x₁ m₁ _ δ Z _ hFD hFD1 hS hK hCl hZm hxm hxZ hFZ hχZ hdZ hdim huniq exists_place_above₆
  have hJ : Z ⊔ Ideal.span {x₁} ≤ m₁ := sup_le hZm ((Ideal.span_singleton_le_iff_mem _).2 hxm)
  obtain ⟨ξ, hξmin, hξm⟩ := Ideal.exists_minimalPrimes_le hJ
  have hξ : ξ.IsPrime := hξmin.1.1
  have hZξ : Z ≤ ξ := le_sup_left.trans hξmin.1.2
  have hxξ : x₁ ∈ ξ := hξmin.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x₁))
  have hmin : ∀ Q : Ideal T, Q.IsPrime → Z ⊔ Ideal.span {x₁} ≤ Q → Q ≤ ξ → Q = ξ :=
    fun Q hQ hle hQξ => le_antisymm hQξ (hξmin.2 ⟨hQ, hle⟩ hQξ)
  have hdξ : ringKrullDim (T ⧸ ξ) + 1 = ringKrullDim (T ⧸ Z) :=
    hdim ξ hξ hZξ hξm hxξ (fun Q' hQ' h1 h2 => hmin Q' hQ' h1 h2)
  have hδξ : (δ : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ ξ) :=
    LocalLengthQuotient.dimCancel _ (LocalLengthQuotient.dimNe ξ) δ (hdξ ▸ hdZ)
  have hIZ : I ≤ Z := LocalLengthQuotient.supLe 𝒦 I D Z hFD hχZ
  have hfin1 : 𝒦.Fin ξ D₁ := LocalLengthQuotient.finite_length_of_fibre_ringKrullDim_le 𝒦 I D₁ V₁ x₁ m₁ ξ δ hFD1 hK hCl hξm hδξ exists_place_above₆
  obtain ⟨hQT, hchi⟩ := LocalLengthQuotient.chiEq 𝒦 ξ x₁ D D₁ hS hfin1
  have huq : ∀ (P : Ideal T) (hP : P.IsPrime), (P.IsPrime ∧ I ≤ P ∧ P ≤ ξ ∧ x₁ ∉ P ∧
      ∀ Q : Ideal T, Q.IsPrime → P ⊔ Ideal.span {x₁} ≤ Q → Q ≤ ξ → Q = ξ) →
      (∀ j, lgP P (𝒦.K j D) < ⊤) → alternatingLength P (𝒦.D + 1) (fun j => 𝒦.K j D) ≠ 0 → P = Z := by
    intro P hP hA hPF hPc
    refine huniq P hP hA.2.1 (hA.2.2.1.trans hξm) hA.2.2.2.1 hPF hPc ?_
    have hd := LocalLengthQuotient.dimStep P ξ hA.2.2.1 x₁ hxξ hA.2.2.2.1
    push_cast
    exact (add_le_add hδξ (le_refl 1)).trans hd
  have hH := h3 T I x₁ ξ 𝒦.D (fun j => 𝒦.K j D) hFD.1 (hIZ.trans hZξ) hxξ (fun j => hFD.2 j) hQT
  have hq := hH.2 Z inferInstance ⟨inferInstance, hIZ, hZξ, hxZ, hmin⟩ hFZ hχZ huq
  have hV : ∀ j, lgP ξ (𝒦.K j D₁) = lgP ξ (𝒦.K j V₁) := fun j => hCl ξ hξ hξm j
  refine ⟨ξ, hξ, hξm, hδξ, fun j => (hV j) ▸ hfin1 j, ?_⟩
  have hc : 𝒦.chi ξ V₁ = 𝒦.chi ξ D₁ := by
    unfold DeltaFunctor.chi alternatingLength
    exact Finset.sum_congr rfl (fun j _ => by rw [hV j])
  rw [hc, hchi]
  exact hq

end ChangeOfWeight
end
end
section

namespace ChangeOfWeight.HerbrandQuotient₂

theorem krull {T : Type} [CommRing T] (I : Ideal T) (hI : IsNoetherianRing (T ⧸ I))
    (q P r : PrimeSpectrum T) (a : T) (hIP : I ≤ P.1) (hPq : P ≤ q) (haq : a ∈ q.1)
    (hmin : ∀ p : PrimeSpectrum T, P ≤ p → a ∈ p.1 → p ≤ q → p = q)
    (hPr : P ≤ r) (hrq : r ≤ q) (har : a ∉ r.1) : r = P := by
  by_contra hne
  haveI : IsNoetherianRing (T ⧸ P.1) :=
    isNoetherianRing_of_surjective (T ⧸ I) (T ⧸ P.1) (Ideal.Quotient.factor hIP)
      (Ideal.Quotient.factor_surjective hIP)
  haveI := P.2
  haveI := q.2
  haveI := r.2
  let π := Ideal.Quotient.mk P.1
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker π = P.1 := Ideal.mk_ker
  have cq : (q.1.map π).comap π = q.1 := by
    rw [Ideal.comap_map_of_surjective _ hπ, ← RingHom.ker_eq_comap_bot, hker, sup_eq_left.2 hPq]
  have cr : (r.1.map π).comap π = r.1 := by
    rw [Ideal.comap_map_of_surjective _ hπ, ← RingHom.ker_eq_comap_bot, hker, sup_eq_left.2 hPr]
  haveI hQ : (q.1.map π).IsPrime := Ideal.map_isPrime_of_surjective hπ (hker.le.trans hPq)
  haveI hR : (r.1.map π).IsPrime := Ideal.map_isPrime_of_surjective hπ (hker.le.trans hPr)
  have hm : q.1.map π ∈ (Ideal.span {π a}).minimalPrimes := by
    refine ⟨⟨hQ, (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem _ haq)⟩, ?_⟩
    rintro J ⟨hJ, hJa⟩ hJQ
    have h1 : (⟨J.comap π, Ideal.comap_isPrime _ _⟩ : PrimeSpectrum T) = q := by
      refine hmin _ ?_ ?_ ?_
      · show P.1 ≤ J.comap π
        intro t ht
        show π t ∈ J
        rw [Ideal.Quotient.eq_zero_iff_mem.2 ht]; exact J.zero_mem
      · show π a ∈ J
        exact hJa (Ideal.mem_span_singleton_self _)
      · show J.comap π ≤ q.1
        rw [← cq]; exact Ideal.comap_mono hJQ
    have h2 : J.comap π = q.1 := congrArg PrimeSpectrum.asIdeal h1
    rw [← h2, Ideal.map_comap_of_surjective _ hπ]
  have hQ1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {π a}) _ hm
  have hb : (⊥ : Ideal (T ⧸ P.1)) < r.1.map π := by
    refine bot_lt_iff_ne_bot.2 fun h => hne ?_
    have : r.1 ≤ P.1 := by rw [← cr, h, ← RingHom.ker_eq_comap_bot, hker]
    exact PrimeSpectrum.ext (le_antisymm this hPr)
  have hrQ : r.1.map π < q.1.map π := by
    refine lt_of_le_of_ne (Ideal.map_mono hrq) fun h => har ?_
    rw [← cr, h, cq]; exact haq
  haveI : (⊥ : Ideal (T ⧸ P.1)).IsPrime := Ideal.isPrime_bot
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hb
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hrQ
  rw [Ideal.height_bot, zero_add] at h1
  have : (2 : ℕ∞) ≤ 1 :=
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ (r.1.map π).height + 1 := add_le_add_left h1 1
      _ ≤ (q.1.map π).height := h2
      _ ≤ 1 := hQ1
  exact absurd this (by decide)

end ChangeOfWeight.HerbrandQuotient₂
end
section

open Function

namespace ChangeOfWeight.HerbrandQuotient₂

theorem quoEquiv {T : Type} [CommRing T] (I : Ideal T) (p : Ideal (T ⧸ I)) :
    Nonempty ((T ⧸ p.comap (Ideal.Quotient.mk I)) ≃ₗ[T] ((T ⧸ I) ⧸ p)) := by
  let φ : T →ₗ[T] (T ⧸ I) ⧸ p := Algebra.linearMap T ((T ⧸ I) ⧸ p)
  have hs : Surjective φ := fun y => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨w, rfl⟩
  have hk : LinearMap.ker φ = p.comap (Ideal.Quotient.mk I) := by
    ext t
    simp only [LinearMap.mem_ker, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem
  exact ⟨(Submodule.quotEquivOfEq _ _ hk.symm).trans (φ.quotKerEquivOfSurjective hs)⟩

theorem finite_killed_module_induction {T : Type} [CommRing T] (I : Ideal T) (hI : IsNoetherianRing (T ⧸ I))
    {motive : (N : Type) → [AddCommGroup N] → [Module T N] → Prop}
    (sub : ∀ (N : Type) [AddCommGroup N] [Module T N] [Subsingleton N], motive N)
    (quo : ∀ (N : Type) [AddCommGroup N] [Module T N] (P : Ideal T), P.IsPrime → I ≤ P →
      (N ≃ₗ[T] T ⧸ P) → motive N)
    (ex : ∀ (N₁ N₂ N₃ : Type) [AddCommGroup N₁] [Module T N₁] [AddCommGroup N₂] [Module T N₂]
      [AddCommGroup N₃] [Module T N₃] (f : N₁ →ₗ[T] N₂) (g : N₂ →ₗ[T] N₃),
      Injective f → Surjective g → Exact f g → motive N₁ → motive N₃ → motive N₂)
    (M : Type) [AddCommGroup M] [Module T M] (hM : Module.Finite T M)
    (hk : ∀ a ∈ I, ∀ v : M, a • v = 0) : motive M := by
  letI : Module (T ⧸ I) M := Module.IsTorsionBySet.module (I := I) (fun v a => hk a.1 a.2 v)
  haveI : IsScalarTower T (T ⧸ I) M := IsScalarTower.of_algebraMap_smul fun t v => rfl
  haveI : Module.Finite (T ⧸ I) M := Module.Finite.of_restrictScalars_finite T (T ⧸ I) M
  suffices H : ∀ (N : Type) [AddCommGroup N] [Module (T ⧸ I) N] [Module.Finite (T ⧸ I) N]
      [Module T N] [IsScalarTower T (T ⧸ I) N], motive N from H M
  intro N _ _ hN
  induction hN using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime with
  | subsingleton N => intro _ _; exact sub N
  | quotient N p e =>
    intro _ _
    obtain ⟨e'⟩ := quoEquiv I p.1
    haveI := p.2
    refine quo N _ (Ideal.comap_isPrime _ _) (fun t ht => ?_) ((e.restrictScalars T).trans e'.symm)
    simp [Ideal.Quotient.eq_zero_iff_mem.2 ht, Submodule.zero_mem]
  | exact N₁ N₂ N₃ f g hf hg h h1 h3 =>
    intro _ _
    letI : Module T N₁ := Module.compHom N₁ (algebraMap T (T ⧸ I))
    haveI : IsScalarTower T (T ⧸ I) N₁ := IsScalarTower.of_algebraMap_smul fun t v => rfl
    letI : Module T N₃ := Module.compHom N₃ (algebraMap T (T ⧸ I))
    haveI : IsScalarTower T (T ⧸ I) N₃ := IsScalarTower.of_algebraMap_smul fun t v => rfl
    exact ex N₁ N₂ N₃ (f.restrictScalars T) (g.restrictScalars T) hf hg h h1 h3

end ChangeOfWeight.HerbrandQuotient₂
end
section

open Function DerivedPatching.ModuleLengths

namespace ChangeOfWeight.HerbrandQuotient₂

variable {T : Type} [CommRing T]

theorem lenLeInj {M N : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N]
    (p : PrimeSpectrum T) (f : M →ₗ[T] N) (hf : Injective f) : len p M ≤ len p N :=
  Module.length_le_of_injective _ (LocalizedModule.map_injective _ f hf)

theorem len_le_of_surjective₂ {M N : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N]
    (p : PrimeSpectrum T) (f : M →ₗ[T] N) (hf : Surjective f) : len p N ≤ len p M :=
  Module.length_le_of_surjective _ (LocalizedModule.map_surjective _ f hf)

theorem lenSub {M : Type} [AddCommGroup M] [Module T M] [Subsingleton M] (p : PrimeSpectrum T) :
    len p M = 0 := len_zero.2 (by simp [Module.support_eq_empty])

theorem lenOne (p : PrimeSpectrum T) : len p (T ⧸ p.1) = 1 := by
  let A := Localization.AtPrime p.1
  let v : LocalizedModule p.1.primeCompl (T ⧸ p.1) := LocalizedModule.mk 1 1
  have h1 : IsLocalRing.maximalIdeal A ≤ LinearMap.ker (LinearMap.toSpanSingleton A _ v) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro r hr
    have : r • (1 : T ⧸ p.1) = 0 := by
      rw [← Algebra.algebraMap_eq_smul_one]; exact Ideal.Quotient.eq_zero_iff_mem.2 hr
    rw [Ideal.mem_comap, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, algebraMap_smul,
      LocalizedModule.smul'_mk, this, LocalizedModule.zero_mk]
  have h2 : Surjective (Submodule.liftQ _ _ h1) := fun w => by
    induction w using LocalizedModule.induction_on with | _ m s =>
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective m
    refine ⟨Submodule.Quotient.mk (Localization.mk r s), ?_⟩
    rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, LocalizedModule.mk_smul_mk, mul_one,
      ← Algebra.algebraMap_eq_smul_one]; rfl
  have := (isSimpleModule_iff_isCoatom (m := IsLocalRing.maximalIdeal A)).2
    (IsLocalRing.maximalIdeal.isMaximal A).out
  have hle : len p (T ⧸ p.1) ≤ 1 :=
    (Module.length_le_of_surjective _ h2).trans (Module.length_eq_one _ _).le
  have hne : len p (T ⧸ p.1) ≠ 0 := fun e => len_zero.1 e ((supp_quot (.refl _ _)).2 le_rfl)
  generalize len p (T ⧸ p.1) = n at hle hne
  rcases ENat.le_one_iff_eq_zero_or_eq_one.1 hle with h | h
  · exact absurd h hne
  · exact h

theorem lenFin (I : Ideal T) (hI : IsNoetherianRing (T ⧸ I)) (q : PrimeSpectrum T) (L : Type)
    [AddCommGroup L] [Module T L] (hL : Module.Finite T L) (hk : ∀ a ∈ I, ∀ v : L, a • v = 0) :
    (∀ r ∈ Module.support T L, r ≤ q → r = q) → len q L ≠ ⊤ := by
  refine finite_killed_module_induction I hI (motive := fun N _ _ => (∀ r ∈ Module.support T N, r ≤ q → r = q) → len q N ≠ ⊤)
    ?_ ?_ ?_ L hL hk
  · intro N _ _ _ _; rw [lenSub]; simp
  · intro N _ _ P hP _ e h
    let r : PrimeSpectrum T := ⟨P, hP⟩
    by_cases hr : r ≤ q
    · have h1 : P = q.1 := congrArg PrimeSpectrum.asIdeal (h r ((supp_quot (r := r) e).2 le_rfl) hr)
      rw [len_eqv e]
      subst h1
      rw [lenOne]; simp
    · rw [len_zero.2 (mt (supp_quot (r := r) e).1 hr)]; simp
  · intro N₁ N₂ N₃ _ _ _ _ _ _ f g hf hg h h1 h3 H
    rw [Module.support_of_exact h hf hg] at H
    rw [len_add f g hf hg h]
    exact WithTop.add_ne_top.2 ⟨h1 fun r hr => H r (.inl hr), h3 fun r hr => H r (.inr hr)⟩

end ChangeOfWeight.HerbrandQuotient₂
end
section

open Function DerivedPatching.ModuleLengths

namespace ChangeOfWeight.HerbrandQuotient₂

variable {T : Type} [CommRing T]

theorem lenTop (p q : PrimeSpectrum T) (hpq : p < q) : len q (T ⧸ p.1) = ⊤ := by
  by_contra hne
  obtain ⟨s, hsq, hsp⟩ := SetLike.exists_of_lt (show p.1 < q.1 from hpq)
  haveI := p.2
  haveI := q.2
  let A := Localization.AtPrime q.1
  let D := LocalizedModule q.1.primeCompl (T ⧸ p.1)
  haveI : IsArtinian A D :=
    (isFiniteLength_iff_isNoetherian_isArtinian.1 (Module.length_ne_top_iff.1 hne)).2
  let μ0 : (T ⧸ p.1) →ₗ[T] (T ⧸ p.1) := LinearMap.lsmul T (T ⧸ p.1) s
  have hμ0 : Injective μ0 := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro m hm
    obtain ⟨m0, rfl⟩ := Ideal.Quotient.mk_surjective m
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply, Algebra.smul_def] at hm
    change Ideal.Quotient.mk p.1 s * Ideal.Quotient.mk p.1 m0 = 0 at hm
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hm
    rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact (p.2.mem_or_mem hm).resolve_left fun h => hsp (by simpa using h)
  let μ : D →ₗ[A] D := LocalizedModule.map q.1.primeCompl μ0
  have hi : Injective μ := LocalizedModule.map_injective _ μ0 hμ0
  obtain ⟨y, hy⟩ := IsArtinian.surjective_of_injective_endomorphism μ hi (LocalizedModule.mk 1 1)
  induction y using LocalizedModule.induction_on with | _ m t =>
  obtain ⟨m0, rfl⟩ := Ideal.Quotient.mk_surjective m
  rw [LocalizedModule.map_mk, LocalizedModule.mk_eq] at hy
  obtain ⟨u, hu⟩ := hy
  have h1 : u.1 * (s * m0) - u.1 * t.1 ∈ p.1 := by
    simp only [one_smul, μ0, LinearMap.lsmul_apply, Submonoid.smul_def, Algebra.smul_def, mul_one] at hu
    change Ideal.Quotient.mk p.1 u.1 * (Ideal.Quotient.mk p.1 s * Ideal.Quotient.mk p.1 m0) =
      Ideal.Quotient.mk p.1 u.1 * Ideal.Quotient.mk p.1 t.1 at hu
    rw [← map_mul, ← map_mul, ← map_mul, Ideal.Quotient.eq] at hu
    exact hu
  have h2 : u.1 * t.1 ∈ q.1 := by
    have h3 : u.1 * (s * m0) ∈ q.1 := q.1.mul_mem_left _ (q.1.mul_mem_right _ hsq)
    have h4 := q.1.sub_mem h3 (hpq.le h1)
    simpa using h4
  rcases q.2.mem_or_mem h2 with h | h
  · exact u.2 h
  · exact t.2 h

theorem lenSupp (p q : PrimeSpectrum T) (hpq : p < q) {L : Type} [AddCommGroup L] [Module T L]
    (hp : p ∈ Module.support T L) : len q L = ⊤ := by
  obtain ⟨m, hm⟩ := Module.mem_support_iff_exists_annihilator.1 hp
  let φ := LinearMap.toSpanSingleton T L m
  have hJ : LinearMap.ker φ ≤ p.1 := fun t ht =>
    hm ((Submodule.mem_annihilator_span_singleton _ _).2 (by simpa [φ] using ht))
  have e1 : len q (T ⧸ p.1) ≤ len q (T ⧸ LinearMap.ker φ) :=
    len_le_of_surjective₂ q (Submodule.factor hJ) (Submodule.factor_surjective hJ)
  have e2 : len q (T ⧸ LinearMap.ker φ) ≤ len q L :=
    lenLeInj q ((LinearMap.range φ).subtype ∘ₗ φ.quotKerEquivRange.toLinearMap)
      (Subtype.val_injective.comp φ.quotKerEquivRange.injective)
  rw [lenTop p q hpq] at e1
  exact top_le_iff.1 (e1.trans e2)

end ChangeOfWeight.HerbrandQuotient₂
end
section

open Function DerivedPatching.ModuleLengths Pointwise

namespace ChangeOfWeight.HerbrandQuotient₂

variable {T : Type} [CommRing T]

def Admis (I : Ideal T) (q : PrimeSpectrum T) (a : T) (r : PrimeSpectrum T) : Prop :=
  I ≤ r.1 ∧ r ≤ q ∧ a ∉ r.1 ∧ ∀ p : PrimeSpectrum T, r ≤ p → a ∈ p.1 → p ≤ q → p = q

def SupportAvoidsBelow (q : PrimeSpectrum T) (a : T) (M : Type) [AddCommGroup M] [Module T M] : Prop :=
  ∀ p ∈ Module.support T M, p ≤ q → a ∈ p.1 → p = q

noncomputable def eMult (q : PrimeSpectrum T) (a : T) (r : PrimeSpectrum T) : ℕ :=
  (len q (QuotSMulTop a (T ⧸ r.1))).toNat

noncomputable def hQuot (q : PrimeSpectrum T) (a : T) (M : Type) [AddCommGroup M] [Module T M] : ℤ :=
  ((len q (QuotSMulTop a M)).toNat : ℤ) - ((len q (Ker a M)).toNat : ℤ)

open Classical in
def Concl (I : Ideal T) (q : PrimeSpectrum T) (a : T) (M : Type) [AddCommGroup M] [Module T M] : Prop :=
  len q (QuotSMulTop a M) ≠ ⊤ ∧ len q (Ker a M) ≠ ⊤ ∧ (∀ r, Admis I q a r → len r M ≠ ⊤) ∧
  (∃ S : Finset (PrimeSpectrum T), ∀ r, Admis I q a r → r ∉ S → len r M = 0) ∧
  ∀ S : Finset (PrimeSpectrum T), (∀ r, Admis I q a r → r ∉ S → len r M = 0) →
    hQuot q a M = ∑ r ∈ S, if Admis I q a r then ((len r M).toNat : ℤ) * (eMult q a r : ℤ) else 0

theorem concl_of_len_eq_zero (I : Ideal T) (q : PrimeSpectrum T) (a : T) (M : Type) [AddCommGroup M] [Module T M]
    (hQ : len q (QuotSMulTop a M) ≠ ⊤) (hK : len q (QuotSMulTop a M) = len q (Ker a M))
    (h0 : ∀ r, Admis I q a r → len r M = 0) : Concl I q a M := by
  refine ⟨hQ, hK ▸ hQ, fun r hr => by rw [h0 r hr]; simp, ⟨∅, fun r hr _ => h0 r hr⟩, fun S _ => ?_⟩
  rw [hQuot, hK, sub_self]
  refine (Finset.sum_eq_zero fun r _ => ?_).symm
  split_ifs with h
  · simp [h0 r h]
  · rfl

theorem suppQuo {M : Type} [AddCommGroup M] [Module T M] (a : T) :
    Module.support T (QuotSMulTop a M) ⊆ Module.support T M :=
  Module.support_subset_of_surjective _ (Submodule.mkQ_surjective _)

theorem suppKer {M : Type} [AddCommGroup M] [Module T M] (a : T) :
    Module.support T (Ker a M) ⊆ Module.support T M :=
  Module.support_subset_of_injective (Ker a M).subtype Subtype.val_injective

theorem caseA (I : Ideal T) (q : PrimeSpectrum T) (a : T) (N : Type) [AddCommGroup N] [Module T N]
    (P : PrimeSpectrum T) (e : N ≃ₗ[T] T ⧸ P.1) (hPq : ¬ P ≤ q) : Concl I q a N := by
  have hs := fun p => supp_quot (p := p) e
  have hq0 : q ∉ Module.support T N := fun h => hPq ((hs q).1 h)
  have h1 : len q (QuotSMulTop a N) = 0 := len_zero.2 fun h => hq0 (suppQuo a h)
  have h2 : len q (Ker a N) = 0 := len_zero.2 fun h => hq0 (suppKer a h)
  refine concl_of_len_eq_zero I q a N (by rw [h1]; simp) (h1.trans h2.symm) fun r hr => len_zero.2 fun h => ?_
  exact hPq (((hs r).1 h).trans hr.2.1)

theorem caseB (I : Ideal T) (q : PrimeSpectrum T) (a : T) (ha : a ∈ q.1) (N : Type) [AddCommGroup N]
    [Module T N] (e : N ≃ₗ[T] T ⧸ q.1) : Concl I q a N := by
  have hs := fun p => supp_quot (p := p) e
  have hk : ∀ v : N, a • v = 0 := fun v => e.injective (by
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (e v)
    rw [map_smul, ← ht, map_zero, Algebra.smul_def]
    change Ideal.Quotient.mk q.1 a * Ideal.Quotient.mk q.1 t = 0
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (q.1.mul_mem_right _ ha))
  have hN : len q N = 1 := by rw [len_eqv e]; exact lenOne q
  have hb : (a • ⊤ : Submodule T N) = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hv
    simp [hk w]
  have h1 : len q (QuotSMulTop a N) = len q N := by
    refine le_antisymm (len_le_of_surjective₂ q _ (Submodule.mkQ_surjective _)) (lenLeInj q (Submodule.mkQ _) ?_)
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ]; exact hb
  have h2 : len q (Ker a N) = len q N :=
    le_antisymm (lenLeInj q (Ker a N).subtype Subtype.val_injective)
      (len_le_of_surjective₂ q (Ker a N).subtype fun v => ⟨⟨v, by simp [hk v]⟩, rfl⟩)
  refine concl_of_len_eq_zero I q a N (by rw [h1, hN]; simp) (h1.trans h2.symm) fun r hr => len_zero.2 fun h => ?_
  exact hr.2.2.1 ((le_antisymm hr.2.1 ((hs r).1 h)) ▸ ha)

end ChangeOfWeight.HerbrandQuotient₂
end
section

open Function DerivedPatching.ModuleLengths Pointwise

namespace ChangeOfWeight.HerbrandQuotient₂

variable {T : Type} [CommRing T]

theorem caseC (I : Ideal T) (hI : IsNoetherianRing (T ⧸ I)) (q : PrimeSpectrum T) (a : T) (ha : a ∈ q.1)
    (N : Type) [AddCommGroup N] [Module T N] (P : PrimeSpectrum T) (hIP : I ≤ P.1)
    (e : N ≃ₗ[T] T ⧸ P.1) (hPq : P ≤ q) (haP : a ∉ P.1) (H : SupportAvoidsBelow q a N) : Concl I q a N := by
  haveI := P.2
  have hs := fun p => supp_quot (p := p) e
  have hAdm : Admis I q a P := ⟨hIP, hPq, haP, fun p hp hap hpq => H p ((hs p).2 hp) hpq hap⟩
  have hr : ∀ r, Admis I q a r → r ≠ P → len r N = 0 := fun r hr hne => len_zero.2 fun h =>
    hne (krull I hI q P r a hIP hPq ha hAdm.2.2.2 ((hs r).1 h) hr.2.1 hr.2.2.1)
  have hP1 : len P N = 1 := by rw [len_eqv e]; exact lenOne P
  have hK : len q (Ker a N) = 0 := by
    have h0 : ∀ u ∈ Ker a N, e u = 0 := fun u hu => by
      have := congrArg e (show a • u = 0 from hu)
      rw [map_smul, map_zero, Algebra.smul_def, mul_eq_zero] at this
      exact this.resolve_left fun h => haP (Ideal.Quotient.eq_zero_iff_mem.1 h)
    haveI : Subsingleton (Ker a N) := ⟨fun ⟨u, hu⟩ ⟨w, hw⟩ =>
      Subtype.ext (e.injective ((h0 u hu).trans (h0 w hw).symm))⟩
    exact lenSub q
  have hQ : len q (QuotSMulTop a N) ≠ ⊤ := by
    haveI : Module.Finite T N := Module.Finite.equiv e.symm
    refine lenFin I hI q _ inferInstance (fun t ht v => ?_) (fun r hr hrq => ?_)
    · obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
      rw [← map_smul]
      have : t • w = 0 := e.injective (by
        obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (e w)
        rw [map_smul, ← hu, map_zero, Algebra.smul_def]
        change Ideal.Quotient.mk P.1 t * Ideal.Quotient.mk P.1 u = 0
        rw [← map_mul]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (P.1.mul_mem_right _ (hIP ht)))
      rw [this, map_zero]
    · rw [Module.support_quotSMulTop] at hr
      obtain ⟨hr1, hr2⟩ := hr
      exact H r hr1 hrq (by simpa using hr2)
  refine ⟨hQ, by rw [hK]; simp, fun r hr' => ?_,
    ⟨{P}, fun r hr' hrS => hr r hr' (by simpa using hrS)⟩, fun S hS => ?_⟩
  · by_cases h : r = P
    · subst h; rw [hP1]; simp
    · rw [hr r hr' h]; simp
  · have hPS : P ∈ S := by
      by_contra h
      have := hS P hAdm h
      rw [hP1] at this
      exact one_ne_zero this
    rw [Finset.sum_eq_single P (fun b _ hb => by
      split_ifs with h
      · simp [hr b h hb]
      · rfl) (fun h => absurd hPS h)]
    rw [if_pos hAdm, hP1, hQuot, hK, eMult, len_eqv (QuotSMulTop.congr a e)]
    simp

end ChangeOfWeight.HerbrandQuotient₂
end
section

open Function DerivedPatching.ModuleLengths Pointwise

namespace ChangeOfWeight.HerbrandQuotient₂

variable {T : Type} [CommRing T]

theorem exStep (I : Ideal T) (q : PrimeSpectrum T) (a : T) {N₁ N₂ N₃ : Type} [AddCommGroup N₁] [Module T N₁]
    [AddCommGroup N₂] [Module T N₂] [AddCommGroup N₃] [Module T N₃] (f : N₁ →ₗ[T] N₂) (g : N₂ →ₗ[T] N₃)
    (hf : Injective f) (hg : Surjective g) (h : Exact f g)
    (h1 : SupportAvoidsBelow q a N₁ → Concl I q a N₁) (h3 : SupportAvoidsBelow q a N₃ → Concl I q a N₃) :
    SupportAvoidsBelow q a N₂ → Concl I q a N₂ := by
  classical
  intro H
  have hsu := Module.support_of_exact h hf hg
  obtain ⟨Q1, K1, F1, ⟨S1, C1⟩, E1⟩ := h1 fun p hp => H p (hsu ▸ Or.inl hp)
  obtain ⟨Q3, K3, F3, ⟨S3, C3⟩, E3⟩ := h3 fun p hp => H p (hsu ▸ Or.inr hp)
  obtain ⟨b, c, d, e1, e2, e3, e4⟩ := snake (p := q) (a := a) f g hf hg h
  have hl : ∀ r, len r N₂ = len r N₁ + len r N₃ := fun r => len_add f g hf hg h
  have hb : b ≠ ⊤ := (WithTop.add_ne_top.1 (e2 ▸ K3)).1
  have hc : c ≠ ⊤ := (WithTop.add_ne_top.1 (e2 ▸ K3)).2
  have hd : d ≠ ⊤ := (WithTop.add_ne_top.1 (e3 ▸ Q1)).2
  have cov : ∀ S : Finset (PrimeSpectrum T), (∀ r, Admis I q a r → r ∉ S → len r N₂ = 0) →
      (∀ r, Admis I q a r → r ∉ S → len r N₁ = 0) ∧ (∀ r, Admis I q a r → r ∉ S → len r N₃ = 0) :=
    fun S hS => ⟨fun r hr hrS => (add_eq_zero.1 ((hl r).symm.trans (hS r hr hrS))).1,
      fun r hr hrS => (add_eq_zero.1 ((hl r).symm.trans (hS r hr hrS))).2⟩
  refine ⟨e4 ▸ WithTop.add_ne_top.2 ⟨hd, Q3⟩, e1 ▸ WithTop.add_ne_top.2 ⟨K1, hb⟩,
    fun r hr => hl r ▸ WithTop.add_ne_top.2 ⟨F1 r hr, F3 r hr⟩, ⟨S1 ∪ S3, fun r hr hrS => ?_⟩,
    fun S hS => ?_⟩
  · rw [Finset.mem_union, not_or] at hrS
    rw [hl r, C1 r hr hrS.1, C3 r hr hrS.2, add_zero]
  · have hh : hQuot q a N₂ = hQuot q a N₁ + hQuot q a N₃ := by
      simp only [hQuot]
      rw [e4, e1, e2, e3, ENat.toNat_add hd Q3, ENat.toNat_add K1 hb, ENat.toNat_add hb hc,
        ENat.toNat_add hc hd]
      push_cast; ring
    rw [hh, E1 S (cov S hS).1, E3 S (cov S hS).2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hA
    · rw [hl r, ENat.toNat_add (F1 r hA) (F3 r hA)]; push_cast; ring
    · simp

theorem perMod (I : Ideal T) (hI : IsNoetherianRing (T ⧸ I)) (q : PrimeSpectrum T) (a : T) (ha : a ∈ q.1)
    (M : Type) [AddCommGroup M] [Module T M] (hM : Module.Finite T M)
    (hk : ∀ t ∈ I, ∀ v : M, t • v = 0) (H : SupportAvoidsBelow q a M) : Concl I q a M := by
  refine finite_killed_module_induction I hI (motive := fun N _ _ => SupportAvoidsBelow q a N → Concl I q a N) ?_ ?_ ?_ M hM hk H
  · intro N _ _ _ _
    have h0 : ∀ p, p ∉ Module.support T N := by simp [Module.support_eq_empty]
    have hQ : len q (QuotSMulTop a N) = 0 := len_zero.2 fun h => h0 _ (suppQuo a h)
    have hK : len q (Ker a N) = 0 := len_zero.2 fun h => h0 _ (suppKer a h)
    exact concl_of_len_eq_zero I q a N (by rw [hQ]; simp) (hQ.trans hK.symm) fun r _ => len_zero.2 (h0 r)
  · intro N _ _ P hP hIP e H'
    let P' : PrimeSpectrum T := ⟨P, hP⟩
    by_cases hPq : P' ≤ q
    · by_cases haP : a ∈ P
      · have h1 : P = q.1 :=
          congrArg PrimeSpectrum.asIdeal (H' P' ((supp_quot (r := P') e).2 le_rfl) hPq haP)
        subst h1
        exact caseB I q a ha N e
      · exact caseC I hI q a ha N P' hIP e hPq haP H'
    · exact caseA I q a N P' e hPq
  · intro N₁ N₂ N₃ _ _ _ _ _ _ f g hf hg h h1 h3
    exact exStep I q a f g hf hg h h1 h3

end ChangeOfWeight.HerbrandQuotient₂
end
section

open Function DerivedPatching.ModuleLengths Pointwise

namespace ChangeOfWeight.HerbrandQuotient₂

variable {T : Type} [CommRing T]

theorem quoLen (x : T) (q : PrimeSpectrum T) (M : Type) [AddCommGroup M] [Module T M] :
    lgP q.1 (Quo x M) = len q (QuotSMulTop x M) :=
  len_eqv (Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul x ⊤))

theorem torLen (x : T) (q : PrimeSpectrum T) (M : Type) [AddCommGroup M] [Module T M] :
    lgP q.1 (Tor x M) = len q (Ker x M) := rfl

theorem hypOf (q : PrimeSpectrum T) (x : T) (M : Type) [AddCommGroup M] [Module T M]
    [Module.Finite T M] (h : lgP q.1 (Quo x M) < ⊤) : SupportAvoidsBelow q x M := by
  intro p hp hpq hxp
  by_contra hne
  have hs : p ∈ Module.support T (QuotSMulTop x M) := by
    rw [Module.support_quotSMulTop]
    exact ⟨hp, by simpa using hxp⟩
  have := lenSupp p q (lt_of_le_of_ne hpq hne) hs
  rw [quoLen] at h
  exact h.ne this

open Classical in
theorem keySum (I : Ideal T) (x : T) (q : PrimeSpectrum T) (D : ℕ)
    (M : ℕ → Type) [∀ j, AddCommGroup (M j)] [∀ j, Module T (M j)] (hI : IsNoetherianRing (T ⧸ I))
    (hx : x ∈ q.1) (hM : ∀ j, Module.Finite T (M j) ∧ ∀ a ∈ I, ∀ v : M j, a • v = 0)
    (hf : ∀ j, lgP q.1 (Quo x (M j)) < ⊤ ∧ lgP q.1 (Tor x (M j)) < ⊤) :
    ∃ S : Finset (PrimeSpectrum T),
      (∑ j ∈ Finset.range (D + 1), (-1 : ℤ) ^ j *
        (((lgP q.1 (Quo x (M j))).toNat : ℤ) - ((lgP q.1 (Tor x (M j))).toNat : ℤ)) =
        ∑ r ∈ S, if Admis I q x r then (eMult q x r : ℤ) * alternatingLength r.1 (D + 1) M else 0) ∧
      (∀ r, Admis I q x r → ∀ j, len r (M j) ≠ ⊤) ∧
      (∀ r, Admis I q x r → r ∉ S → ∀ j ∈ Finset.range (D + 1), len r (M j) = 0) := by
  classical
  have hC : ∀ j, Concl I q x (M j) := fun j => by
    haveI := (hM j).1
    exact perMod I hI q x hx (M j) (hM j).1 (hM j).2 (hypOf q x (M j) (hf j).1)
  choose S hS using fun j => (hC j).2.2.2.1
  let S' := (Finset.range (D + 1)).biUnion S
  have cov : ∀ j ∈ Finset.range (D + 1), ∀ r, Admis I q x r → r ∉ S' → len r (M j) = 0 :=
    fun j hj r hr hrS => hS j r hr fun h => hrS (Finset.mem_biUnion.2 ⟨j, hj, h⟩)
  refine ⟨S', ?_, fun r hr j => (hC j).2.2.1 r hr, fun r hr hrS j hj => cov j hj r hr hrS⟩
  calc _ = ∑ j ∈ Finset.range (D + 1), (-1 : ℤ) ^ j * ∑ r ∈ S',
        (if Admis I q x r then ((len r (M j)).toNat : ℤ) * (eMult q x r : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← (hC j).2.2.2.2 S' fun r hr hrS => cov j hj r hr hrS, hQuot, quoLen, torLen]
    _ = ∑ r ∈ S', ∑ j ∈ Finset.range (D + 1), (-1 : ℤ) ^ j *
        (if Admis I q x r then ((len r (M j)).toNat : ℤ) * (eMult q x r : ℤ) else 0) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs with hA
        · rw [alternatingLength, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show lgP r.1 (M j) = len r (M j) from rfl]; ring
        · simp

end ChangeOfWeight.HerbrandQuotient₂
end
section

open Function DerivedPatching.ModuleLengths Pointwise

namespace ChangeOfWeight.HerbrandQuotient₂

theorem eMult_ne_zero_of_admissible {T : Type} [CommRing T] (I : Ideal T) (hI : IsNoetherianRing (T ⧸ I)) (q : PrimeSpectrum T)
    (x : T) (hx : x ∈ q.1) (z : PrimeSpectrum T) (hA : Admis I q x z) : (eMult q x z : ℤ) ≠ 0 := by
  have hs := fun p => supp_quot (p := p) (r := z) (LinearEquiv.refl T (T ⧸ z.1))
  have hL : len q (QuotSMulTop x (T ⧸ z.1)) ≠ ⊤ := by
    refine lenFin I hI q _ inferInstance (fun t ht v => ?_) (fun r hr hrq => ?_)
    · obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective w
      rw [← map_smul, Algebra.smul_def]
      change Submodule.mkQ _ (Ideal.Quotient.mk z.1 t * Ideal.Quotient.mk z.1 u) = 0
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (z.1.mul_mem_right _ (hA.1 ht)), map_zero]
    · rw [Module.support_quotSMulTop] at hr
      obtain ⟨h1, h2⟩ := hr
      exact hA.2.2.2 r ((hs r).1 h1) (by simpa using h2) hrq
  have h0 : len q (QuotSMulTop x (T ⧸ z.1)) ≠ 0 := fun e => len_zero.1 e (by
    rw [Module.support_quotSMulTop]
    exact ⟨(hs q).2 hA.2.1, by simpa using hx⟩)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hL
  rw [eMult, ← hn, ENat.toNat_natCast]
  rw [← hn] at h0
  exact_mod_cast fun h : n = 0 => h0 (by simp [h])

end ChangeOfWeight.HerbrandQuotient₂

namespace ChangeOfWeight

theorem herbrandQuotient_holds : ChangeOfWeight.T.HerbrandQuotientDimOne := by
  intro T _ I x 𝔵 h𝔵 D M _ _ hI _ hx hM hf q Admis'
  classical
  let qq : PrimeSpectrum T := ⟨𝔵, h𝔵⟩
  obtain ⟨S, hsum, hfin, hcov⟩ := HerbrandQuotient₂.keySum I x qq D M hI hx hM hf
  have hQuot' : q = _ := hsum
  have admIff : ∀ r : PrimeSpectrum T, Admis' r.1 ↔ HerbrandQuotient₂.Admis I qq x r := fun r => by
    constructor
    · intro h
      exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, fun p hrp hxp hpq => PrimeSpectrum.ext
        (h.2.2.2.2 p.1 p.2 (sup_le hrp ((Ideal.span_singleton_le_iff_mem _).2 hxp)) hpq)⟩
    · intro h
      exact ⟨r.2, h.1, h.2.1, h.2.2.1, fun Q hQ hle hQ𝔵 => congrArg PrimeSpectrum.asIdeal
        (h.2.2.2 ⟨Q, hQ⟩ (le_sup_left.trans hle)
          (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))) hQ𝔵)⟩
  constructor
  · intro hq0
    rw [hQuot'] at hq0
    obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq0
    by_cases hA : HerbrandQuotient₂.Admis I qq x r
    · rw [if_pos hA] at hr
      exact ⟨r.1, r.2, (admIff r).2 hA, fun j => lt_top_iff_ne_top.2 (hfin r hA j),
        right_ne_zero_of_mul hr⟩
    · rw [if_neg hA] at hr
      exact absurd rfl hr
  · intro Z hZ hAZ _ hχZ huniq
    let z : PrimeSpectrum T := ⟨Z, hZ⟩
    have hA : HerbrandQuotient₂.Admis I qq x z := (admIff z).1 hAZ
    have hzS : z ∈ S := by
      by_contra h
      apply hχZ
      unfold alternatingLength
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [show lgP Z (M j) = len z (M j) from rfl, hcov z hA h j hj]
      simp
    rw [hQuot', Finset.sum_eq_single z ?_ (fun h => absurd hzS h), if_pos hA]
    · exact mul_ne_zero (HerbrandQuotient₂.eMult_ne_zero_of_admissible I hI qq x hx z hA) hχZ
    · intro r _ hrz
      split_ifs with hAr
      · have : alternatingLength r.1 (D + 1) M = 0 := by
          by_contra hne
          exact hrz (PrimeSpectrum.ext (huniq r.1 r.2 ((admIff r).2 hAr)
            (fun j => lt_top_iff_ne_top.2 (hfin r hAr j)) hne))
        rw [this, mul_zero]
      · rfl


end ChangeOfWeight
end
section

noncomputable section
namespace ChangeOfWeight.EulerLength

theorem lgP_add_of_exact {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] {A B C : Type}
    [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B] [AddCommGroup C] [Module T C]
    (i : A →ₗ[T] B) (p : B →ₗ[T] C) (hi : Function.Injective i) (hp : Function.Surjective p)
    (ex : Function.Exact i p) : lgP 𝔭 B = lgP 𝔭 A + lgP 𝔭 C := by
  unfold lgP
  exact Module.length_eq_add_of_exact
    ((IsLocalizedModule.map 𝔭.primeCompl (LocalizedModule.mkLinearMap 𝔭.primeCompl A)
      (LocalizedModule.mkLinearMap 𝔭.primeCompl B) i).extendScalarsOfIsLocalization
        𝔭.primeCompl (Localization.AtPrime 𝔭))
    ((IsLocalizedModule.map 𝔭.primeCompl (LocalizedModule.mkLinearMap 𝔭.primeCompl B)
      (LocalizedModule.mkLinearMap 𝔭.primeCompl C) p).extendScalarsOfIsLocalization
        𝔭.primeCompl (Localization.AtPrime 𝔭))
    (IsLocalizedModule.map_injective _ _ _ i hi)
    (IsLocalizedModule.map_surjective _ _ _ p hp)
    (LocalizedModule.map_exact _ i p ex)

theorem lgP_congr_submodule {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] {M : Type} [AddCommGroup M]
    [Module T M] (S S' : Submodule T M) (h : S = S') : lgP 𝔭 S = lgP 𝔭 S' := by
  subst h; rfl

theorem lgP_eq_zero_of_subsingleton {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] (M : Type) [AddCommGroup M]
    [Module T M] [Subsingleton M] : lgP 𝔭 M = 0 := by
  unfold lgP
  have : Subsingleton (LocalizedModule 𝔭.primeCompl M) := by
    refine ⟨fun a b => ?_⟩
    induction a using LocalizedModule.induction_on with
    | h m s =>
      induction b using LocalizedModule.induction_on with
      | h m' s' =>
        rw [Subsingleton.elim m 0, Subsingleton.elim m' 0, LocalizedModule.zero_mk,
          LocalizedModule.zero_mk]
  exact Module.length_eq_zero

end ChangeOfWeight.EulerLength
end
end
section

noncomputable section
namespace ChangeOfWeight.EulerLength

theorem lgP_eq_ker_add_ker {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] (L : LongExactSequence₂ T) (k : ℕ) :
    lgP 𝔭 (L.X k) = lgP 𝔭 (LinearMap.ker (L.f k)) + lgP 𝔭 (LinearMap.ker (L.f (k + 1))) := by
  rw [← lgP_congr_submodule 𝔭 _ _ (L.ex k)]
  refine lgP_add_of_exact 𝔭 (LinearMap.ker (L.f k)).subtype (L.f k).rangeRestrict
    (Submodule.injective_subtype _) (LinearMap.surjective_rangeRestrict _) ?_
  intro x
  refine ⟨fun hx => ⟨⟨x, ?_⟩, rfl⟩, ?_⟩
  · have := congrArg Subtype.val hx
    exact LinearMap.mem_ker.mpr (by simpa using this)
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    simp [LinearMap.mem_ker.mp y.2]

theorem kerZero {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] (L : LongExactSequence₂ T) :
    lgP 𝔭 (LinearMap.ker (L.f 0)) = 0 := by
  have : Subsingleton (LinearMap.ker (L.f 0)) :=
    ⟨fun a b => Subtype.ext (L.inj (by rw [LinearMap.mem_ker.mp a.2, LinearMap.mem_ker.mp b.2]))⟩
  exact lgP_eq_zero_of_subsingleton 𝔭 _

theorem kerTop {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] (L : LongExactSequence₂ T) (n : ℕ)
    (hn : L.N ≤ n) : lgP 𝔭 (LinearMap.ker (L.f n)) = 0 := by
  have := L.zero n hn
  have : Subsingleton (LinearMap.ker (L.f n)) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  exact lgP_eq_zero_of_subsingleton 𝔭 _

theorem telescope (c : ℕ → ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (c k + c (k + 1)) = c 0 - (-1 : ℤ) ^ n * c n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

end ChangeOfWeight.EulerLength
end
end
section

noncomputable section
namespace ChangeOfWeight

open ChangeOfWeight.EulerLength in
theorem eulHolds : ChangeOfWeight.T.LongExactEulerVanishing := by
  intro T _ 𝔭 _ L hfin n hn
  have hsum : ∀ k, lgP 𝔭 (LinearMap.ker (L.f k)) ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top (hfin k).ne (by rw [lgP_eq_ker_add_ker 𝔭 L k]; exact le_self_add)
  have hk : ∀ k, ((lgP 𝔭 (L.X k)).toNat : ℤ) =
      ((lgP 𝔭 (LinearMap.ker (L.f k))).toNat : ℤ) +
        ((lgP 𝔭 (LinearMap.ker (L.f (k + 1)))).toNat : ℤ) := by
    intro k
    rw [lgP_eq_ker_add_ker 𝔭 L k, ENat.toNat_add (hsum k) (hsum (k + 1))]
    push_cast; rfl
  unfold alternatingLength
  simp_rw [hk]
  rw [telescope (fun k => ((lgP 𝔭 (LinearMap.ker (L.f k))).toNat : ℤ)) n]
  simp [kerZero 𝔭 L, kerTop 𝔭 L n hn]

open ChangeOfWeight.EulerLength in
theorem longExactTwoOutOfThree_holds : ChangeOfWeight.T.LongExactTwoOutOfThree := by
  intro T _ 𝔭 _ L r hr h k
  by_cases hkr : k % 3 = r
  · rw [lgP_eq_ker_add_ker 𝔭 L k]
    refine ENat.add_lt_top.mpr ⟨?_, ?_⟩
    · cases k with
      | zero => rw [kerZero 𝔭 L]; exact ENat.natCast_lt_top 0
      | succ j =>
        refine lt_of_le_of_lt ?_ (h j (by omega))
        rw [lgP_eq_ker_add_ker 𝔭 L j]; exact le_add_self
    · refine lt_of_le_of_lt ?_ (h (k + 1) (by omega))
      rw [lgP_eq_ker_add_ker 𝔭 L (k + 1)]; exact le_self_add
  · exact h k hkr

end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalLengthExactSequence

theorem lengthAtPrime_eq_of_linearEquiv {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] {M N : Type} [AddCommGroup M]
    [Module T M] [AddCommGroup N] [Module T N] (e : M ≃ₗ[T] N) : lgP 𝔭 M = lgP 𝔭 N := by
  unfold lgP
  exact (IsLocalizedModule.mapEquiv 𝔭.primeCompl (LocalizedModule.mkLinearMap 𝔭.primeCompl M)
    (LocalizedModule.mkLinearMap 𝔭.primeCompl N) (Localization.AtPrime 𝔭) e).length_eq

theorem lengthAtPrime_eq_zero_iff_primeCompl_smul {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] (M : Type) [AddCommGroup M]
    [Module T M] : lgP 𝔭 M = 0 ↔ ∀ m : M, ∃ r ∈ 𝔭.primeCompl, r • m = 0 := by
  unfold lgP
  rw [Module.length_eq_zero_iff, LocalizedModule.subsingleton_iff]

theorem lengthAtPrime_eq_zero_of_subsingleton {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] (M : Type) [AddCommGroup M]
    [Module T M] [Subsingleton M] : lgP 𝔭 M = 0 := by
  rw [lengthAtPrime_eq_zero_iff_primeCompl_smul]
  intro m
  exact ⟨1, 𝔭.primeCompl.one_mem, Subsingleton.elim _ _⟩

theorem van_mid {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] (L : LongExactSequence₂ T) (k : ℕ)
    (h0 : lgP 𝔭 (L.X k) = 0) (h2 : lgP 𝔭 (L.X (k + 2)) = 0) : lgP 𝔭 (L.X (k + 1)) = 0 := by
  rw [lengthAtPrime_eq_zero_iff_primeCompl_smul] at *
  intro y
  obtain ⟨s, hs, hsy⟩ := h2 (L.f (k + 1) y)
  have hk : s • y ∈ LinearMap.ker (L.f (k + 1)) := by
    rw [LinearMap.mem_ker, map_smul, hsy]
  rw [← L.ex k] at hk
  obtain ⟨x, hx⟩ := hk
  obtain ⟨t, ht, htx⟩ := h0 x
  refine ⟨t * s, 𝔭.primeCompl.mul_mem ht hs, ?_⟩
  rw [mul_smul, ← hx, ← map_smul, htx, map_zero]

theorem van_zero {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] (L : LongExactSequence₂ T)
    (h1 : lgP 𝔭 (L.X 1) = 0) : lgP 𝔭 (L.X 0) = 0 := by
  rw [lengthAtPrime_eq_zero_iff_primeCompl_smul] at *
  intro y
  obtain ⟨s, hs, hsy⟩ := h1 (L.f 0 y)
  refine ⟨s, hs, L.inj ?_⟩
  rw [map_smul, hsy, map_zero]

theorem sum_three (u v w : ℕ → ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (3 * n), (-1 : ℤ) ^ k *
      (if k % 3 = 0 then u (k / 3) else if k % 3 = 1 then v (k / 3) else w (k / 3)) =
    ∑ j ∈ Finset.range n, (-1 : ℤ) ^ j * (u j - v j + w j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have e0 : (3 * n) % 3 = 0 := by omega
    have e1 : (3 * n + 1) % 3 = 1 := by omega
    have e2 : (3 * n + 1 + 1) % 3 = 2 := by omega
    have d0 : (3 * n) / 3 = n := by omega
    have d1 : (3 * n + 1) / 3 = n := by omega
    have d2 : (3 * n + 1 + 1) / 3 = n := by omega
    simp only [e0, e1, e2, d0, d1, d2, if_true, show (2 : ℕ) ≠ 0 from by omega,
      show (2 : ℕ) ≠ 1 from by omega, if_false, one_ne_zero]
    have hp : (-1 : ℤ) ^ (3 * n) = (-1) ^ n := by rw [pow_mul]; norm_num
    rw [pow_add, pow_add, hp]
    ring

end LocalLengthExactSequence
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalLengthExactSequence

variable {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] (L : LongExactSequence₂ T) (la lb lc : ℕ → ℕ∞)

theorem pos_eq (hA : ∀ j, lgP 𝔭 (L.X (3 * j)) = la j) (hB : ∀ j, lgP 𝔭 (L.X (3 * j + 1)) = lb j)
    (hC : ∀ j, lgP 𝔭 (L.X (3 * j + 2)) = lc j) (k : ℕ) :
    lgP 𝔭 (L.X k) = if k % 3 = 0 then la (k / 3) else if k % 3 = 1 then lb (k / 3) else lc (k / 3) := by
  obtain ⟨j, rfl | rfl | rfl⟩ : ∃ j, k = 3 * j ∨ k = 3 * j + 1 ∨ k = 3 * j + 2 := ⟨k / 3, by omega⟩
  · rw [if_pos (by omega), hA, show 3 * j / 3 = j by omega]
  · rw [if_neg (by omega), if_pos (by omega), hB, show (3 * j + 1) / 3 = j by omega]
  · rw [if_neg (by omega), if_neg (by omega), hC, show (3 * j + 2) / 3 = j by omega]

theorem fin_rest (h' : ChangeOfWeight.T.LongExactTwoOutOfThree)
    (hA : ∀ j, lgP 𝔭 (L.X (3 * j)) = la j) (hB : ∀ j, lgP 𝔭 (L.X (3 * j + 1)) = lb j)
    (hC : ∀ j, lgP 𝔭 (L.X (3 * j + 2)) = lc j) :
    ((∀ j, la j < ⊤) → (∀ j, lc j < ⊤) → ∀ j, lb j < ⊤) ∧
    ((∀ j, la j < ⊤) → (∀ j, lb j < ⊤) → ∀ j, lc j < ⊤) ∧
    ((∀ j, lb j < ⊤) → (∀ j, lc j < ⊤) → ∀ j, la j < ⊤) := by
  have P := pos_eq 𝔭 L la lb lc hA hB hC
  refine ⟨fun ha hc j => ?_, fun ha hb j => ?_, fun hb hc j => ?_⟩
  · rw [← hB]
    refine h' T 𝔭 L 1 (by norm_num) (fun k hk => ?_) _
    rw [P k]
    by_cases h0 : k % 3 = 0
    · rw [if_pos h0]; exact ha _
    rw [if_neg h0]
    by_cases h1 : k % 3 = 1
    · rw [if_pos h1]; exact absurd h1 hk
    · rw [if_neg h1]; exact hc _
  · rw [← hC]
    refine h' T 𝔭 L 2 (by norm_num) (fun k hk => ?_) _
    rw [P k]
    by_cases h0 : k % 3 = 0
    · rw [if_pos h0]; exact ha _
    rw [if_neg h0]
    by_cases h1 : k % 3 = 1
    · rw [if_pos h1]; exact hb _
    · rw [if_neg h1]; exact absurd (by omega) hk
  · rw [← hA]
    refine h' T 𝔭 L 0 (by norm_num) (fun k hk => ?_) _
    rw [P k]
    by_cases h0 : k % 3 = 0
    · rw [if_pos h0]; exact absurd h0 hk
    rw [if_neg h0]
    by_cases h1 : k % 3 = 1
    · rw [if_pos h1]; exact hb _
    · rw [if_neg h1]; exact hc _

theorem sum_trunc (f : ℕ → ℤ) (D n : ℕ) (hn : D + 1 ≤ n) (hf : ∀ j, D < j → f j = 0) :
    ∑ j ∈ Finset.range n, f j = ∑ j ∈ Finset.range (D + 1), f j := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.2 hn)
  intro j _ hj
  rw [Finset.mem_range] at hj
  exact hf j (by omega)

theorem euler_three (h : ChangeOfWeight.T.LongExactEulerVanishing)
    (hA : ∀ j, lgP 𝔭 (L.X (3 * j)) = la j) (hB : ∀ j, lgP 𝔭 (L.X (3 * j + 1)) = lb j)
    (hC : ∀ j, lgP 𝔭 (L.X (3 * j + 2)) = lc j) (ha : ∀ j, la j < ⊤) (hb : ∀ j, lb j < ⊤)
    (hc : ∀ j, lc j < ⊤) (n : ℕ) (hn : L.N ≤ 3 * n) :
    ∑ j ∈ Finset.range n, (-1 : ℤ) ^ j * (((la j).toNat : ℤ) - ((lb j).toNat : ℤ) + ((lc j).toNat : ℤ))
      = 0 := by
  have P := pos_eq 𝔭 L la lb lc hA hB hC
  have hfin : ∀ k, lgP 𝔭 (L.X k) < ⊤ := by
    intro k
    rw [P k]
    by_cases h0 : k % 3 = 0
    · rw [if_pos h0]; exact ha _
    rw [if_neg h0]
    by_cases h1 : k % 3 = 1
    · rw [if_pos h1]; exact hb _
    · rw [if_neg h1]; exact hc _
  have E := h T 𝔭 L hfin (3 * n) hn
  unfold alternatingLength at E
  rw [← sum_three (fun j => ((la j).toNat : ℤ)) (fun j => ((lb j).toNat : ℤ))
    (fun j => ((lc j).toNat : ℤ)) n, ← E]
  apply Finset.sum_congr rfl
  intro k _
  rw [P k]
  split_ifs <;> rfl

end LocalLengthExactSequence
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalLengthExactSequence

theorem longExactSequence_lgP_eq {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (𝔭 : Ideal T) [𝔭.IsPrime]
    {a b c : Ob} (hs : 𝒦.Ses a b c) : ∃ L : LongExactSequence₂ T,
    (∀ j, lgP 𝔭 (L.X (3 * j)) = lgP 𝔭 (𝒦.K j a)) ∧ (∀ j, lgP 𝔭 (L.X (3 * j + 1)) = lgP 𝔭 (𝒦.K j b)) ∧
    (∀ j, lgP 𝔭 (L.X (3 * j + 2)) = lgP 𝔭 (𝒦.K j c)) := by
  obtain ⟨L, hL⟩ := 𝒦.existsLongExactSequence a b c hs
  refine ⟨L, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · obtain ⟨e⟩ := (hL j).1
    exact lengthAtPrime_eq_of_linearEquiv 𝔭 e
  · obtain ⟨e⟩ := (hL j).2.1
    exact lengthAtPrime_eq_of_linearEquiv 𝔭 e
  · obtain ⟨e⟩ := (hL j).2.2
    exact lengthAtPrime_eq_of_linearEquiv 𝔭 e

theorem chi_trunc {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (𝔭 : Ideal T) [𝔭.IsPrime]
    (a : Ob) (n : ℕ) (hn : 𝒦.D + 1 ≤ n) :
    ∑ j ∈ Finset.range n, (-1 : ℤ) ^ j * ((lgP 𝔭 (𝒦.K j a)).toNat : ℤ) = 𝒦.chi 𝔭 a := by
  unfold DeltaFunctor.chi alternatingLength
  apply sum_trunc _ _ _ hn
  intro j hj
  have := 𝒦.top j a hj
  rw [lengthAtPrime_eq_zero_of_subsingleton]
  simp

end LocalLengthExactSequence

theorem dAddHolds (h : ChangeOfWeight.T.LongExactEulerVanishing) (h' : ChangeOfWeight.T.LongExactTwoOutOfThree) : ChangeOfWeight.T.EulerLengthAdditivity := by
  intro T _ Ob 𝒦 𝔭 _ a b c hs
  obtain ⟨L, hA, hB, hC⟩ := LocalLengthExactSequence.longExactSequence_lgP_eq 𝒦 𝔭 hs
  refine ⟨LocalLengthExactSequence.fin_rest 𝔭 L _ _ _ h' hA hB hC, fun ha hb hc => ?_⟩
  have E := LocalLengthExactSequence.euler_three 𝔭 L _ _ _ h hA hB hC ha hb hc (𝒦.D + 1 + L.N) (by omega)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at E
  rw [LocalLengthExactSequence.chi_trunc 𝒦 𝔭 a _ (by omega), LocalLengthExactSequence.chi_trunc 𝒦 𝔭 b _ (by omega),
    LocalLengthExactSequence.chi_trunc 𝒦 𝔭 c _ (by omega)] at E
  linarith

theorem dVanHolds (h : ChangeOfWeight.T.LongExactEulerVanishing) (h' : ChangeOfWeight.T.LongExactTwoOutOfThree) : ChangeOfWeight.T.DeltaFunctorVanishing := by
  intro T _ Ob 𝒦 𝔭 _ a b c
  refine ⟨fun ha => ⟨fun j => by simp [ha j], ?_⟩, fun hs => ?_⟩
  · unfold DeltaFunctor.chi alternatingLength
    apply Finset.sum_eq_zero
    intro j _
    simp [ha j]
  · obtain ⟨L, hA, hB, hC⟩ := LocalLengthExactSequence.longExactSequence_lgP_eq 𝒦 𝔭 hs
    refine ⟨fun ha hc j => ?_, fun ha hb j => ?_, fun hb hc j => ?_⟩
    · rw [← hB]
      exact LocalLengthExactSequence.van_mid 𝔭 L (3 * j) (by rw [hA]; exact ha j) (by rw [hC]; exact hc j)
    · rw [← hC]
      have h2 : lgP 𝔭 (L.X (3 * j + 1 + 2)) = 0 := by
        rw [show 3 * j + 1 + 2 = 3 * (j + 1) by ring, hA]; exact ha (j + 1)
      exact LocalLengthExactSequence.van_mid 𝔭 L (3 * j + 1) (by rw [hB]; exact hb j) h2
    · rw [← hA]
      cases j with
      | zero => exact LocalLengthExactSequence.van_zero 𝔭 L (by rw [show (1 : ℕ) = 3 * 0 + 1 by rfl, hB]; exact hb 0)
      | succ i =>
        have h2 : lgP 𝔭 (L.X (3 * i + 2 + 2)) = 0 := by
          rw [show 3 * i + 2 + 2 = 3 * (i + 1) + 1 by ring, hB]; exact hb (i + 1)
        have := LocalLengthExactSequence.van_mid 𝔭 L (3 * i + 2) (by rw [hC]; exact hc i) h2
        rwa [show 3 * i + 2 + 1 = 3 * (i + 1) by ring] at this

end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace TorsionLatticeAction

section
variable {G S : Type} [CommRing G] [CommRing S] (p : ℕ) (ρ : G →+* S) {Z W : Type} [AddCommGroup Z] [Module S Z]
  [AddCommGroup W] [Module G W]

theorem tors (ι : Z →+ W) (hi : Function.Injective ι) (hl : ∀ g z, ι (ρ g • z) = g • ι z) (c : ℕ)
    (hs : ∀ w, ∃ z, ι z = ((p : ℕ) : G) ^ c • w) (φ gu h : G) (k N : ℕ) (hk : gu * h = ((p : ℕ) : G) ^ k)
    (hT : ∀ z : Z, ρ φ • z = 0 → ρ gu ^ N • z = 0) (w : W) (hw : φ • w = 0) :
    ∃ r : ℕ, ((p : ℕ) : G) ^ r • w = 0 := by
  obtain ⟨z, hz⟩ := hs w
  have h1 : ρ φ • z = 0 := hi (by rw [hl, hz, smul_comm, hw, smul_zero, map_zero])
  have h2 : gu ^ N • ((p : ℕ) : G) ^ c • w = 0 := by rw [← hz, ← hl, map_pow, hT z h1, map_zero]
  refine ⟨k * N + c, ?_⟩
  rw [pow_add, pow_mul, ← hk, mul_pow, mul_comm (gu ^ N), mul_assoc, mul_smul, mul_smul, h2, smul_zero]

theorem mk_zero {L : Type} [AddCommGroup L] [Module G L] (x : L) (s : Submonoid.powers ((p : ℕ) : G)) :
    LocalizedModule.mk x s = 0 ↔ ∃ r : ℕ, ((p : ℕ) : G) ^ r • x = 0 := by
  rw [← LocalizedModule.zero_mk s, LocalizedModule.mk_eq]
  constructor
  · rintro ⟨⟨_, a, rfl⟩, ha⟩
    obtain ⟨_, b, rfl⟩ := s
    refine ⟨a + b, ?_⟩
    rw [pow_add, mul_smul]
    simpa [Submonoid.smul_def] using ha
  · rintro ⟨r, hr⟩
    refine ⟨⟨_, r, rfl⟩, ?_⟩
    simp only [Submonoid.smul_def, smul_zero]
    rw [smul_comm, hr, smul_zero]

theorem mk_smul {L : Type} [AddCommGroup L] [Module G L] (g : G) (x : L) :
    LocalizedModule.mk (g • x) (1 : Submonoid.powers ((p : ℕ) : G)) =
      algebraMap G (Localization.Away ((p : ℕ) : G)) g • LocalizedModule.mk x 1 := by
  rw [algebraMap_smul, LocalizedModule.smul'_mk]

theorem exists_mk_pow_smul_eq_pow_smul {L : Type} [AddCommGroup L] [Module G L]
    (y : LocalizedModule (Submonoid.powers ((p : ℕ) : G)) L) : ∃ (m : ℕ) (x : L), ∀ a : ℕ,
      LocalizedModule.mk (((p : ℕ) : G) ^ a • x) 1 = (((p : ℕ) : Localization.Away ((p : ℕ) : G)) ^ (a + m)) • y := by
  induction y using LocalizedModule.induction_on with
  | h x s =>
    obtain ⟨_, m, rfl⟩ := s
    refine ⟨m, x, fun a => ?_⟩
    have e : ((p : ℕ) : Localization.Away ((p : ℕ) : G)) ^ (a + m) =
        algebraMap G (Localization.Away ((p : ℕ) : G)) (((p : ℕ) : G) ^ (a + m)) := by
      rw [map_pow, map_natCast]
    rw [e, algebraMap_smul, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [Submonoid.smul_def, one_smul, OneMemClass.coe_one]
    rw [add_comm, pow_add, mul_smul]

def toK {L K : Type} [AddCommGroup L] [Module G L] [AddCommGroup K] [Module (Localization.Away ((p : ℕ) : G)) K]
    (e : K ≃ₗ[Localization.Away ((p : ℕ) : G)] LocalizedModule (Submonoid.powers ((p : ℕ) : G)) L) : L →+ K :=
  e.symm.toLinearMap.toAddMonoidHom.comp
    (LocalizedModule.mkLinearMap (Submonoid.powers ((p : ℕ) : G)) L).toAddMonoidHom

section
variable {L K : Type} [AddCommGroup L] [Module G L] [AddCommGroup K] [Module (Localization.Away ((p : ℕ) : G)) K]
  (e : K ≃ₗ[Localization.Away ((p : ℕ) : G)] LocalizedModule (Submonoid.powers ((p : ℕ) : G)) L)

theorem toK_app (x : L) : toK p e x = e.symm (LocalizedModule.mk x 1) := rfl

theorem toK_smul (g : G) (x : L) : toK p e (g • x) = algebraMap G (Localization.Away ((p : ℕ) : G)) g • toK p e x := by
  rw [toK_app, toK_app, mk_smul, map_smul]

theorem toK_zero (x : L) (h : toK p e x = 0) : ∃ r : ℕ, ((p : ℕ) : G) ^ r • x = 0 := by
  rw [toK_app, LinearEquiv.map_eq_zero_iff] at h
  exact (mk_zero p x 1).1 h

theorem exists_toK_pow_smul_eq (y : K) : ∃ (m : ℕ) (x : L), ∀ a : ℕ,
    toK p e (((p : ℕ) : G) ^ a • x) = (((p : ℕ) : Localization.Away ((p : ℕ) : G)) ^ (a + m)) • y := by
  obtain ⟨m, x, h⟩ := exists_mk_pow_smul_eq_pow_smul p (e y)
  exact ⟨m, x, fun a => by rw [toK_app, h, map_smul, LinearEquiv.symm_apply_apply]⟩
end

theorem plain (ι : Z →+ W) (hi : Function.Injective ι) (hl : ∀ g z, ι (ρ g • z) = g • ι z) (c : ℕ)
    (hs : ∀ w, ∃ z, ι z = ((p : ℕ) : G) ^ c • w) {K : Type} [AddCommGroup K]
    [Module (Localization.Away ((p : ℕ) : G)) K]
    (e : K ≃ₗ[Localization.Away ((p : ℕ) : G)] LocalizedModule (Submonoid.powers ((p : ℕ) : G)) W) :
    ∃ κ₀ : Z →+ K, (∀ g v, κ₀ (ρ g • v) = algebraMap G (Localization.Away ((p : ℕ) : G)) g • κ₀ v) ∧
      (∀ v, κ₀ v = 0 → ∃ k : ℕ, ((p : S) ^ k) • v = 0) ∧
      ∀ x, ∃ (k : ℕ) (v : Z), κ₀ v = (((p : ℕ) : Localization.Away ((p : ℕ) : G)) ^ k) • x := by
  refine ⟨(toK p e).comp ι, fun g v => ?_, fun v hv => ?_, fun x => ?_⟩
  · rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hl, toK_smul]
  · obtain ⟨r, hr⟩ := toK_zero p e _ hv
    refine ⟨r, hi ?_⟩
    rw [← map_natCast ρ, ← map_pow, hl, hr, map_zero]
  · obtain ⟨m, w, h⟩ := exists_toK_pow_smul_eq p e x
    obtain ⟨z, hz⟩ := hs w
    exact ⟨c + m, z, by rw [AddMonoidHom.comp_apply, hz, h]⟩

theorem zero {L K : Type} [AddCommGroup L] [Module G L] [AddCommGroup K] [Module (Localization.Away ((p : ℕ) : G)) K]
    (e : K ≃ₗ[Localization.Away ((p : ℕ) : G)] LocalizedModule (Submonoid.powers ((p : ℕ) : G)) L) (φ : G)
    (α : L →ₗ[G] W) (hα : Function.Injective α)
    (h1 : LinearMap.range α = LinearMap.ker (φ • LinearMap.id : W →ₗ[G] W))
    (hT : ∀ w : W, φ • w = 0 → ∃ r : ℕ, ((p : ℕ) : G) ^ r • w = 0) : Subsingleton K := by
  refine subsingleton_of_forall_eq 0 fun y => e.injective ?_
  rw [map_zero]
  generalize e y = y'
  induction y' using LocalizedModule.induction_on with
  | h x s =>
    have hx : α x ∈ LinearMap.ker (φ • LinearMap.id : W →ₗ[G] W) := h1 ▸ LinearMap.mem_range_self α x
    obtain ⟨r, hr⟩ := hT (α x) hx
    exact (mk_zero p x s).2 ⟨r, hα (by rw [map_smul, hr, map_zero])⟩

theorem cone (ι : Z →+ W) (hi : Function.Injective ι) (hl : ∀ g z, ι (ρ g • z) = g • ι z) (c : ℕ)
    (hs : ∀ w, ∃ z, ι z = ((p : ℕ) : G) ^ c • w) {L W₁ K : Type} [AddCommGroup L] [Module G L] [AddCommGroup W₁]
    [Module G W₁] [AddCommGroup K] [Module (Localization.Away ((p : ℕ) : G)) K]
    (e : K ≃ₗ[Localization.Away ((p : ℕ) : G)] LocalizedModule (Submonoid.powers ((p : ℕ) : G)) L) (φ : G)
    (β : W →ₗ[G] L) (α : L →ₗ[G] W₁)
    (h1 : LinearMap.range (φ • LinearMap.id : W →ₗ[G] W) = LinearMap.ker β)
    (h2 : LinearMap.range β = LinearMap.ker α)
    (h3 : LinearMap.range α = LinearMap.ker (φ • LinearMap.id : W₁ →ₗ[G] W₁))
    (hT : ∀ w : W₁, φ • w = 0 → ∃ r : ℕ, ((p : ℕ) : G) ^ r • w = 0) :
    ∃ κ : Quo (ρ φ) Z →+ K, (∀ g v, κ (ρ g • v) = algebraMap G (Localization.Away ((p : ℕ) : G)) g • κ v) ∧
      (∀ v, κ v = 0 → ∃ k : ℕ, ((p : S) ^ k) • v = 0) ∧
      ∀ x, ∃ (k : ℕ) (v : Quo (ρ φ) Z), κ v = (((p : ℕ) : Localization.Away ((p : ℕ) : G)) ^ k) • x := by
  let f : Z →+ K := (toK p e).comp (β.toAddMonoidHom.comp ι)
  have hf : ∀ z, f z = toK p e (β (ι z)) := fun z => rfl
  have hmem : ∀ z : Z, z ∈ (Ideal.span {ρ φ} • ⊤ : Submodule S Z) ↔ ∃ z', ρ φ • z' = z := fun z => by
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp
  have hβφ : ∀ w, β (φ • w) = 0 := fun w => by
    have : φ • w ∈ LinearMap.ker β := h1 ▸ ⟨w, rfl⟩
    exact this
  let κ : Quo (ρ φ) Z →+ K := QuotientAddGroup.lift (Ideal.span {ρ φ} • ⊤ : Submodule S Z).toAddSubgroup f (by
    intro z hz
    obtain ⟨z', rfl⟩ := (hmem z).1 hz
    rw [AddMonoidHom.mem_ker, hf, hl, hβφ, map_zero])
  have hκ : ∀ z, κ (Submodule.Quotient.mk z) = toK p e (β (ι z)) := fun z => rfl
  refine ⟨κ, fun g v => ?_, fun v hv => ?_, fun x => ?_⟩
  · induction v using Submodule.Quotient.induction_on with
    | H z => rw [← Submodule.Quotient.mk_smul, hκ, hκ, hl, map_smul, toK_smul]
  · induction v using Submodule.Quotient.induction_on with
    | H z =>
      rw [hκ] at hv
      obtain ⟨r, hr⟩ := toK_zero p e _ hv
      have h4 : ((p : ℕ) : G) ^ r • ι z ∈ LinearMap.range (φ • LinearMap.id : W →ₗ[G] W) := by
        rw [h1, LinearMap.mem_ker, map_smul, hr]
      obtain ⟨w, hw⟩ := h4
      have hw' : φ • w = ((p : ℕ) : G) ^ r • ι z := hw
      obtain ⟨z', hz'⟩ := hs w
      refine ⟨c + r, ?_⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hmem]
      refine ⟨z', hi ?_⟩
      rw [hl, hz', smul_comm, hw', ← map_natCast ρ, ← map_pow, hl, pow_add, mul_smul]
  · obtain ⟨m, y, h⟩ := exists_toK_pow_smul_eq p e x
    have hy : α y ∈ LinearMap.ker (φ • LinearMap.id : W₁ →ₗ[G] W₁) := h3 ▸ LinearMap.mem_range_self α y
    obtain ⟨r, hr⟩ := hT (α y) hy
    have h5 : ((p : ℕ) : G) ^ r • y ∈ LinearMap.range β := by rw [h2, LinearMap.mem_ker, map_smul, hr]
    obtain ⟨w, hw⟩ := h5
    obtain ⟨z, hz⟩ := hs w
    refine ⟨c + r + m, Submodule.Quotient.mk z, ?_⟩
    rw [hκ, hz, map_smul, hw, smul_smul, ← pow_add, h]
end

end TorsionLatticeAction
end ChangeOfWeight
end
end
section

open scoped TensorProduct

noncomputable section
namespace ChangeOfWeight
namespace TorsionLatticeAction

theorem lat {G R W V N : Type} [CommRing G] [CommRing R] [IsNoetherianRing R] [AddCommGroup W] [Module G W]
    [AddCommGroup V] [Module G V] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (π : G →+* R) (ρ : G →+* PowerSeries R) (Θ : W ≃+ (ℕ → V)) (yG : G) (Bp : G → Prop)
    (h1 : ∀ g, Bp g → ∀ w, Θ (g • w) = g • Θ w)
    (h2 : ∀ w m, Θ (yG • w) m = if m = 0 then 0 else Θ w (m - 1))
    (cf : ℕ → G → G) (hcf : ∀ i g, Bp (cf i g)) (hρ : ∀ g i, PowerSeries.coeff i (ρ g) = π (cf i g))
    (htr : ∀ g k, ∃ r, g = ∑ i ∈ Finset.range k, cf i g * yG ^ i + yG ^ k * r)
    (ν : N →+ V) (hν : Function.Injective ν) (hνl : ∀ g v, ν (π g • v) = g • ν v)
    (q : G) (hq : Bp q) (hνs : ∀ v, ∃ x, ν x = q • v) :
    ∃ ι : PowerSeries R ⊗[R] N →+ W, Function.Injective ι ∧ (∀ g z, ι (ρ g • z) = g • ι z) ∧
      ∀ w, ∃ z, ι z = q • w := by
  let ι : PowerSeries R ⊗[R] N →+ W := Θ.symm.toAddMonoidHom.comp
    ((ν.compLeft ℕ).comp (ScaledCohomologyLattices.psE R N).toLinearMap.toAddMonoidHom)
  have hι : ∀ z m, Θ (ι z) m = ν (ScaledCohomologyLattices.psE R N z m) := fun z m => by
    show Θ (Θ.symm _) m = _
    rw [AddEquiv.apply_symm_apply]; rfl
  refine ⟨ι, fun z z' h => (ScaledCohomologyLattices.psE R N).injective (funext fun m => hν ?_), fun g z => ?_, fun w => ?_⟩
  · rw [← hι, ← hι, h]
  · refine Θ.injective (funext fun m => ?_)
    rw [hι, ScaledCohomologyLattices.powerSeriesTensorEquiv_smul, ScaledCohomologyLattices.th_conv Θ yG Bp h1 h2 g (fun i => cf i g) (fun i => hcf i g) (htr g), map_sum,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hρ, hνl, hι]
  · choose x hx using hνs
    refine ⟨(ScaledCohomologyLattices.psE R N).symm fun m => x (Θ w m), Θ.injective (funext fun m => ?_)⟩
    rw [hι, LinearEquiv.apply_symm_apply, hx, h1 q hq, Pi.smul_apply]

end TorsionLatticeAction
end ChangeOfWeight
end
end
