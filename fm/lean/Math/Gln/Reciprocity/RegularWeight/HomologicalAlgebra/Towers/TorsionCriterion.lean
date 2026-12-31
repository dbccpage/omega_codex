import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.TorsionAndRegularity
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.KonigLemma
section

noncomputable section
namespace Classicality
namespace DichotomyTorsionCriterion
open NonTorsionGenerization

theorem notTorsAux : Classicality.T.NotTors := by
  intro T _ I z _ s N _ _ hI hIz hN hk h
  exact notTorsGen z s N h

theorem dichotomy_holds : Classicality.T.DichotomySecondBranch := by
  intro T _ I z _ s Nc N' N Pc P Nc' _ _ _ _ _ _ _ _ _ _ _ _ i j π δ ρ κ P₀ hI hIz hs hN hk hiπ hπδ hρ hNc hreg
    htor hne
  apply notTorsGen z s
  intro hH
  obtain ⟨⟨w, hw⟩, hw'⟩ := not_forall.mp hne
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hw
  apply hw'
  obtain ⟨b₁, hb₁, h₁⟩ := hNc (δ y)
  have hv : b₁ • y ∈ LinearMap.range π := by
    rw [hπδ, LinearMap.mem_ker, map_smul, h₁]
  obtain ⟨v, hv⟩ := hv
  obtain ⟨b₂, hb₂, e, h₂⟩ := htor ⟨y, hy⟩
  have h₂' : (b₂ * s ^ e) • y = 0 := congrArg Subtype.val h₂
  have hu : (b₂ * s ^ e) • v ∈ LinearMap.range i := by
    rw [hiπ, LinearMap.mem_ker, map_smul, hv, smul_comm, h₂', smul_zero]
  obtain ⟨u, hu⟩ := hu
  obtain ⟨b₃, hb₃, f, h₃⟩ := hH ⟨j (i u), u, rfl⟩
  have h₃' : (b₃ * s ^ f) • j (i u) = 0 := congrArg Subtype.val h₃
  rw [hu, map_smul, smul_smul] at h₃'
  have h₄ : s ^ (e + f) • ((b₃ * b₂) • j v) = 0 := by
    rw [smul_smul, ← h₃']
    congr 1
    ring
  obtain ⟨c, hc, h₅⟩ := regPow z s N hreg (e + f) _ h₄
  refine ⟨c * b₃ * b₂ * b₁, mulNot z (mulNot z (mulNot z hc hb₃) hb₂) hb₁, ?_⟩
  apply Subtype.ext
  show (c * b₃ * b₂ * b₁) • κ y = 0
  rw [mul_smul, ← map_smul, ← hv, ← hρ, ← map_smul, mul_assoc, mul_smul, h₅, map_zero]

end DichotomyTorsionCriterion
end Classicality
end
end
section

noncomputable section
namespace Classicality
namespace UnitProductRegularity
open NonTorsionGenerization

theorem prodEq {T : Type} [CommRing T] {M : Type} [AddCommGroup M] [Module T M] (s a p : T) (x : M)
    (h : s • x = a • x) :
    ∀ n : ℕ, (∏ l ∈ Finset.range n, (s - p ^ l)) • x = (∏ l ∈ Finset.range n, (a - p ^ l)) • x := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (s - p ^ n) • x = (a - p ^ n) • x := by rw [sub_smul, sub_smul, h]
    simp only [Finset.prod_range_succ, mul_smul]
    rw [e, smul_comm (∏ l ∈ Finset.range n, (s - p ^ l)), ih, smul_comm]

theorem unitProd {T : Type} [CommRing T] (p : T) (hp : IsUnit p) (hp1 : ∀ k > 0, IsUnit (p ^ k - 1)) (k : ℕ) :
    ∀ n ≤ k, IsUnit (∏ l ∈ Finset.range n, (p ^ k - p ^ l)) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    rw [Finset.prod_range_succ]
    refine (ih (by omega)).mul ?_
    have e : p ^ k - p ^ n = p ^ n * (p ^ (k - n) - 1) := by
      rw [mul_sub, ← pow_add, Nat.add_sub_cancel' (by omega), mul_one]
    rw [e]
    exact (hp.pow n).mul (hp1 (k - n) (by omega))

theorem regEv {T : Type} [CommRing T] (s p : T) (N : Type) [AddCommGroup N] [Module T N] [IsNoetherian T N]
    (H : Submodule T N) (hp : IsUnit p) (hp1 : ∀ k > 0, IsUnit (p ^ k - 1)) :
    ∃ n₀ : ℕ, ∀ k, n₀ ≤ k → ∀ v : N, (s - p ^ k) • v ∈ H → v ∈ H := by
  have hK : Monotone (fun n => LinearMap.ker
      ((∏ l ∈ Finset.range n, (s - p ^ l)) • (LinearMap.id : (N ⧸ H) →ₗ[T] (N ⧸ H)))) := by
    intro a b hab x hx
    simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] at hx ⊢
    rw [← Finset.prod_range_mul_prod_Ico _ hab, mul_comm, mul_smul, hx, smul_zero]
  obtain ⟨n₀, hn₀⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance) ⟨_, hK⟩
  refine ⟨n₀, fun k hk v hv => ?_⟩
  have hx : (s - p ^ k) • H.mkQ v = 0 := by
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hv
  have e1 : s • H.mkQ v = p ^ k • H.mkQ v := by
    rw [sub_smul, sub_eq_zero] at hx
    exact hx
  have hm : H.mkQ v ∈ LinearMap.ker
      ((∏ l ∈ Finset.range (k + 1), (s - p ^ l)) • (LinearMap.id : (N ⧸ H) →ₗ[T] (N ⧸ H))) := by
    simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply]
    rw [Finset.prod_range_succ, mul_smul, hx, smul_zero]
  have h3 : LinearMap.ker ((∏ l ∈ Finset.range k, (s - p ^ l)) • (LinearMap.id : (N ⧸ H) →ₗ[T] (N ⧸ H))) =
      LinearMap.ker ((∏ l ∈ Finset.range (k + 1), (s - p ^ l)) • (LinearMap.id : (N ⧸ H) →ₗ[T] (N ⧸ H))) :=
    (hn₀ k hk).symm.trans (hn₀ (k + 1) (by omega))
  rw [← h3] at hm
  simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] at hm
  rw [prodEq s (p ^ k) p _ e1 k] at hm
  have h4 := ((unitProd p hp hp1 k k le_rfl).smul_eq_zero).mp hm
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h4

end UnitProductRegularity
end Classicality
end
end
section

noncomputable section
namespace Classicality
namespace FibreNakayama
open NonTorsionGenerization UnitProductRegularity

theorem not_zeroAt_map_mkQ {T : Type} [CommRing T] (t : T) (N : Type) [AddCommGroup N] [Module T N] [IsNoetherian T N]
    (H : Submodule T N) (hreg : ∀ v : N, t • v ∈ H → v ∈ H) (y : Ideal T) (hy : y.IsPrime) (ht : t ∈ y)
    (hH : ¬ ZeroAt y H) : ¬ ZeroAt y (H.map (Ideal.span {t} • ⊤ : Submodule T N).mkQ) := by
  let P : PrimeSpectrum T := ⟨y, hy⟩
  have hP : P ∈ Module.support T H := by
    by_contra h
    exact hH ((Module.notMem_support_iff').mp h)
  have hPq : P ∈ Module.support T (H ⧸ (Ideal.span {t} • ⊤ : Submodule T H)) := by
    rw [Module.support_quotient]
    refine ⟨hP, ?_⟩
    rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.span_le]
    simpa using ht
  let L := (Ideal.span {t} • ⊤ : Submodule T N).mkQ
  let φ : H →ₗ[T] H.map L := L.submoduleMap H
  have hker : LinearMap.ker φ = (Ideal.span {t} • ⊤ : Submodule T H) := by
    ext h
    rw [LinearMap.mem_ker, Submodule.ideal_span_singleton_smul t (⊤ : Submodule T H),
      Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · intro hh
      have h0 : L h = 0 := congrArg Subtype.val hh
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul t (⊤ : Submodule T N),
        Submodule.mem_smul_pointwise_iff_exists] at h0
      obtain ⟨v, -, hv⟩ := h0
      have hvH : v ∈ H := hreg v (hv ▸ h.2)
      exact ⟨⟨v, hvH⟩, trivial, Subtype.ext hv⟩
    · rintro ⟨h', -, rfl⟩
      apply Subtype.ext
      show L (t • (h' : N)) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.ideal_span_singleton_smul t (⊤ : Submodule T N)]
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨h', trivial, rfl⟩
  let g := (Ideal.span {t} • ⊤ : Submodule T H).liftQ φ hker.ge
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ hker.le
  have h5 := Module.support_subset_of_injective g hg hPq
  intro hz
  exact (Module.notMem_support_iff' (M := ↥(H.map L)) (p := P)).mpr hz h5

theorem fibre_statement_holds : Classicality.T.FibreNonvanishing := by
  intro T _ I s p N _ _ H hI hN hk hp hp1
  have : IsNoetherian T N := isNoeth I N hI hN hk
  obtain ⟨n₀, hn₀⟩ := regEv s p N H hp hp1
  rw [Filter.eventually_atTop]
  exact ⟨n₀, fun k hk0 y hy ht hH => not_zeroAt_map_mkQ (s - p ^ k) N H (hn₀ k hk0) y hy ht hH⟩

end FibreNakayama
end Classicality
end
end
section

namespace Classicality

theorem dichotomy_holds₂ : Classicality.T.DichotomySecondBranch := DichotomyTorsionCriterion.dichotomy_holds

theorem notTors_holds : Classicality.T.NotTors := DichotomyTorsionCriterion.notTorsAux

theorem fibr_statement_holds : Classicality.T.FibreNonvanishing := FibreNakayama.fibre_statement_holds

end Classicality

end
section

noncomputable section
namespace Classicality
namespace PowerSaturation
open UnitProductRegularity

def pSat {T : Type} [CommRing T] {M : Type} [AddCommGroup M] [Module T M] (P : T) (H : Submodule T M) :
    Submodule T M where
  carrier := {v | ∃ m : ℕ, P ^ m • v ∈ H}
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    have e1 : P ^ (m + n) • a = P ^ n • (P ^ m • a) := by rw [pow_add, mul_comm, mul_smul]
    have e2 : P ^ (m + n) • b = P ^ m • (P ^ n • b) := by rw [pow_add, mul_smul]
    rw [smul_add, e1, e2]
    exact H.add_mem (H.smul_mem _ hm) (H.smul_mem _ hn)
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c v ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [smul_comm]
    exact H.smul_mem c hm

theorem mem_sat {T : Type} [CommRing T] {M : Type} [AddCommGroup M] [Module T M] (P : T) (H : Submodule T M)
    (v : M) : v ∈ pSat P H ↔ ∃ m : ℕ, P ^ m • v ∈ H := Iff.rfl

theorem le_sat {T : Type} [CommRing T] {M : Type} [AddCommGroup M] [Module T M] (P : T) (H : Submodule T M) :
    H ≤ pSat P H := fun v hv => ⟨0, by rw [pow_zero, one_smul]; exact hv⟩

theorem sat_pow {T : Type} [CommRing T] {M : Type} [AddCommGroup M] [Module T M] (P : T) (H : Submodule T M)
    (e : ℕ) (v : M) (h : P ^ e • v ∈ pSat P H) : v ∈ pSat P H := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m + e, by rw [pow_add, mul_smul]; exact hm⟩

theorem prodPow {T : Type} [CommRing T] (P : T) (hp1 : ∀ k > 0, IsUnit (P ^ k - 1)) (k : ℕ) :
    ∀ n ≤ k, ∃ (e : ℕ) (u : T), IsUnit u ∧ ∏ l ∈ Finset.range n, (P ^ k - P ^ l) = P ^ e * u := by
  intro n
  induction n with
  | zero => intro _; exact ⟨0, 1, isUnit_one, by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨e, u, hu, he⟩ := ih (by omega)
    have e2 : P ^ k - P ^ n = P ^ n * (P ^ (k - n) - 1) := by
      rw [mul_sub, ← pow_add, Nat.add_sub_cancel' (by omega), mul_one]
    refine ⟨e + n, u * (P ^ (k - n) - 1), hu.mul (hp1 (k - n) (by omega)), ?_⟩
    rw [Finset.prod_range_succ, he, e2, pow_add]
    ring

end PowerSaturation
end Classicality
end
end
section

noncomputable section
namespace Classicality
namespace SaturationRegularity
open UnitProductRegularity PowerSaturation

theorem regEvSat {T : Type} [CommRing T] (s P : T) (N : Type) [AddCommGroup N] [Module T N] [IsNoetherian T N]
    (H : Submodule T N) (hp1 : ∀ k > 0, IsUnit (P ^ k - 1)) :
    ∃ n₀ : ℕ, ∀ k, n₀ ≤ k → ∀ v : N, (s - P ^ k) • v ∈ pSat P H → v ∈ pSat P H := by
  have hK : Monotone (fun n => LinearMap.ker
      ((∏ l ∈ Finset.range n, (s - P ^ l)) •
        (LinearMap.id : (N ⧸ pSat P H) →ₗ[T] (N ⧸ pSat P H)))) := by
    intro a b hab x hx
    simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] at hx ⊢
    rw [← Finset.prod_range_mul_prod_Ico _ hab, mul_comm, mul_smul, hx, smul_zero]
  obtain ⟨n₀, hn₀⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance) ⟨_, hK⟩
  refine ⟨n₀, fun k hk v hv => ?_⟩
  have hx : (s - P ^ k) • (pSat P H).mkQ v = 0 := by
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hv
  have e1 : s • (pSat P H).mkQ v = P ^ k • (pSat P H).mkQ v := by
    rw [sub_smul, sub_eq_zero] at hx
    exact hx
  have hm : (pSat P H).mkQ v ∈ LinearMap.ker
      ((∏ l ∈ Finset.range (k + 1), (s - P ^ l)) •
        (LinearMap.id : (N ⧸ pSat P H) →ₗ[T] (N ⧸ pSat P H))) := by
    simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply]
    rw [Finset.prod_range_succ, mul_smul, hx, smul_zero]
  have h3 : LinearMap.ker ((∏ l ∈ Finset.range k, (s - P ^ l)) •
        (LinearMap.id : (N ⧸ pSat P H) →ₗ[T] (N ⧸ pSat P H))) =
      LinearMap.ker ((∏ l ∈ Finset.range (k + 1), (s - P ^ l)) •
        (LinearMap.id : (N ⧸ pSat P H) →ₗ[T] (N ⧸ pSat P H))) :=
    (hn₀ k hk).symm.trans (hn₀ (k + 1) (by omega))
  rw [← h3] at hm
  simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] at hm
  rw [prodEq s (P ^ k) P _ e1 k] at hm
  obtain ⟨e, u, hu, he⟩ := prodPow P hp1 k k le_rfl
  rw [he, mul_comm, mul_smul] at hm
  have h4 := (hu.smul_eq_zero).mp hm
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h4
  exact sat_pow P H e v h4

end SaturationRegularity
end Classicality
end
end
section

noncomputable section
namespace Classicality
namespace FibreSupportNonvanishing
open Filter PowerSaturation

theorem fibrKey {T : Type} [CommRing T] (s P : T) {N : Type} [AddCommGroup N] [Module T N] (N' : Submodule T N)
    [IsNoetherian T N'] (c : ℕ) (hc : ∀ x : N, P ^ c • x ∈ N') (H : Submodule T N)
    (hp1 : ∀ k > 0, IsUnit (P ^ k - 1)) :
    ∀ᶠ k in atTop, ∀ y : Ideal T, y.IsPrime → P ∉ y → s - P ^ k ∈ y → ¬ ZeroAt y H →
      ¬ ZeroAt y (H.map (Ideal.span {s - P ^ k} • ⊤ : Submodule T N).mkQ) := by
  obtain ⟨n₀, hn₀⟩ := SaturationRegularity.regEvSat s P N' (H.comap N'.subtype) hp1
  rw [eventually_atTop]
  refine ⟨n₀, fun k hk y hy hPy ht hH => ?_⟩
  have hPc : P ^ c ∉ y := fun h => hPy (hy.mem_of_pow_mem c h)
  have h1 : ¬ ZeroAt y (pSat P (H.comap N'.subtype)) := fun h0 => hH fun x => by
    obtain ⟨b, hb, hbx⟩ := h0 ⟨⟨P ^ c • (x : N), hc x⟩,
      le_sat P (H.comap N'.subtype) (show P ^ c • (x : N) ∈ H from H.smul_mem _ x.2)⟩
    refine ⟨b * P ^ c, hy.mul_notMem hb hPc, ?_⟩
    apply Subtype.ext
    show (b * P ^ c) • (x : N) = 0
    rw [mul_smul]
    exact congrArg (fun w : pSat P (H.comap N'.subtype) => ((w : N') : N)) hbx
  have h2 := FibreNakayama.not_zeroAt_map_mkQ (s - P ^ k) N' (pSat P (H.comap N'.subtype)) (hn₀ k hk) y hy ht h1
  intro hz
  apply h2
  rintro ⟨w, hw⟩
  obtain ⟨v, ⟨m, hm⟩, rfl⟩ := Submodule.mem_map.mp hw
  have hm' : P ^ m • (v : N) ∈ H := hm
  obtain ⟨b, hb, hbz⟩ := hz ⟨_, Submodule.mem_map_of_mem hm'⟩
  have hq := congrArg Subtype.val hbz
  simp only [Submodule.coe_smul, Submodule.coe_zero] at hq
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hq
  obtain ⟨u, -, hu⟩ := hq
  have hPm : P ^ m ∉ y := fun h => hPy (hy.mem_of_pow_mem m h)
  refine ⟨b * P ^ m * P ^ c, hy.mul_notMem (hy.mul_notMem hb hPm) hPc, ?_⟩
  apply Subtype.ext
  simp only [Submodule.coe_smul, Submodule.coe_zero]
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨⟨P ^ c • u, hc u⟩, trivial, ?_⟩
  apply Subtype.ext
  show (s - P ^ k) • P ^ c • u = ((b * P ^ m * P ^ c) • v : N')
  rw [smul_comm, hu, Submodule.coe_smul, ← mul_smul, ← mul_smul]
  congr 1
  ring

theorem fibreSupportUniform_holds : T.FibreSupportUniform := by
  intro A T _ _ _ α p z _ hp s N _ _ H hN hp1
  obtain ⟨c, I, hI, hfin, hIk⟩ := NotTorsionReduction.reduce_fin α p hN
  have hkill : ∀ t ∈ I, ∀ x : LinearMap.range (LinearMap.lsmul T N ((p : T) ^ c)), t • x = 0 := by
    intro t ht x
    obtain ⟨x', hx'⟩ := x.2
    apply Subtype.ext
    show t • (x : N) = 0
    rw [← hx']
    exact (hIk t).1 ht x'
  have := NonTorsionGenerization.isNoeth I _ hI hfin hkill
  exact fibrKey s (p : T) (LinearMap.range (LinearMap.lsmul T N ((p : T) ^ c))) c
    (fun x => LinearMap.mem_range.mpr ⟨x, rfl⟩) H hp1

end FibreSupportNonvanishing
end Classicality
end
end
section

namespace Classicality

theorem fibreImpliesUniformForm_holds : Classicality.FiniteUpToPFormImplications.FibreImpliesUniformForm := fun _ => FibreSupportNonvanishing.fibreSupportUniform_holds

end Classicality

end
