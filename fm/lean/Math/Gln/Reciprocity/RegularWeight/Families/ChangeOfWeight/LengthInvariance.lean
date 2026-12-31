import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.UltraproductPowers
import Gln.Reciprocity.RegularWeight.Families.Patching.UltraproductAnnihilation
import Gln.Reciprocity.RegularWeight.Families.Patching.AutomorphicDataStatements
import Gln.Reciprocity.RegularWeight.Families.Patching.ActionThroughSubring
import Gln.Reciprocity.RegularWeight.Families.Patching.TorsionFreeFiniteness
section

open IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace PatchedNakayamaKilling

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ]

theorem lg_eq {Tp : Type} [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) (hp : p.Prime)
    (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (hA : IsAnchoredToPlainComplexes 𝔇 p 𝒦) (hS : ∀ a b c, ProfiniteCoefficientModule.ShortExactExists a b c → 𝒦.Ses a b c)
    (I : Ideal A) (M M' : ProfiniteCoefficientModule A Δ) (e : M.X ≃ₗ[A] M'.X) (he : ∀ δ v, e (M.act δ v) = M'.act δ (e v))
    (hM : ∀ i, M.F i = (I ^ i • ⊤ : Submodule A M.X)) (hM' : ∀ i, M'.F i = (I ^ i • ⊤ : Submodule A M'.X))
    (P : Ideal (𝔇.Tr p)) [P.IsPrime] (j : ℕ) : lgP P (𝒦.K j M) = lgP P (𝒦.K j M') := by
  obtain ⟨e'⟩ := KillingAfterLocalization.coefficientIsoInvariance_holds anchored_killing_holds A Δ Tp U 𝔇 p 𝒦 M M' e hp hA hS he
    (fun i => ⟨i, fun v hv => by rw [hM] at hv; rw [hM']; exact map_smulTop e.toLinearMap _ hv⟩)
    (fun i => ⟨i, fun v hv => by rw [hM'] at hv; rw [hM]; exact map_smulTop e.symm.toLinearMap _ hv⟩) j
  unfold lgP
  exact LinearEquiv.length_eq (IsLocalizedModule.mapEquiv P.primeCompl
    (LocalizedModule.mkLinearMap P.primeCompl _) (LocalizedModule.mkLinearMap P.primeCompl _)
    (Localization.AtPrime P) e')

variable [IsLocalRing A] [IsNoetherianRing A]

theorem iso_bot (hk : Finite (A ⧸ maximalIdeal A)) (V : ProfiniteCoefficientModule A Δ) (hV : Module.Finite A V.X) :
    ∃ e : V.X ≃ₗ[A] (adicQuotientModule hk V hV ⊥).X, ∀ δ v, e (V.act δ v) = (adicQuotientModule hk V hV ⊥).act δ (e v) :=
  ⟨(Submodule.quotEquivOfEqBot _ (Submodule.bot_smul _)).symm, fun _ _ => rfl⟩

theorem iso_red (hk : Finite (A ⧸ maximalIdeal A)) (V V₀ : ProfiniteCoefficientModule A Δ) (hV : Module.Finite A V.X) (𝔞 : Ideal A)
    (h : RedBy 𝔞 V V₀) :
    ∃ e : (adicQuotientModule hk V hV 𝔞).X ≃ₗ[A] V₀.X, ∀ δ v, e ((adicQuotientModule hk V hV 𝔞).act δ v) = V₀.act δ (e v) := by
  obtain ⟨g, hs, hker, hδ⟩ := h
  refine ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hs), fun δ v => ?_⟩
  induction v using Submodule.Quotient.induction_on with
  | H v => exact hδ δ v

end
end PatchedNakayamaKilling
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight

theorem patchedNakayama_holds : ChangeOfWeight.T.PatchedNakayama := by
  intro p _ A _ _ _ Δ Tp _ _ U 𝔇 𝒦 V V₀ q η z₀ hk hcomp hI hA hS hSX hV hVF hV₀F hreg hred hann hη
  have hp : p.Prime := Fact.out
  obtain ⟨z, hz⟩ := PatchedNakayamaKilling.ext_z p z₀
  refine ⟨z, hz, ?_⟩
  have hFinI : ∀ M : ProfiniteCoefficientModule A Δ, Module.Finite A M.X → ∃ I, IsFiniteKilledBy 𝒦 I M := fun M hM => by
    obtain ⟨I, hI, -⟩ := coefficientFiniteIdeal_holds fin0Holds plainLimit_finite_holds anchored_killing_holds A Δ Tp U 𝔇 p hp hk hcomp A (RingHom.id A)
      𝒦 M hA hM (fun a => ⟨a, fun v => by simp⟩)
    exact ⟨I, hI⟩
  have hAdm : AdmissibleTransitionMaps.Adm 𝔇 V := AdmissibleShortExact.adm_of 𝔇 V fun l v hv => by rw [hVF l, ← hI]; exact hv
  obtain ⟨I₀, hI₀⟩ := hFinI V hV
  have hsupV : 𝒦.Sup (RingHom.ker z) V :=
    PatchedNakayamaKilling.mem_support_of_annihilator_le_ker p 𝔇 𝒦 V z₀ z hz hA hAdm (plainLimit_finite_holds A Δ Tp U 𝔇 hk hcomp V hV) (fun j => (hI₀.2 j).1) hann
  set rs := List.ofFn η with hrs
  let W : ℕ → ProfiniteCoefficientModule A Δ := fun i => PatchedNakayamaKilling.adicQuotientModule hk V hV (Ideal.ofList (rs.take i))
  obtain ⟨I, hIW⟩ := PatchedNakayamaKilling.exists_common_finiteModIdeal 𝒦 W (fun i => hFinI (W i) (PatchedNakayamaKilling.quo_fin hk V hV _)) q
  have hlen : rs.length = q := by simp [rs]
  have hWq : ∀ i, q ≤ i → W i = PatchedNakayamaKilling.adicQuotientModule hk V hV (Ideal.span (Set.range η)) := fun i hi => by
    have h1 : rs.take i = rs := List.take_of_length_le (by omega)
    have h2 : Ideal.ofList rs = Ideal.span (Set.range η) :=
      congrArg Ideal.span (Set.ext fun r => List.mem_ofFn)
    simp only [W, h1, h2]
  have hW : ∀ i, IsFiniteKilledBy 𝒦 I (W i) := fun i => by
    rcases le_or_gt i q with h | h
    · exact hIW i h
    · rw [hWq i h.le, ← hWq q le_rfl]
      exact hIW q le_rfl
  let η' : ℕ → 𝔇.Tr p := fun i => if h : i < q then 𝔇.alg p (η ⟨i, h⟩) else 0
  have htake : ∀ i (h : i < q), Ideal.ofList (rs.take (i + 1)) = Ideal.ofList (rs.take i) ⊔ Ideal.span {η ⟨i, h⟩} := by
    intro i h
    rw [List.take_add_one, Ideal.ofList_append]
    have e : rs[i]? = some (η ⟨i, h⟩) := by simp [rs, h]
    rw [e, Option.toList_some, Ideal.ofList_singleton]
  have hses : ∀ i < q, 𝒦.SesX (η' i) (W i) (W (i + 1)) := by
    intro i h
    have hx := hreg.regular_mod_prev i (by rw [hlen]; exact h)
    have e : rs[i]'(by rw [hlen]; exact h) = η ⟨i, h⟩ := by simp [rs]
    rw [e] at hx
    have hm := PatchedNakayamaKilling.sesMul hk V hV _ _ hx
    rw [← htake i h] at hm
    simp only [η', dif_pos h]
    exact hSX _ _ _ hm
  have hmem : ∀ i < q, η' i ∈ RingHom.ker z := by
    intro i h
    simp only [η', dif_pos h, RingHom.mem_ker]
    show z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) (fun n => 𝔇.s n (η ⟨i, h⟩))) = 0
    rw [hz]
    exact hη _
  have h0 : 𝒦.Sup (RingHom.ker z) (W 0) := by
    have hW0 : W 0 = PatchedNakayamaKilling.adicQuotientModule hk V hV ⊥ := by simp [W]
    rw [hW0]
    obtain ⟨j, hj⟩ := hsupV
    obtain ⟨e, he⟩ := PatchedNakayamaKilling.iso_bot hk V hV
    refine ⟨j, ?_⟩
    rw [← PatchedNakayamaKilling.lg_eq 𝔇 p hp 𝒦 hA hS (maximalIdeal A) V _ e he hVF (PatchedNakayamaKilling.quo_F hk V hV ⊥)]
    exact hj
  have hq := LocalLengthVanishing.endN0 (𝔇.Tr p) (ProfiniteCoefficientModule A Δ) 𝒦 I q W η' (RingHom.ker z) hW hses hmem h0
  rw [hWq q le_rfl] at hq
  obtain ⟨j, hj⟩ := hq
  obtain ⟨e, he⟩ := PatchedNakayamaKilling.iso_red hk V V₀ hV _ hred
  refine ⟨j, ?_⟩
  rw [← PatchedNakayamaKilling.lg_eq 𝔇 p hp 𝒦 hA hS (maximalIdeal A) _ V₀ e he (PatchedNakayamaKilling.quo_F hk V hV _) hV₀F]
  exact hj

end ChangeOfWeight
end
end
