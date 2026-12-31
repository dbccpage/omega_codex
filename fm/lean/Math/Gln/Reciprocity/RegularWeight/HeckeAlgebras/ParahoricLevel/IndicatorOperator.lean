import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.InducedFunctionInclusion
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.BlockIdempotentChain
import Gln.Reciprocity.RegularWeight.Families.Patching.OccurrenceComparison
section

open ChangeOfWeight Classicality CategoryTheory ChangeOfWeight.IwahoriHeckeAction EichlerShimuraIwahori.IwahoriHeckeStatements SemistableCompatibility.ParahoricLifting SemistableCompatibility.IwahoriParahoricCosets SemistableCompatibility.ParahoricKernelFunction
open ChangeOfWeight.InducedFunctionInclusion (filtrationQuotientAction filtrationQuotientAction_mk patchedComplexInclusion patchedComplexInclusion_f hecke_finsum_invariant lift_coch hPa_k act_evQuotient_comm evQuotient filtrationQuotientCoeff largerLevelQuotientCoeff IsInvariantUnderLargerLevel)

noncomputable section
namespace SemistableCompatibility
namespace UniversalParahoricOperator

section
variable {A Γ 𝒢 Δ Tp Δ' Tp' Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [Monoid Δ'] [One Tp']
  [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
  (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Tp) (P' : HeckeMonoidDatum Γ 𝒢 Tp') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ) (e' : P'.Δ ≃* Δ')
  (V : ProfiniteCoefficientModule A Δ) (V' : ProfiniteCoefficientModule A Δ') (ev : V.X ≃ₗ[A] V'.X) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)
  (hF : ∀ i x, ev x ∈ V'.F i ↔ x ∈ V.F i) (hacF : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i)
  (hac' : ∀ (δ' : P'.Δ) (g : Mi), (δ' : 𝒢) = g → ∀ x, V'.act (e' δ') (ev x) = ev (ac g x))
  (hPa0 : ∀ (δ : P.Δ), (δ : 𝒢) ∈ P.K → ∀ (g : Mi), (g : 𝒢) = δ → ∀ x, ac g x = V.act (e δ) x)
  (hPK : ∀ g ∈ P.K, g ∈ P'.K) (hKM : ∀ g ∈ P'.K, g ∈ Mi) (hι : P'.ι = P.ι)
  (𝔇 : PatchedFunctor A Δ Tp U) (φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n)
  (ε : ∀ n (a : FiniteCoefficientModule A Δ) j, (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j ≃+ (𝔇.D n a).X j)
  (𝔇' : PatchedFunctor A Δ' Tp' U) (φ' : ∀ n, MvPolynomial Tp' (R n) ≃+* 𝔇'.H n)
  (ε' : ∀ n (a : FiniteCoefficientModule A Δ') j, (cyC 𝒜 ℬ (indRep P' (𝒳.F n) (restrictFiniteModule₂ e'.toMonoidHom a))).X j ≃+ (𝔇'.D n a).X j)
  (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (hP' : IsPatchedFunctor 𝒳 P' 𝒜 ℬ e' 𝔇' φ' ε')


variable {m : ℕ} {Pl : Type} [Fintype Pl] [DecidableEq Pl] {K : Pl → Type} [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v)) (β : Pl → SymplecticTransfer.Blocks m)
  (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)) (gI : 𝒢 ≃* 𝔇.Gp)
  (hMi : ∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v)))
  (hIw : ∀ x, gI x ∈ 𝔇.IwG ↔ ∀ v, ω x v ∈ iwahoriSubgroup (L v) m)
  (hcl : ∀ k : Δ, 𝔇.cls k = 1 → ∀ (g : Mi), (g : 𝒢) = gI.symm (𝔇.emb k) → ∀ x, ac g x = V.act k x)
  (hKi : ∀ g, g ∈ P.K ↔ ∀ v, ω g v ∈ iwahoriSubgroup (L v) m) (hKh : ∀ g, g ∈ P'.K ↔ ∀ v, ω g v ∈ blockParahoric (L v) (β v))
  (hform : ∀ n a b ψ h hf j (v : (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j) y x,
      (show IndS P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom b) from ((ε n b j).symm (𝔇.hk n a b ψ h hf j (ε n a j v))).1 y).1 x =
        ∑ᶠ c : 𝒢 ⧸ P.K, fm (𝒳.F n) (ψ (gI c.out)) ((show IndS P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a) from v.1 y).1 (x * c.out)))

include hKh in
theorem inSD_univ_iff_mem (g : 𝒢) : memPartialParahoric L β ω Finset.univ g ↔ g ∈ P'.K :=
  ⟨fun h => (hKh g).2 h.1, fun h => ⟨(hKh g).1 h, fun w hw => absurd (Finset.mem_univ w) hw⟩⟩

include hMi hKM hKh in
open Classical in
theorem psi_univ (k : ℕ) (a : A) (h : 𝒢) :
    quotientHeckeKernel 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hacF k) (scaledPartialParahoricIndicator L β ω a Finset.univ) 1 (gI h) =
      if h ∈ P'.K then a ^ (Finset.univ : Finset Pl).card • filtrationQuotientAction P e V Mi ac hacF k h else 0 := by
  by_cases hh : h ∈ P'.K
  · rw [if_pos hh]
    have hs : memPartialParahoric L β ω Finset.univ (gI.symm (gI h)) := by
      rw [MulEquiv.symm_apply_apply]; exact (inSD_univ_iff_mem P' L β ω hKh h).2 hh
    have e1 : filtrationQuotientAction P e V Mi ac hacF k h = quotientActionEnd V Mi ac (stable_filtration_step V Mi ac hacF k) ⟨h, hKM h hh⟩ := dif_pos _
    rw [psiK_scaledIndicator_of_mem hMi _ a _ _ hs, e1, quotientActionEnd_congr₂ V Mi ac _ _ ⟨h, hKM h hh⟩ (by simp)]
    rfl
  · rw [if_neg hh]
    exact psiK_scaledIndicator_of_not_mem _ a _ _ (by rw [MulEquiv.symm_apply_apply, inSD_univ_iff_mem P' L β ω hKh]; exact hh)

include hKM in
theorem actQ_mul (k : ℕ) (a b : 𝒢) (ha : a ∈ P'.K) (hb : b ∈ P'.K) :
    filtrationQuotientAction P e V Mi ac hacF k (a * b) = filtrationQuotientAction P e V Mi ac hacF k a * filtrationQuotientAction P e V Mi ac hacF k b := by
  refine LinearMap.ext fun x => ?_
  induction x using Submodule.Quotient.induction_on with
  | H y =>
    show filtrationQuotientAction P e V Mi ac hacF k (a * b) (Submodule.Quotient.mk y : (filtrationQuotientCoeff P e V k).X) =
      filtrationQuotientAction P e V Mi ac hacF k a (filtrationQuotientAction P e V Mi ac hacF k b (Submodule.Quotient.mk y : (filtrationQuotientCoeff P e V k).X))
    rw [filtrationQuotientAction_mk P e V Mi ac hacF k b (hKM b hb), filtrationQuotientAction_mk P e V Mi ac hacF k a (hKM a ha),
      filtrationQuotientAction_mk P e V Mi ac hacF k (a * b) (hKM _ (P'.K.mul_mem ha hb))]
    show Submodule.Quotient.mk (ac (⟨a, hKM a ha⟩ * ⟨b, hKM b hb⟩) y) = _
    rw [map_mul]
    rfl

include hKi hKh in
theorem fin_univ : {c : 𝒢 ⧸ P.K | c.out ∈ P'.K}.Finite :=
  (cos_fin L β ω (MulEquiv.refl 𝒢) P.K (fun x => hKi x) Finset.univ).subset fun c hc =>
    (inSD_univ_iff_mem P' L β ω hKh _).2 hc

include hMi hIw hcl hKi hKh hform in
theorem indicatorOperator_mem_range_inclusion (a : A) (n k j : ℕ) (v : (𝔇.D n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k))).X j) :
    ∃ w, hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hacF k) (scaledPartialParahoricIndicator L β ω a Finset.univ) 1 n j v =
      (patchedComplexInclusion 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι 𝔇 φ ε 𝔇' φ' ε' hP hP' n k).f j w := by
  haveI := 𝒳.add n
  obtain ⟨X, rfl⟩ := (ε n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k)) j).surjective v
  have o := okK_scaledIndicator (β := β) hMi hIw hcl (stable_filtration_step V Mi ac hacF k) a Finset.univ
  have hv : hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hacF k) (scaledPartialParahoricIndicator L β ω a Finset.univ) 1 n j (ε n _ j X) =
      𝔇.hk n _ _ _ o.1 o.2 j (ε n _ j X) := by unfold hkF; rw [dif_pos o]
  have hX : ∀ y, IsInvariantUnderLargerLevel (𝒳.F n) P P' (filtrationQuotientCoeff P e V k) (filtrationQuotientAction P e V Mi ac hacF k)
      (((ε n _ j).symm (𝔇.hk n _ _ _ o.1 o.2 j (ε n _ j X))).1 y) := fun y k0 hk0 g => by
    rw [hform n _ _ _ o.1 o.2 j X y (g * k0), hform n _ _ _ o.1 o.2 j X y g]
    exact hecke_finsum_invariant (𝒳.F n) P P' (filtrationQuotientCoeff P e V k) (filtrationQuotientAction P e V Mi ac hacF k) gI _ _ hPK
      (hPa_k P P' e V Mi ac hacF hPa0 hPK hKM k) (actQ_mul P P' e V Mi ac hacF hKM k)
      (psi_univ P P' e V Mi ac hacF hKM 𝔇 L β ω gI hMi hKh k a) (fin_univ P P' L β ω hKi hKh) (X.1 y) k0 hk0 g
  obtain ⟨W, hW⟩ := lift_coch (𝒳.F n) P P' (filtrationQuotientCoeff P e V k) (largerLevelQuotientCoeff P' e' V' k) (evQuotient P P' e e' V V' ev hF k)
    (filtrationQuotientAction P e V Mi ac hacF k) hPK (hPa_k P P' e V Mi ac hacF hPa0 hPK hKM k)
    (act_evQuotient_comm P P' e e' V V' ev Mi ac hF hacF hac' hKM k) hι 𝒜 ℬ j _ hX
  refine ⟨ε' n (V'.q k) j W, ?_⟩
  rw [patchedComplexInclusion_f, AddEquiv.symm_apply_apply, hv]
  exact ((ε n _ j).apply_symm_apply _).symm.trans (congrArg _ hW.symm)

end
end UniversalParahoricOperator
end SemistableCompatibility
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements SemistableCompatibility.ParahoricLifting ChangeOfWeight ChangeOfWeight.IwahoriHeckeAction SemistableCompatibility.IwahoriParahoricCosets SemistableCompatibility.ParahoricKernelFunction

noncomputable section
namespace SemistableCompatibility
namespace ParahoricIndicatorOperator

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (p : ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  {𝒢 : Type} [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)
  (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (j : ℕ)
  (m : ℕ) {Pl : Type} [DecidableEq Pl] (K : Pl → Type) [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v)) (β : Pl → SymplecticTransfer.Blocks m)
  (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)) (v : Pl)

omit [DecidableEq Pl] in
theorem numN_parahoricIndicator_eq_zero : commonDenomExponent p m K v (parahoricIndicator₂ (L v) (β v) (Ap A p)) = 0 := by
  classical
  have hex : ∃ N, ∀ x, ∃ a : A, algebraMap A (Ap A p) a = ((p : ℕ) : Ap A p) ^ N * parahoricIndicator₂ (L v) (β v) (Ap A p) x :=
    ⟨0, fun x => by
      unfold parahoricIndicator₂
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩⟩
  unfold commonDenomExponent
  rw [dif_pos hex, Nat.find_eq_zero]
  intro x
  unfold parahoricIndicator₂
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

theorem kap_one : singlePlaceKernel m K L ω v (fun x => invertPrimeNumerator p 0 (parahoricIndicator₂ (L v) (β v) (Ap A p) x)) =
    scaledPartialParahoricIndicator L β ω (invertPrimeNumerator p 0 (1 : Ap A p)) {v} := by
  funext g
  unfold singlePlaceKernel scaledPartialParahoricIndicator parahoricIndicator₂
  by_cases h1 : ∀ w, w ≠ v → ω g w ∈ iwahoriSubgroup (L w) m
  · rw [if_pos h1]
    dsimp only
    by_cases h2 : ω g v ∈ blockParahoric (L v) (β v)
    · have hs : memPartialParahoric L β ω {v} g := ⟨fun w => by
          by_cases hw : w = v
          · subst hw; exact h2
          · exact (iwahori_par _ _ (h1 w hw)), fun w hw => h1 w (by simpa using hw)⟩
      rw [if_pos h2, if_pos hs, Finset.card_singleton, pow_one]
    · have hs : ¬ memPartialParahoric L β ω {v} g := fun h => h2 (h.1 v)
      rw [if_neg h2, if_neg hs]
      unfold invertPrimeNumerator
      rw [if_pos rfl]
  · have hs : ¬ memPartialParahoric L β ω {v} g := fun h => h1 fun w hw => h.2 w (by simpa using hw)
    rw [if_neg h1, if_neg hs]

theorem kS_parahoricIndicator_eq_zero (hMi : ∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v))) :
    kS Mi m K L ω v (fun x => invertPrimeNumerator p 0 (parahoricIndicator₂ (L v) (β v) (Ap A p) x)) = 0 := by
  have h0 : ∀ g, singlePlaceKernel m K L ω v (fun x => invertPrimeNumerator p 0 (parahoricIndicator₂ (L v) (β v) (Ap A p) x)) g ≠ 0 →
      singlePlaceShiftElement m K L ω v ^ 0 * g ∈ Mi := fun g hg => by
    rw [kap_one] at hg
    unfold scaledPartialParahoricIndicator at hg
    split_ifs at hg with hs
    · rw [pow_zero]; exact one_mul_mem_of_inSD hMi hs
    · exact absurd rfl hg
  classical
  unfold kS
  rw [dif_pos ⟨0, h0⟩, Nat.find_eq_zero]
  exact h0

theorem rhoV_one (hMi : ∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v))) (ci : Ap A p) :
    letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
    letI : Module (Ap A p) (LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (apM p (𝔇.alg p) (alg_p_unit p 𝔇))
    placeKernelOperator₂ p 𝔇 gI V Mi ac hac j m K L ω v ci (parahoricIndicator₂ (L v) (β v) (Ap A p)) = 0 ∨
      ∀ y, placeKernelOperator₂ p 𝔇 gI V Mi ac hac j m K L ω v ci (parahoricIndicator₂ (L v) (β v) (Ap A p)) y =
        awayLocalizedAddHom ((p : ℕ) : ∀ n, 𝔇.H n) (hkL 𝔇 gI V Mi ac hac (scaledPartialParahoricIndicator L β ω (invertPrimeNumerator p 0 (1 : Ap A p)) {v}) 1 j)
          (limitHecke_smul 𝔇 gI V Mi ac hac _ _ j _ (p_H0 p 𝔇)) y := by
  letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
  letI : Module (Ap A p) (LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (apM p (𝔇.alg p) (alg_p_unit p 𝔇))
  unfold placeKernelOperator₂
  split_ifs with h
  · right
    intro y
    show additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci (parahoricIndicator₂ (L v) (β v) (Ap A p)) y = _
    have hs : scale₃ p Mi m K L ω v ci (parahoricIndicator₂ (L v) (β v) (Ap A p)) = 1 := by
      unfold scale₃
      rw [numN_parahoricIndicator_eq_zero, kS_parahoricIndicator_eq_zero p Mi m K L β ω v hMi, pow_zero, pow_zero, mul_one]
    unfold additiveKernelOperator
    rw [AddMonoidHom.comp_apply, DistribMulAction.toAddMonoidHom_apply, hs, map_one, one_smul]
    unfold opB
    refine awayLocalizedAddHom_congr _ _ _ _ _ (fun x => ?_) y
    rw [numN_parahoricIndicator_eq_zero, kap_one, kS_parahoricIndicator_eq_zero p Mi m K L β ω v hMi, pow_zero]
  · left; rfl

end
end ParahoricIndicatorOperator
end SemistableCompatibility
end
end
