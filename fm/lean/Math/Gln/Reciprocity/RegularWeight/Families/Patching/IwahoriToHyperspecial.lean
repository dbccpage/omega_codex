import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.InducedFunctionInclusion
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.Families.Patching.OccurrenceComparison
import Gln.Reciprocity.RegularWeight.Families.Patching.IndicatorOperators
import Gln.Reciprocity.RegularWeight.Families.Patching.ProductOverPlacesKilling
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsFromInvertibility
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.SphericalGeneration
section

open EichlerShimuraIwahori.IwahoriHeckeStatements ChangeOfWeight.IwahoriHeckeAction

noncomputable section
namespace ChangeOfWeight
namespace InducedFunctionInclusion

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (p : ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  {𝒢 : Type} [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)
  (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (j : ℕ)
  {m : ℕ} {Pl : Type} [Fintype Pl] [DecidableEq Pl] {K : Pl → Type} [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v))
  (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v))
  (hMi : ∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v)))
  (hIw : ∀ x, gI x ∈ 𝔇.IwG ↔ ∀ v, ω x v ∈ iwahoriSubgroup (L v) m)
  (hcl : ∀ k : Δ, 𝔇.cls k = 1 → ∀ (g : Mi), (g : 𝒢) = gI.symm (𝔇.emb k) → ∀ x, ac g x = V.act k x)

set_option maxHeartbeats 2000000 in
include hMi hIw hcl in
theorem prodL (a : A)
    (ρ : Pl →
      letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
      letI : Module (Ap A p) (LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (apM p (𝔇.alg p) (alg_p_unit p 𝔇))
      Module.End (Ap A p) (LocalizedLimitCohomology p 𝔇 V j))
    (hρ : ∀ v y, ρ v y = awayLocalizedAddHom ((p : ℕ) : ∀ n, 𝔇.H n) (hkL 𝔇 gI V Mi ac hac (iwahoriOutsideKernel L ω a {v}) 1 j)
      (limitHecke_smul 𝔇 gI V Mi ac hac _ _ j _ (p_H0 p 𝔇)) y) :
    ∀ l : List Pl, l.Nodup → l ≠ [] → ∀ y, (l.map ρ).prod y =
      awayLocalizedAddHom ((p : ℕ) : ∀ n, 𝔇.H n) (hkL 𝔇 gI V Mi ac hac (iwahoriOutsideKernel L ω a l.toFinset) 1 j)
        (limitHecke_smul 𝔇 gI V Mi ac hac _ _ j _ (p_H0 p 𝔇)) y := by
  letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
  letI : Module (Ap A p) (LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (apM p (𝔇.alg p) (alg_p_unit p 𝔇))
  intro l
  induction l with
  | nil => intro _ h; exact absurd rfl h
  | cons v l ih =>
    intro hnd _ y
    by_cases hl : l = []
    · subst hl
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have e : [v].toFinset = {v} := by simp
      exact (hρ v y).trans (awayLocalizedAddHom_congr _ _ _ _ _ (fun z => by rw [e]) y)
    · rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
      have hv : v ∉ l.toFinset := by rw [List.mem_toFinset]; exact (List.nodup_cons.1 hnd).1
      refine (hρ v _).trans ?_
      refine (congrArg (awayLocalizedAddHom ((p : ℕ) : ∀ n, 𝔇.H n) (hkL 𝔇 gI V Mi ac hac (iwahoriOutsideKernel L ω a {v}) 1 j)
        (limitHecke_smul 𝔇 gI V Mi ac hac _ _ j _ (p_H0 p 𝔇))) (ih hnd.of_cons hl y)).trans ?_
      refine (awayLocalizedAddHom_comp _ _ _ _ _ y).symm.trans (awayLocalizedAddHom_congr _ _ _ _ _ (fun z => ?_) y)
      rw [AddMonoidHom.comp_apply, List.toFinset_cons]
      exact limitHecke_comp 𝔇 gI V Mi ac hac _ _ _ 1 1 1 (fun i => okK_kapD hMi hIw hcl _ a _)
        (fun i => okK_kapD hMi hIw hcl _ a _) (fun i => okK_kapD hMi hIw hcl _ a _)
        (fun i n j v => hkF_kapD_insert hMi hIw hcl _ a hv n j v) j z

theorem smul_limit_eq_zero_of_rep (Φ : ∀ n k, AdditiveChainMap₂ (𝔇.D n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k))) (𝔇.D n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k)))) (b : ∀ n, 𝔇.H n)
    (hk : ∀ ξ : ∀ k, UPr U 𝔇.H (fun n => (𝔇.D n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k))).H j),
      (∀ k, Pk.plainUltraproductMap 𝔇 (Pk.qHom V (filtration_succ_le₂ V k)) j (ξ (k + 1)) = ξ k) →
      ∀ k, b • upA U (fun n => (Φ n k).hm j) (ξ k) = 0)
    (w z : Pk.PlainCohomologyLimit 𝔇 V j) (hw : ∀ W, ∃ i, ∃ h : FiltrationOpenSubmodule V i ≤ W,
      w.1 W = Pk.plainUltraproductMap 𝔇 (Pk.qHom V h) j (upA U (fun n => (Φ n i).hm j) (z.1 (FiltrationOpenSubmodule V i)))) : b • w = 0 := by
  refine Subtype.ext (funext fun W => ?_)
  obtain ⟨i, h, e⟩ := hw W
  show b • w.1 W = 0
  rw [e, ← map_smul, hk (fun k => z.1 (FiltrationOpenSubmodule V k)) (fun k => z.2 _ _ (filtration_succ_le₂ V k)) i, map_zero]

end
end InducedFunctionInclusion
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements ChangeOfWeight.IwahoriHeckeAction

noncomputable section
namespace ChangeOfWeight
namespace InducedFunctionInclusion

set_option maxHeartbeats 4000000 in
theorem iwahori_to_hyperspecial_holds : ChangeOfWeight.IwahoriHeckeAction.PaB := by
  intro p _ A Γ 𝒢 Δ Tp Δ' Tp' Y _ _ _ _ _ _ _ _ _ U R _ 𝒳 P P' 𝒜 ℬ e e' 𝔇 φ ε 𝔇' φ' ε' m Pl _ _ K _ L ω tU Mi
    V V' ev ac nv j gI cv civ hP hP' hι hp hq hKi hKh hΔ hMi ht hF hacF hac' hacn hnvc hn1 descentField1 hcvp hci g1 g2 hform
  letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
  letI : Module (Ap A p) (LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (apM p (𝔇.alg p) (alg_p_unit p 𝔇))
  intro r hr x
  have hIw : ∀ x, gI x ∈ 𝔇.IwG ↔ ∀ v, ω x v ∈ iwahoriSubgroup (L v) m := fun x => (g2 x).trans (hKi x)
  have hPK : ∀ g ∈ P.K, g ∈ P'.K := fun g h => (hKh g).2 fun v => ((hKi g).1 h v).1
  have hKM : ∀ g ∈ P'.K, g ∈ Mi := fun g h => (hMi g).2 fun v => ((hKh g).1 h v).1
  have hembI : ∀ k : Δ, 𝔇.emb k = gI (e.symm k) := fun k => by rw [← g1, MulEquiv.apply_symm_apply]
  have hclsK : ∀ δ : P.Δ, (δ : 𝒢) ∈ P.K → 𝔇.cls (e δ) = 1 := fun δ h => by
    obtain ⟨k, hk1, hk2⟩ := 𝔇.iwahori_surjective (gI δ) ((g2 δ).2 h)
    have : e.symm k = δ := by
      rw [hembI] at hk2
      exact Subtype.ext (gI.injective hk2)
    rw [← this, MulEquiv.apply_symm_apply]; exact hk1
  have hcls1 : 𝔇.cls (e 1) = 1 := hclsK 1 (by simpa using P.K.one_mem)
  have hnv : ∀ δ : P.Δ, (δ : 𝒢) ∈ P.K → nv δ = 1 := fun δ h =>
    (hnvc δ 1 (by rw [hclsK δ h, hcls1])).trans hn1
  have hPa0 : ∀ (δ : P.Δ), (δ : 𝒢) ∈ P.K → ∀ (g : Mi), (g : 𝒢) = δ → ∀ x, ac g x = V.act (e δ) x :=
    fun δ h g hg x => by rw [hacn δ g hg.symm x, hnv δ h, one_smul]
  have hcl : ∀ k : Δ, 𝔇.cls k = 1 → ∀ (g : Mi), (g : 𝒢) = gI.symm (𝔇.emb k) → ∀ x, ac g x = V.act k x :=
    fun k hk g hg x => by
      have hδ : ((e.symm k : P.Δ) : 𝒢) ∈ P.K := (g2 _).1 (by rw [← hembI]; exact 𝔇.iwahori_emb_mem k hk)
      have := hPa0 (e.symm k) hδ g (by rw [hg, hembI, MulEquiv.symm_apply_apply]) x
      rwa [MulEquiv.apply_symm_apply] at this
  set C' : ∀ n, 𝔇.H n := fun n => φ n (MvPolynomial.C (r n)) with hC'
  have hbY : ∀ Y : ∀ k, UPr U 𝔇'.H (fun n => (𝔇'.D n (V'.q k)).H j),
      (∀ k, upMap U (fun n => (𝔇'.map n (V'.tr k)).hmap j) (Y (k + 1)) = Y k) →
      ∀ k, (fun n => φ' n (MvPolynomial.C (r n))) • Y k = 0 := by
    intro Y hY k
    have h1 : (fun n => φ' n (MvPolynomial.C (r n))) ∈ Submodule.annihilator (𝔇'.PatchedCohomologyLimit V' j) :=
      (Submodule.mem_iInf _).1 hr j
    rw [Submodule.mem_annihilator] at h1
    exact congrFun (h1 Y hY) k
  have kill : ∀ Φ : ∀ n k, AdditiveChainMap₂ (𝔇.D n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k))) (𝔇.D n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k))),
      (∀ n k j v, (𝔇.map n (Pk.qHom V (filtration_succ_le₂ V k))).f j ((Φ n (k + 1)).1 j v) =
        (Φ n k).1 j ((𝔇.map n (Pk.qHom V (filtration_succ_le₂ V k))).f j v)) →
      (∀ n k j v, ∃ w, (Φ n k).1 j v =
        (patchedComplexInclusion 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι 𝔇 φ ε 𝔇' φ' ε' hP hP' n k).f j w) →
      ∀ ξ : ∀ k, UPr U 𝔇.H (fun n => (𝔇.D n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k))).H j),
      (∀ k, Pk.plainUltraproductMap 𝔇 (Pk.qHom V (filtration_succ_le₂ V k)) j (ξ (k + 1)) = ξ k) →
      ∀ k, C' • upA U (fun n => (Φ n k).hm j) (ξ k) = 0 :=
    fun Φ hΦ him ξ hξ k => killPhi (fun n k => 𝔇.map n (Pk.qHom V (filtration_succ_le₂ V k))) (fun n k => 𝔇'.map n (V'.tr k)) Φ
      (fun n k => patchedComplexInclusion 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι 𝔇 φ ε 𝔇' φ' ε' hP hP' n k) C'
      (fun n => φ' n (MvPolynomial.C (r n)))
      (fun n k j => patchedComplexInclusion_injective 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι 𝔇 φ ε 𝔇' φ' ε' hP hP' n k j)
      him hΦ (fun n k j w => incA_naturality_filtration_succ 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι 𝔇 φ ε 𝔇' φ' ε' hP hP' n k j w)
      (fun n k j w => patchedComplexInclusion_C_smul 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι 𝔇 φ ε 𝔇' φ' ε' hP hP' n k j (r n) w)
      j hbY ξ hξ k
  have toMt : ∀ (w : Pk.PlainCohomologyLimit 𝔇 V j) (t : Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)), C' • w = 0 →
      (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) C') • (LocalizedModule.mk w t : LocalizedLimitCohomology p 𝔇 V j) = 0 := fun w t hw => by
    rw [← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk, hw, LocalizedModule.zero_mk]
  set a1 := invertPrimeNumerator p 0 (1 : Ap A p) with ha1
  by_cases hz : ∃ v, placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) (maximalCompactIndicator (L v) m (Ap A p)) = 0
  · obtain ⟨v, hv⟩ := hz
    rw [List.prod_eq_zero (List.mem_map.2 ⟨v, Finset.mem_toList.2 (Finset.mem_univ v), hv⟩), LinearMap.zero_apply,
      smul_zero]
  · simp only [not_exists] at hz
    have hρ := fun v => (placeKernelOperator_indicator p 𝔇 gI V Mi ac hacF j m K L ω v hMi (civ v)).resolve_left (hz v)
    by_cases hPl : (Finset.univ : Finset Pl).toList = []
    · have hPK' : ∀ g ∈ P'.K, g ∈ P.K := fun g _ =>
        (hKi g).2 fun v => absurd (Finset.mem_toList.2 (Finset.mem_univ v)) (by rw [hPl]; exact List.not_mem_nil)
      rw [hPl, List.map_nil, List.prod_nil, Module.End.one_apply]
      induction x using LocalizedModule.induction_on with
      | h z t =>
        refine toMt z t ?_
        let Φ : ∀ n k, AdditiveChainMap₂ (𝔇.D n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k))) (𝔇.D n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k))) :=
          fun n k => ⟨fun j => AddMonoidHom.id _, fun j v => rfl⟩
        refine smul_limit_eq_zero_of_rep 𝔇 V j Φ C' (kill Φ (fun n k j v => rfl)
          (fun n k j v => exists_eq_incA_apply 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι 𝔇 φ ε 𝔇' φ' ε' hP hP'
            hPK' n k j v)) z z (fun W => ⟨idx V W, le_idx V W, ?_⟩)
        rw [ultraproductAddHom_id U _ (fun n v => AdditiveChainMap₂.cohomologyMap_id₂ _ j (fun w => rfl) v)]
        exact (z.2 _ _ (le_idx V W)).symm
    · rw [prodL p 𝔇 gI V Mi ac hacF j L ω hMi hIw hcl a1 _ hρ _ (Finset.nodup_toList _) hPl x]
      induction x using LocalizedModule.induction_on with
      | h z t =>
        rw [awayLocalizedAddHom_mk]
        refine toMt _ t ?_
        rw [Finset.toList_toFinset]
        let Φ : ∀ n k, AdditiveChainMap₂ (𝔇.D n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k))) (𝔇.D n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k))) :=
          fun n k => hkC 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hacF k) (iwahoriOutsideKernel L ω a1 Finset.univ) 1 n
        refine smul_limit_eq_zero_of_rep 𝔇 V j Φ C' (kill Φ
          (fun n k j v => levelHecke_naturality 𝔇 gI V Mi ac (filtration_succ_le₂ V k) _ _ _ _ (okK_kapD hMi hIw hcl _ a1 _) (okK_kapD hMi hIw hcl _ a1 _)
            n j v)
          (fun n k j v => exists_hkF_kapD_univ_eq_incA 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι 𝔇 φ ε 𝔇' φ' ε' hP hP'
            L ω gI hMi hIw hcl hKi hKh hform a1 n k j v)) _ z (fun W => ⟨idx V W, le_idx V W, ?_⟩)
        unfold hkL
        rw [dif_pos (fun i => okK_kapD hMi hIw hcl _ a1 _)]
        rfl

end InducedFunctionInclusion
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight

theorem iwahori_hyperspecial_holds : ChangeOfWeight.T.IwahoriHyperspecialComparison :=
  IwahoriHeckeAction.iwahori_hyperspecial_of_relations InducedFunctionInclusion.iwahori_to_hyperspecial_holds EichlerShimuraIwahori.ihTau (EichlerShimuraIwahori.SphericalGenerationOverTorus EichlerShimuraIwahori.ihRelF)


end ChangeOfWeight
end
end
