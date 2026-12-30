import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveMaps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.TorsionAndRegularity
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.KernelTower
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.SubringLinearCones
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace LimitCoefficientsInjective
open CoefficientMapSemilinear

theorem mkSum {S : Type} [CommRing S] (C : NonnegCochainComplex S) (j k : ℕ) (a : LinearMap.ker (C.d j)) (b : Fin k → LinearMap.ker (C.d j))
    (c : Fin k → S) (h : a.1 = ∑ l, c l • (b l).1) :
    (Submodule.Quotient.mk a : C.H j) = ∑ l, c l • (Submodule.Quotient.mk (b l) : C.H j) := by
  have : a = ∑ l, c l • b l := Subtype.ext (by rw [h, Submodule.coe_sum]; simp only [Submodule.coe_smul])
  rw [this]
  have := map_sum (Submodule.mkQ ((C.B j).submoduleOf (LinearMap.ker (C.d j)))) (fun l => c l • b l) Finset.univ
  simpa only [Submodule.mkQ_apply, map_smul, Submodule.Quotient.mk_smul] using this

theorem cyc {S S' : Type} [CommRing S] [CommRing S'] {C : NonnegCochainComplex S'} {C' : NonnegCochainComplex S} (f : ∀ j, C.X j →+ C'.X j)
    (hf : ∀ j v, f (j + 1) (C.d j v) = C'.d j (f j v)) (j : ℕ) (v : C.X j) (hv : C.d j v = 0) : C'.d j (f j v) = 0 := by
  rw [← hf, hv, map_zero]

variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ} {R₀ : ∀ n, Subring (R n)} {T T₀ : ComplexTower₂ R}
  {Y : ∀ n, R n}

theorem inj (P : ComplexTower₂.Pow U R₀ T T₀ Y) (j : ℕ) (x : T.L U j) (h : ∀ l, lA U (P.e l) j x = 0) : x = 0 := by
  refine Subtype.ext (funext fun i => ?_)
  show x.1 i = 0
  obtain ⟨k, i', hi, hl, hev⟩ := P.sum i
  have hz : ∀ l : Fin k, uA U (P.e l) (P.ι.h.σ i) j (upH U (fun n => T.tr n (hl l l.2)) j (x.1 i')) = 0 := fun l => by
    rw [x.2 _ _ (hl l l.2)]
    exact congrArg (fun y : T₀.L U j => y.1 (P.ι.h.σ i)) (h l)
  rw [← x.2 _ _ hi]
  generalize x.1 i' = a at hz ⊢
  induction a using Submodule.Quotient.induction_on with
  | H v =>
    have hall : ∀ᶠ n in (U : Filter ℕ), ∀ l : Fin k,
        cA (P.e l) n (P.ι.h.σ i) j (hm (T.tr n (hl l l.2)) j (v n)) = 0 :=
      Filter.eventually_all.2 fun l => (ultraproduct_mk_eq_zero_iff₃ (U := U) (H := R)
        (fun n => cA (P.e l) n (P.ι.h.σ i) j (hm (T.tr n (hl l l.2)) j (v n)))).1 (hz l)
    refine (ultraproduct_mk_eq_zero_iff₃ (U := U) (H := R) (fun n => hm (T.tr n hi) j (v n))).2 ?_
    filter_upwards [hev, hall] with n hn ha
    generalize v n = b at ha ⊢
    induction b using Submodule.Quotient.induction_on with
    | H w =>
      have mem : ∀ l : Fin k, (P.ι.h.f n i).f j (((P.e l).h.f n (P.ι.h.σ i)).f j ((T.tr n (hl l l.2)).f j w.1)) ∈
          LinearMap.ker ((T.X n i).d j) := fun l =>
        cyc (fun j => ((P.ι.h.f n i).f j).toAddMonoidHom) (fun j v => (P.ι.h.f n i).comm j v) j _
          (cyc (fun j => (((P.e l).h.f n (P.ι.h.σ i)).f j).toAddMonoidHom) (fun j v => ((P.e l).h.f n _).comm j v) j _
            (cyc (fun j => ((T.tr n (hl l l.2)).f j).toAddMonoidHom) (fun j v => (T.tr n (hl l l.2)).comm j v) j _ w.2))
      have m0 : (T.tr n hi).f j w.1 ∈ LinearMap.ker ((T.X n i).d j) :=
        cyc (fun j => ((T.tr n hi).f j).toAddMonoidHom) (fun j v => (T.tr n hi).comm j v) j _ w.2
      show (Submodule.Quotient.mk (⟨(T.tr n hi).f j w.1, m0⟩ : LinearMap.ker ((T.X n i).d j)) : (T.X n i).H j) = 0
      rw [mkSum _ j k _ (fun l => ⟨_, mem l⟩) (fun l => Y n ^ (l : ℕ)) (hn j w.1).2]
      refine Finset.sum_eq_zero fun l _ => ?_
      have e1 : (Submodule.Quotient.mk (⟨_, mem l⟩ : LinearMap.ker ((T.X n i).d j)) : (T.X n i).H j) =
          cA P.ι n i j (cA (P.e l) n (P.ι.h.σ i) j (hm (T.tr n (hl l l.2)) j (Submodule.Quotient.mk w))) := rfl
      rw [e1, ha l, map_zero]
      exact smul_zero _
end LimitCoefficientsInjective
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace PowerSeriesLimitStructure
open CoefficientMapSemilinear

theorem lim : PowerSeriesTowerLimit.Lim := by
  intro R _ U R₀ T T₀ Y P q
  exact ⟨fun l => lA U (P.e l) q, fun l c x hc => lA_map_smul (P.e l) q c hc x, fun l x => CoefficientShiftSurjective.shift P l q x,
    fun x h => LimitCoefficientsInjective.inj P q x h, fun x => CoefficientShiftSurjective.first P q x, fun y => ⟨_, CoefficientShiftSurjective.onto P q y⟩⟩
end PowerSeriesLimitStructure
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace KernelTowerIsomorphism
open KernelTowerReindexing KernelTowerInverseMap

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ} {T₁ T₂ T₃ : ComplexTower₂ R} {f : T₁.Hom T₂}
  {g : T₂.Hom T₃}

theorem injUp (hs : ComplexTower₂.Ses U f g) (i : ℕ) : ∃ (i₁ : ℕ) (h : i ≤ f.σ i₁), ∀ a (ha : i₁ ≤ a),
    ∀ᶠ n in (U : Filter ℕ), KernelDiesAfterTransition f n i a (h.trans (f.mono ha)) := by
  obtain ⟨i₁, h, ev⟩ := hs.inj i
  refine ⟨i₁, h, fun a ha => ?_⟩
  filter_upwards [ev] with n hn
  intro j v hv
  have h0 : (f.f n i₁).f j ((T₁.tr n (f.mono ha)).f j v) = 0 := by rw [f.comm n ha, hv, map_zero]
  have h1 := hn j _ h0
  rwa [T₁.tr_tr] at h1

theorem midUp (hs : ComplexTower₂.Ses U f g) (a : ℕ) : ∃ (m₀ : ℕ) (h : a ≤ g.σ m₀), ∀ m (hm : m₀ ≤ m),
    ∀ᶠ n in (U : Filter ℕ), KernelInImageAfterTransition f g n a m (h.trans (g.mono hm)) := by
  obtain ⟨m₀, h, ev⟩ := hs.mid a
  refine ⟨m₀, h, fun m hm => ?_⟩
  filter_upwards [ev] with n hn
  intro j v hv
  obtain ⟨w, hw⟩ := hn j ((T₂.tr n (g.mono hm)).f j v) (by rw [g.comm n hm, hv, map_zero])
  exact ⟨w, hw.trans (T₂.tr_tr n h (g.mono hm) j v)⟩

theorem kernelInclusion_comp_lift (hs : ComplexTower₂.Ses U f g) (j i : ℕ) (z : T₁.UltraproductCohomology₂ U j (f.σ (g.σ i))) :
    upH U (fun n => kerIn (g.f n i)) j (upH U (fun n => phN f g n i) j z) = upH U (fun n => f.f n (g.σ i)) j z := by
  induction z using Submodule.Quotient.induction_on with
  | H v =>
    show (Submodule.Quotient.mk (fun n => hm (kerIn (g.f n i)) j (hm (phN f g n i) j (v n))) :
      T₂.UltraproductCohomology₂ U j (g.σ i)) = Submodule.Quotient.mk (fun n => hm (f.f n (g.σ i)) j (v n))
    refine (ChangeOfWeight.Pk.up_mk_eq _ _).mpr ?_
    filter_upwards [hs.zero i] with n z1
    have z1' : CompEqZeroAt f g n i := z1
    refine (cohomologyMap_comp₅ (phN f g n i) (kerIn (g.f n i)) j (v n)).trans (cohomologyMap_congr₃ _ _ j (fun w => ?_) _)
    simp only [NonnegCochainMap.comp, LinearMap.comp_apply, phN, dif_pos z1']
    rfl
end

end KernelTowerIsomorphism
theorem KernelTowerIsomorphism.kerIso : KernelTowerReindexing.T.KerIso := by
  intro R _ U T₁ T₂ T₃ f g hs j
  have hτm : Monotone (fun i => f.σ (g.σ i)) := fun _ _ h => f.mono (g.mono h)
  have hτt : Tendsto (fun i => f.σ (g.σ i)) atTop atTop := hs.cf.comp hs.cg
  have hN : ∀ i₀, ∃ M, ∀ i, f.σ (g.σ i) ≤ i₀ → i ≤ M := by
    intro i₀
    obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_atTop.mp hτt (i₀ + 1))
    refine ⟨M, fun i hi => ?_⟩
    by_contra hc
    have := hM i (by omega)
    omega
  choose N hN using hN
  choose i₁ hi₁ hI using KernelTowerIsomorphism.injUp hs
  choose m₀ hm₀ hM using KernelTowerIsomorphism.midUp hs
  let a := fun i₀ => max (i₁ i₀) (g.σ (N i₀))
  let s := fun i₀ => max (m₀ (a i₀)) (N i₀)
  have ha : ∀ i₀, a i₀ ≤ g.σ (s i₀) := fun i₀ => (hm₀ (a i₀)).trans (g.mono (le_max_left _ _))
  have hb : ∀ i₀, i₀ ≤ f.σ (a i₀) := fun i₀ => (hi₁ i₀).trans (f.mono (le_max_left _ _))
  have hτs : ∀ i₀, i₀ ≤ f.σ (g.σ (s i₀)) := fun i₀ => (hb i₀).trans (f.mono (ha i₀))
  have hsτ : ∀ i, i ≤ s (f.σ (g.σ i)) := fun i => (hN _ i le_rfl).trans (le_max_right _ _)
  have hga : ∀ i, g.σ i ≤ a (f.σ (g.σ i)) := fun i => (g.mono (hN _ i le_rfl)).trans (le_max_right _ _)
  have hGd : ∀ i₀, ∀ᶠ n in (U : Filter ℕ),
      KernelTowerInverseMap.KernelInImageAfterTransition f g n (a i₀) (s i₀) (ha i₀) ∧ KernelTowerInverseMap.KernelDiesAfterTransition f n i₀ (a i₀) (hb i₀) := fun i₀ =>
    (hM (a i₀) (s i₀) (le_max_left _ _)).and (hI i₀ (a i₀) (le_max_left _ _))
  let Φ : ∀ i, T₁.UltraproductCohomology₂ U j (f.σ (g.σ i)) →ₗ[∀ n, R n] (KernelTowerReindexing.kernelTower g).UltraproductCohomology₂ U j i :=
    fun i => upH U (fun n => KernelTowerInverseMap.phN f g n i) j
  let Ψ : ∀ i₀, (KernelTowerReindexing.kernelTower g).UltraproductCohomology₂ U j (s i₀) →ₗ[∀ n, R n] T₁.UltraproductCohomology₂ U j i₀ :=
    fun i₀ => upH U (fun n => KernelTowerInverseMap.psN f g n i₀ (a i₀) (s i₀) (ha i₀) (hb i₀)) j
  have nat : ∀ i i' (h : i ≤ i') x, upH U (fun n => (KernelTowerReindexing.kernelTower g).tr n h) j (Φ i' x) =
      Φ i (upH U (fun n => T₁.tr n (hτm h)) j x) := by
    intro i i' h x
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      show (Submodule.Quotient.mk (fun n => hm ((KernelTowerReindexing.kernelTower g).tr n h) j (hm (KernelTowerInverseMap.phN f g n i') j (v n))) :
        (KernelTowerReindexing.kernelTower g).UltraproductCohomology₂ U j i) =
        Submodule.Quotient.mk (fun n => hm (KernelTowerInverseMap.phN f g n i) j (hm (T₁.tr n (hτm h)) j (v n)))
      refine (ChangeOfWeight.Pk.up_mk_eq _ _).mpr ?_
      filter_upwards [hs.zero i, hs.zero i'] with n z1 z2
      have z1' : KernelTowerInverseMap.CompEqZeroAt f g n i := z1
      have z2' : KernelTowerInverseMap.CompEqZeroAt f g n i' := z2
      refine (cohomologyMap_comp₅ _ _ j (v n)).trans ((cohomologyMap_congr₃ _ _ j (fun w => ?_) _).trans (cohomologyMap_comp₅ _ _ j (v n)).symm)
      simp only [NonnegCochainMap.comp, LinearMap.comp_apply, KernelTowerInverseMap.phN, dif_pos z1', dif_pos z2']
      exact Subtype.ext ((f.comm n (g.mono h) j w).symm)
  have h1 : ∀ i₀ x, Ψ i₀ (Φ (s i₀) x) = upH U (fun n => T₁.tr n (hτs i₀)) j x := by
    intro i₀ x
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      show (Submodule.Quotient.mk (fun n => hm (KernelTowerInverseMap.psN f g n i₀ (a i₀) (s i₀) (ha i₀) (hb i₀)) j
        (hm (KernelTowerInverseMap.phN f g n (s i₀)) j (v n))) : T₁.UltraproductCohomology₂ U j i₀) =
        Submodule.Quotient.mk (fun n => hm (T₁.tr n (hτs i₀)) j (v n))
      refine (ChangeOfWeight.Pk.up_mk_eq _ _).mpr ?_
      filter_upwards [hs.zero (s i₀), hGd i₀] with n z1 z2
      have z1' : KernelTowerInverseMap.CompEqZeroAt f g n (s i₀) := z1
      refine (cohomologyMap_comp₅ _ _ j (v n)).trans (cohomologyMap_congr₃ _ _ j (fun w => ?_) _)
      simp only [NonnegCochainMap.comp, LinearMap.comp_apply, KernelTowerInverseMap.phN, KernelTowerInverseMap.psN, dif_pos z1', dif_pos z2]
      exact (KernelTowerInverseMap.kernelLift_spec z2.1 z2.2 j _ _ (f.comm n (ha i₀) j w)).trans (T₁.tr_tr n _ _ j w)
  have h2 : ∀ i y, Φ i (Ψ (f.σ (g.σ i)) y) = upH U (fun n => (KernelTowerReindexing.kernelTower g).tr n (hsτ i)) j y := by
    intro i y
    induction y using Submodule.Quotient.induction_on with
    | H v =>
      show (Submodule.Quotient.mk (fun n => hm (KernelTowerInverseMap.phN f g n i) j (hm (KernelTowerInverseMap.psN f g n (f.σ (g.σ i))
        (a (f.σ (g.σ i))) (s (f.σ (g.σ i))) (ha _) (hb _)) j (v n))) : (KernelTowerReindexing.kernelTower g).UltraproductCohomology₂ U j i) =
        Submodule.Quotient.mk (fun n => hm ((KernelTowerReindexing.kernelTower g).tr n (hsτ i)) j (v n))
      refine (ChangeOfWeight.Pk.up_mk_eq _ _).mpr ?_
      filter_upwards [hs.zero i, hGd (f.σ (g.σ i))] with n z1 z2
      have z1' : KernelTowerInverseMap.CompEqZeroAt f g n i := z1
      refine (cohomologyMap_comp₅ _ _ j (v n)).trans (cohomologyMap_congr₃ _ _ j (fun w => ?_) _)
      simp only [NonnegCochainMap.comp, LinearMap.comp_apply, KernelTowerInverseMap.phN, KernelTowerInverseMap.psN, dif_pos z1', dif_pos z2]
      apply Subtype.ext
      show (f.f n (g.σ i)).f j ((T₁.tr n (hb _)).f j (z2.1 j w.1 w.2).choose) = (T₂.tr n (g.mono (hsτ i))).f j w.1
      rw [f.comm n (hga i), (z2.1 j w.1 w.2).choose_spec, T₂.tr_tr]
  obtain ⟨E, hE, hEx⟩ := TowerProIsomorphism.proIso T₁ (KernelTowerReindexing.kernelTower g) j (fun i => f.σ (g.σ i)) s hτm Φ nat Ψ hτs hsτ h1 h2
  refine ⟨LinearEquiv.ofBijective E hE, fun x => Subtype.ext (funext fun i => ?_)⟩
  show upH U (fun n => KernelTowerReindexing.kerIn (g.f n i)) j ((E x).1 i) = upH U (fun n => f.f n (g.σ i)) j (x.1 (f.σ (g.σ i)))
  rw [hEx]
  exact KernelTowerIsomorphism.kernelInclusion_comp_lift hs j i _

end Classicality
end
end
section

namespace Classicality

theorem towerLongExactSequence_holds : Classicality.T.TowerLongExactSequence :=
  TowerLongExactAssembly.tower_longExact_of_strict StrictLongExactSequence.lesStrict StrictTowerBoundedness.strictBdd ReindexedTowerLimit.rxBij KernelTowerIsomorphism.kerIso

end Classicality

end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace IteratedConeSwap
section
variable {S : Type} [CommRing S] (C : NonnegCochainComplex S) (θ θ' : S)

def swF : ∀ j, ((C.cone (mulC C θ)).cone (mulC _ θ')).X j →ₗ[S] ((C.cone (mulC C θ')).cone (mulC _ θ)).X j
  | 0 => LinearMap.id
  | k + 1 =>
    { toFun := fun v => ((v.1.1, v.2.1), (v.1.2, -v.2.2))
      map_add' := fun v w => by
        refine Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl ?_)
        exact neg_add _ _
      map_smul' := fun c v => by
        refine Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl ?_)
        exact (smul_neg c _).symm }

theorem coneSwap_comm_d (j : ℕ) (v : ((C.cone (mulC C θ)).cone (mulC _ θ')).X j) :
    swF C θ θ' (j + 1) (((C.cone (mulC C θ)).cone (mulC _ θ')).d j v) =
      ((C.cone (mulC C θ')).cone (mulC _ θ)).d j (swF C θ θ' j v) := by
  cases j with
  | zero =>
    obtain ⟨⟨a, b⟩, c⟩ := v
    exact Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl rfl)
  | succ k =>
    obtain ⟨⟨a, b⟩, c, e⟩ := v
    refine Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl ?_)
    show -(θ' • (show C.X k from b) + -(θ • c + (show C.X k from C.shD k e))) =
      θ • c + -(θ' • (show C.X k from b) + (show C.X k from C.shD k (-e)))
    dsimp only
    rw [map_neg]
    abel

def doubleConeSwapChainMap : NonnegCochainMap ((C.cone (mulC C θ)).cone (mulC _ θ')) ((C.cone (mulC C θ')).cone (mulC _ θ)) where
  f := swF C θ θ'
  comm := coneSwap_comm_d C θ θ'

theorem coneSwap_coneSwap (j : ℕ) (v : ((C.cone (mulC C θ)).cone (mulC _ θ')).X j) : swF C θ' θ j (swF C θ θ' j v) = v := by
  cases j with
  | zero => rfl
  | succ k =>
    obtain ⟨⟨a, b⟩, c, e⟩ := v
    exact Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl (neg_neg _))
end

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ)
def doubleConeSwapTowerHom (T : ComplexTower₂ R) (θ θ' : ∀ n, R n) : ((T.cone θ).cone θ').Hom ((T.cone θ').cone θ) where
  σ := id
  mono := monotone_id
  f n i := doubleConeSwapChainMap (T.X n i) (θ n) (θ' n)
  comm n i i' h j v := by
    cases j with
    | zero => rfl
    | succ k =>
      obtain ⟨⟨a, b⟩, c, e⟩ := v
      exact Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl (map_neg _ _).symm)

theorem swL (T : ComplexTower₂ R) (θ θ' : ∀ n, R n) (j : ℕ) (x : ((T.cone θ).cone θ').L U j) :
    (doubleConeSwapTowerHom T θ' θ).lm U j ((doubleConeSwapTowerHom T θ θ').lm U j x) = x := by
  refine Subtype.ext (funext fun i => ?_)
  show upH U (fun n => (doubleConeSwapTowerHom T θ' θ).f n i) j (upH U (fun n => (doubleConeSwapTowerHom T θ θ').f n ((doubleConeSwapTowerHom T θ' θ).σ i)) j
    (x.1 ((doubleConeSwapTowerHom T θ θ').σ ((doubleConeSwapTowerHom T θ' θ).σ i)))) = x.1 i
  change _ = x.1 ((doubleConeSwapTowerHom T θ θ').σ ((doubleConeSwapTowerHom T θ' θ).σ i))
  induction x.1 ((doubleConeSwapTowerHom T θ θ').σ ((doubleConeSwapTowerHom T θ' θ).σ i)) using Submodule.Quotient.induction_on with
  | H v =>
    refine (CoefficientMapSemilinear.upEq (U := U) (H := R)
      (fun n => hm ((doubleConeSwapTowerHom T θ' θ).f n i) j (hm ((doubleConeSwapTowerHom T θ θ').f n ((doubleConeSwapTowerHom T θ' θ).σ i)) j (v n))) v).2
      (Eventually.of_forall fun n => ?_)
    induction v n using Submodule.Quotient.induction_on with
    | H w => exact congrArg Submodule.Quotient.mk (Subtype.ext (coneSwap_coneSwap (T.X n i) (θ n) (θ' n) j w.1))

theorem swap (T : ComplexTower₂ R) (θ θ' : ∀ n, R n) (j : ℕ) :
    Nonempty (((T.cone θ).cone θ').L U j ≃ₗ[∀ n, R n] ((T.cone θ').cone θ).L U j) :=
  ⟨LinearEquiv.ofLinear ((doubleConeSwapTowerHom T θ θ').lm U j) ((doubleConeSwapTowerHom T θ' θ).lm U j) (LinearMap.ext fun x => swL U T θ' θ j x)
    (LinearMap.ext fun x => swL U T θ θ' j x)⟩
end
end IteratedConeSwap
end Classicality
end
end
section

namespace Classicality
theorem varH_holds : Classicality.T.PowerSeriesConeNonvanishing := VariableChangeKernelCokernel.powerSeriesConeNonvanishing_of_limit PowerSeriesLimitStructure.lim

theorem conesCommute_holds : Classicality.T.ConesCommute := fun _ _ U =>
  ⟨fun T θ θ' j => IteratedConeSwap.swap U T θ θ' j, fun _ _ _ _ θ hθ ⟨P⟩ => ⟨ConePowerSeriesStructure.conePow P θ hθ⟩⟩
end Classicality

end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace LimitMapLinearity
theorem upEq {U : Ultrafilter ℕ} {H : ℕ → Type} [∀ n, CommRing (H n)] {X : ℕ → Type} [∀ n, AddCommGroup (X n)]
    [∀ n, Module (H n) (X n)] (x y : ∀ n, X n) :
    (Submodule.Quotient.mk x : UPr U H X) = Submodule.Quotient.mk y ↔ ∀ᶠ n in (U : Filter ℕ), x n = y n := by
  rw [Submodule.Quotient.eq]
  show (∀ᶠ n in (U : Filter ℕ), x n - y n = 0) ↔ _
  simp only [sub_eq_zero]

theorem ultraproduct_mk_eq_zero_iff_eventually {U : Ultrafilter ℕ} {H : ℕ → Type} [∀ n, CommRing (H n)] {X : ℕ → Type} [∀ n, AddCommGroup (X n)]
    [∀ n, Module (H n) (X n)] (x : ∀ n, X n) :
    (Submodule.Quotient.mk x : UPr U H X) = 0 ↔ ∀ᶠ n in (U : Filter ℕ), x n = 0 :=
  Submodule.Quotient.mk_eq_zero _

variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ} {R₀ : ∀ n, Subring (R n)} {T T' : ComplexTower₂ R}

def cohMap (g : ComplexTower₂.AdditiveTowerHom R₀ T T') (n i j : ℕ) : ComplexCohomology (T.X n (g.h.σ i)) j →+ ComplexCohomology (T'.X n i) j :=
  AdditiveComplexMapCohomology.hA (C := T.X n (g.h.σ i)) (C' := T'.X n i) (fun j => ((g.h.f n i).f j).toAddMonoidHom)
    (fun j v => (g.h.f n i).comm j v) j

theorem cohMap_mk (g : ComplexTower₂.AdditiveTowerHom R₀ T T') (n i j : ℕ) (w : LinearMap.ker ((T.X n (g.h.σ i)).d j)) :
    ∃ h, cohMap g n i j (Submodule.Quotient.mk w : (T.X n (g.h.σ i)).H j) =
      (Submodule.Quotient.mk ⟨((g.h.f n i).f j) w.1, h⟩ : (T'.X n i).H j) := ⟨_, rfl⟩

variable (U) in
def upMapA (g : ComplexTower₂.AdditiveTowerHom R₀ T T') (i j : ℕ) : T.UltraproductCohomology₂ U j (g.h.σ i) →+ T'.UltraproductCohomology₂ U j i := AdditiveTowerMapLimit.upA U fun n => cohMap g n i j

theorem cohMap_tr (g : ComplexTower₂.AdditiveTowerHom R₀ T T') (n : ℕ) {i i' : ℕ} (h : i ≤ i') (j : ℕ) (v : ComplexCohomology (T.X n (g.h.σ i')) j) :
    hm (T'.tr n h) j (cohMap g n i' j v) = cohMap g n i j (hm (T.tr n (g.h.mono h)) j v) := by
  induction v using Submodule.Quotient.induction_on with
  | H w => exact congrArg Submodule.Quotient.mk (Subtype.ext (g.h.comm n h j w.1).symm)

variable (U) in
def limMap (g : ComplexTower₂.AdditiveTowerHom R₀ T T') (j : ℕ) (x : T.L U j) : T'.L U j :=
  ⟨fun i => upMapA U g i j (x.1 (g.h.σ i)), fun i i' h => by
    show upH U (fun n => T'.tr n h) j (upMapA U g i' j (x.1 (g.h.σ i'))) = upMapA U g i j (x.1 (g.h.σ i))
    rw [← x.2 (g.h.σ i) (g.h.σ i') (g.h.mono h)]
    induction x.1 (g.h.σ i') using Submodule.Quotient.induction_on with
    | H v =>
      exact (upEq (U := U) (H := R) (fun n => hm (T'.tr n h) j (cohMap g n i' j (v n)))
        (fun n => cohMap g n i j (hm (T.tr n (g.h.mono h)) j (v n)))).2 (Eventually.of_forall fun n => cohMap_tr g n h j (v n))⟩

theorem limMap_apply (g : ComplexTower₂.AdditiveTowerHom R₀ T T') (j : ℕ) (x : T.L U j) (i : ℕ) : (limMap U g j x).1 i = upMapA U g i j (x.1 (g.h.σ i)) := rfl

theorem cohMap_smul (g : ComplexTower₂.AdditiveTowerHom R₀ T T') (n i j : ℕ) (c : R n) (hc : c ∈ R₀ n) (v : ComplexCohomology (T.X n (g.h.σ i)) j) :
    cohMap g n i j (c • v) = c • cohMap g n i j v := by
  induction v using Submodule.Quotient.induction_on with
  | H w => exact congrArg Submodule.Quotient.mk (Subtype.ext (((g.h.f n i).f j).map_smul ⟨c, hc⟩ w.1))

theorem limMap_smul (g : ComplexTower₂.AdditiveTowerHom R₀ T T') (j : ℕ) (c : ∀ n, R n) (hc : ∀ n, c n ∈ R₀ n) (x : T.L U j) :
    limMap U g j (c • x) = c • limMap U g j x := by
  refine Subtype.ext (funext fun i => ?_)
  show upMapA U g i j (c • x.1 (g.h.σ i)) = c • upMapA U g i j (x.1 (g.h.σ i))
  induction x.1 (g.h.σ i) using Submodule.Quotient.induction_on with
  | H v =>
    exact (upEq (U := U) (H := R) (fun n => cohMap g n i j ((c • v) n)) (c • fun n => cohMap g n i j (v n))).2
      (Eventually.of_forall fun n => cohMap_smul g n i j (c n) (hc n) (v n))
theorem limMap_add (g : ComplexTower₂.AdditiveTowerHom R₀ T T') (j : ℕ) (x y : T.L U j) : limMap U g j (x + y) = limMap U g j x + limMap U g j y :=
  Subtype.ext (funext fun i => map_add (upMapA U g i j) (x.1 (g.h.σ i)) (y.1 (g.h.σ i)))

end LimitMapLinearity
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace LimitCoefficientSurjective
open LimitMapLinearity
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ} {R₀ : ∀ n, Subring (R n)} {T T₀ : ComplexTower₂ R}
  {Y : ∀ n, R n}

theorem shift (P : ComplexTower₂.Pow U R₀ T T₀ Y) (l j : ℕ) (x : T.L U j) : limMap U (P.e (l + 1)) j (Y • x) = limMap U (P.e l) j x := by
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨i', h₁, h₂, hev⟩ := P.sh l i
  show upMapA U (P.e (l + 1)) i j (Y • x.1 ((P.e (l + 1)).h.σ i)) = upMapA U (P.e l) i j (x.1 ((P.e l).h.σ i))
  rw [← x.2 _ _ h₁, ← x.2 _ _ h₂]
  induction x.1 i' using Submodule.Quotient.induction_on with
  | H v =>
    refine (upEq (U := U) (H := R) (fun n => cohMap (P.e (l + 1)) n i j (Y n • hm (T.tr n h₁) j (v n)))
      (fun n => cohMap (P.e l) n i j (hm (T.tr n h₂) j (v n)))).2 ?_
    filter_upwards [hev] with n hn
    induction v n using Submodule.Quotient.induction_on with
    | H w =>
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      show ((P.e (l + 1)).h.f n i).f j (Y n • (T.tr n h₁).f j w.1) = ((P.e l).h.f n i).f j ((T.tr n h₂).f j w.1)
      rw [← ((T.tr n h₁).f j).map_smul]
      exact hn j w.1

theorem heqLem {T' : ComplexTower₂ R} (g : ComplexTower₂.AdditiveTowerHom R₀ T T') (i : ℕ) {k : ℕ} (hk : k = g.h.σ i) (F : ∀ n, NonnegCochainMap (T.X n k) (T'.X n i))
    (hFG : ∀ n j v v', HEq v v' → (F n).f j v = ((g.h.f n i).f j) v') (j : ℕ) (a : T.UltraproductCohomology₂ U j k) (a' : T.UltraproductCohomology₂ U j (g.h.σ i))
    (ha : HEq a a') : upH U F j a = upMapA U g i j a' := by
  subst hk
  rw [eq_of_heq ha]
  induction a' using Submodule.Quotient.induction_on with
  | H v =>
    refine (upEq (U := U) (H := R) (fun n => hm (F n) j (v n)) (fun n => cohMap g n i j (v n))).2
      (Eventually.of_forall fun n => ?_)
    induction v n using Submodule.Quotient.induction_on with
    | H w => exact congrArg Submodule.Quotient.mk (Subtype.ext (hFG n j w.1 w.1 HEq.rfl))

theorem first (P : ComplexTower₂.Pow U R₀ T T₀ Y) (j : ℕ) (x : T.L U j) : limMap U (P.e 0) j x = P.e0.lm U j x := by
  refine Subtype.ext (funext fun i => ?_)
  show upMapA U (P.e 0) i j (x.1 ((P.e 0).h.σ i)) = upH U (fun n => P.e0.f n i) j (x.1 (P.e0.σ i))
  exact (heqLem (P.e 0) i (congrFun P.he0.1 i) (fun n => P.e0.f n i) (fun n j v v' h => P.he0.2 n i j v v' h) j _ _
    (congr_arg_heq x.1 (congrFun P.he0.1 i))).symm

theorem onto (P : ComplexTower₂.Pow U R₀ T T₀ Y) (j : ℕ) (y : T₀.L U j) : P.e0.lm U j (limMap U P.ι j y) = y := by
  rw [← first]
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨i', h₁, h₂, hev⟩ := P.con 0 i
  show upMapA U (P.e 0) i j (upMapA U P.ι ((P.e 0).h.σ i) j (y.1 (P.ι.h.σ ((P.e 0).h.σ i)))) = y.1 i
  rw [← y.2 _ _ h₁, ← y.2 _ _ h₂]
  induction y.1 i' using Submodule.Quotient.induction_on with
  | H v =>
    refine (upEq (U := U) (H := R)
      (fun n => cohMap (P.e 0) n i j (cohMap P.ι n ((P.e 0).h.σ i) j (hm (T₀.tr n h₁) j (v n))))
      (fun n => hm (T₀.tr n h₂) j (v n))).2 ?_
    filter_upwards [hev] with n hn
    induction v n using Submodule.Quotient.induction_on with
    | H w => exact congrArg Submodule.Quotient.mk (Subtype.ext ((hn j w.1).trans (if_pos rfl)))
end LimitCoefficientSurjective
end Classicality
end
end
