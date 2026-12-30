import Gln.Reciprocity.RegularWeight.Families.Classicality.FreeModelExactness
import Gln.Reciprocity.RegularWeight.Families.Classicality.CochainExactness
import Gln.Reciprocity.RegularWeight.Families.Classicality.SupportPoints
import Gln.Reciprocity.RegularWeight.Families.Classicality.QuotientTowers
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CoboundaryAntisymmetrisation
import Gln.Reciprocity.RegularWeight.Families.Classicality.UnipotentSubgroups
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CellRestrictionKernel
open CellFiltrationInjSurj CellRestrictionHeckeOperator CellRestrictionMaps
section
variable {A R Γ 𝒢 σ 𝔓 : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [Group 𝔓] {P : HeckeMonoidDatum Γ 𝒢 σ} {j : 𝔓 →* 𝒢}
  {r : ℕ} {ℓ : 𝒢 → Fin r} {w : Fin r → 𝒢} {Q : Fin r → HeckeMonoidDatum Γ 𝔓 σ} {φ : ∀ c, (Q c).Δ →* P.Δ} (hc : Cells P j ℓ w Q φ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (M : ProfiniteCoefficientModule A P.Δ) (i : ℕ) (c : Fin r)
def fa (δ : P.Δ) : FX P F (M.q i) →ₗ[R] FX P F (M.q i) := fm F ((M.q i).act δ)
theorem quotientAction_mul₂ (δ δ' : P.Δ) (v : FX P F (M.q i)) : fa F M i δ (fa F M i δ' v) = fa F M i (δ * δ') v := by
  unfold fa; rw [functorMap_comp₂, ← Module.End.mul_eq_comp, ← map_mul]
theorem quotientAction_one (v : FX P F (M.q i)) : fa F M i 1 v = v := by
  unfold fa fm
  rw [map_one, show (1 : Module.End A (M.q i).X) = LinearMap.id from rfl, ModuleCat.ofHom_id, CategoryTheory.Functor.map_id]
  rfl
theorem quotientAction_inv_apply (k : 𝒢) (hk : k ∈ P.K) (v : FX P F (M.q i)) :
    fa F M i ⟨k⁻¹, P.le _ (inv_mem hk)⟩ (fa F M i ⟨k, P.le _ hk⟩ v) = v := by
  rw [quotientAction_mul₂, show (⟨k⁻¹, P.le _ (inv_mem hk)⟩ * ⟨k, P.le _ hk⟩ : P.Δ) = 1 from Subtype.ext (inv_mul_cancel k), quotientAction_one]
theorem ker_iff (f : InducedSupportFiltration.S P F (M.q i) hc.down c.val) :
    cellRestrictionOnFiltration hc F M i c f = 0 ↔ f.1 ∈ InducedSupportFiltration.S P F (M.q i) hc.down (c.val + 1) := by
  constructor
  · intro h g hg
    by_cases hlt : (ℓ g).val < c.val
    · exact f.2 g hlt
    · have hl : ℓ g = c := Fin.ext (by omega)
      obtain ⟨x, k, hk, e⟩ := (hc.cell g c).1 hl
      have h1 := (f.1 : IndS P F (M.q i)).2 k hk (j x * w c)
      have h0 : (f.1 : IndS P F (M.q i)).1 (j x * w c) = 0 := congrArg (fun z : Ind (Q c) F _ => (z : IndS _ _ _).1 x) h
      rw [h0, ← e] at h1
      show (f.1 : IndS P F (M.q i)).1 g = 0
      rw [← quotientAction_inv_apply F M i k hk ((f.1 : IndS P F (M.q i)).1 g)]
      exact (congrArg _ h1).trans (map_zero _)
  · intro h
    refine Subtype.ext (funext fun x => ?_)
    show (f.1 : IndS P F (M.q i)).1 (j x * w c) = 0
    exact h _ (by rw [cellIndex_parabolic_mul_rep hc]; omega)
end
end CellRestrictionKernel
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CellRestrictionExtension
open CellFiltrationInjSurj CellRestrictionHeckeOperator CellRestrictionMaps CellRestrictionKernel
section
variable {A R Γ 𝒢 σ 𝔓 : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [Group 𝔓] {P : HeckeMonoidDatum Γ 𝒢 σ} {j : 𝔓 →* 𝒢}
  {r : ℕ} {ℓ : 𝒢 → Fin r} {w : Fin r → 𝒢} {Q : Fin r → HeckeMonoidDatum Γ 𝔓 σ} {φ : ∀ c, (Q c).Δ →* P.Δ} (hc : Cells P j ℓ w Q φ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (M : ProfiniteCoefficientModule A P.Δ) (i : ℕ) (c : Fin r) (h : IndS (Q c) F ((resP (φ c) M).q i))
def V (x : 𝔓) (k : 𝒢) (hk : k ∈ P.K) : FX P F (M.q i) := fa F M i ⟨k⁻¹, P.le _ (inv_mem hk)⟩ (h.1 x)
include hc in
theorem wd (x x' : 𝔓) (k k' : 𝒢) (hk : k ∈ P.K) (hk' : k' ∈ P.K) (e : j x * w c * k = j x' * w c * k') :
    V F M i c h x k hk = V F M i c h x' k' hk' := by
  have e2 : (w c)⁻¹ * j (x'⁻¹ * x) * w c = k' * k⁻¹ := calc
    (w c)⁻¹ * j (x'⁻¹ * x) * w c = (w c)⁻¹ * (j x')⁻¹ * (j x * w c * k) * k⁻¹ := by rw [map_mul, map_inv]; group
    _ = (w c)⁻¹ * (j x')⁻¹ * (j x' * w c * k') * k⁻¹ := by rw [e]
    _ = k' * k⁻¹ := by group
  have hu : x'⁻¹ * x ∈ (Q c).K := (hc.lev c _).2 (by rw [e2]; exact mul_mem hk' (inv_mem hk))
  have h1 := h.2 _ hu x'
  rw [mul_inv_cancel_left] at h1
  have hφ : φ c ⟨x'⁻¹ * x, (Q c).le _ hu⟩ = ⟨k' * k⁻¹, P.le _ (mul_mem hk' (inv_mem hk))⟩ :=
    Subtype.ext ((phi_val hc c _).trans e2)
  have h2 : fa F M i ⟨k' * k⁻¹, P.le _ (mul_mem hk' (inv_mem hk))⟩ (h.1 x) = h.1 x' := by rw [← hφ]; exact h1
  unfold V
  rw [← h2]
  have hm : ((⟨k'⁻¹, P.le _ (inv_mem hk')⟩ : P.Δ) * ⟨k' * k⁻¹, P.le _ (mul_mem hk' (inv_mem hk))⟩) =
      ⟨k⁻¹, P.le _ (inv_mem hk)⟩ := Subtype.ext (by show k'⁻¹ * (k' * k⁻¹) = k⁻¹; group)
  exact (congrArg (fun δ => fa F M i δ (h.1 x)) hm).symm.trans (quotientAction_mul₂ F M i _ _ _).symm
def cellExtensionByZero (g : 𝒢) : FX P F (M.q i) :=
  if hg : ℓ g = c then V F M i c h ((hc.cell g c).1 hg).choose ((hc.cell g c).1 hg).choose_spec.choose
    ((hc.cell g c).1 hg).choose_spec.choose_spec.1 else 0
theorem cellExtensionByZero_apply (x : 𝔓) (k : 𝒢) (hk : k ∈ P.K) : cellExtensionByZero hc F M i c h (j x * w c * k) = V F M i c h x k hk := by
  have hl : ℓ (j x * w c * k) = c := by rw [l_rk hc _ _ hk, cellIndex_parabolic_mul_rep hc]
  unfold cellExtensionByZero
  rw [dif_pos hl]
  exact (wd hc F M i c h _ _ _ _ _ _ ((hc.cell _ c).1 hl).choose_spec.choose_spec.2).symm
def ext : IndS P F (M.q i) := ⟨cellExtensionByZero hc F M i c h, fun k0 hk0 g => by
  by_cases hl : ℓ g = c
  · obtain ⟨x, k, hk, e⟩ := (hc.cell g c).1 hl
    subst e
    rw [show j x * w c * k * k0 = j x * w c * (k * k0) by group, cellExtensionByZero_apply hc F M i c h _ _ (mul_mem hk hk0),
      cellExtensionByZero_apply hc F M i c h _ _ hk]
    unfold V
    have hm : ((⟨k0, P.le _ hk0⟩ : P.Δ) * ⟨(k * k0)⁻¹, P.le _ (inv_mem (mul_mem hk hk0))⟩) = ⟨k⁻¹, P.le _ (inv_mem hk)⟩ :=
      Subtype.ext (by show k0 * (k * k0)⁻¹ = k⁻¹; group)
    exact (quotientAction_mul₂ F M i _ _ _).trans (congrArg (fun δ => fa F M i δ (h.1 x)) hm)
  · have hl' : ℓ (g * k0) ≠ c := by rw [l_rk hc _ _ hk0]; exact hl
    show fa F M i _ (cellExtensionByZero hc F M i c h (g * k0)) = cellExtensionByZero hc F M i c h g
    unfold cellExtensionByZero
    rw [dif_neg hl, dif_neg hl', map_zero]⟩
theorem ext_mem : (ext hc F M i c h : Ind P F (M.q i)) ∈ InducedSupportFiltration.S P F (M.q i) hc.down c.val := fun g hg => by
  show cellExtensionByZero hc F M i c h g = 0
  unfold cellExtensionByZero
  rw [dif_neg fun e => by rw [e] at hg; exact lt_irrefl _ hg]
theorem res_ext : cellRestrictionOnFiltration hc F M i c ⟨ext hc F M i c h, ext_mem hc F M i c h⟩ = h := by
  refine Subtype.ext (funext fun x => ?_)
  show cellExtensionByZero hc F M i c h (j x * w c) = h.1 x
  rw [← mul_one (j x * w c), cellExtensionByZero_apply hc F M i c h x 1 (one_mem _)]
  unfold V
  have : (⟨(1 : 𝒢)⁻¹, P.le _ (inv_mem (one_mem P.K))⟩ : P.Δ) = 1 := Subtype.ext inv_one
  rw [this]
  exact quotientAction_one F M i _
end
end CellRestrictionExtension
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CochainStrictShortExact
section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) {r : ℕ} {ℓ : 𝒢 → Fin r} (hd : ∀ g, ∀ x ∈ P.Δ, ℓ (g * x) ≤ ℓ g)
  (hl : ∀ γ g, ℓ (P.ι γ * g) = ℓ g)
def fmap {M₁ M₂ : FiniteCoefficientModule A P.Δ} (u : FiniteCoefficientModule.Hom M₁ M₂) (c : ℕ) : InducedSupportFiltration.rep P F M₁ hd hl c ⟶ InducedSupportFiltration.rep P F M₂ hd hl c :=
  Rep.ofHom ⟨{ toFun := fun f => ⟨(indMap P F u).hom.toLinearMap f.1, fun g hg => by
                  exact (congrArg (fm F u.1) (f.2 g hg)).trans (map_zero _)⟩
               map_add' := fun f f' => Subtype.ext (map_add _ f.1 f'.1)
               map_smul' := fun p f => Subtype.ext ((indMap P F u).hom.toLinearMap.map_smul p f.1) },
    fun γ => LinearMap.ext fun f => Subtype.ext (Rep.hom_comm_apply (indMap P F u) γ f.1)⟩
end
section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {Γ Y : Type} [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
def cyS {𝒩 𝒩' : RepTower R Γ} (u : ∀ n i, 𝒩.N n i ⟶ 𝒩'.N n i)
    (hu : ∀ n i i' (h : i ≤ i') v, (u n i).hom ((𝒩.tr n h).hom v) = (𝒩'.tr n h).hom ((u n i').hom v)) :
    StrictTowerHom (𝒩.cy 𝒜 ℬ) (𝒩'.cy 𝒜 ℬ) where
  f n i := coefficientChangeMap 𝒜 ℬ (u n i)
  comm n i i' h k v := Subtype.ext (funext fun y => by
    show (if 𝒜.fr.mem (Set.range y) then (u n i).hom (if 𝒜.fr.mem (Set.range y) then (𝒩.tr n h).hom (v.1 y) else 0) else 0) =
      if 𝒜.fr.mem (Set.range y) then (𝒩'.tr n h).hom (if 𝒜.fr.mem (Set.range y) then (u n i').hom (v.1 y) else 0) else 0
    by_cases hy : 𝒜.fr.mem (Set.range y)
    · rw [if_pos hy, if_pos hy, if_pos hy, if_pos hy, hu]
    · rw [if_neg hy, if_neg hy])
theorem strictShortExact_cyS (U : Ultrafilter ℕ) {𝒩₁ 𝒩₂ 𝒩₃ : RepTower R Γ} (f : ∀ n i, 𝒩₁.N n i ⟶ 𝒩₂.N n i) (g : ∀ n i, 𝒩₂.N n i ⟶ 𝒩₃.N n i)
    (hf) (hg) (inj : ∀ n i, Function.Injective (f n i).hom) (surj : ∀ n i, Function.Surjective (g n i).hom)
    (ex : ∀ n i v, (g n i).hom v = 0 ↔ ∃ u, (f n i).hom u = v) : StrictShortExact U (cyS 𝒜 ℬ f hf) (cyS 𝒜 ℬ g hg) := fun i =>
  Eventually.of_forall fun n k => ⟨CochainTermwiseExactness.coefficientChangeMap_injective₂ 𝒜 ℬ (f n i) (inj n i) k, CochainTermwiseExactness.coefficientChangeMap_surjective 𝒜 ℬ (g n i) (surj n i) k,
    CochainTermwiseExactness.range_eq_ker_coefficientChangeMap 𝒜 ℬ (f n i) (g n i) (inj n i) (ex n i) k⟩
end
end CochainStrictShortExact
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace SubrepresentationFiltration
open CellFiltrationInjSurj CochainStrictShortExact
section
variable {A Γ 𝒢 σ 𝔓 : Type} [CommRing A] [Group Γ] [Group 𝒢] [Group 𝔓] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] {P : HeckeMonoidDatum Γ 𝒢 σ} {j : 𝔓 →* 𝒢} {r : ℕ} {ℓ : 𝒢 → Fin r} {w : Fin r → 𝒢} {Q : Fin r → HeckeMonoidDatum Γ 𝔓 σ}
  {φ : ∀ c, (Q c).Δ →* P.Δ} (hc : Cells P j ℓ w Q φ) (𝒳 : PrimeToPFunctor A Γ U R) (M : ProfiniteCoefficientModule A P.Δ)
def tw (c : ℕ) : RepTower (fun n => MvPolynomial σ (R n)) Γ where
  N n i := InducedSupportFiltration.rep P (𝒳.F n) (M.q i) hc.down (cellIndex_iota_mul hc) c
  tr n _ _ h := fmap P (𝒳.F n) hc.down (cellIndex_iota_mul hc) (quotientTransition M h) c
  tr_id n i v := Subtype.ext ((𝒳.tw P M).tr_id n i v.1)
  tr_tr n _ _ _ h h' v := Subtype.ext ((𝒳.tw P M).tr_tr n h h' v.1)
theorem rep_sub {B S' : Type} [CommRing B] [CommRing S'] (F : ModuleCat.{0} B ⥤ Rep.{0} S' Γ) (M₀ : FiniteCoefficientModule B P.Δ)
    (f f' : InducedSupportFiltration.S P F M₀ hc.down r) : f = f' :=
  Subtype.ext (Subtype.ext (funext fun g => (f.2 g (ℓ g).2).trans (f'.2 g (ℓ g).2).symm))
end
set_option maxHeartbeats 400000 in
theorem filt : CellFiltration.Filt := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ 𝔓 _ j r ℓ w Q φ M hc
  refine ⟨fun c => (tw hc 𝒳 M c).cy 𝒜 ℬ, fun n i k => ⟨fun a b => Subtype.ext (funext fun y =>
    rep_sub hc (𝒳.F n) (M.q i) (a.1 y) (b.1 y))⟩, ?_, fun c => ?_⟩
  · refine ⟨cyS 𝒜 ℬ (𝒩 := tw hc 𝒳 M r) (𝒩' := 𝒳.tw P M)
      (fun n i => InducedSupportFiltration.toInd P (𝒳.F n) (M.q i) hc.down (cellIndex_iota_mul hc) r) (fun n i i' h v => rfl),
      cyS 𝒜 ℬ (𝒩 := 𝒳.tw P M) (𝒩' := tw hc 𝒳 M 0)
      (fun n i => InducedSupportFiltration.ofInd P (𝒳.F n) (M.q i) hc.down (cellIndex_iota_mul hc)) (fun n i i' h v => rfl), ?_⟩
    refine strictShortExact_cyS 𝒜 ℬ U _ _ _ _ (fun n i a b e => Subtype.ext e) (fun n i v => ⟨v.1, rfl⟩) (fun n i v => ⟨fun h => ?_, ?_⟩)
    · refine ⟨0, ?_⟩
      have : v = 0 := congrArg Subtype.val h
      rw [this, map_zero]
    · rintro ⟨u, rfl⟩
      rw [rep_sub hc (𝒳.F n) (M.q i) u 0]
      exact Subtype.ext rfl
  · refine ⟨cyS 𝒜 ℬ (𝒩 := tw hc 𝒳 M (c.val + 1)) (𝒩' := tw hc 𝒳 M c.val)
      (fun n i => InducedSupportFiltration.incl P (𝒳.F n) (M.q i) hc.down (cellIndex_iota_mul hc) (Nat.le_succ c.val)) (fun n i i' h v => rfl),
      cyS 𝒜 ℬ (𝒩 := tw hc 𝒳 M c.val) (𝒩' := 𝒳.tw (Q c) (resP (φ c) M))
      (fun n i => CellRestrictionMaps.cellRestrictionRepHom hc (𝒳.F n) M i c) (fun n i i' h v => rfl), ?_⟩
    refine strictShortExact_cyS 𝒜 ℬ U _ _ _ _ (fun n i a b e => by
        have := congrArg (fun z : InducedSupportFiltration.S P (𝒳.F n) (M.q i) hc.down c.val => (z : Ind P (𝒳.F n) (M.q i))) e
        exact Subtype.ext this)
      (fun n i h => ⟨⟨CellRestrictionExtension.ext hc (𝒳.F n) M i c h, CellRestrictionExtension.ext_mem hc (𝒳.F n) M i c h⟩, CellRestrictionExtension.res_ext hc (𝒳.F n) M i c h⟩)
      (fun n i v => ⟨fun h => ⟨⟨v.1, (CellRestrictionKernel.ker_iff hc (𝒳.F n) M i c v).1 h⟩, rfl⟩, ?_⟩)
    rintro ⟨u, rfl⟩
    exact (CellRestrictionKernel.ker_iff hc (𝒳.F n) M i c _).2 u.2
end SubrepresentationFiltration
end Classicality
end
end
section

namespace Classicality
theorem cellDevissage_holds (hC : T.Calc) : T.CellDecomposition := CellFiltrationAssembly.cellDevissage_of_filtration hC SubrepresentationFiltration.filt
end Classicality

end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CoboundaryPrismNaturality
open KernelRepresentationMaps InflationTowerInjection ResolutionRestrictionMap ArithmeticGroupCohomology.AntisymmetrizedCoboundary
section
variable {V M : Type} [AddCommGroup M]
theorem alternatingSum_eq_coboundary : ∀ (m : ℕ) (g : (Fin m → V) → M), IntegralDuality.alternatingFaceSum m g = cobd m g
  | 0, g => funext fun x => by
    show ∑ i : Fin 1, _ = g Fin.elim0
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    congr 1
    funext i; exact i.elim0
  | m + 1, g => funext fun x => by
    obtain ⟨a, y, rfl⟩ := exists_cons x
    rw [IntegralDuality.alternatingFaceSum_cons, cobd_cons₂, alternatingSum_eq_coboundary m]
theorem prismOp_natural {V' M' : Type} [AddCommGroup M'] (t : V → V) (t' : V' → V') (f : V → V') (hf : ∀ v, f (t v) = t' (f v))
    (L : M →+ M') : ∀ (m : ℕ) (Φ : (Fin (m + 1) → V') → M) (x : Fin m → V),
    L (prismOp t' m Φ (f ∘ x)) = prismOp t m (fun y => L (Φ (f ∘ y))) x
  | 0, Φ, x => by simp [prismOp]
  | m + 1, Φ, x => by
    obtain ⟨a, y, rfl⟩ := exists_cons x
    have key : f ∘ Fin.cons a (Fin.cons (t a) (t ∘ y)) = Fin.cons (f a) (Fin.cons (t' (f a)) (t' ∘ (f ∘ y))) := by
      funext i
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [hf]
    rw [Fin.comp_cons, prismOp_cons, prismOp_cons, map_sub, prismOp_natural t t' f hf L m (fun z => Φ (Fin.cons (f a) z)) y]
    congr 1
    · exact congrArg (fun w => L (Φ w)) key.symm
    · congr 1
      funext z
      rw [Fin.comp_cons]
theorem prismOp_zero (t : V → V) : ∀ (m : ℕ) (y : Fin m → V), prismOp t m (fun _ => (0 : M)) y = 0
  | 0, y => rfl
  | m + 1, y => by
    obtain ⟨a, z, rfl⟩ := exists_cons y
    rw [prismOp_cons, prismOp_zero t m z, sub_zero]
variable {W : Type} (t : V → V) (κ : V → W) (hκ : ∀ v, κ (t v) = κ v) (P : Set W → Prop)
include hκ in
theorem prismOp_congr : ∀ (m : ℕ) (B : Set W) (Φ Ψ : (Fin (m + 1) → V) → M) (y : Fin m → V),
    (∀ z, P (κ '' Set.range z ∪ B) → Φ z = Ψ z) → P (κ '' Set.range y ∪ B) → prismOp t m Φ y = prismOp t m Ψ y
  | 0, B, Φ, Ψ, y, h, hy => rfl
  | m + 1, B, Φ, Ψ, y, h, hy => by
    obtain ⟨a, z, rfl⟩ := exists_cons y
    have hr : ∀ (k : ℕ) (c : V) (w : Fin k → V), κ '' Set.range (Fin.cons c w : Fin (k + 1) → V) =
        insert (κ c) (κ '' Set.range w) := fun k c w => by rw [Fin.range_cons, Set.image_insert_eq]
    have ht : κ '' Set.range (t ∘ z) = κ '' Set.range z := by
      rw [Set.range_comp, Set.image_image]; simp only [hκ]
    rw [prismOp_cons, prismOp_cons]
    congr 1
    · refine h _ ?_
      rw [hr, hr, ht, hκ, Set.insert_idem]
      rwa [hr] at hy
    · refine prismOp_congr m (insert (κ a) B) _ _ z (fun w hw => h _ ?_) ?_
      · rw [hr, Set.insert_union]; rwa [Set.union_insert] at hw
      · rw [hr, Set.insert_union] at hy; rwa [Set.union_insert]
end
variable {S Γ Γ' Y Y' : Type} [CommRing S] [Group Γ] [Group Γ'] [MulAction Γ Y'] [MulAction Γ' Y] {π : Γ →* Γ'}
  {s : Γ' →* Γ} {𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y'} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y} (hI : Infl π s 𝒜' ℬ' 𝒜 ℬ) (N : Rep.{0} S Γ) (b : ℕ)
def hF {j : ℕ} (v : (cyC 𝒜' ℬ' (jRep hI.sec N b)).X (j + 1)) (y : Fin (j + 1) → Γ × Y') :
    (jRep hI.sec N b).V :=
  fun x => prismOp (tx s b x) (j + 1) (fun z => (v.1 z : (Fin (b + 1) → π.ker) → N.V) x) y
include hI in
theorem smul_tx_kAct_inv (γ : Γ) (x : Fin (b + 1) → π.ker) (w : Γ × Y') :
    γ • tx s b (fun i => kAct hI.sec γ⁻¹ (x i)) w = tx s b x (γ • w) :=
  Prod.ext (by simp [tx, kAct_val, mul_assoc]) rfl
theorem hF_mem {j : ℕ} (v : (cyC 𝒜' ℬ' (jRep hI.sec N b)).X (j + 1)) :
    hF hI N b v ∈ IntegralDuality.coch 𝒜'.fr ℬ'.fr (jRep hI.sec N b) j := by
  refine ⟨fun γ y => funext fun x => ?_, fun y h => funext fun x => ?_⟩
  · show prismOp (tx s b x) (j + 1) (fun z => (v.1 z : (Fin (b + 1) → π.ker) → N.V) x) ((γ • ·) ∘ y) =
      N.ρ γ (prismOp (tx s b _) (j + 1) (fun z => (v.1 z : (Fin (b + 1) → π.ker) → N.V) _) y)
    rw [← AddMonoidHom.id_apply (M := N.V) (prismOp _ _ _ _),
      prismOp_natural _ _ (γ • ·) (smul_tx_kAct_inv hI b γ x) (AddMonoidHom.id N.V) (j + 1)]
    have e : ∀ z : Fin (j + 2) → Γ × Y', (v.1 ((γ • ·) ∘ z) : (Fin (b + 1) → π.ker) → N.V) x =
        N.ρ γ ((v.1 z : (Fin (b + 1) → π.ker) → N.V) fun i => kAct hI.sec γ⁻¹ (x i)) := fun z => by
      rw [show ((γ • ·) ∘ z) = γ • z from rfl, v.2.1]; rfl
    simp only [AddMonoidHom.id_apply, e]
    have := prismOp_natural (tx s b fun i => kAct hI.sec γ⁻¹ (x i)) (tx s b fun i => kAct hI.sec γ⁻¹ (x i)) id (fun _ => rfl)
      (N.ρ γ).toAddMonoidHom (j + 1) (fun z => (v.1 z : (Fin (b + 1) → π.ker) → N.V) fun i => kAct hI.sec γ⁻¹ (x i)) y
    exact this.symm
  · show prismOp (tx s b x) (j + 1) (fun z => (v.1 z : (Fin (b + 1) → π.ker) → N.V) x) y = 0
    rw [prismOp_congr (tx s b x) Prod.snd (fun _ => rfl) (fun S => ¬ 𝒜'.mem S ∨ ℬ'.mem S) (j + 1) ∅ _ (fun _ => 0) y
      (fun z hz => by rw [Set.union_empty] at hz; rw [v.2.2 z hz]; rfl) (by rw [Set.union_empty]; exact h)]
    exact prismOp_zero _ _ _
section hlin
variable {S Γ Γ' Y Y' : Type} [CommRing S] [Group Γ] [Group Γ'] [MulAction Γ Y'] [MulAction Γ' Y] {π : Γ →* Γ'}
  {s : Γ' →* Γ} {𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y'} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y} (hI : Infl π s 𝒜' ℬ' 𝒜 ℬ) (N : Rep.{0} S Γ) (b : ℕ)
def hL (j : ℕ) : (cyC 𝒜' ℬ' (jRep hI.sec N b)).X (j + 1) →ₗ[S] (cyC 𝒜' ℬ' (jRep hI.sec N b)).X j where
  toFun v := ⟨hF hI N b v, hF_mem hI N b v⟩
  map_add' v w := Subtype.ext (funext fun y => funext fun (x : Fin (b + 1) → π.ker) => by
    have := prismOp_smul_add_smul (tx s b x) 1 1 (j + 1) (fun z => (v.1 z : (Fin (b + 1) → π.ker) → N.V) x)
      (fun z => (w.1 z : (Fin (b + 1) → π.ker) → N.V) x) y
    simp only [one_smul] at this
    exact this)
  map_smul' c v := Subtype.ext (funext fun y => funext fun (x : Fin (b + 1) → π.ker) => by
    have := prismOp_natural (tx s b x) (tx s b x) id (fun _ => rfl) (DistribSMul.toAddMonoidHom N.V c) (j + 1)
      (fun z => (v.1 z : (Fin (b + 1) → π.ker) → N.V) x) y
    exact this.symm)
theorem alternatingSum_apply {V A M : Type} [AddCommGroup M] (n : ℕ) (F : (Fin n → V) → A → M) (y : Fin (n + 1) → V) (a : A) :
    IntegralDuality.alternatingFaceSum n F y a = IntegralDuality.alternatingFaceSum n (fun z => F z a) y := by
  simp [IntegralDuality.alternatingFaceSum, Finset.sum_apply]
theorem pp (j : ℕ) (v : (cyC 𝒜' ℬ' (jRep hI.sec N b)).X (j + 1)) (y : Fin (j + 2) → Γ × Y') (x : Fin (b + 1) → π.ker) :
    (((cyC 𝒜' ℬ' (jRep hI.sec N b)).d j (hL hI N b j v)).1 y : (Fin (b + 1) → π.ker) → N.V) x +
      ((hL hI N b (j + 1) ((cyC 𝒜' ℬ' (jRep hI.sec N b)).d (j + 1) v)).1 y : (Fin (b + 1) → π.ker) → N.V) x =
    (v.1 (fun k => tx s b x (y k)) : (Fin (b + 1) → π.ker) → N.V) x - (v.1 y : (Fin (b + 1) → π.ker) → N.V) x := by
  have ht := frT (𝒜' := 𝒜') (ℬ' := ℬ') (fun k => tx s b x (y k)) y (fun k => rfl)
  by_cases hy : 𝒜'.fr.mem (Set.range y)
  · have e1 : (((cyC 𝒜' ℬ' (jRep hI.sec N b)).d j (hL hI N b j v)).1 y : (Fin (b + 1) → π.ker) → N.V) x =
        cobd (j + 1) (prismOp (tx s b x) (j + 1) fun z => (v.1 z : (Fin (b + 1) → π.ker) → N.V) x) y := by
      show ((if 𝒜'.fr.mem (Set.range y) then IntegralDuality.alternatingFaceSum (j + 1) (hL hI N b j v).1 y else 0 : (jRep hI.sec N b).V) :
        (Fin (b + 1) → π.ker) → N.V) x = _
      rw [if_pos hy]
      exact (alternatingSum_apply _ (fun z => ((hL hI N b j v).1 z : (Fin (b + 1) → π.ker) → N.V)) y x).trans
        (congrFun (alternatingSum_eq_coboundary _ _) y)
    have e2 : ((hL hI N b (j + 1) ((cyC 𝒜' ℬ' (jRep hI.sec N b)).d (j + 1) v)).1 y : (Fin (b + 1) → π.ker) → N.V) x =
        prismOp (tx s b x) (j + 2) (cobd (j + 2) fun z => (v.1 z : (Fin (b + 1) → π.ker) → N.V) x) y :=
      prismOp_congr (tx s b x) Prod.snd (fun _ => rfl) (fun S => 𝒜'.mem S) (j + 2) ∅
        (fun z => (((cyC 𝒜' ℬ' (jRep hI.sec N b)).d (j + 1) v).1 z : (Fin (b + 1) → π.ker) → N.V) x) _ y (fun z hz => by
        rw [Set.union_empty] at hz
        show ((if 𝒜'.fr.mem (Set.range z) then IntegralDuality.alternatingFaceSum (j + 2) v.1 z else 0 : (jRep hI.sec N b).V) :
          (Fin (b + 1) → π.ker) → N.V) x = _
        split_ifs with h'
        · exact (alternatingSum_apply _ (fun z' => (v.1 z' : (Fin (b + 1) → π.ker) → N.V)) z x).trans
            (congrFun (alternatingSum_eq_coboundary _ _) z)
        · exact absurd hz h') (by rw [Set.union_empty]; exact hy)
    rw [e1, e2]
    exact prism (tx s b x) (j + 1) _ y
  · have e1 : (((cyC 𝒜' ℬ' (jRep hI.sec N b)).d j (hL hI N b j v)).1 y : (Fin (b + 1) → π.ker) → N.V) x = 0 := by
      show ((if 𝒜'.fr.mem (Set.range y) then IntegralDuality.alternatingFaceSum (j + 1) (hL hI N b j v).1 y else 0 : (jRep hI.sec N b).V) :
        (Fin (b + 1) → π.ker) → N.V) x = _
      rw [if_neg hy]; rfl
    have e2 : ((hL hI N b (j + 1) ((cyC 𝒜' ℬ' (jRep hI.sec N b)).d (j + 1) v)).1 y : (Fin (b + 1) → π.ker) → N.V) x = 0 :=
      (prismOp_congr (tx s b x) Prod.snd (fun _ => rfl) (fun S => ¬ 𝒜'.mem S) (j + 2) ∅
        (fun z => (((cyC 𝒜' ℬ' (jRep hI.sec N b)).d (j + 1) v).1 z : (Fin (b + 1) → π.ker) → N.V) x) (fun _ => 0) y (fun z hz => by
        rw [Set.union_empty] at hz
        show ((if 𝒜'.fr.mem (Set.range z) then IntegralDuality.alternatingFaceSum (j + 2) v.1 z else 0 : (jRep hI.sec N b).V) :
          (Fin (b + 1) → π.ker) → N.V) x = _
        split_ifs with h'
        · exact absurd h' hz
        · rfl) (by rw [Set.union_empty]; exact hy)).trans (prismOp_zero _ _ _)
    rw [e1, e2, v.2.2 _ (Or.inl hy), v.2.2 _ (Or.inl (mt ht.1.1 hy))]
    simp
theorem pp0 (v : (cyC 𝒜' ℬ' (jRep hI.sec N b)).X 0) (y : Fin 1 → Γ × Y') (x : Fin (b + 1) → π.ker) :
    ((hL hI N b 0 ((cyC 𝒜' ℬ' (jRep hI.sec N b)).d 0 v)).1 y : (Fin (b + 1) → π.ker) → N.V) x =
    (v.1 (fun k => tx s b x (y k)) : (Fin (b + 1) → π.ker) → N.V) x - (v.1 y : (Fin (b + 1) → π.ker) → N.V) x := by
  have ht := frT (𝒜' := 𝒜') (ℬ' := ℬ') (fun k => tx s b x (y k)) y (fun k => rfl)
  by_cases hy : 𝒜'.fr.mem (Set.range y)
  · have e2 : ((hL hI N b 0 ((cyC 𝒜' ℬ' (jRep hI.sec N b)).d 0 v)).1 y : (Fin (b + 1) → π.ker) → N.V) x =
        prismOp (tx s b x) 1 (cobd 1 fun z => (v.1 z : (Fin (b + 1) → π.ker) → N.V) x) y :=
      prismOp_congr (tx s b x) Prod.snd (fun _ => rfl) (fun S => 𝒜'.mem S) 1 ∅
        (fun z => (((cyC 𝒜' ℬ' (jRep hI.sec N b)).d 0 v).1 z : (Fin (b + 1) → π.ker) → N.V) x) _ y (fun z hz => by
        rw [Set.union_empty] at hz
        show ((if 𝒜'.fr.mem (Set.range z) then IntegralDuality.alternatingFaceSum 1 v.1 z else 0 : (jRep hI.sec N b).V) :
          (Fin (b + 1) → π.ker) → N.V) x = _
        split_ifs with h'
        · exact (alternatingSum_apply _ (fun z' => (v.1 z' : (Fin (b + 1) → π.ker) → N.V)) z x).trans
            (congrFun (alternatingSum_eq_coboundary _ _) z)
        · exact absurd hz h') (by rw [Set.union_empty]; exact hy)
    have hp := prism (tx s b x) 0 (fun z => (v.1 z : (Fin (b + 1) → π.ker) → N.V) x) y
    rw [show cobd 0 (prismOp (tx s b x) 0 (fun z => (v.1 z : (Fin (b + 1) → π.ker) → N.V) x)) y = 0 from rfl,
      zero_add] at hp
    rw [e2]
    exact hp
  · have e2 : ((hL hI N b 0 ((cyC 𝒜' ℬ' (jRep hI.sec N b)).d 0 v)).1 y : (Fin (b + 1) → π.ker) → N.V) x = 0 :=
      (prismOp_congr (tx s b x) Prod.snd (fun _ => rfl) (fun S => ¬ 𝒜'.mem S) 1 ∅
        (fun z => (((cyC 𝒜' ℬ' (jRep hI.sec N b)).d 0 v).1 z : (Fin (b + 1) → π.ker) → N.V) x) (fun _ => 0) y (fun z hz => by
        rw [Set.union_empty] at hz
        show ((if 𝒜'.fr.mem (Set.range z) then IntegralDuality.alternatingFaceSum 1 v.1 z else 0 : (jRep hI.sec N b).V) :
          (Fin (b + 1) → π.ker) → N.V) x = _
        split_ifs with h'
        · exact absurd h' hz
        · rfl) (by rw [Set.union_empty]; exact hy)).trans (prismOp_zero _ _ _)
    rw [e2, v.2.2 _ (Or.inl hy), v.2.2 _ (Or.inl (mt ht.1.1 hy))]
    simp
end hlin
section rel
variable {S Γ Γ' Y Y' : Type} [CommRing S] [Group Γ] [Group Γ'] [MulAction Γ Y'] [MulAction Γ' Y] {π : Γ →* Γ'}
  {s : Γ' →* Γ} {𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y'} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y} (hI : Infl π s 𝒜' ℬ' 𝒜 ℬ) (N : Rep.{0} S Γ) (b : ℕ)
theorem rel_pt (j : ℕ) (v : (cyC 𝒜' ℬ' (jRep hI.sec N b)).X j)
    (hd : (cyC 𝒜' ℬ' (jRep hI.sec N b)).d j v ∈ LinearMap.range ((cyM (iMor hI) (icC hI.sec N b)).f (j + 1))) :
    ∃ c, v - (cyM (iMor hI) (icC hI.sec N b)).f j c ∈ (cyC 𝒜' ℬ' (jRep hI.sec N b)).B j := by
  obtain ⟨c', hc'⟩ := hd
  refine ⟨rL hI N b j v, ?_⟩
  have hdz : (cyC 𝒜' ℬ' (jRep hI.sec N b)).d j (v - (cyM (iMor hI) (icC hI.sec N b)).f j (rL hI N b j v)) = 0 := by
    rw [map_sub, ← (cyM (iMor hI) (icC hI.sec N b)).comm j (rL hI N b j v), ← r_d, ← hc', inflationRetraction_inflation, sub_self]
  have hr0 : rL hI N b j (v - (cyM (iMor hI) (icC hI.sec N b)).f j (rL hI N b j v)) = 0 := by
    rw [map_sub, inflationRetraction_inflation, sub_self]
  have hrz : ∀ (y : Fin (j + 1) → Γ × Y') (x : Fin (b + 1) → π.ker), ((v - (cyM (iMor hI) (icC hI.sec N b)).f j (rL hI N b j v)).1 (fun k => tx s b x (y k)) :
      (Fin (b + 1) → π.ker) → N.V) x = 0 := fun y x => by
    rw [← inflation_inflationRetraction_apply hI N b j _ y x, hr0, map_zero]
    rfl
  cases j with
  | zero =>
    refine (Submodule.mem_bot _).2 (Subtype.ext (funext fun y => funext fun (x : Fin (b + 1) → π.ker) => ?_))
    have h1 := pp0 hI N b (v - (cyM (iMor hI) (icC hI.sec N b)).f 0 (rL hI N b 0 v)) y x
    rw [hdz, map_zero, hrz, zero_sub] at h1
    exact (neg_eq_zero.1 (h1.symm.trans rfl))
  | succ j =>
    refine ⟨-(hL hI N b j (v - (cyM (iMor hI) (icC hI.sec N b)).f (j + 1) (rL hI N b (j + 1) v))),
      Subtype.ext (funext fun y => funext fun (x : Fin (b + 1) → π.ker) => ?_)⟩
    have h1 := pp hI N b j (v - (cyM (iMor hI) (icC hI.sec N b)).f (j + 1) (rL hI N b (j + 1) v)) y x
    rw [hdz, map_zero, hrz, zero_sub] at h1
    rw [map_neg]
    exact (congrArg Neg.neg ((add_zero _).symm.trans h1)).trans (neg_neg _)
end rel
end CoboundaryPrismNaturality
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LadderInjectionTowers
open KernelRepresentationMaps ConstantCochainBijection CochainShortExactLift CochainTowerShortExact InflationTowerInjection
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {Γ Γ' Y Y' : Type} [Group Γ] [Group Γ'] [MulAction Γ Y'] [MulAction Γ' Y]
  {π : Γ →* Γ'} {s : Γ' →* Γ} {𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y'} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y} (hI : Infl π s 𝒜' ℬ' 𝒜 ℬ) (𝒩 : RepTower R Γ)
  {U : Ultrafilter ℕ}
def iaT (b : ℕ) : StrictTowerHom ((aTw π s 𝒩 b).cy 𝒜 ℬ) ((zTw hI.sec 𝒩 b).cy 𝒜' ℬ') :=
  iT hI (fun n i => cocycleInflation hI.sec (𝒩.N n i) b) fun n i i' h x => rfl
def icT (b : ℕ) : StrictTowerHom ((cTw π s 𝒩 b).cy 𝒜 ℬ) ((jRepTower hI.sec 𝒩 b).cy 𝒜' ℬ') :=
  iT hI (fun n i => icC hI.sec (𝒩.N n i) b) fun n i i' h x => rfl
def t0T : StrictTowerHom (𝒩.cy 𝒜' ℬ') ((zTw hI.sec 𝒩 0).cy 𝒜' ℬ') :=
  cyT 𝒜' ℬ' (fun n i => constantCocycle hI.sec (𝒩.N n i)) fun n i i' h x => rfl
def zeroCocycleEvalTowerMap : StrictTowerHom ((zTw hI.sec 𝒩 0).cy 𝒜' ℬ') (𝒩.cy 𝒜' ℬ') :=
  cyT 𝒜' ℬ' (fun n i => ConstantCochainBijection.evC hI.sec (𝒩.N n i)) fun n i i' h x => rfl
def zerothCohomologyToATower : StrictTowerHom ((𝒩.uH π s 0).cy 𝒜 ℬ) ((aTw π s 𝒩 0).cy 𝒜 ℬ) :=
  cyT 𝒜 ℬ (fun n i => zerothCohomologyToCocycles π s (𝒩.N n i)) fun n i i' h q => by
    induction q using Submodule.Quotient.induction_on with
    | H v => exact Subtype.ext (Subtype.ext (funext fun y => (conjugationCochainMap_val π (𝒩.tr n h) 1 0 v.1 y).trans (by simp [cjK]; rfl)))
theorem t0l (n i j v) : ((zeroCocycleEvalTowerMap hI 𝒩).f n i).f j (((t0T hI 𝒩).f n i).f j v) = v :=
  Subtype.ext (funext fun y => (coefficientChangeMap_val₂ 𝒜' ℬ' _ j _ y).trans ((congrArg (ConstantCochainBijection.evC hI.sec (𝒩.N n i)).hom
    (coefficientChangeMap_val₂ 𝒜' ℬ' _ j v y)).trans (eval_constantCocycle _ _ _)))
theorem t0r (n i j v) : ((t0T hI 𝒩).f n i).f j (((zeroCocycleEvalTowerMap hI 𝒩).f n i).f j v) = v :=
  Subtype.ext (funext fun y => (coefficientChangeMap_val₂ 𝒜' ℬ' _ j _ y).trans ((congrArg (constantCocycle hI.sec (𝒩.N n i)).hom
    (coefficientChangeMap_val₂ 𝒜' ℬ' _ j v y)).trans (constantCocycle_eval _ _ _)))
theorem g0b (i : ℕ) : ∀ᶠ n in (U : Filter ℕ), ∀ j, Function.Bijective (((zerothCohomologyToATower (π := π) (s := s) (𝒜 := 𝒜) (ℬ := ℬ) 𝒩).f n i).f j) :=
  Filter.Eventually.of_forall fun n j => ⟨coefficientChangeMap_f_injective 𝒜 ℬ _ (zerothCohomologyToCocycles_bijective _).1 j, fun w =>
    ⟨cochainLiftOfInjective 𝒜 ℬ _ (zerothCohomologyToCocycles_bijective _).1 j w fun y => (zerothCohomologyToCocycles_bijective _).2 _, Subtype.ext (funext fun y =>
      (coefficientChangeMap_val₂ 𝒜 ℬ _ j _ y).trans (cochainLiftOfInjective_val 𝒜 ℬ _ _ j w _ y))⟩⟩
theorem eventually_injective_cocycleInflation (b i : ℕ) : ∀ᶠ n in (U : Filter ℕ), ∀ j, Function.Injective (((iaT hI 𝒩 b).f n i).f j) :=
  Filter.Eventually.of_forall fun n j => towerInflation_injective hI _ _ n i j (cocycleInflation_injective _ _ b)
theorem injC (b i : ℕ) : ∀ᶠ n in (U : Filter ℕ), ∀ j, Function.Injective (((icT hI 𝒩 b).f n i).f j) :=
  Filter.Eventually.of_forall fun n j => towerInflation_injective hI _ _ n i j fun x y h => Subtype.ext h
end LadderInjectionTowers
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CocycleMapSurjKernel
open KernelRepresentationMaps CochainTowerShortExact
section rep
variable {S Γ Γ' : Type} [CommRing S] [Group Γ] [Group Γ'] {π : Γ →* Γ'} {s : Γ' →* Γ} (hs : ∀ g, π (s g) = g)
  (N : Rep.{0} S Γ)
theorem repKernelLift_jD_surjective (b : ℕ) : Function.Surjective (repKernelLift (jD hs N b) (jD hs N (b + 1)) (jD_comp_jD_eq_zero hs N b)).hom := by
  intro w
  refine ⟨fun x => w.1 (Fin.cons 1 x), Subtype.ext (funext fun x => ?_)⟩
  have h0 : IntegralDuality.alternatingFaceSum (b + 2) w.1 (Fin.cons 1 x) = 0 := congrFun (w.2 : (jD hs N (b + 1)).hom w.1 = 0) _
  show IntegralDuality.alternatingFaceSum (b + 1) (fun z => w.1 (Fin.cons 1 z)) x = w.1 x
  exact (sub_eq_zero.1 ((IntegralDuality.alternatingFaceSum_cons (b + 1) w.1 1 x).symm.trans h0)).symm
theorem repKernelLift_jD_eq_zero_iff (b : ℕ) (x) : (repKernelLift (jD hs N b) (jD hs N (b + 1)) (jD_comp_jD_eq_zero hs N b)).hom x = 0 ↔
    x ∈ Set.range (repKernelIncl (jD hs N b)).hom :=
  ⟨fun h => ⟨⟨x, congrArg Subtype.val h⟩, rfl⟩, fun ⟨y, hy⟩ => Subtype.ext (by rw [← hy]; exact y.2)⟩
variable (π s) in
theorem cochainToCoboundary_eq_zero_iff (b : ℕ) (x) : (cbM π s N b).hom x = 0 ↔ x ∈ Set.range (cocycleInclusion π s N b).hom :=
  ⟨fun h => ⟨⟨x, congrArg Subtype.val h⟩, rfl⟩, fun ⟨y, hy⟩ => Subtype.ext (by rw [← hy]; exact y.2)⟩
variable (π s) in
theorem cocycleToCohomology_eq_zero_iff (b : ℕ) (x) : (ahM π s N b).hom x = 0 ↔ x ∈ Set.range (baM π s N b).hom := by
  refine (Submodule.Quotient.mk_eq_zero _).trans ⟨fun ⟨y, hy⟩ => ⟨⟨x.1, y, hy⟩, rfl⟩, ?_⟩
  rintro ⟨y, rfl⟩
  exact y.2
end rep
section tw
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {Γ Γ' Y Y' : Type} [Group Γ] [Group Γ'] [MulAction Γ Y']
  [MulAction Γ' Y] {π : Γ →* Γ'} {s : Γ' →* Γ} (hs : ∀ g, π (s g) = g) (𝒩 : RepTower R Γ) (𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y')
  (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y) (U : Ultrafilter ℕ)
def zTowerToJTower (b : ℕ) : StrictTowerHom ((zTw hs 𝒩 b).cy 𝒜' ℬ') ((jRepTower hs 𝒩 b).cy 𝒜' ℬ') :=
  cyT 𝒜' ℬ' (fun n i => repKernelIncl (jD hs (𝒩.N n i) b)) (fun n i i' h x => rfl)
def jTowerToZTowerSucc (b : ℕ) : StrictTowerHom ((jRepTower hs 𝒩 b).cy 𝒜' ℬ') ((zTw hs 𝒩 (b + 1)).cy 𝒜' ℬ') :=
  cyT 𝒜' ℬ' (fun n i => repKernelLift (jD hs (𝒩.N n i) b) (jD hs (𝒩.N n i) (b + 1)) (jD_comp_jD_eq_zero hs _ b))
    (fun n i i' h x => Subtype.ext (jMap_comm_differential hs (𝒩.tr n h) b x).symm)
theorem strictShortExact_zTowerToJTower (b : ℕ) : StrictShortExact U (zTowerToJTower hs 𝒩 𝒜' ℬ' b) (jTowerToZTowerSucc hs 𝒩 𝒜' ℬ' b) :=
  towerCoefficientChange_strictShortExact 𝒜' ℬ' _ _ _ _ (fun n i => Subtype.val_injective) (fun n i => repKernelLift_jD_surjective hs _ b) (fun n i x => repKernelLift_jD_eq_zero_iff hs _ b x)
variable (π s)
def acT (b : ℕ) : StrictTowerHom ((aTw π s 𝒩 b).cy 𝒜 ℬ) ((cTw π s 𝒩 b).cy 𝒜 ℬ) :=
  cyT 𝒜 ℬ (fun n i => cocycleInclusion π s (𝒩.N n i) b) (fun n i i' h x => rfl)
def cTowerToBTower (b : ℕ) : StrictTowerHom ((cTw π s 𝒩 b).cy 𝒜 ℬ) ((bTw π s 𝒩 b).cy 𝒜 ℬ) :=
  cyT 𝒜 ℬ (fun n i => cbM π s (𝒩.N n i) b) (fun n i i' h x => Subtype.ext (cMap_comm_differential (𝒩.tr n h) b x).symm)
def bTowerToATowerSucc (b : ℕ) : StrictTowerHom ((bTw π s 𝒩 b).cy 𝒜 ℬ) ((aTw π s 𝒩 (b + 1)).cy 𝒜 ℬ) :=
  cyT 𝒜 ℬ (fun n i => baM π s (𝒩.N n i) b) (fun n i i' h x => rfl)
def aTowerToCohomologyTower (b : ℕ) : StrictTowerHom ((aTw π s 𝒩 (b + 1)).cy 𝒜 ℬ) ((𝒩.uH π s (b + 1)).cy 𝒜 ℬ) :=
  cyT 𝒜 ℬ (fun n i => ahM π s (𝒩.N n i) b) (fun n i i' h x => by
    show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    refine Subtype.ext (Subtype.ext (funext fun y => ?_))
    refine Eq.trans ?_ (conjugationCochainMap_val π (𝒩.tr n h) 1 (b + 1) x.1 y).symm
    show (𝒩.tr n h).hom (x.1.1 y) = _
    simp [cjK])
theorem strictShortExact_cTowerToBTower (b : ℕ) : StrictShortExact U (acT π s 𝒩 𝒜 ℬ b) (cTowerToBTower π s 𝒩 𝒜 ℬ b) :=
  towerCoefficientChange_strictShortExact 𝒜 ℬ _ _ _ _ (fun n i => Subtype.val_injective) (fun n i => LinearMap.surjective_rangeRestrict _)
    (fun n i x => cochainToCoboundary_eq_zero_iff π s _ b x)
theorem strictShortExact_aTowerToCohomologyTower (b : ℕ) : StrictShortExact U (bTowerToATowerSucc π s 𝒩 𝒜 ℬ b) (aTowerToCohomologyTower π s 𝒩 𝒜 ℬ b) :=
  towerCoefficientChange_strictShortExact 𝒜 ℬ _ _ _ _ (fun n i x y h => Subtype.ext (congrArg Subtype.val h : _)) (fun n i => Submodule.mkQ_surjective _)
    (fun n i x => cocycleToCohomology_eq_zero_iff π s _ b x)
theorem sA_all (b : ℕ) : ∀ n i j, Function.Injective ((((bTowerToATowerSucc π s 𝒩 𝒜 ℬ b).f n i).f j)) ∧
    Function.Surjective ((((aTowerToCohomologyTower π s 𝒩 𝒜 ℬ b).f n i).f j)) ∧
    LinearMap.range (((bTowerToATowerSucc π s 𝒩 𝒜 ℬ b).f n i).f j) = LinearMap.ker (((aTowerToCohomologyTower π s 𝒩 𝒜 ℬ b).f n i).f j) :=
  cyT_strict_exact_of_exact 𝒜 ℬ _ _ _ _ (fun n i x y h => Subtype.ext (congrArg Subtype.val h : _)) (fun n i => Submodule.mkQ_surjective _)
    (fun n i x => cocycleToCohomology_eq_zero_iff π s _ b x)
end tw
end CocycleMapSurjKernel
end Classicality
end
end
