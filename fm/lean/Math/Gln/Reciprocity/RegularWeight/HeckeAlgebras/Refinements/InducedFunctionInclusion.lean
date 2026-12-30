import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.ChainMapsAndCones
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.Families.Patching.AnnihilatorPullback
section

open ChangeOfWeight Classicality CategoryTheory

noncomputable section
namespace ChangeOfWeight
namespace InducedFunctionInclusion

section
variable {A R Γ : Type} [CommRing A] [CommRing R] [Group Γ] (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ)

theorem functionMap_id {M : Type} [AddCommGroup M] [Module A M] (v) : fm F (LinearMap.id : M →ₗ[A] M) v = v := by
  unfold fm; rw [ModuleCat.ofHom_id, CategoryTheory.Functor.map_id]; rfl

theorem fmZero [F.Additive] {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (v) :
    fm F (0 : M →ₗ[A] N) v = 0 := by
  unfold fm
  rw [show ModuleCat.ofHom (0 : M →ₗ[A] N) = 0 from rfl, F.map_zero]; rfl

theorem functorMap_congr {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (f g : M →ₗ[A] N)
    (e : f = g) (v) : fm F f v = fm F g v := by rw [e]
end

section
variable {A R Γ 𝒢 Tp Tp' : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢]
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (P : HeckeMonoidDatum Γ 𝒢 Tp) (P' : HeckeMonoidDatum Γ 𝒢 Tp') (M : FiniteCoefficientModule A P.Δ) (M' : FiniteCoefficientModule A P'.Δ)
  (q : M.X ≃ₗ[A] M'.X) (act' : 𝒢 → Module.End A M.X)
  (hPK : ∀ g ∈ P.K, g ∈ P'.K) (hPa : ∀ k (h : k ∈ P.K) x, M.act ⟨k, P.le k h⟩ x = act' k x)
  (hsq : ∀ k (h : k ∈ P'.K) x, M'.act ⟨k, P'.le k h⟩ (q x) = q (act' k x)) (hι : P'.ι = P.ι)

def IsInvariantUnderLargerLevel (f : IndS P F M) : Prop := ∀ k ∈ P'.K, ∀ g, fm F (act' k) (f.1 (g * k)) = f.1 g

include hPK hPa hsq in
theorem sq_symm (k : 𝒢) (h : k ∈ P.K) (x : M'.X) :
    M.act ⟨k, P.le k h⟩ (q.symm x) = q.symm (M'.act ⟨k, P'.le k (hPK k h)⟩ x) := by
  rw [hPa k h]
  apply q.injective
  rw [LinearEquiv.apply_symm_apply, ← hsq k (hPK k h), LinearEquiv.apply_symm_apply]

def inducedLevelInclusion : IndS P' F M' →+ IndS P F M where
  toFun f := ⟨fun g => fm F q.symm.toLinearMap (f.1 g), fun k hk g => by
    rw [functorMap_comp₂, functorMap_congr F _ ((q.symm.toLinearMap).comp (M'.act ⟨k, P'.le k (hPK k hk)⟩))
      (LinearMap.ext fun x => sq_symm P P' M M' q act' hPK hPa hsq k hk x), ← functorMap_comp₂]
    exact congrArg _ (f.2 k (hPK k hk) g)⟩
  map_zero' := Subtype.ext (funext fun g => map_zero _)
  map_add' f f' := Subtype.ext (funext fun g => map_add _ _ _)

theorem inducedLevelInclusion_val (f : IndS P' F M') (g : 𝒢) :
    (inducedLevelInclusion F P P' M M' q act' hPK hPa hsq f).1 g = fm F q.symm.toLinearMap (f.1 g) := rfl

include hι in
theorem inducedLevelInclusion_equivariant (γ : Γ) (f : (indRep P' F M').V) :
    inducedLevelInclusion F P P' M M' q act' hPK hPa hsq ((indRep P' F M').ρ γ f) =
      (indRep P F M).ρ γ (inducedLevelInclusion F P P' M M' q act' hPK hPa hsq f) :=
  Subtype.ext (funext fun g => by
    show fm F q.symm.toLinearMap ((F.obj _).ρ γ (f.1 (P'.ι γ⁻¹ * g))) = (F.obj _).ρ γ (fm F q.symm.toLinearMap (f.1 (P.ι γ⁻¹ * g)))
    rw [functorMap_rho, hι])

def inducedLevelLift (f : IndS P F M) (hf : IsInvariantUnderLargerLevel F P P' M act' f) : IndS P' F M' :=
  ⟨fun g => fm F q.toLinearMap (f.1 g), fun k hk g => by
    rw [functorMap_comp₂, functorMap_congr F _ (q.toLinearMap.comp (act' k)) (LinearMap.ext fun x => hsq k hk x), ← functorMap_comp₂, hf k hk g]⟩

theorem inducedLevelInclusion_inducedLevelLift (f : IndS P F M) (hf : IsInvariantUnderLargerLevel F P P' M act' f) :
    inducedLevelInclusion F P P' M M' q act' hPK hPa hsq (inducedLevelLift F P P' M M' q act' hsq f hf) = f :=
  Subtype.ext (funext fun g => by
    show fm F q.symm.toLinearMap (fm F q.toLinearMap (f.1 g)) = f.1 g
    rw [functorMap_comp₂, functorMap_congr F _ LinearMap.id (LinearMap.ext fun x => q.symm_apply_apply x), functionMap_id])

variable {Y : Type} [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)

include hι in
theorem lift_coch (j : ℕ) (X : (cyC 𝒜 ℬ (indRep P F M)).X j) (hX : ∀ y, IsInvariantUnderLargerLevel F P P' M act' (X.1 y)) :
    ∃ W : (cyC 𝒜 ℬ (indRep P' F M')).X j,
      InducedCochainScalarMaps.cochP 𝒜.fr ℬ.fr (inducedLevelInclusion F P P' M M' q act' hPK hPa hsq)
        (fun γ v => inducedLevelInclusion_equivariant F P P' M M' q act' hPK hPa hsq hι γ v) j W = X := by
  refine ⟨⟨fun y => inducedLevelLift F P P' M M' q act' hsq (X.1 y) (hX y), fun γ y => ?_, fun y hy => ?_⟩, ?_⟩
  · refine Subtype.ext (funext fun g => ?_)
    have e := X.2.1 γ y
    show fm F q.toLinearMap ((X.1 (γ • y)).1 g) = (F.obj _).ρ γ (fm F q.toLinearMap ((X.1 y).1 (P'.ι γ⁻¹ * g)))
    rw [e]
    show fm F q.toLinearMap ((F.obj (ModuleCat.of A M.X)).ρ γ ((X.1 y).1 (P.ι γ⁻¹ * g))) = _
    rw [functorMap_rho, hι]
  · refine Subtype.ext (funext fun g => ?_)
    show fm F q.toLinearMap ((X.1 y).1 g) = 0
    rw [X.2.2 y hy]
    exact map_zero _
  · exact Subtype.ext (funext fun y => inducedLevelInclusion_inducedLevelLift F P P' M M' q act' hPK hPa hsq (X.1 y) (hX y))

end
end InducedFunctionInclusion
end ChangeOfWeight
end
end
section

open ChangeOfWeight Classicality CategoryTheory ChangeOfWeight.IwahoriHeckeAction

noncomputable section
namespace ChangeOfWeight
namespace InducedFunctionInclusion

section
variable {A Γ 𝒢 Δ Tp Δ' Tp' Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [Monoid Δ'] [One Tp']
  [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
  (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Tp) (P' : HeckeMonoidDatum Γ 𝒢 Tp') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ) (e' : P'.Δ ≃* Δ')
  (V : ProfiniteCoefficientModule A Δ) (V' : ProfiniteCoefficientModule A Δ') (ev : V.X ≃ₗ[A] V'.X) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)
  (hF : ∀ i x, ev x ∈ V'.F i ↔ x ∈ V.F i) (hacF : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i)
  (hac' : ∀ (δ' : P'.Δ) (g : Mi), (δ' : 𝒢) = g → ∀ x, V'.act (e' δ') (ev x) = ev (ac g x))
  (hPa0 : ∀ (δ : P.Δ), (δ : 𝒢) ∈ P.K → ∀ (g : Mi), (g : 𝒢) = δ → ∀ x, ac g x = V.act (e δ) x)
  (hPK : ∀ g ∈ P.K, g ∈ P'.K) (hKM : ∀ g ∈ P'.K, g ∈ Mi) (hι : P'.ι = P.ι)

abbrev filtrationQuotientCoeff (k : ℕ) : FiniteCoefficientModule A P.Δ := restrictFiniteModule₂ e.toMonoidHom (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k))
abbrev largerLevelQuotientCoeff (k : ℕ) : FiniteCoefficientModule A P'.Δ := restrictFiniteModule₂ e'.toMonoidHom (V'.q k)

def evQuotient (k : ℕ) : (filtrationQuotientCoeff P e V k).X ≃ₗ[A] (largerLevelQuotientCoeff P' e' V' k).X :=
  Submodule.Quotient.equiv (V.F k) (V'.F k) ev (by
    ext y; rw [Submodule.mem_map_equiv, ← hF k, LinearEquiv.apply_symm_apply])

theorem evQuotient_mk (k : ℕ) (x : V.X) : evQuotient P P' e e' V V' ev hF k (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ev x) :=
  rfl

open Classical in
def filtrationQuotientAction (k : ℕ) (g : 𝒢) : Module.End A (filtrationQuotientCoeff P e V k).X :=
  if h : g ∈ Mi then quotientActionEnd V Mi ac (stable_filtration_step V Mi ac hacF k) ⟨g, h⟩ else 0

theorem filtrationQuotientAction_mk (k : ℕ) (g : 𝒢) (h : g ∈ Mi) (x : V.X) :
    filtrationQuotientAction P e V Mi ac hacF k g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ac ⟨g, h⟩ x) := by
  have e1 : filtrationQuotientAction P e V Mi ac hacF k g = quotientActionEnd V Mi ac (stable_filtration_step V Mi ac hacF k) ⟨g, h⟩ := dif_pos h
  rw [e1]; rfl

include hPa0 hKM hPK in
theorem hPa_k (k : ℕ) (g : 𝒢) (h : g ∈ P.K) (x : (filtrationQuotientCoeff P e V k).X) :
    (filtrationQuotientCoeff P e V k).act ⟨g, P.le g h⟩ x = filtrationQuotientAction P e V Mi ac hacF k g x := by
  induction x using Submodule.Quotient.induction_on with
  | H y =>
    rw [filtrationQuotientAction_mk P e V Mi ac hacF k g (hKM g (hPK g h)), hPa0 ⟨g, P.le g h⟩ h ⟨g, hKM g (hPK g h)⟩ rfl]
    rfl

include hac' hKM in
theorem act_evQuotient_comm (k : ℕ) (g : 𝒢) (h : g ∈ P'.K) (x : (filtrationQuotientCoeff P e V k).X) :
    (largerLevelQuotientCoeff P' e' V' k).act ⟨g, P'.le g h⟩ (evQuotient P P' e e' V V' ev hF k x) =
      evQuotient P P' e e' V V' ev hF k (filtrationQuotientAction P e V Mi ac hacF k g x) := by
  induction x using Submodule.Quotient.induction_on with
  | H y =>
    rw [filtrationQuotientAction_mk P e V Mi ac hacF k g (hKM g h), evQuotient_mk, evQuotient_mk]
    show Submodule.Quotient.mk (V'.act (e' ⟨g, P'.le g h⟩) (ev y)) = _
    rw [hac' ⟨g, P'.le g h⟩ ⟨g, hKM g h⟩ rfl]

def inducedQuotientInclusion (n k : ℕ) : IndS P' (𝒳.F n) (largerLevelQuotientCoeff P' e' V' k) →+ IndS P (𝒳.F n) (filtrationQuotientCoeff P e V k) :=
  inducedLevelInclusion (𝒳.F n) P P' (filtrationQuotientCoeff P e V k) (largerLevelQuotientCoeff P' e' V' k) (evQuotient P P' e e' V V' ev hF k) (filtrationQuotientAction P e V Mi ac hacF k) hPK
    (hPa_k P P' e V Mi ac hacF hPa0 hPK hKM k) (act_evQuotient_comm P P' e e' V V' ev Mi ac hF hacF hac' hKM k)

include hι in
theorem inducedQuotientInclusion_equivariant (n k : ℕ) (γ : Γ) (f : (indRep P' (𝒳.F n) (largerLevelQuotientCoeff P' e' V' k)).V) :
    inducedQuotientInclusion 𝒳 P P' e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM n k ((indRep P' (𝒳.F n) (largerLevelQuotientCoeff P' e' V' k)).ρ γ f) =
      (indRep P (𝒳.F n) (filtrationQuotientCoeff P e V k)).ρ γ (inducedQuotientInclusion 𝒳 P P' e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM n k f) :=
  inducedLevelInclusion_equivariant _ _ _ _ _ _ _ _ _ _ hι γ f

def inducedCochainInclusion (n k j : ℕ) : (cyC 𝒜 ℬ (indRep P' (𝒳.F n) (largerLevelQuotientCoeff P' e' V' k))).X j →+
    (cyC 𝒜 ℬ (indRep P (𝒳.F n) (filtrationQuotientCoeff P e V k))).X j :=
  InducedCochainScalarMaps.cochP 𝒜.fr ℬ.fr (inducedQuotientInclusion 𝒳 P P' e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM n k)
    (fun γ v => inducedQuotientInclusion_equivariant 𝒳 P P' e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι n k γ v) j

theorem inducedQuotientInclusion_injective (n k : ℕ) : Function.Injective (inducedQuotientInclusion 𝒳 P P' e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM n k) := by
  intro f f' h
  refine Subtype.ext (funext fun g => ?_)
  have := congrArg (fun x => fm (𝒳.F n) (evQuotient P P' e e' V V' ev hF k).toLinearMap (x.1 g)) h
  simp only [inducedQuotientInclusion, inducedLevelInclusion_val, functorMap_comp₂] at this
  rwa [functorMap_congr (𝒳.F n) _ LinearMap.id (LinearMap.ext fun x => by simp), functionMap_id,
    functorMap_congr (𝒳.F n) _ LinearMap.id (LinearMap.ext fun x => by simp), functionMap_id] at this

theorem inducedCochainInclusion_injective (n k j : ℕ) : Function.Injective (inducedCochainInclusion 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι n k j) := by
  intro f f' h
  refine Subtype.ext (funext fun y => ?_)
  exact inducedQuotientInclusion_injective 𝒳 P P' e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM n k (congrArg (fun x => x.1 y) h)

end
end InducedFunctionInclusion
end ChangeOfWeight
end
end
section

open ChangeOfWeight Classicality CategoryTheory ChangeOfWeight.IwahoriHeckeAction

noncomputable section
namespace ChangeOfWeight
namespace InducedFunctionInclusion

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

theorem inducedCochainInclusion_d (n k j : ℕ) (v) :
    inducedCochainInclusion 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι n k (j + 1)
      ((cyC 𝒜 ℬ (indRep P' (𝒳.F n) (largerLevelQuotientCoeff P' e' V' k))).d j v) =
    (cyC 𝒜 ℬ (indRep P (𝒳.F n) (filtrationQuotientCoeff P e V k))).d j (inducedCochainInclusion 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι n k j v) :=
  InducedCochainScalarMaps.cochainPostcomp_comm_d _ _ _ _ j v

include hP hP' in
def patchedComplexInclusion (n k : ℕ) : TowerKillingTransfer.AdditiveChainMap (𝔇'.D n (V'.q k)) (𝔇.D n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k))) where
  f j := ((ε n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k)) j).toAddMonoidHom.comp
    (inducedCochainInclusion 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι n k j)).comp (ε' n (V'.q k) j).symm.toAddMonoidHom
  comm j v := by
    obtain ⟨w, rfl⟩ := (ε' n (V'.q k) j).surjective v
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    rw [← hP'.dif, AddEquiv.symm_apply_apply, inducedCochainInclusion_d, hP.dif]

theorem patchedComplexInclusion_f (n k j : ℕ) (w) : (patchedComplexInclusion 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι 𝔇 φ ε 𝔇' φ' ε' hP hP' n k).f j w =
    ε n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k)) j (inducedCochainInclusion 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι n k j
      ((ε' n (V'.q k) j).symm w)) := rfl

theorem patchedComplexInclusion_injective (n k j : ℕ) :
    Function.Injective ((patchedComplexInclusion 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι 𝔇 φ ε 𝔇' φ' ε' hP hP' n k).f j) := by
  intro w w' h
  rw [patchedComplexInclusion_f, patchedComplexInclusion_f] at h
  exact (ε' n (V'.q k) j).symm.injective (inducedCochainInclusion_injective 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι n k j
    ((ε n _ j).injective h))

theorem induced_C_smul_apply {σ R₀ 𝒢₀ Γ₀ A₀ : Type} [CommRing R₀] [Group 𝒢₀] [Group Γ₀] [CommRing A₀] (Q : HeckeMonoidDatum Γ₀ 𝒢₀ σ)
    (F : ModuleCat.{0} A₀ ⥤ Rep.{0} R₀ Γ₀) (M : FiniteCoefficientModule A₀ Q.Δ) (r : R₀) (f : Ind Q F M) (g : 𝒢₀) :
    ((MvPolynomial.C r : MvPolynomial σ R₀) • f : IndS Q F M).1 g = r • (f : IndS Q F M).1 g := by
  show (indA Q F M (MvPolynomial.C r) f).1 g = _
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rfl

include hP' in
theorem symmS (n : ℕ) (a : FiniteCoefficientModule A Δ') (j : ℕ) (c : MvPolynomial Tp' (R n)) (v) :
    (ε' n a j).symm (φ' n c • v) = c • (ε' n a j).symm v :=
  (ε' n a j).injective (by rw [hP'.lin, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply])

theorem patchedComplexInclusion_C_smul (n k j : ℕ) (r : R n) (w) :
    (patchedComplexInclusion 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι 𝔇 φ ε 𝔇' φ' ε' hP hP' n k).f j
      (φ' n (MvPolynomial.C r) • w) =
    φ n (MvPolynomial.C r) • (patchedComplexInclusion 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι 𝔇 φ ε 𝔇' φ' ε' hP hP' n k).f j w := by
  rw [patchedComplexInclusion_f, patchedComplexInclusion_f, symmS 𝒳 P' 𝒜 ℬ e' 𝔇' φ' ε' hP', ← hP.lin]
  congr 1
  unfold inducedCochainInclusion
  refine InducedCochainScalarMaps.cochainPostcomp_smul _ _ _ _ j _ _ (fun v => Subtype.ext (funext fun g => ?_)) _
  refine (congrArg (fm (𝒳.F n) _) (induced_C_smul_apply P' (𝒳.F n) _ r v g)).trans ?_
  refine (LinearMap.map_smul _ _ _).trans ?_
  exact (induced_C_smul_apply P (𝒳.F n) (filtrationQuotientCoeff P e V k) r (inducedQuotientInclusion 𝒳 P P' e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM n k v) g).symm

end
end InducedFunctionInclusion
end ChangeOfWeight
end
end
section

open ChangeOfWeight Classicality CategoryTheory

noncomputable section
namespace ChangeOfWeight
namespace InducedFunctionInclusion

section
variable {A R Γ 𝒢 Tp Tp' Gp : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [Group Gp]
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) [F.Additive] (P : HeckeMonoidDatum Γ 𝒢 Tp) (P' : HeckeMonoidDatum Γ 𝒢 Tp') (M : FiniteCoefficientModule A P.Δ)
  (act' : 𝒢 → Module.End A M.X) (gI : 𝒢 ≃* Gp) (ψ : Gp → Module.End A M.X) (c0 : A)

open Classical in
theorem hecke_finsum_invariant (hPK : ∀ g ∈ P.K, g ∈ P'.K) (hPa : ∀ k (h : k ∈ P.K) x, M.act ⟨k, P.le k h⟩ x = act' k x)
    (hmul : ∀ a b, a ∈ P'.K → b ∈ P'.K → act' (a * b) = act' a * act' b)
    (hψ : ∀ h, ψ (gI h) = if h ∈ P'.K then c0 • act' h else 0)
    (hfin : {c : 𝒢 ⧸ P.K | c.out ∈ P'.K}.Finite) (f : IndS P F M) (k : 𝒢) (hk : k ∈ P'.K) (g : 𝒢) :
    fm F (act' k) (∑ᶠ c : 𝒢 ⧸ P.K, fm F (ψ (gI c.out)) (f.1 (g * k * c.out))) =
      ∑ᶠ c : 𝒢 ⧸ P.K, fm F (ψ (gI c.out)) (f.1 (g * c.out)) := by
  classical
  have hz : ∀ c : 𝒢 ⧸ P.K, c.out ∉ P'.K → ψ (gI c.out) = 0 := fun c hc => by rw [hψ, if_neg hc]
  rw [map_finsum (fm F (act' k)) (hfin.subset fun c hc => by
    by_contra h
    exact hc (by simp only; rw [hz c h, fmZero]))]
  conv_rhs => rw [← finsum_comp_equiv (MulAction.toPerm k : Equiv.Perm (𝒢 ⧸ P.K))]
  refine finsum_congr fun c => ?_
  set c' : 𝒢 ⧸ P.K := (MulAction.toPerm k : Equiv.Perm (𝒢 ⧸ P.K)) c with hc'
  have hc'e : (QuotientGroup.mk (k * c.out) : 𝒢 ⧸ P.K) = QuotientGroup.mk c'.out := by
    rw [QuotientGroup.out_eq', hc', MulAction.toPerm_apply]
    conv_rhs => rw [← QuotientGroup.out_eq' c]
    rfl
  rw [QuotientGroup.eq] at hc'e
  set p := (k * c.out)⁻¹ * c'.out with hp
  have ep : c'.out = k * c.out * p := by rw [hp]; group
  have hpK : p ∈ P'.K := hPK p hc'e
  by_cases hin : c.out ∈ P'.K
  · have hin' : c'.out ∈ P'.K := by rw [ep]; exact P'.K.mul_mem (P'.K.mul_mem hk hin) hpK
    rw [hψ, if_pos hin, hψ, if_pos hin', ← f.2 p hc'e (g * k * c.out), functorMap_comp₂, functorMap_comp₂]
    rw [show g * c'.out = g * k * c.out * p by rw [ep]; group]
    refine functorMap_congr F _ _ (LinearMap.ext fun x => ?_) _
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.map_smul]
    rw [ep, hmul _ _ (P'.K.mul_mem hk hin) hpK, hmul _ _ hk hin, Module.End.mul_apply, Module.End.mul_apply,
      hPa p hc'e]
  · have hin' : c'.out ∉ P'.K := fun h => hin (by
      have : c.out = k⁻¹ * c'.out * p⁻¹ := by rw [ep]; group
      rw [this]; exact P'.K.mul_mem (P'.K.mul_mem (P'.K.inv_mem hk) h) (P'.K.inv_mem hpK))
    rw [hz c hin, hz c' hin', fmZero, fmZero, map_zero]

end
end InducedFunctionInclusion
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriDoubleCosetFiniteness

theorem int_neg {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ} {X : Matrix (Fin m) (Fin m) K}
    (hX : hasIntegralEntries₂ L m X) : hasIntegralEntries₂ L m (-X) := fun a b => by
  rw [Matrix.neg_apply]; exact L.O.neg_mem (hX a b)

theorem coset_eq {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ} (h : GL (Fin m) K) (a : ℕ)
    (ha1 : hasIntegralEntries₂ L m ((L.ϖ : K) ^ a • (h : Matrix (Fin m) (Fin m) K)))
    (ha2 : hasIntegralEntries₂ L m ((L.ϖ : K) ^ a • ((h⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)))
    {k k' : GL (Fin m) K} (hk : k ∈ iwahoriSubgroup L m) (hk' : k' ∈ iwahoriSubgroup L m)
    (hdg : ∀ i j, residueDigitChoice L (2 * a + 1) ((k : Matrix (Fin m) (Fin m) K) i j) =
      residueDigitChoice L (2 * a + 1) ((k' : Matrix (Fin m) (Fin m) K) i j)) :
    (QuotientGroup.mk (k * h) : GL (Fin m) K ⧸ iwahoriSubgroup L m) = QuotientGroup.mk (k' * h) := by
  have h0 : (L.ϖ : K) ≠ 0 := L.ϖ.ne_zero
  have hN : ((L.ϖ : K) ^ (2 * a + 1)) ≠ 0 := pow_ne_zero _ h0
  have hX : ∃ X, hasIntegralEntries₂ L m X ∧ (k' : Matrix (Fin m) (Fin m) K) - k = (L.ϖ : K) ^ (2 * a + 1) • X := by
    refine ⟨Matrix.of fun i j => ((k' : Matrix (Fin m) (Fin m) K) i j - (k : Matrix (Fin m) (Fin m) K) i j) *
      ((L.ϖ : K) ^ (2 * a + 1))⁻¹, fun i j => ?_, ?_⟩
    · obtain ⟨y, hy, e⟩ := residueDigitChoice_eq L (N := 2 * a + 1) (hk.1.1 i j)
      obtain ⟨y', hy', e'⟩ := residueDigitChoice_eq L (N := 2 * a + 1) (hk'.1.1 i j)
      rw [hdg i j] at e
      have hh : (k' : Matrix (Fin m) (Fin m) K) i j - (k : Matrix (Fin m) (Fin m) K) i j =
          (L.ϖ : K) ^ (2 * a + 1) * (y' - y) := by linear_combination e' - e
      rw [Matrix.of_apply, hh, mul_comm, inv_mul_cancel_left₀ hN]
      exact L.O.sub_mem hy' hy
    · ext i j
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ hN, mul_one]
  obtain ⟨X, hXi, hd⟩ := hX
  have hd' : (k : Matrix (Fin m) (Fin m) K) - k' = (L.ϖ : K) ^ (2 * a + 1) • (-X) := by
    rw [← neg_sub, hd, smul_neg]
  have u1 := conj_unit L h (k⁻¹ * k') a (diff_unit L hd)
  have u2 := conj_unit L h (k'⁻¹ * k) a (diff_unit L hd')
  rw [QuotientGroup.eq]
  have e : (k * h)⁻¹ * (k' * h) = h⁻¹ * (k⁻¹ * k') * h := by group
  have e2 : (h⁻¹ * (k⁻¹ * k') * h)⁻¹ = h⁻¹ * (k'⁻¹ * k) * h := by group
  rw [e]
  refine mem_iwahoriSubgroup_of_eq_one_add_smul L ?_ ?_ u1 (by rw [e2]; exact u2)
  · exact hasIntegralEntries_mul₂ L m (hasIntegralEntries_mul₂ L m ha2 (hasIntegralEntries_mul₂ L m hk.1.2 hXi)) ha1
  · exact hasIntegralEntries_mul₂ L m (hasIntegralEntries_mul₂ L m ha2 (hasIntegralEntries_mul₂ L m hk'.1.2 (int_neg L hXi))) ha1

theorem iwahori_doubleCoset_finite_holds : ChangeOfWeight.IwahoriHeckeAction.IwahoriDoubleCosetFinite := by
  intro K _ L m h
  obtain ⟨a, ha1, ha2⟩ := exists_pow_smul_integral_and_inv_integral L h
  have : Finite (truncatedResidueSums L (2 * a + 1)) := (truncatedResidueSums_finite L _).to_subtype
  let dg : iwahoriSubgroup L m → (Fin m → Fin m → truncatedResidueSums L (2 * a + 1)) := fun k i j =>
    ⟨residueDigitChoice L (2 * a + 1) (((k : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i j), residueDigitChoice_mem L (k.2.1.1 i j)⟩
  have : Nonempty (iwahoriSubgroup L m) := ⟨1⟩
  refine (Set.finite_range fun c => (QuotientGroup.mk (((Function.invFun dg c : iwahoriSubgroup L m) : GL (Fin m) K) * h) :
    GL (Fin m) K ⧸ iwahoriSubgroup L m)).subset ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨dg k, ?_⟩
  have hk : dg (Function.invFun dg (dg k)) = dg k := Function.invFun_eq ⟨k, rfl⟩
  exact coset_eq L h a ha1 ha2 (Function.invFun dg (dg k)).2 k.2
    (fun i j => congrArg Subtype.val (congrFun (congrFun hk i) j))

end IwahoriDoubleCosetFiniteness
end ChangeOfWeight

end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace InducedFunctionInclusion

theorem iwahori_coset_eq_of_residueDigitChoice {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ} {k k' : GL (Fin m) K} (hk : k ∈ integralGL₂ L m)
    (hk' : k' ∈ integralGL₂ L m)
    (hdg : ∀ i j, IwahoriDoubleCosetFiniteness.residueDigitChoice L 1 ((k : Matrix (Fin m) (Fin m) K) i j) =
      IwahoriDoubleCosetFiniteness.residueDigitChoice L 1 ((k' : Matrix (Fin m) (Fin m) K) i j)) :
    (QuotientGroup.mk k : GL (Fin m) K ⧸ iwahoriSubgroup L m) = QuotientGroup.mk k' := by
  have h0 : (L.ϖ : K) ≠ 0 := L.ϖ.ne_zero
  have hX : ∃ X, hasIntegralEntries₂ L m X ∧ (k' : Matrix (Fin m) (Fin m) K) - k = (L.ϖ : K) ^ 1 • X := by
    refine ⟨Matrix.of fun i j => ((k' : Matrix (Fin m) (Fin m) K) i j - (k : Matrix (Fin m) (Fin m) K) i j) *
      (L.ϖ : K)⁻¹, fun i j => ?_, ?_⟩
    · obtain ⟨y, hy, e⟩ := IwahoriDoubleCosetFiniteness.residueDigitChoice_eq L (N := 1) (hk.1 i j)
      obtain ⟨y', hy', e'⟩ := IwahoriDoubleCosetFiniteness.residueDigitChoice_eq L (N := 1) (hk'.1 i j)
      rw [hdg i j] at e
      have hh : (k' : Matrix (Fin m) (Fin m) K) i j - (k : Matrix (Fin m) (Fin m) K) i j =
          (L.ϖ : K) * (y' - y) := by linear_combination e' - e
      rw [Matrix.of_apply, hh, mul_comm, inv_mul_cancel_left₀ h0]
      exact L.O.sub_mem hy' hy
    · ext i j
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, pow_one]
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ h0, mul_one]
  obtain ⟨X, hXi, hd⟩ := hX
  have hd' : (k : Matrix (Fin m) (Fin m) K) - k' = (L.ϖ : K) ^ 1 • (-X) := by
    rw [← neg_sub, hd, smul_neg]
  have u1 := IwahoriDoubleCosetFiniteness.diff_unit L hd
  have u2 := IwahoriDoubleCosetFiniteness.diff_unit L hd'
  rw [pow_one] at u1 u2
  rw [QuotientGroup.eq]
  have e2 : (k⁻¹ * k')⁻¹ = k'⁻¹ * k := by group
  refine IwahoriDoubleCosetFiniteness.mem_iwahoriSubgroup_of_eq_one_add_smul L (hasIntegralEntries_mul₂ L m hk.2 hXi) (hasIntegralEntries_mul₂ L m hk'.2 (IwahoriDoubleCosetFiniteness.int_neg L hXi)) u1 (by rw [e2]; exact u2)

theorem finite_iwahori_cosets_of_kmax {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ) :
    {q : GL (Fin m) K ⧸ iwahoriSubgroup L m | ∃ g ∈ integralGL₂ L m, q = QuotientGroup.mk g}.Finite := by
  have : Finite (IwahoriDoubleCosetFiniteness.truncatedResidueSums L 1) := (IwahoriDoubleCosetFiniteness.truncatedResidueSums_finite L _).to_subtype
  let dg : integralGL₂ L m → (Fin m → Fin m → IwahoriDoubleCosetFiniteness.truncatedResidueSums L 1) := fun k i j =>
    ⟨IwahoriDoubleCosetFiniteness.residueDigitChoice L 1 (((k : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i j), IwahoriDoubleCosetFiniteness.residueDigitChoice_mem L (k.2.1 i j)⟩
  have : Nonempty (integralGL₂ L m) := ⟨1⟩
  refine (Set.finite_range fun c => (QuotientGroup.mk ((Function.invFun dg c : integralGL₂ L m) : GL (Fin m) K) :
    GL (Fin m) K ⧸ iwahoriSubgroup L m)).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨dg ⟨g, hg⟩, ?_⟩
  have hk : dg (Function.invFun dg (dg ⟨g, hg⟩)) = dg ⟨g, hg⟩ := Function.invFun_eq ⟨⟨g, hg⟩, rfl⟩
  exact iwahori_coset_eq_of_residueDigitChoice L (Function.invFun dg (dg ⟨g, hg⟩)).2 hg
    (fun i j => congrArg Subtype.val (congrFun (congrFun hk i) j))

end InducedFunctionInclusion
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace InducedFunctionInclusion

section
variable {𝒢 : Type} [Group 𝒢] {m : ℕ} {Pl : Type} {K : Pl → Type} [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v))
  (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v))

def isIwahoriOutside (D : Finset Pl) (g : 𝒢) : Prop := (∀ w, ω g w ∈ integralGL₂ (L w) m) ∧ ∀ w, w ∉ D → ω g w ∈ iwahoriSubgroup (L w) m

theorem isIwahoriOutside_mul_iwahori_iff {D : Finset Pl} {k₁ k₂ : 𝒢} (h₁ : ∀ w, ω k₁ w ∈ iwahoriSubgroup (L w) m) (h₂ : ∀ w, ω k₂ w ∈ iwahoriSubgroup (L w) m)
    (g : 𝒢) : isIwahoriOutside L ω D (k₁ * g * k₂) ↔ isIwahoriOutside L ω D g := by
  simp only [isIwahoriOutside, map_mul, Pi.mul_apply]
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨fun w => ?_, fun w hw => ?_⟩
    · have := (integralGL₂ (L w) m).mul_mem ((integralGL₂ (L w) m).mul_mem ((integralGL₂ (L w) m).inv_mem (h₁ w).1) (ha w))
        ((integralGL₂ (L w) m).inv_mem (h₂ w).1)
      simpa [mul_assoc] using this
    · have := (iwahoriSubgroup (L w) m).mul_mem ((iwahoriSubgroup (L w) m).mul_mem ((iwahoriSubgroup (L w) m).inv_mem (h₁ w)) (hb w hw))
        ((iwahoriSubgroup (L w) m).inv_mem (h₂ w))
      simpa [mul_assoc] using this
  · rintro ⟨ha, hb⟩
    exact ⟨fun w => (integralGL₂ (L w) m).mul_mem ((integralGL₂ (L w) m).mul_mem (h₁ w).1 (ha w)) (h₂ w).1,
      fun w hw => (iwahoriSubgroup (L w) m).mul_mem ((iwahoriSubgroup (L w) m).mul_mem (h₁ w) (hb w hw)) (h₂ w)⟩

theorem isIwahoriOutside_insert_of_mul [DecidableEq Pl] {D : Finset Pl} {v : Pl} (x g : 𝒢) (hx : isIwahoriOutside L ω {v} x)
    (hy : isIwahoriOutside L ω D (x⁻¹ * g)) : isIwahoriOutside L ω (insert v D) g := by
  have e : g = x * (x⁻¹ * g) := by group
  rw [e]
  simp only [isIwahoriOutside, map_mul, Pi.mul_apply] at hx hy ⊢
  refine ⟨fun w => (integralGL₂ (L w) m).mul_mem (hx.1 w) (hy.1 w), fun w hw => ?_⟩
  rw [Finset.mem_insert, not_or] at hw
  exact (iwahoriSubgroup (L w) m).mul_mem (hx.2 w (by simpa using hw.1)) (hy.2 w hw.2)

variable {Gp : Type} [Group Gp] (gI : 𝒢 ≃* Gp) (IwG : Subgroup Gp)

theorem cos_fin [Finite Pl] (hIw : ∀ x, gI x ∈ IwG ↔ ∀ v, ω x v ∈ iwahoriSubgroup (L v) m) (D : Finset Pl) :
    {x : Gp ⧸ IwG | isIwahoriOutside L ω D (gI.symm x.out)}.Finite := by
  let F : Gp ⧸ IwG → ∀ v, GL (Fin m) (K v) ⧸ iwahoriSubgroup (L v) m := fun x v => QuotientGroup.mk (ω (gI.symm x.out) v)
  have hF : Function.Injective F := by
    intro x y hxy
    rw [← Quotient.out_eq x, ← Quotient.out_eq y]
    show (QuotientGroup.mk x.out : Gp ⧸ IwG) = QuotientGroup.mk y.out
    rw [QuotientGroup.eq]
    have : x.out⁻¹ * y.out = gI ((gI.symm x.out)⁻¹ * gI.symm y.out) := by simp
    rw [this, hIw]
    intro v
    have := congrFun hxy v
    simp only [F] at this
    rw [QuotientGroup.eq] at this
    simpa using this
  have hs := Set.Finite.pi (t := fun v => {q : GL (Fin m) (K v) ⧸ iwahoriSubgroup (L v) m | ∃ g ∈ integralGL₂ (L v) m,
    q = QuotientGroup.mk g}) fun v => finite_iwahori_cosets_of_kmax (L v) m
  refine (hs.preimage hF.injOn).subset fun x hx => ?_
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
  exact fun v => ⟨_, hx.1 v, rfl⟩

end
end InducedFunctionInclusion
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements ChangeOfWeight.IwahoriHeckeAction

noncomputable section
namespace ChangeOfWeight
namespace InducedFunctionInclusion

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) {𝒢 : Type}
  [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)
  {m : ℕ} {Pl : Type} {K : Pl → Type} [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v)) (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v))

open Classical in
def iwahoriOutsideKernel (a : A) (D : Finset Pl) : 𝒢 → A := fun g => if isIwahoriOutside L ω D g then a ^ D.card else 0

theorem quotientActionEnd_congr {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (g g' : Mi) (e : (g : 𝒢) = g') :
    quotientActionEnd V Mi ac hW g = quotientActionEnd V Mi ac hW g' := by
  rw [Subtype.ext e]

theorem quotientActionEnd_mul₂ {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (g g' : Mi) :
    quotientActionEnd V Mi ac hW (g * g') = (quotientActionEnd V Mi ac hW g).comp (quotientActionEnd V Mi ac hW g') := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  simp only [quotientActionEnd, map_mul]
  rfl

variable {𝔇 gI V Mi ac L ω}

theorem one_mul_mem_of_isIwahoriOutside (hMi : ∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v))) {D : Finset Pl} {g : 𝒢}
    (h : isIwahoriOutside L ω D g) : 1 * g ∈ Mi := by
  rw [one_mul, hMi]; exact fun v => (h.1 v).1

theorem psiK_kapD_of_isIwahoriOutside (hMi : ∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v))) {W : Pk.OpenStableSubmodule V}
    (hW : IsStableOpenSubmodule V Mi ac W) (a : A) (D : Finset Pl) (y : 𝔇.Gp) (h : isIwahoriOutside L ω D (gI.symm y)) :
    quotientHeckeKernel 𝔇 gI V Mi ac hW (iwahoriOutsideKernel L ω a D) 1 y = a ^ D.card • quotientActionEnd V Mi ac hW ⟨_, one_mul_mem_of_isIwahoriOutside hMi h⟩ := by
  unfold quotientHeckeKernel
  rw [dif_pos (one_mul_mem_of_isIwahoriOutside hMi h)]
  unfold iwahoriOutsideKernel
  rw [if_pos h]

theorem psiK_kapD_of_not_isIwahoriOutside {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (a : A) (D : Finset Pl) (y : 𝔇.Gp)
    (h : ¬ isIwahoriOutside L ω D (gI.symm y)) : quotientHeckeKernel 𝔇 gI V Mi ac hW (iwahoriOutsideKernel L ω a D) 1 y = 0 := by
  unfold quotientHeckeKernel
  split_ifs
  · unfold iwahoriOutsideKernel; rw [if_neg h, zero_smul]
  · rfl

theorem okK_kapD [Finite Pl] (hMi : ∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v)))
    (hIw : ∀ x, gI x ∈ 𝔇.IwG ↔ ∀ v, ω x v ∈ iwahoriSubgroup (L v) m)
    (hcl : ∀ k : Δ, 𝔇.cls k = 1 → ∀ (g : Mi), (g : 𝒢) = gI.symm (𝔇.emb k) → ∀ x, ac g x = V.act k x)
    {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (a : A) (D : Finset Pl) : OkK 𝔇 gI V Mi ac hW (iwahoriOutsideKernel L ω a D) 1 := by
  refine ⟨fun k k' g hk hk' => ?_, ?_⟩
  · have h1 : ∀ w, ω (gI.symm (𝔇.emb k)) w ∈ iwahoriSubgroup (L w) m := (hIw _).1 (by simpa using 𝔇.iwahori_emb_mem k hk)
    have h2 : ∀ w, ω (gI.symm (𝔇.emb k')) w ∈ iwahoriSubgroup (L w) m := (hIw _).1 (by simpa using 𝔇.iwahori_emb_mem k' hk')
    have e : gI.symm (𝔇.emb k * g * 𝔇.emb k') = gI.symm (𝔇.emb k) * gI.symm g * gI.symm (𝔇.emb k') := by simp
    by_cases hs : isIwahoriOutside L ω D (gI.symm g)
    · have hs' : isIwahoriOutside L ω D (gI.symm (𝔇.emb k * g * 𝔇.emb k')) := by rw [e, isIwahoriOutside_mul_iwahori_iff L ω h1 h2]; exact hs
      rw [psiK_kapD_of_isIwahoriOutside hMi hW a D _ hs', psiK_kapD_of_isIwahoriOutside hMi hW a D _ hs]
      have m1 : gI.symm (𝔇.emb k) ∈ Mi := by
        rw [hMi]; exact fun v => (h1 v).1.1
      have m2 : gI.symm (𝔇.emb k') ∈ Mi := by
        rw [hMi]; exact fun v => (h2 v).1.1
      have m3 : gI.symm g ∈ Mi := by simpa using one_mul_mem_of_isIwahoriOutside hMi hs
      rw [quotientActionEnd_congr V Mi ac hW ⟨_, one_mul_mem_of_isIwahoriOutside hMi hs'⟩ (⟨_, m1⟩ * ⟨_, m3⟩ * ⟨_, m2⟩) (by simp [e]), quotientActionEnd_mul₂, quotientActionEnd_mul₂]
      refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
      show (a ^ D.card • Submodule.Quotient.mk (ac ⟨_, m1⟩ (ac ⟨_, m3⟩ (ac ⟨_, m2⟩ x))) : V.X ⧸ W.1) =
        Submodule.mapQ W.1 W.1 (V.act k) (fun v hv => W.2.2 k v hv)
          (a ^ D.card • Submodule.Quotient.mk (ac ⟨1 * gI.symm g, one_mul_mem_of_isIwahoriOutside hMi hs⟩ (V.act k' x)))
      have e1 : (⟨1 * gI.symm g, one_mul_mem_of_isIwahoriOutside hMi hs⟩ : Mi) = ⟨_, m3⟩ := Subtype.ext (one_mul _)
      rw [e1, ← hcl k' hk' ⟨_, m2⟩ rfl, LinearMap.map_smul, Submodule.mapQ_apply, ← hcl k hk ⟨_, m1⟩ rfl]
    · have hs' : ¬ isIwahoriOutside L ω D (gI.symm (𝔇.emb k * g * 𝔇.emb k')) := by rw [e, isIwahoriOutside_mul_iwahori_iff L ω h1 h2]; exact hs
      rw [psiK_kapD_of_not_isIwahoriOutside hW a D _ hs', psiK_kapD_of_not_isIwahoriOutside hW a D _ hs, LinearMap.zero_comp, LinearMap.comp_zero]
  · refine (cos_fin L ω gI 𝔇.IwG hIw D).subset fun x hx => ?_
    by_contra h
    exact hx (psiK_kapD_of_not_isIwahoriOutside hW a D _ h)

end
end InducedFunctionInclusion
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements ChangeOfWeight.IwahoriHeckeAction

noncomputable section
namespace ChangeOfWeight
namespace InducedFunctionInclusion

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} {𝔇 : PatchedFunctor A Δ Tp U} {𝒢 : Type}
  [Group 𝒢] {gI : 𝒢 ≃* 𝔇.Gp} {V : ProfiniteCoefficientModule A Δ} {Mi : Submonoid 𝒢} {ac : Mi →* Module.End A V.X}
  {m : ℕ} {Pl : Type} {K : Pl → Type} [∀ v, Field (K v)] {L : ∀ v, DiscretelyValuedFieldData (K v)} {ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)}

theorem key_cos [DecidableEq Pl] {D : Finset Pl} {v : Pl}
    (hv : v ∉ D) (h : 𝒢) (c : 𝒢) (hx : isIwahoriOutside L ω {v} c) (hy : isIwahoriOutside L ω D (c⁻¹ * h)) :
    ∀ w, ω (c⁻¹ * ω.symm (Pi.mulSingle v (ω h v))) w ∈ iwahoriSubgroup (L w) m := by
  intro w
  rw [map_mul, map_inv, MulEquiv.apply_symm_apply, Pi.mul_apply, Pi.inv_apply]
  by_cases hw : w = v
  · subst hw
    rw [Pi.mulSingle_eq_same]
    have := hy.2 w hv
    rwa [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply] at this
  · rw [Pi.mulSingle_eq_of_ne hw, mul_one]
    exact (iwahoriSubgroup (L w) m).inv_mem (hx.2 w (by simpa using hw))

theorem psiK_kapD_eq_finsum_comp [DecidableEq Pl] (hMi : ∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v)))
    (hIw : ∀ x, gI x ∈ 𝔇.IwG ↔ ∀ v, ω x v ∈ iwahoriSubgroup (L v) m) {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (a : A)
    {D : Finset Pl} {v : Pl} (hv : v ∉ D) (g : 𝔇.Gp) :
    quotientHeckeKernel 𝔇 gI V Mi ac hW (iwahoriOutsideKernel L ω a (insert v D)) 1 g = ∑ᶠ x : 𝔇.Gp ⧸ 𝔇.IwG,
      (quotientHeckeKernel 𝔇 gI V Mi ac hW (iwahoriOutsideKernel L ω a {v}) 1 x.out).comp (quotientHeckeKernel 𝔇 gI V Mi ac hW (iwahoriOutsideKernel L ω a D) 1 (x.out⁻¹ * g)) := by
  set h := gI.symm g with hh
  let c0 : 𝒢 := ω.symm (Pi.mulSingle v (ω h v))
  have hsym : ∀ x : 𝔇.Gp ⧸ 𝔇.IwG, gI.symm (x.out⁻¹ * g) = (gI.symm x.out)⁻¹ * h := fun x => by simp [hh]
  have key : ∀ x : 𝔇.Gp ⧸ 𝔇.IwG, isIwahoriOutside L ω {v} (gI.symm x.out) → isIwahoriOutside L ω D (gI.symm (x.out⁻¹ * g)) →
      x = QuotientGroup.mk (gI c0) := fun x hx hy => by
    rw [hsym] at hy
    rw [← QuotientGroup.out_eq' x, QuotientGroup.eq]
    have e : x.out⁻¹ * gI c0 = gI ((gI.symm x.out)⁻¹ * c0) := by simp
    rw [e, hIw]
    exact key_cos hv h _ hx hy
  have zero_of : ∀ x : 𝔇.Gp ⧸ 𝔇.IwG, ¬ (isIwahoriOutside L ω {v} (gI.symm x.out) ∧ isIwahoriOutside L ω D (gI.symm (x.out⁻¹ * g))) →
      (quotientHeckeKernel 𝔇 gI V Mi ac hW (iwahoriOutsideKernel L ω a {v}) 1 x.out).comp (quotientHeckeKernel 𝔇 gI V Mi ac hW (iwahoriOutsideKernel L ω a D) 1 (x.out⁻¹ * g)) = 0 :=
    fun x hn => by
      by_cases h1 : isIwahoriOutside L ω {v} (gI.symm x.out)
      · rw [psiK_kapD_of_not_isIwahoriOutside hW a D _ fun h2 => hn ⟨h1, h2⟩, LinearMap.comp_zero]
      · rw [psiK_kapD_of_not_isIwahoriOutside hW a {v} _ h1, LinearMap.zero_comp]
  rw [finsum_eq_single _ (QuotientGroup.mk (gI c0) : 𝔇.Gp ⧸ 𝔇.IwG) (fun x hx => zero_of x fun hb => hx (key x hb.1 hb.2))]
  set x0 : 𝔇.Gp ⧸ 𝔇.IwG := QuotientGroup.mk (gI c0) with hx0
  set c := gI.symm x0.out with hc
  have hk : ∀ w, ω (c0⁻¹ * c) w ∈ iwahoriSubgroup (L w) m := by
    rw [← hIw]
    have : (QuotientGroup.mk (gI c0) : 𝔇.Gp ⧸ 𝔇.IwG) = QuotientGroup.mk x0.out := by rw [QuotientGroup.out_eq']
    rw [QuotientGroup.eq] at this
    simpa [hc] using this
  have hk' : ∀ w, ω (c0⁻¹ * c)⁻¹ w ∈ iwahoriSubgroup (L w) m := fun w => by
    rw [map_inv, Pi.inv_apply]; exact (iwahoriSubgroup (L w) m).inv_mem (hk w)
  have h1w : ∀ w, ω (1 : 𝒢) w ∈ iwahoriSubgroup (L w) m := fun w => by simp [(iwahoriSubgroup (L w) m).one_mem]
  have ec : c = 1 * c0 * (c0⁻¹ * c) := by group
  have ec' : c⁻¹ * h = (c0⁻¹ * c)⁻¹ * (c0⁻¹ * h) * 1 := by group
  have iffv : isIwahoriOutside L ω {v} c ↔ isIwahoriOutside L ω {v} c0 := by rw [ec, isIwahoriOutside_mul_iwahori_iff L ω h1w hk]
  have iffD : isIwahoriOutside L ω D (c⁻¹ * h) ↔ isIwahoriOutside L ω D (c0⁻¹ * h) := by rw [ec', isIwahoriOutside_mul_iwahori_iff L ω hk' h1w]
  by_cases hs : isIwahoriOutside L ω (insert v D) h
  · have hc0 : isIwahoriOutside L ω {v} c0 := by
      refine ⟨fun w => ?_, fun w hw => ?_⟩
      · simp only [c0, MulEquiv.apply_symm_apply]
        by_cases hw : w = v
        · subst hw; rw [Pi.mulSingle_eq_same]; exact hs.1 w
        · rw [Pi.mulSingle_eq_of_ne hw]; exact (integralGL₂ (L w) m).one_mem
      · simp only [c0, MulEquiv.apply_symm_apply]
        rw [Pi.mulSingle_eq_of_ne (by simpa using hw)]; exact (iwahoriSubgroup (L w) m).one_mem
    have hd0 : isIwahoriOutside L ω D (c0⁻¹ * h) := by
      refine ⟨fun w => ?_, fun w hw => ?_⟩ <;>
      · simp only [c0, map_mul, map_inv, MulEquiv.apply_symm_apply, Pi.mul_apply, Pi.inv_apply]
        by_cases hw' : w = v
        · subst hw'; rw [Pi.mulSingle_eq_same, inv_mul_cancel]
          first | exact (integralGL₂ (L w) m).one_mem | exact (iwahoriSubgroup (L w) m).one_mem
        · rw [Pi.mulSingle_eq_of_ne hw', inv_one, one_mul]
          first | exact hs.1 w | exact hs.2 w (by rw [Finset.mem_insert, not_or]; exact ⟨hw', hw⟩)
    have hcv : isIwahoriOutside L ω {v} (gI.symm x0.out) := iffv.2 hc0
    have hcD : isIwahoriOutside L ω D (gI.symm (x0.out⁻¹ * g)) := by rw [hsym]; exact iffD.2 hd0
    rw [psiK_kapD_of_isIwahoriOutside hMi hW a _ g hs, psiK_kapD_of_isIwahoriOutside hMi hW a _ _ hcv, psiK_kapD_of_isIwahoriOutside hMi hW a _ _ hcD, LinearMap.smul_comp,
      LinearMap.comp_smul, smul_smul, ← quotientActionEnd_mul₂]
    congr 1
    · rw [Finset.card_insert_of_notMem hv, Finset.card_singleton]; ring
    · exact quotientActionEnd_congr V Mi ac hW _ _ (by simp [hsym, hh])
  · rw [psiK_kapD_of_not_isIwahoriOutside hW a _ g hs, zero_of]
    rintro ⟨h1, h2⟩
    rw [hsym] at h2
    exact hs (isIwahoriOutside_insert_of_mul L ω _ h h1 h2)

theorem hkF_kapD_insert [DecidableEq Pl] [Finite Pl]
    (hMi : ∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v)))
    (hIw : ∀ x, gI x ∈ 𝔇.IwG ↔ ∀ v, ω x v ∈ iwahoriSubgroup (L v) m)
    (hcl : ∀ k : Δ, 𝔇.cls k = 1 → ∀ (g : Mi), (g : 𝒢) = gI.symm (𝔇.emb k) → ∀ x, ac g x = V.act k x)
    {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (a : A) {D : Finset Pl} {v : Pl} (hv : v ∉ D) (n j : ℕ) (w) :
    hkF 𝔇 gI V Mi ac hW (iwahoriOutsideKernel L ω a (insert v D)) 1 n j w =
      hkF 𝔇 gI V Mi ac hW (iwahoriOutsideKernel L ω a {v}) 1 n j (hkF 𝔇 gI V Mi ac hW (iwahoriOutsideKernel L ω a D) 1 n j w) := by
  have o1 := okK_kapD hMi hIw hcl hW a (insert v D)
  have o2 := okK_kapD hMi hIw hcl hW a {v}
  have o3 := okK_kapD hMi hIw hcl hW a D
  unfold hkF
  rw [dif_pos o1, dif_pos o2, dif_pos o3]
  exact 𝔇.hk_conv n _ _ _ _ _ _ o2.1 o2.2 o3.1 o3.2 o1.1 o1.2 (psiK_kapD_eq_finsum_comp hMi hIw hW a hv) j w

end
end InducedFunctionInclusion
end ChangeOfWeight
end
end
section

open ChangeOfWeight Classicality CategoryTheory ChangeOfWeight.IwahoriHeckeAction EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace InducedFunctionInclusion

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

theorem filtration_succ_le₂ (k : ℕ) : FiltrationOpenSubmodule V (k + 1) ≤ FiltrationOpenSubmodule V k := V.anti (Nat.le_succ k)

theorem incA_naturality_filtration_succ (n k j : ℕ) (w) :
    (patchedComplexInclusion 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι 𝔇 φ ε 𝔇' φ' ε' hP hP' n k).f j
      ((𝔇'.map n (V'.tr k)).f j w) =
    (𝔇.map n (Pk.qHom V (filtration_succ_le₂ V k))).f j
      ((patchedComplexInclusion 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι 𝔇 φ ε 𝔇' φ' ε' hP hP' n (k + 1)).f j w) := by
  obtain ⟨X, rfl⟩ := (ε' n (V'.q (k + 1)) j).surjective w
  rw [patchedComplexInclusion_f, patchedComplexInclusion_f, ← hP'.nat, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, ← hP.nat]
  congr 1
  refine Subtype.ext (funext fun y => ?_)
  simp only [inducedCochainInclusion, coefficientChangeMap, cyM]
  erw [InducedCochainScalarMaps.cochainPostcomp_apply, IntegralDuality.Mor.pull_val, IntegralDuality.Mor.pull_val, InducedCochainScalarMaps.cochainPostcomp_apply]
  split_ifs
  · refine Subtype.ext (funext fun g => ?_)
    show fm (𝒳.F n) (evQuotient P P' e e' V V' ev hF k).symm.toLinearMap (fm (𝒳.F n) (V'.tr k).1 _) =
      fm (𝒳.F n) (Pk.qHom V (filtration_succ_le₂ V k)).1 (fm (𝒳.F n) (evQuotient P P' e e' V V' ev hF (k + 1)).symm.toLinearMap _)
    erw [functorMap_comp₂, functorMap_comp₂]
    exact functorMap_congr (𝒳.F n) ((evQuotient P P' e e' V V' ev hF k).symm.toLinearMap.comp (V'.tr k).1)
      ((Pk.qHom V (filtration_succ_le₂ V k)).1.comp (evQuotient P P' e e' V V' ev hF (k + 1)).symm.toLinearMap)
      (Submodule.linearMap_qext _ (LinearMap.ext fun y => rfl)) _
  · exact map_zero _

theorem exists_eq_incA_apply (hPK' : ∀ g ∈ P'.K, g ∈ P.K) (n k j : ℕ) (v : (𝔇.D n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k))).X j) :
    ∃ w, v = (patchedComplexInclusion 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι 𝔇 φ ε 𝔇' φ' ε' hP hP' n k).f j w := by
  obtain ⟨X, rfl⟩ := (ε n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k)) j).surjective v
  have hX : ∀ y, IsInvariantUnderLargerLevel (𝒳.F n) P P' (filtrationQuotientCoeff P e V k) (filtrationQuotientAction P e V Mi ac hacF k) (X.1 y) := fun y k0 hk0 g => by
    rw [functorMap_congr (𝒳.F n) _ ((filtrationQuotientCoeff P e V k).act ⟨k0, P.le k0 (hPK' k0 hk0)⟩)
      (LinearMap.ext fun x => (hPa_k P P' e V Mi ac hacF hPa0 hPK hKM k k0 (hPK' k0 hk0) x).symm)]
    exact (X.1 y).2 k0 (hPK' k0 hk0) g
  obtain ⟨W, hW⟩ := lift_coch (𝒳.F n) P P' (filtrationQuotientCoeff P e V k) (largerLevelQuotientCoeff P' e' V' k) (evQuotient P P' e e' V V' ev hF k)
    (filtrationQuotientAction P e V Mi ac hacF k) hPK (hPa_k P P' e V Mi ac hacF hPa0 hPK hKM k)
    (act_evQuotient_comm P P' e e' V V' ev Mi ac hF hacF hac' hKM k) hι 𝒜 ℬ j X hX
  refine ⟨ε' n (V'.q k) j W, ?_⟩
  rw [patchedComplexInclusion_f, AddEquiv.symm_apply_apply]
  exact congrArg _ hW.symm

variable {m : ℕ} {Pl : Type} [Fintype Pl] [DecidableEq Pl] {K : Pl → Type} [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v))
  (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)) (gI : 𝒢 ≃* 𝔇.Gp)
  (hMi : ∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v)))
  (hIw : ∀ x, gI x ∈ 𝔇.IwG ↔ ∀ v, ω x v ∈ iwahoriSubgroup (L v) m)
  (hcl : ∀ k : Δ, 𝔇.cls k = 1 → ∀ (g : Mi), (g : 𝒢) = gI.symm (𝔇.emb k) → ∀ x, ac g x = V.act k x)
  (hKi : ∀ g, g ∈ P.K ↔ ∀ v, ω g v ∈ iwahoriSubgroup (L v) m) (hKh : ∀ g, g ∈ P'.K ↔ ∀ v, ω g v ∈ integralGL₂ (L v) m)
  (hform : ∀ n a b ψ h hf j (v : (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j) y x,
      (show IndS P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom b) from ((ε n b j).symm (𝔇.hk n a b ψ h hf j (ε n a j v))).1 y).1 x =
        ∑ᶠ c : 𝒢 ⧸ P.K, fm (𝒳.F n) (ψ (gI c.out)) ((show IndS P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a) from v.1 y).1 (x * c.out)))

include hKh in
theorem isIwahoriOutside_univ_iff (g : 𝒢) : isIwahoriOutside L ω Finset.univ g ↔ g ∈ P'.K :=
  ⟨fun h => (hKh g).2 h.1, fun h => ⟨(hKh g).1 h, fun w hw => absurd (Finset.mem_univ w) hw⟩⟩

include hMi hKM hKh in
open Classical in
theorem psi_univ (k : ℕ) (a : A) (h : 𝒢) :
    quotientHeckeKernel 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hacF k) (iwahoriOutsideKernel L ω a Finset.univ) 1 (gI h) =
      if h ∈ P'.K then a ^ (Finset.univ : Finset Pl).card • filtrationQuotientAction P e V Mi ac hacF k h else 0 := by
  by_cases hh : h ∈ P'.K
  · rw [if_pos hh]
    have hs : isIwahoriOutside L ω Finset.univ (gI.symm (gI h)) := by
      rw [MulEquiv.symm_apply_apply]; exact (isIwahoriOutside_univ_iff P' L ω hKh h).2 hh
    have e1 : filtrationQuotientAction P e V Mi ac hacF k h = quotientActionEnd V Mi ac (stable_filtration_step V Mi ac hacF k) ⟨h, hKM h hh⟩ := dif_pos _
    rw [psiK_kapD_of_isIwahoriOutside hMi _ a _ _ hs, e1, quotientActionEnd_congr V Mi ac _ _ ⟨h, hKM h hh⟩ (by simp)]
    rfl
  · rw [if_neg hh]
    exact psiK_kapD_of_not_isIwahoriOutside _ a _ _ (by rw [MulEquiv.symm_apply_apply, isIwahoriOutside_univ_iff P' L ω hKh]; exact hh)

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
  (cos_fin L ω (MulEquiv.refl 𝒢) P.K (fun x => hKi x) Finset.univ).subset fun c hc =>
    (isIwahoriOutside_univ_iff P' L ω hKh _).2 hc

include hMi hIw hcl hKi hKh hform in
theorem exists_hkF_kapD_univ_eq_incA (a : A) (n k j : ℕ) (v : (𝔇.D n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k))).X j) :
    ∃ w, hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hacF k) (iwahoriOutsideKernel L ω a Finset.univ) 1 n j v =
      (patchedComplexInclusion 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι 𝔇 φ ε 𝔇' φ' ε' hP hP' n k).f j w := by
  haveI := 𝒳.add n
  obtain ⟨X, rfl⟩ := (ε n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k)) j).surjective v
  have o := okK_kapD hMi hIw hcl (stable_filtration_step V Mi ac hacF k) a Finset.univ
  have hv : hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hacF k) (iwahoriOutsideKernel L ω a Finset.univ) 1 n j (ε n _ j X) =
      𝔇.hk n _ _ _ o.1 o.2 j (ε n _ j X) := by unfold hkF; rw [dif_pos o]
  have hX : ∀ y, IsInvariantUnderLargerLevel (𝒳.F n) P P' (filtrationQuotientCoeff P e V k) (filtrationQuotientAction P e V Mi ac hacF k)
      (((ε n _ j).symm (𝔇.hk n _ _ _ o.1 o.2 j (ε n _ j X))).1 y) := fun y k0 hk0 g => by
    rw [hform n _ _ _ o.1 o.2 j X y (g * k0), hform n _ _ _ o.1 o.2 j X y g]
    exact hecke_finsum_invariant (𝒳.F n) P P' (filtrationQuotientCoeff P e V k) (filtrationQuotientAction P e V Mi ac hacF k) gI _ _ hPK
      (hPa_k P P' e V Mi ac hacF hPa0 hPK hKM k) (actQ_mul P P' e V Mi ac hacF hKM k)
      (psi_univ P P' e V Mi ac hacF hKM 𝔇 L ω gI hMi hKh k a) (fin_univ P P' L ω hKi hKh) (X.1 y) k0 hk0 g
  obtain ⟨W, hW⟩ := lift_coch (𝒳.F n) P P' (filtrationQuotientCoeff P e V k) (largerLevelQuotientCoeff P' e' V' k) (evQuotient P P' e e' V V' ev hF k)
    (filtrationQuotientAction P e V Mi ac hacF k) hPK (hPa_k P P' e V Mi ac hacF hPa0 hPK hKM k)
    (act_evQuotient_comm P P' e e' V V' ev Mi ac hF hacF hac' hKM k) hι 𝒜 ℬ j _ hX
  refine ⟨ε' n (V'.q k) j W, ?_⟩
  rw [patchedComplexInclusion_f, AddEquiv.symm_apply_apply, hv]
  exact ((ε n _ j).apply_symm_apply _).symm.trans (congrArg _ hW.symm)

end
end InducedFunctionInclusion
end ChangeOfWeight
end
end
section

open Classicality ChangeOfWeight.IwahoriHeckeAction ChangeOfWeight.PatchedChainMapClasses

noncomputable section
namespace ChangeOfWeight
namespace InducedFunctionInclusion

section
variable {U : Ultrafilter ℕ} {H H' : ℕ → Type} [∀ n, CommRing (H n)] [∀ n, CommRing (H' n)]
  {C : ∀ n, ℕ → NonnegCochainComplex (H n)} {C' : ∀ n, ℕ → NonnegCochainComplex (H' n)}
  (tr : ∀ n k, NonnegCochainMap (C n (k + 1)) (C n k)) (tr' : ∀ n k, NonnegCochainMap (C' n (k + 1)) (C' n k))
  (Φ : ∀ n k, AdditiveChainMap₂ (C n k) (C n k)) (inc : ∀ n k, TowerKillingTransfer.AdditiveChainMap (C' n k) (C n k)) (b : ∀ n, H n) (b' : ∀ n, H' n)

theorem rep_of (j : ℕ) (k : ℕ) (x : UPr U H fun n => (C n k).H j) :
    ∃ (z : ∀ n, (C n k).X j) (hz : ∀ n, z n ∈ LinearMap.ker ((C n k).d j)),
      x = Submodule.Quotient.mk (fun n => hcl _ j (z n) (hz n)) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have : ∀ n, ∃ (z : (C n k).X j) (hz : z ∈ LinearMap.ker ((C n k).d j)), hcl _ j z hz = w n := fun n => by
    obtain ⟨⟨z, hz⟩, e⟩ := Submodule.Quotient.mk_surjective _ (w n)
    exact ⟨z, hz, e⟩
  choose z hz hw using this
  exact ⟨z, hz, congrArg _ (funext fun n => (hw n).symm)⟩

include inc in
theorem inc_B (hinj : ∀ n k j, Function.Injective ((inc n k).f j))
    (him : ∀ n k j v, ∃ w, (Φ n k).1 j v = (inc n k).f j w) (n k j : ℕ) (v : (C n k).X j) (hv : v ∈ (C n k).B j)
    (w : (C' n k).X j) (hw : (Φ n k).1 j v = (inc n k).f j w) : w ∈ (C' n k).B j := by
  cases j with
  | zero =>
    have h0 : v = 0 := hv
    rw [h0, map_zero] at hw
    have : w = 0 := hinj n k 0 (by rw [← hw, map_zero])
    rw [this]; exact Submodule.zero_mem _
  | succ j =>
    obtain ⟨β, rfl⟩ := (hv : v ∈ LinearMap.range ((C n k).d j))
    obtain ⟨wβ, hβ⟩ := him n k j β
    have e : (inc n k).f (j + 1) w = (inc n k).f (j + 1) ((C' n k).d j wβ) := by
      rw [← hw, (inc n k).comm, ← hβ, (Φ n k).2]
    rw [hinj n k (j + 1) e]
    exact ⟨wβ, rfl⟩

theorem killPhi (hinj : ∀ n k j, Function.Injective ((inc n k).f j))
    (him : ∀ n k j v, ∃ w, (Φ n k).1 j v = (inc n k).f j w)
    (hΦ : ∀ n k j v, (tr n k).f j ((Φ n (k + 1)).1 j v) = (Φ n k).1 j ((tr n k).f j v))
    (hnat : ∀ n k j w, (inc n k).f j ((tr' n k).f j w) = (tr n k).f j ((inc n (k + 1)).f j w))
    (hsm : ∀ n k j w, (inc n k).f j (b' n • w) = b n • (inc n k).f j w) (j : ℕ)
    (hb : ∀ Y : ∀ k, UPr U H' (fun n => (C' n k).H j),
      (∀ k, upMap U (fun n => (tr' n k).hmap j) (Y (k + 1)) = Y k) → ∀ k, b' • Y k = 0)
    (ξ : ∀ k, UPr U H (fun n => (C n k).H j))
    (hξ : ∀ k, upMap U (fun n => (tr n k).hmap j) (ξ (k + 1)) = ξ k) (k : ℕ) :
    b • upA U (fun n => (Φ n k).hm j) (ξ k) = 0 := by
  choose z hz hxz using fun k => rep_of (U := U) (C := C) j k (ξ k)
  choose w hw using fun k n => him n k j (z k n)
  have hwk : ∀ k n, w k n ∈ LinearMap.ker ((C' n k).d j) := fun k n => by
    rw [LinearMap.mem_ker]
    refine hinj n k (j + 1) ?_
    rw [(inc n k).comm, ← hw, ← (Φ n k).2, (show (C n k).d j (z k n) = 0 from hz k n), map_zero, map_zero]
  let Y : ∀ k, UPr U H' (fun n => (C' n k).H j) := fun k =>
    Submodule.Quotient.mk (fun n => hcl _ j (w k n) (hwk k n))
  have hY : ∀ k, upMap U (fun n => (tr' n k).hmap j) (Y (k + 1)) = Y k := by
    intro k
    have h1 := hξ k
    rw [hxz, hxz, upMap_mk, ultraproduct_mk_eq_iff] at h1
    show upMap _ _ (Submodule.Quotient.mk _) = Submodule.Quotient.mk _
    rw [upMap_mk, ultraproduct_mk_eq_iff]
    filter_upwards [h1] with n hn
    rw [homologyMap_class₂, cohomologyClass_sub, cohomologyClass_eq_zero_iff] at hn ⊢
    refine inc_B Φ inc hinj him n k j _ hn _ ?_
    rw [map_sub, map_sub, hnat, ← hw, ← hw, hΦ]
  have hbY := hb Y hY k
  rw [← Submodule.Quotient.mk_smul, ultraproduct_mk_eq_zero_iff] at hbY
  rw [hxz, ultraproductAddHom_mk, ← Submodule.Quotient.mk_smul, ultraproduct_mk_eq_zero_iff]
  filter_upwards [hbY] with n hn
  rw [Pi.smul_apply', smul_cohomologyClass, cohomologyClass_eq_zero_iff] at hn
  rw [Pi.smul_apply', AdditiveChainMap₂.cohomologyMap_mk₃, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  show b n • (Φ n k).1 j (z k n) ∈ (C n k).B j
  rw [hw, ← hsm]
  exact addChainMap_mem_boundaries (inc n k) j _ hn

end
end InducedFunctionInclusion
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp'))

open Classical in
def extendedKernel (κ : GL (Fin m) K → A) : 𝔇.Gp → A := fun g => if (ι g).2 ∈ IwG' then κ (ι g).1 else 0

def centralUniformizerElement : 𝔇.Gp := ι.symm (diagonalUnitGL m (fun _ => L.ϖ), 1)

theorem diag_const_comm (x : Kˣ) (h : GL (Fin m) K) : diagonalUnitGL m (fun _ => x) * h = h * diagonalUnitGL m (fun _ => x) := by
  ext a b
  simp [diagonalUnitGL, Matrix.mul_apply, Matrix.diagonal, mul_comm]

theorem centralUniformizerElement_comm (g : 𝔇.Gp) : centralUniformizerElement 𝔇 L m ι * g = g * centralUniformizerElement 𝔇 L m ι := by
  apply ι.injective
  rw [map_mul, map_mul, centralUniformizerElement, MulEquiv.apply_symm_apply]
  ext1
  · exact diag_const_comm m L.ϖ _
  · simp

theorem zG_pow_mul_comm (k : ℕ) (g : 𝔇.Gp) : centralUniformizerElement 𝔇 L m ι ^ k * g = g * centralUniformizerElement 𝔇 L m ι ^ k :=
  ((Commute.pow_left (centralUniformizerElement_comm 𝔇 L m ι g) k) : _)

theorem memIw (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG') (g : 𝔇.Gp) :
    g ∈ 𝔇.IwG ↔ (ι g).1 ∈ iwahoriSubgroup L m ∧ (ι g).2 ∈ IwG' := by
  have : ι g ∈ 𝔇.IwG.map ι.toMonoidHom ↔ g ∈ 𝔇.IwG := by
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨x, hx, e⟩
      rwa [← ι.injective e]
    · intro hg; exact ⟨g, hg, rfl⟩
  rw [← this, hI, Subgroup.mem_prod]

theorem extendedKernel_biinvariant (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG') (κ : GL (Fin m) K → A)
    (hκ : ∀ a ∈ iwahoriSubgroup L m, ∀ b ∈ iwahoriSubgroup L m, ∀ x, κ (a * x * b) = κ x) (a b g : 𝔇.Gp) (ha : a ∈ 𝔇.IwG)
    (hb : b ∈ 𝔇.IwG) : extendedKernel 𝔇 m IwG' ι κ (a * g * b) = extendedKernel 𝔇 m IwG' ι κ g := by
  rw [memIw 𝔇 L m IwG' ι hI] at ha hb
  unfold extendedKernel
  simp only [map_mul, Prod.fst_mul, Prod.snd_mul]
  rw [hκ _ ha.1 _ hb.1]
  congr 1
  apply propext
  constructor
  · intro h
    simp only [map_mul, Prod.snd_mul] at h
    have := IwG'.mul_mem (IwG'.mul_mem (IwG'.inv_mem ha.2) h) (IwG'.inv_mem hb.2)
    simpa [mul_assoc] using this
  · intro h
    simpa only [map_mul, Prod.snd_mul] using IwG'.mul_mem (IwG'.mul_mem ha.2 h) hb.2

end
end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
