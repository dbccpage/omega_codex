import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.PiecesAtDepth
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.Devissage
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.RegularElements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.TranslationRepresentation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial
open scoped Classical

noncomputable section
namespace Classicality
namespace RelatedListsScalarComposite
section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ}
  {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] (𝒳 : PrimeToPFunctor A Γ U R) (𝒴 : PrimeToPFunctor A Γ U R')
  (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (M : ProfiniteCoefficientModule A P.Δ) (G : ∀ n, R n → R' n → Prop)
  (τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V) (τ' : ∀ n X, ((𝒴.F n).obj X).V →+ ((𝒳.F n).obj X).V)
  (hτ : SemilinearNatMap 𝒳 𝒴 G τ) (hτ' : SemilinearNatMap 𝒴 𝒳 (fun n r' r => G n r r') τ') (c : ∀ n, R n)

theorem base (hc : ∀ n X v, τ' n X (τ n X v) = c n • v) : ∀ n i j v,
    (ConeKoszulScalar.twM 𝒴 𝒳 P 𝒜 ℬ M (fun n r' r => G n r r') τ' hτ').f n i j ((ConeKoszulScalar.twM 𝒳 𝒴 P 𝒜 ℬ M G τ hτ).f n i j v) =
      cR σ c n • v := by
  intro n i j v
  refine Subtype.ext (funext fun y => Subtype.ext (funext fun g => ?_))
  show τ' n _ (τ n _ ((v.1 y).1 g)) = _
  rw [hc]
  show _ = (indA P (𝒳.F n) (M.q i) (C (c n)) (v.1 y)).1 g
  rw [← algebraMap_eq, AlgHom.commutes]
  rfl
end

theorem rel_fst {σ : Type} {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] (G : ∀ n, R n → R' n → Prop) :
    ∀ θ : List ((∀ n, MvPolynomial σ (R n)) × ∀ n, MvPolynomial σ (R' n)), (∀ x ∈ θ, CoeffwiseRelated σ G x.1 x.2) →
    List.Forall₂ (fun θ θ' => ∀ n, CoefficientRelationInduction.CoefRel (G n) (θ n) (θ' n)) (θ.map Prod.fst) (θ.map Prod.snd)
  | [], _ => List.Forall₂.nil
  | x :: t, h => List.Forall₂.cons (fun n d => h x (by simp) n d) (rel_fst G t fun y hy => h y (by simp [hy]))

theorem rel_snd {σ : Type} {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] (G : ∀ n, R n → R' n → Prop) :
    ∀ θ : List ((∀ n, MvPolynomial σ (R n)) × ∀ n, MvPolynomial σ (R' n)), (∀ x ∈ θ, CoeffwiseRelated σ G x.1 x.2) →
    List.Forall₂ (fun θ' θ => ∀ n, CoefficientRelationInduction.CoefRel (fun r' r => G n r r') (θ' n) (θ n)) (θ.map Prod.snd) (θ.map Prod.fst)
  | [], _ => List.Forall₂.nil
  | x :: t, h => List.Forall₂.cons (fun n d => h x (by simp) n d) (rel_snd G t fun y hy => h y (by simp [hy]))
end RelatedListsScalarComposite
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial
open scoped Classical

noncomputable section
namespace Classicality
theorem sNatK_holds : T.SemilinearNatMapKilling := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ R' _ 𝒴 G τ τ' c M θ b b' j hτ hτ' hc hθ hb hK
  rw [TowerKillingTransfer.kills_iff_eventually_killsCohomologyAt] at hK ⊢
  intro i
  have hl := RelatedListsScalarComposite.rel_fst G θ hθ
  have hl' := RelatedListsScalarComposite.rel_snd G θ hθ
  filter_upwards [hK i] with n hn
  refine TowerKillingTransfer.transfer _ _ (fun _ : Unit => ((ConeKoszulScalar.twM 𝒳 𝒴 P 𝒜 ℬ M G τ hτ).kos _ _ hl).additiveChainMapAt n i)
    (fun _ : Unit => ((ConeKoszulScalar.twM 𝒴 𝒳 P 𝒜 ℬ M _ τ' hτ').kos _ _ hl').additiveChainMapAt n i) (b' n) _ j (fun z => ?_) hn
  rw [Fintype.sum_unique]
  show ((ConeKoszulScalar.twM 𝒴 𝒳 P 𝒜 ℬ M _ τ' hτ').kos _ _ hl').f n i j
    (b' n • ((ConeKoszulScalar.twM 𝒳 𝒴 P 𝒜 ℬ M G τ hτ).kos _ _ hl).f n i j z) = _
  rw [((ConeKoszulScalar.twM 𝒴 𝒳 P 𝒜 ℬ M _ τ' hτ').kos _ _ hl').cm n i (b' n) (b n) (fun d => hb n d) j,
    ConeKoszulScalar.kos_scal _ _ _ (RelatedListsScalarComposite.base 𝒳 𝒴 P 𝒜 ℬ M G τ τ' hτ hτ' c hc) _ _ hl hl' n i j z, smul_smul, mul_comm]
  rfl
end Classicality

end
end
section

open ChangeOfWeight ChangeOfWeight.CochainCone CategoryTheory MvPolynomial

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace AlmostQuasiIsoKoszul
open CohomologyKillingQuotient KoszulNakayamaNullhomotopy CochainQuotientFactorization
section
variable {T : Type} [CommRing T]
structure IsExactUpTo {Y E : Type} [AddCommGroup Y] [Module T Y] [AddCommGroup E] [Module T E] (f : Y →ₗ[T] Y) (π : Y →ₗ[T] E) (w : ℕ) : Prop where
  inj : ∀ v, f v = 0 → v = 0
  sur : Function.Surjective π
  pz : ∀ v, π (f v) = 0
  ker : ∀ v, π v = 0 → ∃ u, f u = w • v
def IsQuasiIsoUpTo {Y : NonnegCochainComplex T} (f : NonnegCochainMap Y Y) (c : T) (j : ℕ) : Prop :=
  (∀ v, Y.d j v = 0 → ∃ u, Y.d j u = 0 ∧ c • v - f.f j u ∈ Y.B j) ∧ ∀ u, Y.d j u = 0 → f.f j u ∈ Y.B j → c • u ∈ Y.B j
variable {Y E : NonnegCochainComplex T} {f f' : NonnegCochainMap Y Y} {π : NonnegCochainMap Y E} {w : ℕ}
theorem isQuasiIsoUpTo_of_kills (h : ∀ j, IsExactUpTo (f.f j) (π.f j) w) {b : T} (j : ℕ) (hb : ∀ k ≤ j, SendsCocyclesToCoboundaries E k b) : IsQuasiIsoUpTo f ((w : T) * b) j := by
  constructor
  · intro v hv
    obtain ⟨β, hβ, e⟩ := exists_coboundary_lift₂ π (fun j => (h j).sur) j _ (hb j le_rfl (π.f j v) (by rw [← π.comm, hv, map_zero]))
    obtain ⟨u, hu⟩ := (h j).ker (b • v - β) (by rw [map_sub, map_smul, e, sub_self])
    refine ⟨u, (h _).inj _ ?_, ?_⟩
    · rw [f.comm, hu, map_nsmul, map_sub, map_smul, hv, dB0 Y j β hβ, smul_zero, sub_zero, smul_zero]
    · rw [hu, mul_smul, Nat.cast_smul_eq_nsmul, smul_sub, sub_sub_cancel]; exact nsmul_mem hβ _
  · intro a ha hf
    cases j with
    | zero => rw [(h 0).inj a ((Submodule.mem_bot T).1 hf), smul_zero]; exact Submodule.zero_mem _
    | succ k =>
      obtain ⟨β, hβ⟩ := hf
      obtain ⟨β', hβ', e⟩ := exists_coboundary_lift₂ π (fun j => (h j).sur) k _ (hb k (Nat.le_succ k) (π.f k β) (by rw [← π.comm, hβ, (h _).pz]))
      obtain ⟨u, hu⟩ := (h k).ker (b • β - β') (by rw [map_sub, map_smul, e, sub_self])
      refine ⟨u, (sub_eq_zero.1 ((h _).inj _ ?_))⟩
      rw [map_sub, f.comm, hu, map_nsmul, map_sub, dB0 Y k β' hβ', map_smul, hβ, sub_zero, map_smul, mul_smul,
        Nat.cast_smul_eq_nsmul, sub_self]
theorem kills_of_isQuasiIsoUpTo (h : ∀ j, IsExactUpTo (f.f j) (π.f j) w) {c : T} (j : ℕ) (hc : IsQuasiIsoUpTo f c j) (hc' : IsQuasiIsoUpTo f c (j + 1)) : SendsCocyclesToCoboundaries E j ((w : T) * (c * c)) := by
  intro z hz
  obtain ⟨β, rfl⟩ := (h j).sur z
  obtain ⟨a, ha⟩ := (h (j + 1)).ker (Y.d j β) (by rw [π.comm, hz])
  have h1 : Y.d (j + 1) a = 0 := (h _).inj _ (by rw [f.comm, ha, map_nsmul, Y.dd, smul_zero])
  obtain ⟨a', ha'⟩ := hc'.2 a h1 ⟨w • β, by rw [map_nsmul, ha]⟩
  obtain ⟨u, -, hu⟩ := hc.1 (c • w • β - f.f j a') (by
    rw [map_sub, ← f.comm, ha', map_smul (f.f _), ha, map_smul, map_nsmul, sub_self])
  have := hom_b Y π j _ hu
  rw [map_sub, (h j).pz, sub_zero, map_smul, map_sub, (h j).pz, sub_zero, map_smul, map_nsmul] at this
  rwa [mul_comm, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul]
theorem isQuasiIsoUpTo_sub_smul {φ c : T} (hn : IsNullHomotopicSmul Y φ) (e : ∀ j v, f'.f j v = f.f j v - φ • v) {j : ℕ} (hc : IsQuasiIsoUpTo f c j) : IsQuasiIsoUpTo f' c j := by
  have hk : ∀ v, Y.d j v = 0 → φ • v ∈ Y.B j := fun v hv => by
    obtain ⟨h, hh⟩ := hn
    rw [← hh j v, hv, map_zero]
    cases j with
    | zero => show (0 : Y.X 0) - 0 ∈ _; rw [sub_zero]; exact Submodule.zero_mem _
    | succ k => exact ⟨toX Y k (h (k + 1) v), by show _ = (0 : Y.X (k + 1)) - -Y.d k _; rw [zero_sub, neg_neg]; rfl⟩
  constructor
  · intro v hv
    obtain ⟨u, hu, h1⟩ := hc.1 v hv
    refine ⟨u, hu, ?_⟩
    rw [e, ← sub_add]; exact add_mem h1 (hk u hu)
  · intro u hu h1
    refine hc.2 u hu ?_
    have := add_mem h1 (hk u hu)
    rwa [e, sub_add_cancel] at this
theorem isExactUpTo_koszul (h : ∀ j, IsExactUpTo (f.f j) (π.f j) w) (l : List T) : ∀ j, IsExactUpTo ((iteratedConeMap f l).f j) ((iteratedConeMap π l).f j) w := by
  induction l with
  | nil => exact h
  | cons θ l ih =>
    intro j
    have h' : IsExactUpTo ((iteratedConeMap f l).shF j) ((iteratedConeMap π l).shF j) w := by
      cases j with
      | zero => exact ⟨fun _ _ => rfl, fun _ => ⟨0, rfl⟩, fun _ => rfl, fun _ _ => ⟨0, rfl⟩⟩
      | succ k => exact ih k
    refine ⟨fun v hv => Prod.ext ((ih j).inj v.1 (congrArg Prod.fst hv)) (h'.inj v.2 (congrArg Prod.snd hv)),
      (ih j).sur.prodMap h'.sur, fun v => Prod.ext ((ih j).pz v.1) (h'.pz v.2), fun v hv => ?_⟩
    obtain ⟨a, ha⟩ := (ih j).ker v.1 (congrArg Prod.fst hv)
    obtain ⟨c, hc⟩ := h'.ker v.2 (congrArg Prod.snd hv)
    exact ⟨(a, c), Prod.ext ha hc⟩
theorem sub_kos {φ : T} (e : ∀ j v, f'.f j v = f.f j v - φ • v) (l : List T) :
    ∀ j v, (iteratedConeMap f' l).f j v = (iteratedConeMap f l).f j v - φ • v := by
  induction l with
  | nil => exact e
  | cons θ l ih =>
    intro j v
    refine Prod.ext (ih j v.1) ?_
    cases j with
    | zero => rfl
    | succ k => exact ih k v.2
theorem ret_kos {g : NonnegCochainMap E Y} (e : ∀ j v, g.f j (π.f j v) = v) (l : List T) :
    ∀ j v, (iteratedConeMap g l).f j ((iteratedConeMap π l).f j v) = v := by
  induction l with
  | nil => exact e
  | cons θ l ih =>
    intro j v
    refine Prod.ext (ih j v.1) ?_
    cases j with
    | zero => rfl
    | succ k => exact ih k v.2
theorem step {E' : NonnegCochainComplex T} {π' : NonnegCochainMap Y E'} {φ : T} (h : ∀ j, IsExactUpTo (f.f j) (π.f j) w) (h' : ∀ j, IsExactUpTo (f'.f j) (π'.f j) w)
    (e : ∀ j v, f'.f j v = f.f j v - φ • v) (l : List T) (hφ : φ ∈ l) (b : T) (j : ℕ) (hb : ∀ k ≤ j + 1, SendsCocyclesToCoboundaries (iteratedCone E l) k b) :
    SendsCocyclesToCoboundaries (iteratedCone E' l) j (((w : T) * b) ^ 3) := by
  have := (kills_of_isQuasiIsoUpTo (isExactUpTo_koszul h' l) j (isQuasiIsoUpTo_sub_smul (isNullHomotopicSmul_iteratedCone Y l φ hφ) (sub_kos e l) (isQuasiIsoUpTo_of_kills (isExactUpTo_koszul h l) j fun k hk => hb k (by omega)))
    (isQuasiIsoUpTo_sub_smul (isNullHomotopicSmul_iteratedCone Y l φ hφ) (sub_kos e l) (isQuasiIsoUpTo_of_kills (isExactUpTo_koszul h l) (j + 1) hb))).mul b
  convert this using 1; ring
end

section
variable {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {N₂ N₃ : Rep.{0} T Γ}
theorem alm_coefficientChangeMap (f : N₂ ⟶ N₂) (u : N₂ ⟶ N₃) {w : ℕ} (h : IsExactUpTo f.hom.toLinearMap u.hom.toLinearMap w) (j : ℕ) :
    IsExactUpTo ((coefficientChangeMap 𝒜 ℬ f).f j) ((coefficientChangeMap 𝒜 ℬ u).f j) w where
  inj v hv := Subtype.ext (funext fun y => h.inj _ ((coefficientChangeMap_apply₂ 𝒜 ℬ f j v y).symm.trans (congrArg (fun c => c.1 y) hv)))
  sur v := by
    obtain ⟨c, hc⟩ := exists_cochain_lift₃ 𝒜 ℬ u.hom.toLinearMap (fun γ x => Rep.hom_comm_apply u γ x) j v fun y => h.sur _
    exact ⟨c, Subtype.ext (funext fun y => (coefficientChangeMap_apply₂ 𝒜 ℬ u j c y).trans (hc y))⟩
  pz v := Subtype.ext (funext fun y => ((coefficientChangeMap_apply₂ 𝒜 ℬ u j _ y).trans (congrArg _ (coefficientChangeMap_apply₂ 𝒜 ℬ f j v y))).trans (h.pz (v.1 y)))
  ker v hv := by
    obtain ⟨c, hc⟩ := exists_cochain_lift₃ 𝒜 ℬ f.hom.toLinearMap (fun γ x => Rep.hom_comm_apply f γ x) j (w • v) fun y =>
      h.ker _ ((coefficientChangeMap_apply₂ 𝒜 ℬ u j v y).symm.trans (congrArg (fun c => c.1 y) hv))
    exact ⟨c, Subtype.ext (funext fun y => (coefficientChangeMap_apply₂ 𝒜 ℬ f j c y).trans (hc y))⟩
end

section
variable {A R Γ 𝒢 σ Y : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [MulAction Γ Y] (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
  {F F' F'' : ModuleCat.{0} A ⥤ Rep.{0} R Γ} (M : FiniteCoefficientModule A P.Δ)
structure CommutesWithActions (t : FX P F M →ₗ[R] FX P F' M) : Prop where
  ha : ∀ x v, t (fm F (M.act x) v) = fm F' (M.act x) (t v)
  hr : ∀ γ v, t ((F.obj (ModuleCat.of A M.X)).ρ γ v) = (F'.obj (ModuleCat.of A M.X)).ρ γ (t v)
theorem isExactUpTo_induced {f : FX P F M →ₗ[R] FX P F M} {t : FX P F M →ₗ[R] FX P F' M} (hf : CommutesWithActions P M f) (ht : CommutesWithActions P M t) {w : ℕ} (h : IsExactUpTo f t w) :
    IsExactUpTo (inducedPolynomialLinearMap P M f hf.ha) (inducedPolynomialLinearMap P M t ht.ha) w where
  inj v hv := Subtype.ext (funext fun g => h.inj _ (congrArg (fun c => c.1 g) hv))
  sur v := by
    obtain ⟨c, hc⟩ := ind_lift P M t ht.ha v fun y => h.sur _
    exact ⟨c, Subtype.ext (funext hc)⟩
  pz v := Subtype.ext (funext fun g => h.pz (v.1 g))
  ker v hv := by
    obtain ⟨c, hc⟩ := ind_lift P M f hf.ha (w • v) fun g => h.ker _ (congrArg (fun c => c.1 g) hv)
    exact ⟨c, Subtype.ext (funext hc)⟩
def kx (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (l : List (MvPolynomial σ R)) : NonnegCochainComplex (MvPolynomial σ R) :=
  iteratedCone (cyC 𝒜 ℬ (indRep P F M)) l
theorem kilZ_kx_mul_pow_three {f f' : FX P F M →ₗ[R] FX P F M} {t : FX P F M →ₗ[R] FX P F' M} {t' : FX P F M →ₗ[R] FX P F'' M}
    (hf : CommutesWithActions P M f) (hf' : CommutesWithActions P M f') (ht : CommutesWithActions P M t) (ht' : CommutesWithActions P M t') {w : ℕ} (h : IsExactUpTo f t w) (h' : IsExactUpTo f' t' w) {φ : R}
    (e : ∀ v, f' v = f v - φ • v) (l : List (MvPolynomial σ R)) (hφ : C φ ∈ l) (b : MvPolynomial σ R)
    (j : ℕ) (hb : ∀ k ≤ j + 1, SendsCocyclesToCoboundaries (kx P 𝒜 ℬ M F' l) k b) : SendsCocyclesToCoboundaries (kx P 𝒜 ℬ M F'' l) j (((w : MvPolynomial σ R) * b) ^ 3) := by
  refine step (alm_coefficientChangeMap 𝒜 ℬ (inducedRepHom P M f hf.ha hf.hr) (inducedRepHom P M t ht.ha ht.hr) (isExactUpTo_induced P M hf ht h))
    (alm_coefficientChangeMap 𝒜 ℬ (inducedRepHom P M f' hf'.ha hf'.hr) (inducedRepHom P M t' ht'.ha ht'.hr) (isExactUpTo_induced P M hf' ht' h')) (fun j v => ?_) l hφ b j hb
  refine Subtype.ext (funext fun y => (coefficientChangeMap_apply₂ 𝒜 ℬ _ j v y).trans ?_)
  refine Eq.trans ?_ (congrArg (· - (C φ : MvPolynomial σ R) • v.1 y) (coefficientChangeMap_apply₂ 𝒜 ℬ (inducedRepHom P M f hf.ha hf.hr) j v y).symm)
  exact Subtype.ext (funext fun g => (e _).trans (congrArg (f ((v.1 y).1 g) - ·) (ind_C_smul_apply P M φ (v.1 y) g).symm))
theorem kilZ_kx_of_retraction {t : FX P F M →ₗ[R] FX P F' M} {t' : FX P F' M →ₗ[R] FX P F M} (ht : CommutesWithActions P M t) (ht' : CommutesWithActions P M t')
    (e : ∀ v, t' (t v) = v) (l : List (MvPolynomial σ R)) (b : MvPolynomial σ R) (j : ℕ)
    (hb : SendsCocyclesToCoboundaries (kx P 𝒜 ℬ M F' l) j b) : SendsCocyclesToCoboundaries (kx P 𝒜 ℬ M F l) j b := by
  refine SendsCocyclesToCoboundaries.retract (iteratedConeMap (coefficientChangeMap 𝒜 ℬ (inducedRepHom P M t ht.ha ht.hr)) l) (iteratedConeMap (coefficientChangeMap 𝒜 ℬ (inducedRepHom P M t' ht'.ha ht'.hr)) l)
    (ret_kos (fun j v => ?_) l) hb
  refine Subtype.ext (funext fun y => ((coefficientChangeMap_apply₂ 𝒜 ℬ _ j _ y).trans (congrArg _ (coefficientChangeMap_apply₂ 𝒜 ℬ _ j v y))).trans ?_)
  exact Subtype.ext (funext fun g => e _)
end
end AlmostQuasiIsoKoszul
end Classicality
end
end
section

open CategoryTheory
open NormFunctor (ratioNormIdeal diamondEliminationIdeal)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace LevelReductionModuloInvariant
open AlmostQuasiIsoKoszul RegularModuloRelations
section
variable {A R Γ ι W : Type} [CommRing A] [CommRing R] [Group Γ] [Group W] [Fintype W] [MulAction W ι] [MulSemiringAction W R]
  {a : A →+* R} {M : ℕ} {δ : ι → Rˣ} (L : IwahoriLevelFunctor A R Γ ι W a M δ) (P : ι → R) (hN : ratioNormIdeal M δ ≤ diamondEliminationIdeal δ P)
  (hP : ∀ (w : W) l, w • P l = P (w • l))
abbrev eliminationSubmodule (X : ModuleCat.{0} A) : Submodule R (L.C.obj X).V := diamondEliminationIdeal δ P • ⊤
include hN in
theorem s_lin (w : W) (X) (r : R) (v) : L.s w X (r • v) - (w • r) • L.s w X v ∈ eliminationSubmodule L P X :=
  Submodule.smul_mono hN le_rfl (L.s_smul w X r v)
include hN hP in
theorem weyl_action_mem_elm (w : W) (X) (v) (hv : v ∈ eliminationSubmodule L P X) : L.s w X v ∈ eliminationSubmodule L P X := by
  refine Submodule.smul_induction_on hv (fun r hr n _ => ?_) fun x y hx hy => by rw [map_add]; exact add_mem hx hy
  have h1 : w • r ∈ diamondEliminationIdeal δ P := by
    have : diamondEliminationIdeal δ P ≤ (diamondEliminationIdeal δ P).comap (MulSemiringAction.toRingHom W R w) := Ideal.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      refine Ideal.subset_span ⟨w • l, ?_⟩
      show _ = w • ((δ l : R) - 1 - P l)
      rw [smul_sub, smul_sub, smul_one, L.perm, hP])
    exact this hr
  have := add_mem (s_lin L P hN w X r n) (Submodule.smul_mem_smul h1 (Submodule.mem_top (x := L.s w X n)))
  rwa [sub_add_cancel] at this
include hN in
theorem s_nrm (w : W) (X) (v) : L.s w X (L.nrm X v) - L.nrm X v ∈ eliminationSubmodule L P X := by
  rw [L.nrm_apply, map_sum, ← Equiv.sum_comp (Equiv.mulLeft w) fun w' => L.s w' X v, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun w' _ => Submodule.smul_mono hN le_rfl (L.s_mul w w' X v)
include hN hP in
theorem nrm_div (X) (t : R) (ht : ∀ w : W, w • t = t) (hr : ∀ v, t • v ∈ eliminationSubmodule L P X → v ∈ eliminationSubmodule L P X) (x z)
    (h : L.nrm X x - t • z ∈ eliminationSubmodule L P X) : t • L.nrm X z - Fintype.card W • L.nrm X x ∈ eliminationSubmodule L P X := by
  have h1 : ∀ w : W, t • L.s w X z - L.nrm X x ∈ eliminationSubmodule L P X := fun w => by
    have h2 := weyl_action_mem_elm L P hN hP w X _ h
    have h3 := s_lin L P hN w X t z
    rw [ht] at h3
    have := sub_mem (sub_mem (s_nrm L P hN w X x) h2) h3
    convert this using 1
    rw [map_sub]; abel
  have := Submodule.sum_mem (eliminationSubmodule L P X) (t := Finset.univ) fun w _ => h1 w
  rwa [Finset.sum_sub_distrib, ← Finset.smul_sum, ← L.nrm_apply, Finset.sum_const, Finset.card_univ] at this
end

section
variable {A R₁ R Γ ι W : Type} [CommRing A] [CommRing R₁] [CommRing R] [Group Γ] [Group W] [Fintype W] [MulAction W ι]
  [MulSemiringAction W R₁] [MulSemiringAction W R] {a₁ : A →+* R₁} {a : A →+* R} {M : ℕ} {δ₁ : ι → R₁ˣ} {δ : ι → Rˣ}
  (L₁ : IwahoriLevelFunctor A R₁ Γ ι W a₁ M δ₁) (L : IwahoriLevelFunctor A R Γ ι W a M δ) (P₁ : ι → R₁) (P : ι → R)
  (hN₁ : ratioNormIdeal M δ₁ ≤ diamondEliminationIdeal δ₁ P₁) (hN : ratioNormIdeal M δ ≤ diamondEliminationIdeal δ P) (cW : InvariantRing R W →+* InvariantRing R₁ W)
structure Red (ev : R₁ →+* R) (p : ∀ X, (L₁.C.obj X).V →+ (L.C.obj X).V) (t : InvariantRing R₁ W) : Prop where
  spc : ∀ X, Spc ev (p X) (InvariantRing.val R₁ W t)
  ed : ∀ l, ev (δ₁ l) = δ l
  eP : ∀ l, ev (P₁ l) = P l
  ec : ∀ s, ev (InvariantRing.val R₁ W (cW s)) = InvariantRing.val R W s
  nat : ∀ {X Y} (f : X ⟶ Y) v, p Y ((L₁.C.map f).hom v) = (L.C.map f).hom (p X v)
  rho : ∀ X γ v, p X ((L₁.C.obj X).ρ γ v) = (L.C.obj X).ρ γ (p X v)
  weylOperator₃ : ∀ w X v, p X (L₁.s w X v) - L.s w X (p X v) ∈ (ratioNormIdeal M δ • ⊤ : Submodule R (L.C.obj X).V)
def restrictedNormFunctor : ModuleCat.{0} A ⥤ Rep.{0} (InvariantRing R W) Γ := L₁.D P₁ hN₁ ⋙ restrictScalarsRepFunctor cW
def mulByInvariant (t : InvariantRing R₁ W) (X : ModuleCat.{0} A) : ((restrictedNormFunctor L₁ P₁ hN₁ cW).obj X).V →ₗ[InvariantRing R W] ((restrictedNormFunctor L₁ P₁ hN₁ cW).obj X).V :=
  restrictScalarsLinearMap₃ cW (N := (L₁.D P₁ hN₁).obj X) (N' := (L₁.D P₁ hN₁).obj X) (t • LinearMap.id)
variable {L₁ L P₁ P cW} {ev : R₁ →+* R} {p : ∀ X, (L₁.C.obj X).V →+ (L.C.obj X).V} {t : InvariantRing R₁ W} (h : Red L₁ L P₁ P cW ev p t)
include h in
theorem Red.map_elim : (diamondEliminationIdeal δ₁ P₁).map ev = diamondEliminationIdeal δ P := by
  unfold diamondEliminationIdeal
  rw [Ideal.map_span, ← Set.range_comp]
  congr 2; funext l; simp [h.ed, h.eP]
def semi (X : ModuleCat.{0} A) : (L₁.C.obj X).V →ₛₗ[ev] (L.C.obj X).V where
  toFun := p X
  map_add' := map_add _
  map_smul' := (h.spc X).lin
def elimQuotientMap (X : ModuleCat.{0} A) : ((L₁.C.obj X).V ⧸ eliminationSubmodule L₁ P₁ X) →ₛₗ[ev] ((L.C.obj X).V ⧸ eliminationSubmodule L P X) :=
  Submodule.mapQ _ _ (semi h X) fun v hv =>
    (h.spc X).push (fun x hx => h.map_elim ▸ Ideal.mem_map_of_mem ev hx) v hv
include hN in
theorem elimQuotientMap_norm (X) (x) : elimQuotientMap h X (L₁.mkE P₁ X (L₁.nrm X x)) = L.mkE P X (L.nrm X (p X x)) := (Submodule.Quotient.eq _).2 (by
  show p X (L₁.nrm X x) - L.nrm X (p X x) ∈ _
  rw [L₁.nrm_apply, L.nrm_apply, map_sum, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun w _ => Submodule.smul_mono hN le_rfl (h.weylOperator₃ w X x))
def prj (X : ModuleCat.{0} A) : ((restrictedNormFunctor L₁ P₁ hN₁ cW).obj X).V →ₗ[InvariantRing R W] ((L.D P hN).obj X).V where
  toFun v := ⟨elimQuotientMap h X v.1, by obtain ⟨_, x, rfl⟩ := v; exact ⟨p X x, (elimQuotientMap_norm hN h X x).symm⟩⟩
  map_add' v v' := Subtype.ext (map_add (elimQuotientMap h X) v.1 v'.1)
  map_smul' c v := Subtype.ext (((elimQuotientMap h X).map_smulₛₗ (InvariantRing.val R₁ W (cW c)) v.1).trans (by rw [h.ec]; rfl))
theorem alm (hP : ∀ (w : W) l, w • P₁ l = P₁ (w • l)) (X : ModuleCat.{0} A)
    (hr : ∀ v, InvariantRing.val R₁ W t • v ∈ eliminationSubmodule L₁ P₁ X → v ∈ eliminationSubmodule L₁ P₁ X) :
    IsExactUpTo (mulByInvariant L₁ P₁ hN₁ cW t X) (prj hN₁ hN h X) (Fintype.card W) where
  inj v hv := by
    obtain ⟨_, x, rfl⟩ := v
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 (hr _ ((Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val hv))))
  sur v := by
    obtain ⟨_, x, rfl⟩ := v
    obtain ⟨y, rfl⟩ := (h.spc X).sp x
    exact ⟨⟨_, y, rfl⟩, Subtype.ext (elimQuotientMap_norm hN h X y)⟩
  pz v := Subtype.ext (((elimQuotientMap h X).map_smulₛₗ (InvariantRing.val R₁ W t) v.1).trans (by rw [(h.spc X).evt, zero_smul]; rfl))
  ker v hv := by
    obtain ⟨_, x, rfl⟩ := v
    have h1 : p X (L₁.nrm X x) ∈ eliminationSubmodule L P X := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val hv)
    obtain ⟨z, hz⟩ := (h.spc X).pull h.map_elim.ge _ h1
    exact ⟨⟨_, z, rfl⟩, Subtype.ext ((Submodule.Quotient.eq _).2 (nrm_div L₁ P₁ hN₁ hP X _ t.2 hr x z hz))⟩
variable {𝒢 σ : Type} [Group 𝒢] (Q : HeckeMonoidDatum Γ 𝒢 σ) (N : ChangeOfWeight.FiniteCoefficientModule A Q.Δ)
theorem cm_prj : CommutesWithActions Q N (F := restrictedNormFunctor L₁ P₁ hN₁ cW) (F' := L.D P hN) (prj hN₁ hN h _) where
  ha x v := by
    obtain ⟨_, y, rfl⟩ := v
    exact Subtype.ext (congrArg Submodule.Quotient.mk (h.nat _ _))
  hr γ v := by
    obtain ⟨_, y, rfl⟩ := v
    exact Subtype.ext (congrArg Submodule.Quotient.mk (h.rho _ _ _))
theorem cm_mul (t : InvariantRing R₁ W) : CommutesWithActions Q N (F := restrictedNormFunctor L₁ P₁ hN₁ cW) (F' := restrictedNormFunctor L₁ P₁ hN₁ cW) (mulByInvariant L₁ P₁ hN₁ cW t _) where
  ha x v := ((fm (L₁.D P₁ hN₁) (N.act x)).map_smul t v).symm
  hr γ v := ((((L₁.D P₁ hN₁).obj _).ρ γ).map_smul t v).symm
theorem Red.reg [Fintype ι] (h : Red L₁ L P₁ P cW ev p t) (hM : 0 < M) (hd : ∀ l, (δ₁ l : R₁) ^ M = 1) (hu : ∀ l, (1 + P₁ l) ^ M = 1)
    (ct : CTv L.C M δ P) (X : ModuleCat.{0} A) (hX : Finite X) (v) (hv : InvariantRing.val R₁ W t • v ∈ eliminationSubmodule L₁ P₁ X) : v ∈ eliminationSubmodule L₁ P₁ X := by
  obtain ⟨y, hy⟩ := ct
  obtain ⟨h1, h2⟩ := hy X hX
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have e0 : eliminationSubmodule L₁ P₁ X = relationSubmodule (fun l => (δ₁ l : R₁) - 1 - P₁ l) (Finset.univ : Finset ι) _ := by
    unfold eliminationSubmodule relationSubmodule diamondEliminationIdeal; rw [Finset.coe_univ, Set.image_univ]
  have eu : (fun l => ev ((δ₁ l : R₁) - 1 - P₁ l)) = fun l => (δ l : R) - 1 - P l := by
    funext l; simp [h.ed, h.eP]
  rw [e0] at hv ⊢
  refine (h.spc X).mem_relationSubmodule_of_smul_mem _ (fun l => ∑ i ∈ Finset.range (k + 1), ((δ₁ l : R₁) * (1 + P₁ l) ^ k) ^ i) (fun l => ?_) ?_ _ v hv
  · have e1 : (δ₁ l : R₁) - 1 - P₁ l = (1 + P₁ l) * ((δ₁ l : R₁) * (1 + P₁ l) ^ k - 1) := by
      linear_combination (-(δ₁ l : R₁)) * hu l
    rw [e1, mul_assoc, mul_geom_sum, mul_pow, hd, ← pow_mul, mul_comm k, pow_mul, hu]; simp
  · intro S l hl v hv
    rw [eu] at hv ⊢
    have hu' : (1 + P l) ^ (k + 1) = 1 := by have := congrArg ev (hu l); simpa [h.eP] using this
    have e2 : ∀ v : (L.C.obj X).V, y l • v = (1 + P l) ^ k • v := fun v => by
      rw [← (h1 l ((1 + P l) ^ k • v)).1, ← mul_smul, mul_assoc, ← pow_succ', hu', mul_one]
    have e3 : ∀ (i : ℕ) (v : (L.C.obj X).V), ((δ l : R) * y l) ^ i • v = ((δ l : R) * (1 + P l) ^ k) ^ i • v := fun i v => by
      induction i with
      | zero => rw [pow_zero, pow_zero]
      | succ i ih => rw [pow_succ', pow_succ', mul_smul, ih, mul_smul, e2, ← mul_smul, ← mul_smul]
    obtain ⟨v', hv'⟩ := (h2 S l hl (Submodule.Quotient.mk v)).1 ((Submodule.Quotient.mk_eq_zero _).2 (by
      have := Submodule.smul_mem _ (y l) hv
      rw [congrFun eu l] at this
      rw [← mul_smul, show y l * ((δ l : R) - 1 - P l) = δ l * y l - y l * (1 + P l) by ring, sub_smul, (h1 l v).1] at this
      show ((δ l : R) * y l - 1) • v ∈ _
      rw [sub_smul, one_smul]; exact this))
    obtain ⟨v', rfl⟩ := Submodule.Quotient.mk_surjective _ v'
    refine ⟨v', ?_⟩
    have := (Submodule.Quotient.eq _).1 hv'
    simp only [map_sum, map_pow, map_mul, map_add, map_one, h.ed, h.eP, Finset.sum_smul, ← e3]
    rw [← Finset.sum_smul]; exact this
end
end LevelReductionModuloInvariant
end Classicality
end
end
section

open CategoryTheory Polynomial
open NormFunctor (ratioNormIdeal diamondEliminationIdeal)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace SwapReduction
open AlmostQuasiIsoKoszul RegularModuloRelations LevelReductionModuloInvariant CohomologyKillingQuotient
section
variable {R V V' V'' : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] [AddCommGroup V''] [Module R V'']
theorem polynomialModule_map_mem_of_single {N : Type} [AddCommGroup N] (g : PolynomialModule R V →+ N) (S : AddSubgroup N)
    (h : ∀ k v, g (PolynomialModule.single R k v) ∈ S) (x) : g x ∈ S := by
  induction x using PolynomialModule.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | single k v => exact h k v
theorem polynomialModule_addHom_ext {N : Type} [AddCommGroup N] (g g' : PolynomialModule R V →+ N)
    (h : ∀ k v, g (PolynomialModule.single R k v) = g' (PolynomialModule.single R k v)) (x) : g x = g' x :=
  sub_eq_zero.1 (AddSubgroup.mem_bot.1 (polynomialModule_map_mem_of_single (g - g') ⊥ (fun k v => AddSubgroup.mem_bot.2 (sub_eq_zero.2 (h k v))) x))
def pmap (f : V →ₗ[R] V') : PolynomialModule R V →ₗ[R[X]] PolynomialModule R V' where
  toFun := PolynomialModule.map R f
  map_add' := map_add _
  map_smul' c v := by rw [PolynomialModule.map_smul]; simp
theorem pmap_single (f : V →ₗ[R] V') (k v) : pmap f (PolynomialModule.single R k v) = PolynomialModule.single R k (f v) :=
  PolynomialModule.map_single R f k v
theorem pmap_comp (f : V →ₗ[R] V') (g : V' →ₗ[R] V'') (g' : V →ₗ[R] V'') (h : ∀ v, g' v = g (f v)) (x) : pmap g' x = pmap g (pmap f x) :=
  polynomialModule_addHom_ext (pmap g').toAddMonoidHom (pmap g ∘ₗ pmap f).toAddMonoidHom (fun k v => by
    show pmap g' _ = pmap g (pmap f _)
    rw [pmap_single, pmap_single, pmap_single, h]) x
theorem pmap_id (f : V →ₗ[R] V) (h : ∀ v, f v = v) (x) : pmap f x = x :=
  polynomialModule_addHom_ext (pmap f).toAddMonoidHom (AddMonoidHom.id _) (fun k v => by
    show pmap f _ = _
    rw [pmap_single, h]; rfl) x
theorem coeffMap_polynomialMap_comm {V₃ : Type} [AddCommGroup V₃] [Module R V₃] (f : V →ₗ[R] V') (s : V' →+ V'') (s' : V →+ V₃) (f' : V₃ →ₗ[R] V'')
    (h : ∀ v, s (f v) = f' (s' v)) (x : PolynomialModule R V) : cfM s (pmap f x) = pmap f' (cfM s' x) :=
  polynomialModule_addHom_ext ((cfM s).comp (pmap f).toAddMonoidHom) ((pmap f').toAddMonoidHom.comp (cfM s')) (fun k v => by
    show cfM s (pmap f _) = pmap f' (cfM s' _)
    rw [pmap_single, coeffMap_single₂, coeffMap_single₂, pmap_single, h]) x
theorem eval_pmap (c : R) (f : V →ₗ[R] V') (x : PolynomialModule R V) :
    PolynomialModule.eval c (pmap f x) = f (PolynomialModule.eval c x) :=
  polynomialModule_addHom_ext ((PolynomialModule.eval c).toAddMonoidHom.comp (pmap f).toAddMonoidHom)
    (f.toAddMonoidHom.comp (PolynomialModule.eval c).toAddMonoidHom) (fun k v => by
    show PolynomialModule.eval c (pmap f _) = f (PolynomialModule.eval c _)
    rw [pmap_single, PolynomialModule.eval_single, PolynomialModule.eval_single, map_smul]) x
end
def polynomialRepFunctor (R Γ : Type) [CommRing R] [Group Γ] : Rep.{0} R Γ ⥤ Rep.{0} R[X] Γ where
  obj N := Rep.of (X := PolynomialModule R N.V)
    { toFun := fun γ => pmap (N.ρ γ)
      map_one' := LinearMap.ext (pmap_id _ fun v => LinearMap.congr_fun (map_one N.ρ) v)
      map_mul' := fun x y => LinearMap.ext (pmap_comp _ _ _ fun v => LinearMap.congr_fun (map_mul N.ρ x y) v) }
  map {N N'} f := Rep.ofHom ⟨pmap f.hom.toLinearMap, fun γ => LinearMap.ext fun v =>
    (pmap_comp (N.ρ γ) f.hom.toLinearMap (f.hom.toLinearMap ∘ₗ N.ρ γ) (fun _ => rfl) v).symm.trans
      (pmap_comp f.hom.toLinearMap (N'.ρ γ) _ (fun v => Rep.hom_comm_apply f γ v) v)⟩
  map_id N := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext (pmap_id _ fun v => rfl)))
  map_comp f g := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext (pmap_comp _ _ _ fun v => rfl)))

section
variable {A R Γ ι W : Type} [CommRing A] [CommRing R] [Group Γ] [Group W] [Fintype W] [MulAction W ι] [MulSemiringAction W R]
  {a : A →+* R} {M : ℕ} {δ : ι → Rˣ} (L : IwahoriLevelFunctor A R Γ ι W a M δ)
theorem smul_C_eq_C_smul (w : W) (r : R) : w • (C r : R[X]) = C (w • r) := by
  rw [← monomial_zero_left, smul_monomial]; rfl
def constPolynomialUnit (δ : ι → Rˣ) (l : ι) : R[X]ˣ := Units.map (C : R →+* R[X]).toMonoidHom (δ l)
theorem norm_C (x : R) (hx : x ∈ ratioNormIdeal M δ) : (C x : R[X]) ∈ ratioNormIdeal M (constPolynomialUnit δ) := by
  have : ratioNormIdeal M δ ≤ (ratioNormIdeal M (constPolynomialUnit δ)).comap C := Ideal.span_le.2 (by
    rintro _ ⟨l, l', rfl⟩
    refine Ideal.subset_span ⟨l, l', ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow]; congr 1; simp [constPolynomialUnit])
  exact this hx
def polynomialLevel : IwahoriLevelFunctor A R[X] Γ ι W ((C : R →+* R[X]).comp a) M (constPolynomialUnit δ) where
  C := L.C ⋙ polynomialRepFunctor R Γ
  add := haveI := L.add; ⟨fun {X Y f g} => Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x =>
    polynomialModule_addHom_ext (pmap (L.C.map (f + g)).hom.toLinearMap).toAddMonoidHom
      (pmap (L.C.map f).hom.toLinearMap + pmap (L.C.map g).hom.toLinearMap).toAddMonoidHom (fun k v => by
        show pmap _ _ = pmap _ _ + pmap _ _
        rw [pmap_single, pmap_single, pmap_single, ← PolynomialModule.single_add, L.C.map_add]; rfl) x))⟩
  smul X c x := polynomialModule_addHom_ext (pmap (L.C.map (c • 𝟙 X)).hom.toLinearMap).toAddMonoidHom
      (DistribSMul.toAddMonoidHom (PolynomialModule R (L.C.obj X).V) (C (a c) : R[X])) (fun k v => by
        show pmap _ _ = (C (a c) : R[X]) • PolynomialModule.single R k v
        rw [pmap_single, ← monomial_zero_left, PolynomialModule.monomial_smul_single, zero_add]
        exact congrArg _ (L.smul X c v)) x
  s w X := cfM (L.s w X)
  fix w c := (smul_C_eq_C_smul w _).trans (congrArg C (L.fix w c))
  perm w l := (smul_C_eq_C_smul w _).trans (congrArg C (L.perm w l))
  s_nat w _ _ f v := coeffMap_polynomialMap_comm _ _ _ _ (L.s_nat w f) v
  s_rho w X γ v := coeffMap_polynomialMap_comm _ _ _ _ (L.s_rho w X γ) v
  s_smul w X r x := by
    change PolynomialModule R (L.C.obj X).V at x
    show cfM (L.s w X) (r • x) - (w • r) • cfM (L.s w X) x ∈ (ratioNormIdeal M (constPolynomialUnit δ) • ⊤ : Submodule R[X] (PolynomialModule R (L.C.obj X).V))
    induction r using Polynomial.induction_on' with
    | add p q hp hq =>
      have := add_mem hp hq
      convert this using 1
      rw [add_smul, map_add, smul_add, add_smul]; abel
    | monomial i c =>
      refine polynomialModule_map_mem_of_single ((cfM (L.s w X)).comp (DistribSMul.toAddMonoidHom _ (monomial i c : R[X])) -
        (DistribSMul.toAddMonoidHom _ (w • monomial i c : R[X])).comp (cfM (L.s w X)))
        (ratioNormIdeal M (constPolynomialUnit δ) • ⊤ : Submodule R[X] (PolynomialModule R (L.C.obj X).V)).toAddSubgroup (fun k v => ?_) x
      show cfM _ ((monomial i c : R[X]) • PolynomialModule.single R k v) -
        (w • monomial i c : R[X]) • cfM (L.s w X) (PolynomialModule.single R k v) ∈
          (ratioNormIdeal M (constPolynomialUnit δ) • ⊤ : Submodule R[X] (PolynomialModule R (L.C.obj X).V))
      rw [smul_monomial, coeffMap_single₂, PolynomialModule.monomial_smul_single, PolynomialModule.monomial_smul_single, coeffMap_single₂]
      have := single_mem norm_C (i + k) _ (L.s_smul w X c v)
      rwa [sub_eq_add_neg, PolynomialModule.single_add, ← neg_one_smul R, PolynomialModule.single_smul, neg_one_smul, ← sub_eq_add_neg] at this
  s_one X x := polynomialModule_addHom_ext (cfM (L.s 1 X)) (AddMonoidHom.id _) (fun k v => by rw [coeffMap_single₂, L.s_one]; rfl) x
  s_mul w w' X x := by
    refine polynomialModule_map_mem_of_single ((cfM (L.s w X)).comp (cfM (L.s w' X)) - cfM (L.s (w * w') X))
        (ratioNormIdeal M (constPolynomialUnit δ) • ⊤ : Submodule R[X] (PolynomialModule R (L.C.obj X).V)).toAddSubgroup (fun k v => ?_) x
    show cfM _ (cfM _ (PolynomialModule.single R k v)) - cfM _ (PolynomialModule.single R k v) ∈
          (ratioNormIdeal M (constPolynomialUnit δ) • ⊤ : Submodule R[X] (PolynomialModule R (L.C.obj X).V))
    rw [coeffMap_single₂, coeffMap_single₂, coeffMap_single₂]
    have := single_mem norm_C k _ (L.s_mul w w' X v)
    rwa [sub_eq_add_neg, PolynomialModule.single_add, ← neg_one_smul R, PolynomialModule.single_smul, neg_one_smul, ← sub_eq_add_neg] at this
def invariantsConst (R W : Type) [CommRing R] [Group W] [MulSemiringAction W R] : InvariantRing R W →+* InvariantRing R[X] W :=
  ((C : R →+* R[X]).comp (InvariantRing.val R W)).codRestrict (FixedPoints.subring R[X] W) fun c w =>
    (Polynomial.smul_C _ _).trans (congrArg C (c.2 w))
def invariantsVar (R W : Type) [CommRing R] [Group W] [MulSemiringAction W R] : InvariantRing R[X] W := ⟨X, fun w => smul_X w⟩
theorem red (c : InvariantRing R W) (P₁ : ι → R[X]) (P : ι → R) (hP : ∀ l, (P₁ l).eval (InvariantRing.val R W c) = P l) :
    Red (polynomialLevel L) L P₁ P (invariantsConst R W) (evalRingHom (InvariantRing.val R W c))
      (fun X => (PolynomialModule.eval (M := (L.C.obj X).V) (InvariantRing.val R W c)).toAddMonoidHom) (invariantsVar R W - invariantsConst R W c) where
  spc X := by rw [map_sub]; exact specialization_eval _
  ed l := eval_C
  eP := hP
  ec s := eval_C
  nat f v := eval_pmap _ _ v
  rho X γ v := eval_pmap _ _ v
  weylOperator₃ w X x := by
    refine polynomialModule_map_mem_of_single ((PolynomialModule.eval (InvariantRing.val R W c)).toAddMonoidHom.comp (cfM (L.s w X)) -
      (L.s w X).comp (PolynomialModule.eval (InvariantRing.val R W c)).toAddMonoidHom)
        (ratioNormIdeal M δ • ⊤ : Submodule R (L.C.obj X).V).toAddSubgroup (fun k v => ?_) x
    show PolynomialModule.eval _ (cfM _ (PolynomialModule.single R k v)) - L.s w X (PolynomialModule.eval _ (PolynomialModule.single R k v)) ∈
          (ratioNormIdeal M δ • ⊤ : Submodule R (L.C.obj X).V)
    rw [coeffMap_single₂, PolynomialModule.eval_single, PolynomialModule.eval_single, ← neg_mem_iff, neg_sub]
    have := L.s_smul w X (InvariantRing.val R W c ^ k) v
    rwa [smul_pow', show w • InvariantRing.val R W c = InvariantRing.val R W c from c.2 w] at this
variable {𝒢 σ Y : Type} [Group 𝒢] [MulAction Γ Y] (Q : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (N : ChangeOfWeight.FiniteCoefficientModule A Q.Δ) [Fintype ι]
theorem swap (P P' B : ι → R) (φ : InvariantRing R W) (e : ∀ l, P' l = P l + InvariantRing.val R W φ * B l) (hP : ∀ (w : W) l, w • P l = P (w • l))
    (hB : ∀ (w : W) l, w • B l = B (w • l)) (hN : ratioNormIdeal M δ ≤ diamondEliminationIdeal δ P) (hN' : ratioNormIdeal M δ ≤ diamondEliminationIdeal δ P') (hM : 0 < M)
    (hd : ∀ l, (δ l : R) ^ M = 1) (hu : (∀ l, (1 + (C (P l) + X * C (B l)) : R[X]) ^ M = 1) ∧
      ratioNormIdeal M (constPolynomialUnit δ) ≤ diamondEliminationIdeal (constPolynomialUnit δ) fun l => C (P l) + X * C (B l)) (ct : CTv L.C M δ P) (ct' : CTv L.C M δ P')
    (l : List (MvPolynomial σ (InvariantRing R W))) (hφ : MvPolynomial.C φ ∈ l) (b) (j : ℕ)
    (hb : ∀ k ≤ j + 1, SendsCocyclesToCoboundaries (kx Q 𝒜 ℬ N (L.D P hN) l) k b) :
    SendsCocyclesToCoboundaries (kx Q 𝒜 ℬ N (L.D P' hN') l) j (((Fintype.card W : MvPolynomial σ (InvariantRing R W)) * b) ^ 3) := by
  have h0 := red L 0 (fun l => C (P l) + X * C (B l)) P (fun l => by rw [map_zero, eval_add, eval_mul, eval_C, eval_X, zero_mul, add_zero])
  have h1 := red L φ (fun l => C (P l) + X * C (B l)) P' (fun l => by rw [e, eval_add, eval_mul, eval_C, eval_C, eval_X])
  have hE : ∀ (w : W) l, w • (C (P l) + X * C (B l) : R[X]) = C (P (w • l)) + X * C (B (w • l)) := fun w l => by
    rw [smul_add, smul_mul', smul_C_eq_C_smul, smul_C_eq_C_smul, smul_X, hP, hB]
  have hd' : ∀ l, (constPolynomialUnit δ l : R[X]) ^ M = 1 := fun l => by
    show (C (δ l : R) : R[X]) ^ M = 1
    rw [← map_pow, hd, map_one]
  refine kilZ_kx_mul_pow_three Q 𝒜 ℬ N (cm_mul hu.2 Q N _) (cm_mul hu.2 Q N _) (cm_prj hu.2 hN h0 Q N) (cm_prj hu.2 hN' h1 Q N)
    (alm hu.2 hN h0 hE _ (h0.reg hM hd' hu.1 ct _ N.fin)) (alm hu.2 hN' h1 hE _ (h1.reg hM hd' hu.1 ct' _ N.fin)) (fun v => ?_) l hφ b j hb
  rw [map_zero, sub_zero]
  exact sub_smul (invariantsVar R W) (invariantsConst R W φ) (show (((polynomialLevel L).D _ hu.2).obj _).V from v)
end
end SwapReduction
end Classicality
end
end
section

open CategoryTheory Polynomial
open NormFunctor (ratioNormIdeal diamondEliminationIdeal)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace KoszulSwapChain
open AlmostQuasiIsoKoszul RegularModuloRelations LevelReductionModuloInvariant SwapReduction CohomologyKillingQuotient
section
variable {A R Γ 𝒢 σ Y : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [MulAction Γ Y] (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
  {F F' : ModuleCat.{0} A ⥤ Rep.{0} R Γ} (M : ChangeOfWeight.FiniteCoefficientModule A P.Δ)
theorem kills_koszul_iff (t : FX P F M ≃ₗ[R] FX P F' M) (ht : CommutesWithActions P M t.toLinearMap) (l : List (MvPolynomial σ R)) (b : MvPolynomial σ R) (j : ℕ) :
    SendsCocyclesToCoboundaries (kx P 𝒜 ℬ M F l) j b ↔ SendsCocyclesToCoboundaries (kx P 𝒜 ℬ M F' l) j b := by
  have ht' : CommutesWithActions P M t.symm.toLinearMap := ⟨fun x v => t.injective (by
      have := ht.ha x (t.symm v)
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
      exact this.symm), fun x v => t.injective (by
      have := ht.hr x (t.symm v)
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
      exact this.symm)⟩
  exact ⟨kilZ_kx_of_retraction P 𝒜 ℬ M ht' ht t.apply_symm_apply l b j, kilZ_kx_of_retraction P 𝒜 ℬ M ht ht' t.symm_apply_apply l b j⟩
end
section
variable {A R Γ ι W : Type} [CommRing A] [CommRing R] [Group Γ] [Group W] [Fintype W] [MulAction W ι] [MulSemiringAction W R]
  {a : A →+* R} {M : ℕ} {δ : ι → Rˣ} (L : IwahoriLevelFunctor A R Γ ι W a M δ)
  {𝒢 σ Y : Type} [Group 𝒢] [MulAction Γ Y] (Q : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (N : ChangeOfWeight.FiniteCoefficientModule A Q.Δ)
theorem pres (P : ι → R) (hN : ratioNormIdeal M δ ≤ diamondEliminationIdeal δ P) (C₂ Ef : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (hF : Ef = C₂ ⋙ idealQuotientRepFunctor (diamondEliminationIdeal δ P))
    (Df : ModuleCat.{0} A ⥤ Rep.{0} (InvariantRing R W) Γ) (s : W → ∀ X, (Ef.obj X).V →+ (Ef.obj X).V) (i : ∀ X, (Df.obj X).V →+ (Ef.obj X).V)
    (inj : ∀ X, Function.Injective (i X)) (rng : ∀ X v, v ∈ Set.range (i X) ↔ ∃ x, ∑ w, s w X x = v)
    (nat : ∀ {X Y} (f : X ⟶ Y) v, i Y ((Df.map f).hom v) = (Ef.map f).hom (i X v))
    (rho : ∀ X γ v, i X ((Df.obj X).ρ γ v) = (Ef.obj X).ρ γ (i X v)) (lin : ∀ X (r : InvariantRing R W) v, i X (r • v) = InvariantRing.val _ W r • i X v)
    (u : ∀ X, (C₂.obj X).V ≃ₗ[R] (L.C.obj X).V) (un : ∀ {X Y} (f : X ⟶ Y) v, u Y ((C₂.map f).hom v) = (L.C.map f).hom (u X v))
    (ur : ∀ X γ v, u X ((C₂.obj X).ρ γ v) = (L.C.obj X).ρ γ (u X v))
    (hE : ∀ X, ((C₂.obj X).V ⧸ (diamondEliminationIdeal δ P • ⊤ : Submodule R (C₂.obj X).V)) = (Ef.obj X).V)
    (us : ∀ w X x, s w X (cast (hE X) (Submodule.Quotient.mk x)) = cast (hE X) (Submodule.Quotient.mk ((u X).symm (L.s w X (u X x)))))
    (l : List (MvPolynomial σ (InvariantRing R W))) (b) (j : ℕ) : SendsCocyclesToCoboundaries (kx Q 𝒜 ℬ N Df l) j b ↔ SendsCocyclesToCoboundaries (kx Q 𝒜 ℬ N (L.D P hN) l) j b := by
  subst hF
  let X := ModuleCat.of A N.X
  let κ : ((C₂.obj X).V ⧸ (diamondEliminationIdeal δ P • ⊤ : Submodule R (C₂.obj X).V)) ≃ₗ[R] (L.C.obj X).V ⧸ eliminationSubmodule L P X :=
    Submodule.Quotient.equiv _ _ (u X) (by rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range])
  have hκ : ∀ x, κ (∑ w, s w X (Submodule.Quotient.mk x)) = L.mkE P X (L.nrm X (u X x)) := fun x => by
    rw [L.nrm_apply, map_sum]
    refine (map_sum κ _ _).trans (Finset.sum_congr rfl fun w _ => (congrArg κ (us w X x)).trans ?_)
    exact congrArg Submodule.Quotient.mk ((u X).apply_symm_apply _)
  let t : (Df.obj X).V →ₗ[InvariantRing R W] ((L.D P hN).obj X).V :=
    { toFun := fun v => ⟨κ (i X v), by
        obtain ⟨y, hy⟩ := (rng X (i X v)).1 ⟨v, rfl⟩
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        exact ⟨u X x, (hκ x).symm.trans (congrArg κ hy)⟩⟩
      map_add' := fun v v' => Subtype.ext ((congrArg κ (map_add (i X) v v')).trans (map_add κ _ _))
      map_smul' := fun c v => Subtype.ext ((congrArg κ (lin X c v)).trans (κ.map_smul _ _)) }
  have hb : Function.Bijective t := ⟨fun v v' h => inj X (κ.injective (congrArg Subtype.val h)), by
    rintro ⟨_, x, rfl⟩
    obtain ⟨y, rfl⟩ := (u X).surjective x
    obtain ⟨v, hv⟩ := (rng X _).2 ⟨Submodule.Quotient.mk y, rfl⟩
    exact ⟨v, Subtype.ext ((congrArg κ hv).trans (hκ y))⟩⟩
  refine kills_koszul_iff Q 𝒜 ℬ N (LinearEquiv.ofBijective t hb) ⟨fun x v => Subtype.ext ?_, fun γ v => Subtype.ext ?_⟩ l b j
  · refine (congrArg κ (nat (ModuleCat.ofHom (N.act x)) v)).trans ?_
    show κ _ = ((L.E P).map (ModuleCat.ofHom (N.act x))).hom (κ (i X v))
    induction i X v using Submodule.Quotient.induction_on with
    | H y => exact congrArg Submodule.Quotient.mk (un _ y)
  · refine (congrArg κ (rho X γ v)).trans ?_
    show κ _ = ((L.E P).obj X).ρ γ (κ (i X v))
    induction i X v using Submodule.Quotient.induction_on with
    | H y => exact congrArg Submodule.Quotient.mk (ur _ γ y)
end
def expo : ℕ → ℕ
  | 0 => 1
  | k + 1 => 3 * (expo k + 1)
theorem chain {T : Type} [CommRing T] (E : ℕ → ChangeOfWeight.NonnegCochainComplex T) (w b : T) (r : ℕ)
    (h : ∀ k < r, ∀ b j, (∀ i ≤ j + 1, SendsCocyclesToCoboundaries (E k) i b) → SendsCocyclesToCoboundaries (E (k + 1)) j ((w * b) ^ 3)) (j : ℕ)
    (hb : ∀ i ≤ j + r, SendsCocyclesToCoboundaries (E 0) i b) : SendsCocyclesToCoboundaries (E r) j ((w * b) ^ expo r) := by
  induction r generalizing j with
  | zero => rw [expo, pow_one]; exact (hb j le_rfl).mul w
  | succ r ih =>
    have := (h r (Nat.lt_succ_self r) _ j fun i hi => ih (fun k hk => h k (by omega)) i fun i' hi' => hb i' (by omega)).mul (b ^ 3)
    convert this using 1
    rw [expo]; ring
end KoszulSwapChain
end Classicality
end
end
section

open CategoryTheory IsDedekindDomain NumberField NormFunctor ChangeOfWeight Filter
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace Classicality
namespace PackageSwapEquivalence
open AlmostQuasiIsoKoszul SwapReduction HeckeValueSums WeylValueOnFunctions KoszulSwapChain CohomologyKillingQuotient KoszulNakayamaNullhomotopy
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] (𝒬 : GlobalLevelData Λ m ℋ) {A O : Type} [CommRing A] [CommRing O] [Algebra O A] (J : Ideal A) (n : ℕ)
theorem o_fix (w : NormFunctor.WQ q m) (a : A) : w • 𝒬.o J n a = 𝒬.o J n a := DiamondLaurentRing.smul_alg (NormFunctor.WQ q m) w _
theorem laurent_single_eq_mul_prod_zpow₂ (e : PlaceRankIndex q m → ℤ) (o : O) :
    𝒬.laurentToHecke J n (AddMonoidAlgebra.single e o) = 𝒬.o J n (algebraMap O A o) * ((∏ z, 𝒬.t J n z ^ e z : (𝒬.R J n)ˣ) : 𝒬.R J n) :=
  AddMonoidAlgebra.liftNC_single _ _ _ _
theorem laurent_mapDomain_eq_smul (w : NormFunctor.WQ q m) (x : LaurentRingAtQ O q m) :
    𝒬.laurentToHecke J n (AddMonoidAlgebra.mapDomain (fun e y => e (w⁻¹ • y)) x) = w • 𝒬.laurentToHecke J n x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [AddMonoidAlgebra.mapDomain_add, map_add, map_add, smul_add, hx, hy]
  | single e o =>
    rw [AddMonoidAlgebra.mapDomain_single, laurent_single_eq_mul_prod_zpow₂, laurent_single_eq_mul_prod_zpow₂, smul_mul', o_fix]
    congr 1
    have h1 : ∀ z, Units.map (MulSemiringAction.toRingHom (NormFunctor.WQ q m) (𝒬.R J n) w).toMonoidHom (𝒬.t J n z) = 𝒬.t J n (w • z) :=
      fun z => Units.ext (DiamondLaurentRing.smul_t (NormFunctor.WQ q m) w z)
    show _ = ((Units.map (MulSemiringAction.toRingHom (NormFunctor.WQ q m) (𝒬.R J n) w).toMonoidHom (∏ z, 𝒬.t J n z ^ e z) : (𝒬.R J n)ˣ) : 𝒬.R J n)
    rw [map_prod, ← Equiv.prod_comp (MulAction.toPerm w)]
    simp only [map_zpow, h1, MulAction.toPerm_apply, inv_smul_smul]
theorem fam_smul {h : ℕ} (η : Fin h → A) (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) (hc : Eqv c) (w : NormFunctor.WQ q m) (z) :
    w • 𝒬.P J η c n z = 𝒬.P J η c n (w • z) := by
  unfold GlobalLevelData.P
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [smul_mul', o_fix, hc, laurent_mapDomain_eq_smul]
theorem fam_mem {h : ℕ} (η : Fin h → A) (hη : ∀ a, η a ∈ J) (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) (z) :
    𝒬.P J η c n z ∈ J.map (𝒬.o J n) :=
  Submodule.sum_mem _ fun a _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hη a))
theorem o_zero (x : A) (hx : x ∈ J ^ Λ.κ n) : 𝒬.o J n x = 0 := by
  show algebraMap (𝒬.T J n) _ (MvPolynomial.C (Ideal.Quotient.mk _ x)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero, map_zero]
theorem del_pow (z) : (𝒬.δ J n z : 𝒬.R J n) ^ l ^ n = 1 := by
  show (DiamondLaurentRing.diamondLaurentDeltaUnit z : (DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (PlaceRankIndex q m) (l ^ n))ˣ).val ^ l ^ n = 1
  unfold DiamondLaurentRing.diamondLaurentDeltaUnit
  dsimp only
  rw [AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.one_def]
  congr 1
  ext y
  · exact (nsmul_eq_mul _ _).trans (by rw [ZMod.natCast_self, zero_mul]; rfl)
  · simp
variable {𝒬 J} {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] [SMulCommClass Γ ℋ Z] [Fact l.Prime] (hg : Good 𝒬 J)
  {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)} (hC : IsC 𝒬 J Γ Z 𝒞 e)
  {𝒞' : PrimeToPFunctor A Γ U (𝒬.R J)} {e' : ∀ n (X : ModuleCat.{0} A), ((𝒞'.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)} (hC' : IsC 𝒬 J Γ Z 𝒞' e')
def cmp (X : ModuleCat.{0} A) : ((𝒞'.F n).obj X).V ≃ₗ[𝒬.R J n] ((𝒞.F n).obj X).V :=
  { (psi hC' n X hg).trans (psi hC n X hg).symm with
    map_smul' := fun r x => (psi hC n X hg).injective (by
      show psi hC n X hg ((psi hC n X hg).symm (psi hC' n X hg (r • x))) = psi hC n X hg (r • (psi hC n X hg).symm (psi hC' n X hg x))
      rw [psi_lin, psi_lin, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]) }
theorem cmp_val (X : ModuleCat.{0} A) (x) : e n X (cmp n hg hC hC' X x) = e' n X x :=
  congrArg (fun v : IwahoriPowerInvariants.IwahoriPowerFixed (levelTranslationRep 𝒬 J Z n X) (l ^ n) => v.1.val) ((psi hC n X hg).apply_symm_apply (psi hC' n X hg x))
theorem killed_cochainPackage_iff_killed_level {h : ℕ} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J Γ Z η c) (P₀ : PlaceRankIndex q m → 𝒬.R J n)
    (hP : P₀ = 𝒬.P J η c n) (hN : ratioNormIdeal (l ^ n) (𝒬.δ J n) ≤ diamondEliminationIdeal (𝒬.δ J n) P₀)
    {𝒢 σ Y : Type} [Group 𝒢] [MulAction Γ Y] (Q : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (N : FiniteCoefficientModule A Q.Δ) (L) (b) (j : ℕ) :
    SendsCocyclesToCoboundaries (kx Q 𝒜 ℬ N (Pk.𝒟.F n) L) j b ↔ SendsCocyclesToCoboundaries (kx Q 𝒜 ℬ N ((lev hC n hg).D P₀ hN) L) j b := by
  subst hP
  refine pres (lev hC n hg) Q 𝒜 ℬ N _ hN (Pk.𝒞.F n) (Pk.ℰ.F n) (Pk.hE.F n) (Pk.𝒟.F n) (Pk.s n) (Pk.i n) (Pk.hD.inj n) (Pk.hD.rng n)
    (Pk.hD.nat n) (Pk.hD.rho n) (Pk.hD.lin n) (cmp n hg hC Pk.hC) (fun f v => hC.inj n _ (funext fun z => ?_))
    (fun X γ v => hC.inj n _ (funext fun z => ?_)) (fun X => by rw [Pk.hE.F n]; rfl) (fun w X x => ?_) L b j
  · exact (congrFun (cmp_val n hg hC Pk.hC _ _) z).trans ((Pk.hC.nat n f v z).trans
      ((hC.nat n f _ z).trans (congrArg _ (congrFun (cmp_val n hg hC Pk.hC _ v) z))).symm)
  · exact (congrFun (cmp_val n hg hC Pk.hC _ _) z).trans ((Pk.hC.act n X γ v z).trans
      ((hC.act n X γ _ z).trans (congrFun (cmp_val n hg hC Pk.hC _ v) _)).symm)
  · obtain ⟨Y, hY⟩ := SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) _ _ (finite_iwahoriPower_quotient_cap n hg (permElementPi w))
    refine Pk.weylOperator₃ n w X x _ Y hY fun z => ?_
    rw [← cmp_val n hg hC Pk.hC X x]
    exact (congrFun ((cmp_val n hg hC Pk.hC X _).symm.trans (congrArg (e n X) ((cmp n hg hC Pk.hC X).apply_symm_apply _))) z).trans
      (wey_apply_eq_sum_translates hC n X hg w Y hY _ z)
end PackageSwapEquivalence
open PackageSwapEquivalence AlmostQuasiIsoKoszul SwapReduction HeckeValueSums WeylValueOnFunctions KoszulSwapChain CohomologyKillingQuotient KoszulNakayamaNullhomotopy CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation in
theorem dSwap_holds (hE : T.EEx) : T.InvariantFamilyChange := by
  intro l _ h
  obtain ⟨n₁, h₀⟩ := hE l h
  choose n₂ h₂ using fun k => NormFunctor.BinomialDivisibilityUnipotence.unip l k k Fact.out
  refine ⟨fun k => max (n₁ k) (max (n₂ k) k), ?_⟩
  intro E hfd
  have h₁ := h₀ E hfd
  intro A _ _ J η F _ _ q m U Λ ℋ Γ Z _ _ _ _ _ 𝒬 hη hJ hm hS hT c c' Pk Pk' r φ 𝒢 σ Y _ _ P 𝒜 ℬ M θ hc hc' ⟨φ₀, Q, hQ, hφ, hd⟩ _
  have hEx := h₁ A J η F q m U Λ ℋ Γ Z 𝒬 hη hJ hm (fun n => (hS n).imp id fun h => (le_max_left _ _).trans h) hT Pk.𝒞 Pk.e Pk.hC
  have hl : (l : A) ∈ J := by
    have := hJ (l : OE E) (by
      show ‖((l : ℕ) : Ql l)‖ < 1
      rw [show ((l : ℕ) : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) from (map_natCast _ _).symm]
      exact (PadicAlgCl.norm_extends l _).trans_lt Padic.norm_p_lt_one)
    rwa [map_natCast] at this
  have hln : ∀ n, (l : A) ^ n ∈ J ^ Λ.κ n := fun n => by
    rcases hS n with h0 | h0
    · rw [h0, pow_zero, Ideal.one_eq_top]; trivial
    · exact Ideal.pow_le_pow_right ((le_max_right _ _).trans ((le_max_right _ _).trans h0)) (Ideal.pow_mem_pow hl n)
  have hg : Good 𝒬 J := ⟨hm, fun n => by
    rw [← map_natCast ((MvPolynomial.C : _ →+* 𝒬.T J n).comp (Ideal.Quotient.mk _)), RingHom.comp_apply, Nat.cast_pow,
      Ideal.Quotient.eq_zero_iff_mem.2 (hln n), map_zero]⟩
  have hun : ∀ n (S : Type) [CommRing S] (f : 𝒬.R J n →+* S) (δ : PlaceRankIndex q m → Sˣ) (B : PlaceRankIndex q m → S),
      (∀ i, B i ∈ (J.map (𝒬.o J n)).map f) → (∀ i, (1 + B i) ^ l ^ n = 1) ∧ ratioNormIdeal (l ^ n) δ ≤ diamondEliminationIdeal δ B := fun n S _ f δ B hB => by
    have hz : ∀ x ∈ J ^ Λ.κ n, f (𝒬.o J n x) = 0 := fun x hx => by rw [o_zero 𝒬 J n x hx, map_zero]
    rcases hS n with h0 | h0
    · have : (1 : S) = 0 := by
        have := hz 1 (by rw [h0, pow_zero, Ideal.one_eq_top]; trivial)
        rwa [map_one, map_one] at this
      have := subsingleton_of_zero_eq_one this.symm
      exact ⟨fun i => Subsingleton.elim _ _, fun x _ => by rw [Subsingleton.elim x 0]; exact zero_mem _⟩
    · refine h₂ (Λ.κ n) n ((le_max_left _ _).trans ((le_max_right _ _).trans h0)) S _ _ δ B ?_ ?_ hB
      · have := hz _ (Ideal.pow_mem_pow hl (Λ.κ n))
        rwa [map_pow, map_pow, map_natCast, map_natCast] at this
      · rw [Ideal.map_map, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]; exact hz
  let cc : ℕ → ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ (OE E) q m := fun k n z a =>
    c n z a + ∑ i : Fin r, if i.val < k then φ₀ i n * Q i n z a else 0
  have c0 : ∀ n, 𝒬.P J η (cc 0) n = 𝒬.P J η c n := fun n => by
    funext z; simp [GlobalLevelData.P, cc]
  have cr : ∀ n, 𝒬.P J η (cc r) n = 𝒬.P J η c' n := fun n => by
    funext z
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [cc, Fin.is_lt, if_true]
    rw [map_add, ← hd, ← map_add, add_sub_cancel]
  have cs : ∀ n (k : Fin r) z, 𝒬.P J η (cc (k + 1)) n z = 𝒬.P J η (cc k) n z + InvariantRing.val _ _ (φ k n) * 𝒬.P J η (Q k) n z := fun n k z => by
    unfold GlobalLevelData.P
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : cc (k + 1) n z a = cc k n z a + φ₀ k n * Q k n z a := by
      simp only [cc]
      rw [add_assoc]; congr 1
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), ← Finset.sum_erase_add (Finset.univ) _ (Finset.mem_univ k),
        if_pos (Nat.lt_succ_self _), if_neg (lt_irrefl _), add_zero]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have : i.val ≠ k.val := fun e => (Finset.mem_erase.1 hi).1 (Fin.ext e)
      exact if_congr (by omega) rfl rfl
    rw [this, map_add, map_mul, hφ]; ring
  have ce : ∀ n k, k ≤ r → ∀ (w : NormFunctor.WQ q m) z, w • 𝒬.P J η (cc k) n z = 𝒬.P J η (cc k) n (w • z) := fun n k hk w z => by
    induction k with
    | zero => rw [c0]; exact fam_smul 𝒬 J n η c hc w z
    | succ k ih =>
      have e1 := cs n ⟨k, hk⟩
      simp only at e1
      rw [e1, e1, smul_add, smul_mul', ih (by omega), fam_smul 𝒬 J n η _ (hQ _)]
      congr 2; exact (φ ⟨k, hk⟩ n).2 w
  have hN : ∀ n k, ratioNormIdeal (l ^ n) (𝒬.δ J n) ≤ diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η (cc k) n) := fun n k =>
    (hun n _ (RingHom.id _) _ _ fun i => Ideal.mem_map_of_mem (RingHom.id _) (fam_mem 𝒬 J n η hη _ i)).2
  have ct : ∀ n k, CTv (lev Pk.hC n hg).C (l ^ n) (𝒬.δ J n) (𝒬.P J η (cc k) n) := fun n k => (hEx (cc k)).choose_spec.ct n
  refine ⟨expo r, fun b hb j => ?_⟩
  set L := List.ofFn (fun i => cR σ (φ i)) ++ θ with hL
  rw [kills_iff_eventually]
  intro i
  have hall : ∀ᶠ n in (U : Filter ℕ), ∀ k ∈ Finset.range (j + r + 1), SendsCocyclesToCoboundaries ((Pk.𝒟.cy P 𝒜 ℬ M).kos L |>.X n i) k (b n) :=
    (Filter.eventually_all_finset _).2 fun k _ => (kills_iff_eventually _ _ _).1 (hb k) i
  filter_upwards [hall] with n hn
  rw [kos_X] at hn ⊢
  refine (killed_cochainPackage_iff_killed_level n hg Pk.hC Pk' _ (cr n) (hN n r) P 𝒜 ℬ (M.q i) _ _ j).2 ?_
  refine chain (fun k => kx P 𝒜 ℬ (M.q i) ((lev Pk.hC n hg).D _ (hN n k)) (L.map fun x => x n)) (Fintype.card (NormFunctor.WQ q m)) (b n) r
    (fun k hk b' j' hb' => ?_) j fun k hk => ?_
  swap
  · have h0 : SendsCocyclesToCoboundaries (kx P 𝒜 ℬ (M.q i) (Pk.𝒟.F n) (L.map fun x => x n)) k (b n) := hn k (Finset.mem_range.2 (by omega))
    exact (killed_cochainPackage_iff_killed_level n hg Pk.hC Pk _ (c0 n) (hN n 0) P 𝒜 ℬ (M.q i) _ _ k).1 h0
  refine SwapReduction.swap (lev Pk.hC n hg) P 𝒜 ℬ (M.q i) _ _ (𝒬.P J η (Q ⟨k, hk⟩) n) (φ ⟨k, hk⟩ n) (cs n ⟨k, hk⟩) (ce n k hk.le)
    (fam_smul 𝒬 J n η _ (hQ _)) (hN n k) (hN n (k + 1)) (pow_pos (Fact.out : l.Prime).pos n) (del_pow 𝒬 J n)
    (hun n _ Polynomial.C _ _ fun z => add_mem (Ideal.mem_map_of_mem _ (fam_mem 𝒬 J n η hη _ z))
      (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (fam_mem 𝒬 J n η hη _ z)))) (ct n k) (ct n (k + 1)) _ ?_ b' j' hb'
  exact List.mem_map.2 ⟨cR σ (φ ⟨k, hk⟩), List.mem_append_left _ (List.mem_ofFn.2 ⟨_, rfl⟩), rfl⟩
end Classicality
end
end
