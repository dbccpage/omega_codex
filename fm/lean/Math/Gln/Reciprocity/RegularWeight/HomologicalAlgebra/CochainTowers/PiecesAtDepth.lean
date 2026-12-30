import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.TripleExactSequence
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.NoCompanionPoint
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.ChainMapsAndCones
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
section

open ChangeOfWeight Filter MvPolynomial
open scoped Classical

noncomputable section
namespace Classicality
namespace PiecesAssembly
theorem pieces_of (h₃ : PieceKillingDefs.CofKill) (h₄ : PieceKillingDefs.ZeroKill) (h₅ : PieceKillingDefs.ConstKill) : DepthPiecesDefs.Pieces := by
  intro hLaw hMaps hCoef A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ M a ϖ u D θ hS hF hFib i
  obtain ⟨htf, exists_place_above₆⟩ := hFib
  obtain ⟨k, hk, hact, hcof⟩ := exists_place_above₆ i
  have hM := hMaps A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ
  have hC := hCoef A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ
  have hL := hLaw (fun n => MvPolynomial σ (R n)) U
  obtain ⟨φ₂, hφ₂⟩ := hM.2.1 _ _ (FilteredModuleSubQuotient.incl M i)
  obtain ⟨ψ₂, hψ₂⟩ := hM.2.1 _ _ (FilteredModuleSubQuotient.proj M (M.F i) (M.stab i))
  obtain ⟨hSs, hSq, ses₂⟩ := hM.2.2.1 _ _ _ _ _ φ₂ ψ₂ hS (FilteredModuleSubQuotient.shortExact_incl_proj M i) hφ₂ hψ₂
  obtain ⟨φ₁, hφ₁⟩ := hM.2.1 _ _ (FilteredModuleSubQuotient.mulPowHom M ϖ k i hk)
  obtain ⟨ψ₁, hψ₁⟩ := hM.2.1 _ _ (FilteredModuleSubQuotient.proj (FilteredModuleSubQuotient.sub M i) _ (FilteredModuleSubQuotient.range_stab M ϖ k i hk))
  obtain ⟨hSw, hSk, ses₁⟩ := hM.2.2.1 _ _ _ _ _ φ₁ ψ₁ hSs (FilteredModuleSubQuotient.ses_mulk_proj M ϖ k i hk htf) hφ₁ hψ₁
  have bdd : ∀ N : ProfiniteCoefficientModule A P.Δ, 𝒳.Sees N → ((((𝒳.tw P N).cy 𝒜 ℬ).cone (uX R a - 𝒳.cA σ u)).kos θ).Bdd U := fun N h =>
    KoszulKilling.bdd_kos hLaw ((hL.2.2.2.2.1 _ _).1 (hC.2.2.2 D hF N h).1) θ
  have onto : ∀ N : ProfiniteCoefficientModule A P.Δ, 𝒳.Sees N → ((((𝒳.tw P N).cy 𝒜 ℬ).cone (uX R a - 𝒳.cA σ u)).kos θ).Onto U := fun N h =>
    KoszulKilling.onto_kos hLaw ((hL.2.2.2.2.1 _ _).2.1 (hM.1 N h).1) θ
  refine ⟨_, _, _, _,
    KoszulKilling.homKos ((φ₁.cy (𝒜 := 𝒜) (ℬ := ℬ) (fun _ a => a) fun _ _ a => a).cone (uX R a - 𝒳.cA σ u)) θ,
    KoszulKilling.homKos ((ψ₁.cy (𝒜 := 𝒜) (ℬ := ℬ) (fun _ a => a) fun _ _ a => a).cone (uX R a - 𝒳.cA σ u)) θ,
    KoszulKilling.homKos ((φ₂.cy (𝒜 := 𝒜) (ℬ := ℬ) (fun _ a => a) fun _ _ a => a).cone (uX R a - 𝒳.cA σ u)) θ,
    KoszulKilling.homKos ((ψ₂.cy (𝒜 := 𝒜) (ℬ := ℬ) (fun _ a => a) fun _ _ a => a).cone (uX R a - 𝒳.cA σ u)) θ,
    KoszulKilling.shortExact_koszul hLaw _ _ (hL.2.2.2.2.2.1 _ _ _ _ _ _ ses₁) θ,
    KoszulKilling.shortExact_koszul hLaw _ _ (hL.2.2.2.2.2.1 _ _ _ _ _ _ ses₂) θ,
    bdd _ hSw, bdd _ hSs, bdd _ hSk, bdd _ hSq, bdd _ hS, onto _ hSw, onto _ hSs, onto _ hSk, onto _ hSq, onto _ hS,
    fun β hb => h₃ hLaw hMaps A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ M _ (FilteredModuleSubQuotient.idToPowFiltration M ϖ k i hk) (FilteredModuleSubQuotient.idFromPowFiltration M ϖ k i hk hcof) _ θ
      (fun _ => rfl) (fun _ => rfl) β hb, ?_, fun β j h => h₅ A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ M i _ θ β j h⟩
  intro j x
  have h0 := h₄ hLaw A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ (FilteredModuleSubQuotient.qk M ϖ k i hk) a u (FilteredModuleSubQuotient.qk_act_eq_zero P a M ϖ k i hk hact)
  exact hL.2.2.2.1 _ j _ (KoszulKilling.tower_kil_pow_of_le (KoszulKilling.koszul_kills_pow hLaw h0 θ j)
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))) x
end PiecesAssembly
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

noncomputable section
namespace Classicality
namespace InductionCochainFunctoriality
theorem cohomologyMap_eq_self {S : Type} [CommRing S] {C : NonnegCochainComplex S} (f : NonnegCochainMap C C) (j : ℕ) (h : ∀ v, f.f j v = v) (x : ComplexCohomology C j) :
    hm f j x = x := by
  induction x using Submodule.Quotient.induction_on with
  | H v => exact congrArg Submodule.Quotient.mk (Subtype.ext (h v))

section
variable {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
theorem coefficientChangeMap_comp {N N' N'' : Rep.{0} T Γ} (u : N ⟶ N') (u' : N' ⟶ N'') (u'' : N ⟶ N'')
    (e : ∀ w, u'.hom (u.hom w) = u''.hom w) : ∀ j v, (coefficientChangeMap 𝒜 ℬ u').f j ((coefficientChangeMap 𝒜 ℬ u).f j v) = (coefficientChangeMap 𝒜 ℬ u'').f j v :=
  fun j v => Subtype.ext (funext fun y => by
    show (if 𝒜.fr.mem (Set.range y) then u'.hom (if 𝒜.fr.mem (Set.range y) then u.hom (v.1 y) else 0) else 0) =
      if 𝒜.fr.mem (Set.range y) then u''.hom (v.1 y) else 0
    by_cases hy : 𝒜.fr.mem (Set.range y)
    · rw [if_pos hy, if_pos hy, if_pos hy]; exact e _
    · rw [if_neg hy, if_neg hy])
theorem coefficientChangeMap_eq_self {N : Rep.{0} T Γ} (u : N ⟶ N) (e : ∀ w, u.hom w = w) : ∀ j v, (coefficientChangeMap 𝒜 ℬ u).f j v = v :=
  fun j v => Subtype.ext (funext fun y => by
    show (if 𝒜.fr.mem (Set.range y) then u.hom (v.1 y) else 0) = v.1 y
    split_ifs with h
    · exact e _
    · exact (v.2.2 y (Or.inl h)).symm)
end

section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ)
theorem ind_comp {M M' M'' : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom M M') (ψ : FiniteCoefficientModule.Hom M' M'') (χ : FiniteCoefficientModule.Hom M M'')
    (e : ∀ v, ψ.1 (φ.1 v) = χ.1 v) (f) : (indMap P F ψ).hom ((indMap P F φ).hom f) = (indMap P F χ).hom f :=
  Subtype.ext (funext fun g => by
    show fm F ψ.1 (fm F φ.1 (f.1 g)) = fm F χ.1 (f.1 g)
    rw [functorMap_comp₂, show ψ.1 ∘ₗ φ.1 = χ.1 from LinearMap.ext e])
theorem ind_id {M : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom M M) (e : ∀ v, φ.1 v = v) (f) : (indMap P F φ).hom f = f :=
  Subtype.ext (funext fun g => by
    show fm F φ.1 (f.1 g) = f.1 g
    rw [show φ.1 = LinearMap.id from LinearMap.ext e]
    unfold fm; rw [ModuleCat.ofHom_id, CategoryTheory.Functor.map_id]; rfl)
end
end InductionCochainFunctoriality
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

noncomputable section
namespace Classicality
namespace CofinalKilling
section
variable {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
def bX {N N' : Rep.{0} T Γ} (u : N ⟶ N') (θ : T) : NonnegCochainMap ((cyC 𝒜 ℬ N).cone (mulC _ θ)) ((cyC 𝒜 ℬ N').cone (mulC _ θ)) :=
  NonnegCochainMap.coneMap (coefficientChangeMap 𝒜 ℬ u) fun j v => by simp [mulC]
theorem bX_apply_bX_of_comp {N N' N'' : Rep.{0} T Γ} (u : N ⟶ N') (u' : N' ⟶ N'') (u'' : N ⟶ N'') (θ : T)
    (e : ∀ w, u'.hom (u.hom w) = u''.hom w) : ∀ j v, (bX 𝒜 ℬ u' θ).f j ((bX 𝒜 ℬ u θ).f j v) = (bX 𝒜 ℬ u'' θ).f j v :=
  KoszulConeHom.cone_comp _ _ _ _ _ _ (InductionCochainFunctoriality.coefficientChangeMap_comp 𝒜 ℬ u u' u'' e)
theorem bX_apply_of_eq_id {N : Rep.{0} T Γ} (u : N ⟶ N) (θ : T) (e : ∀ w, u.hom w = w) : ∀ j v, (bX 𝒜 ℬ u θ).f j v = v :=
  KoszulConeHom.cone_id _ _ (InductionCochainFunctoriality.coefficientChangeMap_eq_self 𝒜 ℬ u e)
end

section
variable {A Γ 𝒢 σ : Type} [CommRing A] [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ)
theorem rep_key {M N : ProfiniteCoefficientModule A P.Δ} (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N M) (hfg : ∀ v, f.1 (g.1 v) = v)
    (φ : (𝒳.tw P M).Hom (𝒳.tw P N)) (ψ : (𝒳.tw P N).Hom (𝒳.tw P M)) (hφ : IsTowerHomOfModuleMap 𝒳 P f.1 φ) (hψ : IsTowerHomOfModuleMap 𝒳 P g.1 ψ)
    (n i i' : ℕ) (h₁ : ψ.σ (φ.σ i) ≤ i') (h₂ : i ≤ i') (w) :
    (φ.f n i).hom ((ψ.f n (φ.σ i)).hom (((𝒳.tw P N).tr n h₁).hom w)) = ((𝒳.tw P N).tr n h₂).hom w := by
  obtain ⟨hf, hφi⟩ := hφ.2 i
  obtain ⟨hg, hψi⟩ := hψ.2 (φ.σ i)
  refine Subtype.ext (funext fun γ => ?_)
  show ((φ.f n i).hom ((ψ.f n (φ.σ i)).hom (((𝒳.tw P N).tr n h₁).hom w))).1 γ = fm (𝒳.F n) (quotientTransition N h₂).1 (w.1 γ)
  refine (hφi n _ γ).trans ?_
  refine (congrArg (fm (𝒳.F n) _) (hψi n _ γ)).trans ?_
  show fm (𝒳.F n) _ (fm (𝒳.F n) _ (fm (𝒳.F n) (quotientTransition N h₁).1 (w.1 γ))) = _
  refine (congrArg (fm (𝒳.F n) _) (functorMap_comp₂ (𝒳.F n) _ _ _)).trans ?_
  refine (functorMap_comp₂ (𝒳.F n) _ _ _).trans ?_
  refine congrArg (fun L => fm (𝒳.F n) L (w.1 γ)) (Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_))
  show Submodule.Quotient.mk (f.1 (g.1 v)) = Submodule.Quotient.mk v
  rw [hfg]
end
end CofinalKilling

theorem CofinalKilling.cofKill_holds : PieceKillingDefs.CofKill := by
  intro hLaw hMaps A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ M N f g c θ hgf hfg β hβ j x
  have hM := hMaps A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ
  have hL := hLaw (fun n => MvPolynomial σ (R n)) U
  obtain ⟨φ, hφ⟩ := hM.2.1 M N f
  obtain ⟨ψ, hψ⟩ := hM.2.1 N M g
  let Φ := KoszulConeHom.kosHom ((φ.cy (𝒜 := 𝒜) (ℬ := ℬ) (fun _ a => a) fun _ _ a => a).cone c) θ
  let Ψ := KoszulConeHom.kosHom ((ψ.cy (𝒜 := 𝒜) (ℬ := ℬ) (fun _ a => a) fun _ _ a => a).cone c) θ
  let Ι := KoszulConeHom.kosHom ((((𝒳.tw P N).idH).cy (𝒜 := 𝒜) (ℬ := ℬ) (fun _ a => a) fun _ _ a => a).cone c) θ
  have hI : ∀ j x, Ι.lm U j x = x := by
    intro j x
    refine (hL.2.1 _ Ι 1 (fun i => ⟨le_refl i, Eventually.of_forall fun n j v => ?_⟩) j x).trans (one_smul _ x)
    rw [Pi.one_apply, one_smul]
    refine (InductionCochainFunctoriality.cohomologyMap_eq_self _ j (fun w => KoszulConeHom.kos_id _ (CofinalKilling.bX_apply_of_eq_id 𝒜 ℬ (𝟙 _) (c n) (fun _ => rfl)) θ j w) v).trans ?_
    exact (InductionCochainFunctoriality.cohomologyMap_eq_self _ j (fun w => (((((𝒳.tw P N).cy 𝒜 ℬ).cone c).kos θ)).tr_id n i j w) v).symm
  have hc : ∀ j x, Φ.lm U j (Ψ.lm U j x) = Ι.lm U j x := by
    refine hL.1 _ _ _ Ψ Φ Ι (fun i => ⟨max (ψ.σ (φ.σ i)) i, le_max_left _ _, le_max_right _ _,
      Eventually.of_forall fun n j v => ?_⟩)
    simp only [cohomologyMap_comp₅]
    refine cohomologyMap_congr₃ _ _ j (fun w => ?_) v
    have key : ∀ w, (KoszulConeHom.kosMap (T := ((𝒳.tw P M).cy 𝒜 ℬ).cone c) (T' := ((𝒳.tw P N).cy 𝒜 ℬ).cone c)
          (CofinalKilling.bX 𝒜 ℬ (φ.f n i) (c n)) θ).f j
        ((KoszulConeHom.kosMap (T := ((𝒳.tw P N).cy 𝒜 ℬ).cone c) (T' := ((𝒳.tw P M).cy 𝒜 ℬ).cone c)
          (CofinalKilling.bX 𝒜 ℬ (ψ.f n (φ.σ i)) (c n)) θ).f j
          ((KoszulConeHom.kosMap (T := ((𝒳.tw P N).cy 𝒜 ℬ).cone c) (T' := ((𝒳.tw P N).cy 𝒜 ℬ).cone c)
            ((((𝒳.tw P N).cy 𝒜 ℬ).cone c).tr n (le_max_left (ψ.σ (φ.σ i)) i)) θ).f j w)) =
        (KoszulConeHom.kosMap (T := ((𝒳.tw P N).cy 𝒜 ℬ).cone c) (T' := ((𝒳.tw P N).cy 𝒜 ℬ).cone c)
          (CofinalKilling.bX 𝒜 ℬ (𝟙 ((𝒳.tw P N).N n i)) (c n)) θ).f j
          ((KoszulConeHom.kosMap (T := ((𝒳.tw P N).cy 𝒜 ℬ).cone c) (T' := ((𝒳.tw P N).cy 𝒜 ℬ).cone c)
            ((((𝒳.tw P N).cy 𝒜 ℬ).cone c).tr n (le_max_right (ψ.σ (φ.σ i)) i)) θ).f j w) := by
      intro w
      rw [KoszulConeHom.kos_comp (T := ((𝒳.tw P N).cy 𝒜 ℬ).cone c) (T' := ((𝒳.tw P N).cy 𝒜 ℬ).cone c)
          (T'' := ((𝒳.tw P M).cy 𝒜 ℬ).cone c)
          ((((𝒳.tw P N).cy 𝒜 ℬ).cone c).tr n (le_max_left (ψ.σ (φ.σ i)) i)) (CofinalKilling.bX 𝒜 ℬ (ψ.f n (φ.σ i)) (c n))
          (CofinalKilling.bX 𝒜 ℬ ((𝒳.tw P N).tr n (le_max_left (ψ.σ (φ.σ i)) i) ≫ ψ.f n (φ.σ i)) (c n))
          (CofinalKilling.bX_apply_bX_of_comp 𝒜 ℬ ((𝒳.tw P N).tr n (le_max_left (ψ.σ (φ.σ i)) i)) (ψ.f n (φ.σ i)) _ (c n) (fun _ => rfl)),
        KoszulConeHom.kos_comp (T := ((𝒳.tw P N).cy 𝒜 ℬ).cone c) (T' := ((𝒳.tw P M).cy 𝒜 ℬ).cone c)
          (T'' := ((𝒳.tw P N).cy 𝒜 ℬ).cone c)
          (CofinalKilling.bX 𝒜 ℬ ((𝒳.tw P N).tr n (le_max_left (ψ.σ (φ.σ i)) i) ≫ ψ.f n (φ.σ i)) (c n))
          (CofinalKilling.bX 𝒜 ℬ (φ.f n i) (c n)) (CofinalKilling.bX 𝒜 ℬ ((𝒳.tw P N).tr n (le_max_right (ψ.σ (φ.σ i)) i)) (c n))
          (CofinalKilling.bX_apply_bX_of_comp 𝒜 ℬ _ _ _ (c n) (fun w => CofinalKilling.rep_key 𝒳 P f g hfg φ ψ hφ hψ n i _ _ _ w)),
        KoszulConeHom.kos_comp (T := ((𝒳.tw P N).cy 𝒜 ℬ).cone c) (T' := ((𝒳.tw P N).cy 𝒜 ℬ).cone c)
          (T'' := ((𝒳.tw P N).cy 𝒜 ℬ).cone c)
          ((((𝒳.tw P N).cy 𝒜 ℬ).cone c).tr n (le_max_right (ψ.σ (φ.σ i)) i)) (CofinalKilling.bX 𝒜 ℬ (𝟙 ((𝒳.tw P N).N n i)) (c n))
          (CofinalKilling.bX 𝒜 ℬ ((𝒳.tw P N).tr n (le_max_right (ψ.σ (φ.σ i)) i)) (c n))
          (CofinalKilling.bX_apply_bX_of_comp 𝒜 ℬ _ _ _ (c n) (fun _ => rfl))]
    have e₁ := KoszulConeHom.tr_kos (((𝒳.tw P N).cy 𝒜 ℬ).cone c) n (le_max_left (ψ.σ (φ.σ i)) i) θ j w
    have e₂ := KoszulConeHom.tr_kos (((𝒳.tw P N).cy 𝒜 ℬ).cone c) n (le_max_right (ψ.σ (φ.σ i)) i) θ j w
    exact (congrArg (fun z => (Φ.f n i).f j ((Ψ.f n (φ.σ i)).f j z)) e₁).trans
      ((key w).trans (congrArg (fun z => (Ι.f n i).f j z) e₂).symm)
  rw [← hI j x, ← hc j x, ← map_smul, hβ j, map_zero]
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial CategoryTheory
open scoped Classical

noncomputable section
namespace Classicality
namespace ZeroActionKilling
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)

theorem induced_operator_eq_zero (n : ℕ) (N : ProfiniteCoefficientModule A P.Δ) (a : σ) (h : ∀ x ∈ P.rep a, ∀ v, N.act x v = 0) (i : ℕ)
    (f : IndS P (𝒳.F n) (N.q i)) : indU P (𝒳.F n) (N.q i) a f = 0 := by
  refine Subtype.ext (funext fun g => ?_)
  show ∑ x ∈ P.rep a, fm (𝒳.F n) ((N.q i).act x) (f.1 (g * x)) = 0
  refine Finset.sum_eq_zero fun x hx => ?_
  have e : (N.q i).act x = ((0 : A) • LinearMap.id : (N.q i).X →ₗ[A] (N.q i).X) := by
    refine LinearMap.ext fun v => ?_
    induction v using Submodule.Quotient.induction_on with
    | H w =>
      show Submodule.Quotient.mk (N.act x w) = ((0 : A) • LinearMap.id : (N.q i).X →ₗ[A] (N.q i).X) (Submodule.Quotient.mk w)
      rw [h x hx w, zero_smul]
      rfl
  rw [e, 𝒳.smul, map_zero, zero_smul]

theorem coch_zero (n : ℕ) (N : ProfiniteCoefficientModule A P.Δ) (a : σ) (h : ∀ x ∈ P.rep a, ∀ v, N.act x v = 0) (i j : ℕ)
    (w : (cyC 𝒜 ℬ (indRep P (𝒳.F n) (N.q i))).X j) : (X a : MvPolynomial σ (R n)) • w = 0 := by
  refine Subtype.ext (funext fun y => ?_)
  show indA P (𝒳.F n) (N.q i) (X a) (w.1 y) = 0
  rw [indA_X]
  exact induced_operator_eq_zero 𝒳 P n N a h i _

theorem cone_zero (n : ℕ) (N : ProfiniteCoefficientModule A P.Δ) (a : σ) (h : ∀ x ∈ P.rep a, ∀ v, N.act x v = 0) (i : ℕ) (θ : MvPolynomial σ (R n)) :
    ∀ j (v : ((cyC 𝒜 ℬ (indRep P (𝒳.F n) (N.q i))).cone (mulC _ θ)).X j), (X a : MvPolynomial σ (R n)) • v = 0
  | 0, v => Prod.ext (coch_zero 𝒳 P 𝒜 ℬ n N a h i 0 v.1) rfl
  | j + 1, v => Prod.ext (coch_zero 𝒳 P 𝒜 ℬ n N a h i (j + 1) v.1) (coch_zero 𝒳 P 𝒜 ℬ n N a h i j v.2)

theorem hc_zero (n : ℕ) (N : ProfiniteCoefficientModule A P.Δ) (a : σ) (h : ∀ x ∈ P.rep a, ∀ v, N.act x v = 0) (i : ℕ) (θ : MvPolynomial σ (R n))
    (j : ℕ) (x : ComplexCohomology ((cyC 𝒜 ℬ (indRep P (𝒳.F n) (N.q i))).cone (mulC _ θ)) j) : (X a : MvPolynomial σ (R n)) • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    have e : (X a : MvPolynomial σ (R n)) • z = 0 := Subtype.ext (cone_zero 𝒳 P 𝒜 ℬ n N a h i θ j z.1)
    show Submodule.Quotient.mk ((X a : MvPolynomial σ (R n)) • z) = 0
    rw [e]
    rfl
end ZeroActionKilling

theorem ZeroActionKilling.zeroKill_holds : PieceKillingDefs.ZeroKill := by
  intro hLaw A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ N a u h j i
  have hk := ((hLaw (fun n => MvPolynomial σ (R n)) U).2.2.2.2.1 ((𝒳.tw P N).cy 𝒜 ℬ) (uX R a - 𝒳.cA σ u)).2.2.2.2.1 j i
  filter_upwards [hk] with n hn x
  have e := hn x
  have e2 := ZeroActionKilling.hc_zero 𝒳 P 𝒜 ℬ n N a h i _ j x
  rw [Pi.sub_apply, sub_smul] at e
  have e3 : uX R a n • x = 0 := e2
  rw [e3, zero_sub, neg_eq_zero] at e
  exact e
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

noncomputable section
namespace Classicality
namespace ConstantModuleKilling
section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
def baseMap (n : ℕ) {N N' : ProfiniteCoefficientModule A P.Δ} {i i' : ℕ} (φ : FiniteCoefficientModule.Hom (N.q i) (N'.q i')) (c : ∀ n, MvPolynomial σ (R n)) :
    NonnegCochainMap ((((𝒳.tw P N).cy 𝒜 ℬ).cone c).X n i) ((((𝒳.tw P N').cy 𝒜 ℬ).cone c).X n i') :=
  NonnegCochainMap.coneMap (coefficientChangeMap 𝒜 ℬ (indMap P (𝒳.F n) φ)) fun j v => by simp [mulC]

theorem base_comp (n : ℕ) {N N' N'' : ProfiniteCoefficientModule A P.Δ} {i i' i'' : ℕ} (φ : FiniteCoefficientModule.Hom (N.q i) (N'.q i'))
    (ψ : FiniteCoefficientModule.Hom (N'.q i') (N''.q i'')) (χ : FiniteCoefficientModule.Hom (N.q i) (N''.q i'')) (c : ∀ n, MvPolynomial σ (R n))
    (e : ∀ v, ψ.1 (φ.1 v) = χ.1 v) :
    ∀ j v, (baseMap 𝒳 P 𝒜 ℬ n ψ c).f j ((baseMap 𝒳 P 𝒜 ℬ n φ c).f j v) = (baseMap 𝒳 P 𝒜 ℬ n χ c).f j v :=
  KoszulConeHom.cone_comp _ _ _ _ _ _ (InductionCochainFunctoriality.coefficientChangeMap_comp 𝒜 ℬ _ _ _ (InductionCochainFunctoriality.ind_comp P (𝒳.F n) φ ψ χ e))

theorem base_id (n : ℕ) {N : ProfiniteCoefficientModule A P.Δ} {i : ℕ} (φ : FiniteCoefficientModule.Hom (N.q i) (N.q i)) (c : ∀ n, MvPolynomial σ (R n))
    (e : ∀ v, φ.1 v = v) : ∀ j v, (baseMap 𝒳 P 𝒜 ℬ n φ c).f j v = v :=
  KoszulConeHom.cone_id _ _ (InductionCochainFunctoriality.coefficientChangeMap_eq_self 𝒜 ℬ _ (InductionCochainFunctoriality.ind_id P (𝒳.F n) φ e))

theorem base_tr (n : ℕ) (N : ProfiniteCoefficientModule A P.Δ) {i i' : ℕ} (h : i ≤ i') (c : ∀ n, MvPolynomial σ (R n)) :
    ∀ j v, ((((𝒳.tw P N).cy 𝒜 ℬ).cone c).tr n h).f j v = (baseMap 𝒳 P 𝒜 ℬ n (quotientTransition N h) c).f j v := fun _ _ => rfl
end

section
variable {A Δ : Type} [CommRing A] [Monoid Δ]
def piQ (M : ProfiniteCoefficientModule A Δ) (i i' : ℕ) : FiniteCoefficientModule.Hom (M.q i) ((FilteredModuleSubQuotient.quo M i).q i') :=
  ⟨Submodule.mkQ _, fun δ v => by induction v using Submodule.Quotient.induction_on; rfl⟩
def quotQuotHom (M : ProfiniteCoefficientModule A Δ) (i : ℕ) : FiniteCoefficientModule.Hom ((FilteredModuleSubQuotient.quo M i).q i) (M.q i) :=
  ⟨((FilteredModuleSubQuotient.quo M i).F i).liftQ LinearMap.id (by
      show Submodule.map (M.F i).mkQ (M.F i) ≤ _
      rw [Submodule.mkQ_map_self]; exact bot_le),
    fun δ v => by
      induction v using Submodule.Quotient.induction_on with
      | H v => induction v using Submodule.Quotient.induction_on; rfl⟩
end
end ConstantModuleKilling

theorem ConstantModuleKilling.constKill_holds : PieceKillingDefs.ConstKill := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ M i c θ β j hβ x
  let Φ : ∀ i' n, NonnegCochainMap (((((𝒳.tw P M).cy 𝒜 ℬ).cone c).kos θ).X n i)
      (((((𝒳.tw P (FilteredModuleSubQuotient.quo M i)).cy 𝒜 ℬ).cone c).kos θ).X n i') :=
    fun i' n => KoszulConeHom.kosMap (ConstantModuleKilling.baseMap 𝒳 P 𝒜 ℬ n (ConstantModuleKilling.piQ M i i') c) θ
  let Ψ : ∀ n, NonnegCochainMap (((((𝒳.tw P (FilteredModuleSubQuotient.quo M i)).cy 𝒜 ℬ).cone c).kos θ).X n i)
      (((((𝒳.tw P M).cy 𝒜 ℬ).cone c).kos θ).X n i) :=
    fun n => KoszulConeHom.kosMap (ConstantModuleKilling.baseMap 𝒳 P 𝒜 ℬ n (ConstantModuleKilling.quotQuotHom M i) c) θ
  have hcomp : ∀ i' i'' (h : i' ≤ i'') n j v,
      (((((𝒳.tw P (FilteredModuleSubQuotient.quo M i)).cy 𝒜 ℬ).cone c).kos θ).tr n h).f j ((Φ i'' n).f j v) = (Φ i' n).f j v := by
    intro i' i'' h n j v
    rw [KoszulConeHom.tr_kos]
    refine KoszulConeHom.kos_comp _ _ _ (fun j v => ?_) θ j v
    rw [ConstantModuleKilling.base_tr]
    exact ConstantModuleKilling.base_comp 𝒳 P 𝒜 ℬ n _ _ _ c (fun v => by
      induction v using Submodule.Quotient.induction_on; rfl) j v
  have hid : ∀ n j v, (Ψ n).f j ((Φ i n).f j v) = v := by
    intro n j v
    rw [KoszulConeHom.kos_comp _ _ (ConstantModuleKilling.baseMap 𝒳 P 𝒜 ℬ n (⟨LinearMap.id, fun _ _ => rfl⟩ : FiniteCoefficientModule.Hom (M.q i) (M.q i)) c)
      (ConstantModuleKilling.base_comp 𝒳 P 𝒜 ℬ n _ _ _ c (fun v => by induction v using Submodule.Quotient.induction_on; rfl))]
    exact KoszulConeHom.kos_id _ (ConstantModuleKilling.base_id 𝒳 P 𝒜 ℬ n _ c (fun _ => rfl)) θ j v
  let y : ((((𝒳.tw P (FilteredModuleSubQuotient.quo M i)).cy 𝒜 ℬ).cone c).kos θ).L U j := ⟨fun i' => upH U (Φ i') j x, fun i' i'' h => by
    refine (Pk.upMap_comp _ _ x).trans (Pk.upMap_congr _ _ (Eventually.of_forall fun n v => ?_) x)
    show hm _ j (hm _ j v) = hm _ j v
    rw [cohomologyMap_comp₅]
    exact cohomologyMap_congr₃ _ _ j (hcomp i' i'' h n j) v⟩
  have h₁ : β • upH U (Φ i) j x = 0 := congrArg (fun z : ((((𝒳.tw P (FilteredModuleSubQuotient.quo M i)).cy 𝒜 ℬ).cone c).kos θ).L U j => z.1 i) (hβ y)
  have h₂ : ∀ z, upH U Ψ j (upH U (Φ i) j z) = z := fun z => by
    refine (Pk.upMap_comp _ _ z).trans (Pk.upMap_id _ (Eventually.of_forall fun n v => ?_) z)
    show hm _ j (hm _ j v) = v
    rw [cohomologyMap_comp₅]
    exact InductionCochainFunctoriality.cohomologyMap_eq_self _ j (hid n j) v
  rw [← h₂ x, ← map_smul, h₁, map_zero]
end Classicality
end
end
section

namespace Classicality
theorem lev_holds : T.Lev :=
  LevelOfPieces.lev_of_pieces (PiecesAssembly.pieces_of CofinalKilling.cofKill_holds ZeroActionKilling.zeroKill_holds ConstantModuleKilling.constKill_holds)
end Classicality

end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial
open scoped Classical

noncomputable section
namespace Classicality
namespace CoefficientRelationInduction
def CoefRel {σ R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] (g : R₁ → R₂ → Prop) (p : MvPolynomial σ R₁)
    (p' : MvPolynomial σ R₂) : Prop := ∀ d, g (coeff d p) (coeff d p')

theorem sum_sup {σ R : Type} [CommRing R] (s : Finset (σ →₀ ℕ)) (p : MvPolynomial σ R) (h : p.support ⊆ s) :
    p = ∑ d ∈ s, monomial d (coeff d p) := by
  conv_lhs => rw [p.as_sum]
  exact Finset.sum_subset h fun d _ hd => by rw [notMem_support_iff.1 hd, monomial_zero]

theorem mono_smul {σ R : Type} [CommRing R] (d : σ →₀ ℕ) (r : R) : monomial d r = r • monomial d (1 : R) := by
  rw [smul_monomial, smul_eq_mul, mul_one]

section
variable {A Γ 𝒢 σ : Type} [CommRing A] [Group Γ] [Group 𝒢] {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
  (P : HeckeMonoidDatum Γ 𝒢 σ) {F₁ : ModuleCat.{0} A ⥤ Rep.{0} R₁ Γ} {F₂ : ModuleCat.{0} A ⥤ Rep.{0} R₂ Γ}
  (u : ∀ X, (F₁.obj X).V →+ (F₂.obj X).V)
  (hn : ∀ {X Y : ModuleCat.{0} A} (f : X ⟶ Y) v, u Y ((F₁.map f).hom v) = (F₂.map f).hom (u X v))
  (M : FiniteCoefficientModule A P.Δ)

theorem indP_mono (d : σ →₀ ℕ) (f : IndS P F₁ M) :
    InducedCochainScalarMaps.indP P u hn M (indA P F₁ M (monomial d 1) f) = indA P F₂ M (monomial d 1) (InducedCochainScalarMaps.indP P u hn M f) := by
  have h := InducedCochainScalarMaps.inducedAddMap_mvPolynomial_map P u hn M (Int.castRingHom R₁) (Int.castRingHom R₂) (fun X r v => by
    simp only [eq_intCast, Int.cast_smul_eq_zsmul, map_zsmul]) (monomial d 1) f
  simpa [map_monomial] using h

theorem inducedAddMap_smul (g : R₁ → R₂ → Prop) (hs : ∀ X r r' v, g r r' → u X (r • v) = r' • u X v) (r : R₁) (r' : R₂) (hr : g r r')
    (f : IndS P F₁ M) : InducedCochainScalarMaps.indP P u hn M (r • f) = r' • InducedCochainScalarMaps.indP P u hn M f :=
  Subtype.ext (funext fun _ => hs _ r r' _ hr)

theorem inducedAddMap_action_of_coeffRel (g : R₁ → R₂ → Prop) (hs : ∀ X r r' v, g r r' → u X (r • v) = r' • u X v) (p : MvPolynomial σ R₁)
    (p' : MvPolynomial σ R₂) (h : CoefRel g p p') (f : IndS P F₁ M) :
    InducedCochainScalarMaps.indP P u hn M (indA P F₁ M p f) = indA P F₂ M p' (InducedCochainScalarMaps.indP P u hn M f) := by
  obtain ⟨s, h1, h2⟩ : ∃ s, p.support ⊆ s ∧ p'.support ⊆ s := ⟨_, Finset.subset_union_left, Finset.subset_union_right⟩
  rw [sum_sup s p h1, sum_sup s p' h2]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [mono_smul d (coeff d p), mono_smul d (coeff d p'), map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    inducedAddMap_smul P u hn M g hs _ _ (h d), indP_mono]
end
end CoefficientRelationInduction
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial
open scoped Classical

noncomputable section
namespace Classicality
namespace ConeKoszulScalar
section
variable {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] {P : ∀ n, R n → R' n → Prop}
  {Q : ∀ n, R' n → R n → Prop} {T : ComplexTower₂ R} {T' : ComplexTower₂ R'}

theorem cone_scal (F : TowerKillingTransfer.TM P T T') (G : TowerKillingTransfer.TM Q T' T) (s : ∀ n, R n)
    (hb : ∀ n i j v, G.f n i j (F.f n i j v) = s n • v) (θ : ∀ n, R n) (θ' : ∀ n, R' n)
    (hF : ∀ n, P n (θ n) (θ' n)) (hG : ∀ n, Q n (θ' n) (θ n)) :
    ∀ n i j v, (G.cone θ' θ hG).f n i j ((F.cone θ θ' hF).f n i j v) = s n • v := by
  intro n i j v
  obtain ⟨a, b⟩ := v
  refine Prod.ext (hb n i j a) ?_
  cases j with
  | zero => rfl
  | succ k => exact hb n i k b

theorem kos_scal (F : TowerKillingTransfer.TM P T T') (G : TowerKillingTransfer.TM Q T' T) (s : ∀ n, R n)
    (hb : ∀ n i j v, G.f n i j (F.f n i j v) = s n • v) :
    ∀ (l : List (∀ n, R n)) (l' : List (∀ n, R' n)) hF hG,
    ∀ n i j v, (G.kos l' l hG).f n i j ((F.kos l l' hF).f n i j v) = s n • v
  | [], [], _, _ => hb
  | θ :: l, θ' :: l', hF, hG => cone_scal _ _ s (kos_scal F G s hb l l' _ _) θ θ' _ _
  | [], _ :: _, hF, _ => absurd hF (by simp)
  | _ :: _, [], hF, _ => absurd hF (by simp)
end

section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ}
  {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] (𝒳 : PrimeToPFunctor A Γ U R) (𝒴 : PrimeToPFunctor A Γ U R')
  (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (M : ProfiniteCoefficientModule A P.Δ) (G : ∀ n, R n → R' n → Prop)
  (τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V) (hτ : SemilinearNatMap 𝒳 𝒴 G τ)

def twM : TowerKillingTransfer.TM (fun n p p' => CoefficientRelationInduction.CoefRel (G n) p p') ((𝒳.tw P M).cy 𝒜 ℬ) ((𝒴.tw P M).cy 𝒜 ℬ) where
  f n i j := InducedCochainScalarMaps.cochP 𝒜.fr ℬ.fr (InducedCochainScalarMaps.indP P (τ n) (fun f v => hτ.nat n f v) (M.q i))
    (fun γ v => InducedCochainScalarMaps.inducedAddMap_equivariant P (τ n) (fun f v => hτ.nat n f v) (M.q i) (hτ.rho n) γ v) j
  comm n i j v := InducedCochainScalarMaps.cochainPostcomp_comm_d _ _ _ _ j v
  cm n i c c' h j v := InducedCochainScalarMaps.cochainPostcomp_smul 𝒜.fr ℬ.fr _
    (fun γ v => InducedCochainScalarMaps.inducedAddMap_equivariant P (τ n) (fun f v => hτ.nat n f v) (M.q i) (hτ.rho n) γ v) j c c'
    (fun w => CoefficientRelationInduction.inducedAddMap_action_of_coeffRel P (τ n) (fun f v => hτ.nat n f v) (M.q i) (G n) (fun X r r' v hr => hτ.lin n X r r' v hr) c c' h w) v

end
end ConeKoszulScalar
end Classicality
end
end
