import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LevelStructures.AdjugateCorankOne
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyKernels.KernelComparison
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.Defs
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.SchemeCriteria
import Gln.Reciprocity.RegularWeight.AbelianVarieties.MonogenicSubgroups.EtaleOrMonogenic
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.InfiniteLevelPoints
import Gln.Reciprocity.RegularWeight.AbelianVarieties.MonogenicSubgroups.KernelOrder
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyKernels.EtaleDualExclusion
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleFrames
import Gln.Reciprocity.RegularWeight.AbelianVarieties.MonogenicSubgroups.VerschiebungKernel
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.OrdersAndHeight
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
namespace PointMapIdentity
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel
variable {κ : Type} [Field κ] {g : ℕ}

theorem pmap_id' {X : AbS κ g} {A : Type} [CommRing A] [Algebra κ A] (x : X.P A) :
    P.map X (AlgHom.id κ A) x = x := by
  apply Subtype.ext; show Spec.map _ ≫ x.1 = x.1
  rw [show CommRingCat.ofHom (AlgHom.id κ A).toRingHom = 𝟙 _ from rfl, Spec.map_id, Category.id_comp]

end PointMapIdentity
namespace FiniteSubgroupOrderBound
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel
variable {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]

theorem order_le_order_ker_mul {g' : ℕ} {X : AbS κ g} {Y : AbS κ g'} {S : PointSubfunctor X} {T : PointSubfunctor Y} (hS : S.IsGrp) (hT : T.IsGrp)
    (h : Hom X Y) (hST : ∀ (A : Type) [CommRing A] [Algebra κ A] (x : X.P A), S A x → T A (Hom.app h _ x))
    {n m k : ℕ} (hn : Ord X S n) (hm : Ord X (S.ker h) m) (hk : Ord Y T k) : n ≤ m * k := by
  obtain ⟨A, _, _, x₀, hAf, _, hAr, hA⟩ := hn
  obtain ⟨C, _, _, z₀, hCf, _, hCr, hC⟩ := hm
  obtain ⟨B, _, _, y₀, hBf, _, hBr, hB⟩ := hk
  have hx₀ : S A x₀ := ((hA A x₀).1).2 ⟨AlgHom.id κ A, PointMapIdentity.pmap_id' x₀⟩
  obtain ⟨φ, hφ⟩ := ((hB A _).1).1 (hST A x₀ hx₀)
  have hnat : ∀ {D D' : Type} [CommRing D] [Algebra κ D] [CommRing D'] [Algebra κ D'] (ψ : D →ₐ[κ] D')
      (x : X.P D), Hom.app h _ (P.map X ψ x) = P.map Y ψ (Hom.app h _ x) := by
    intros; exact Hom.app_res _ _ _ _
  have hadd : ∀ (D : Type) [CommRing D] [Algebra κ D] (x y : X.P D), S D x → S D y → S D (x + y) := by
    intro D _ _ x y hx hy
    have h0 := (hS D).2 0 y (hS D).1 hy
    have := (hS D).2 x _ hx h0
    simpa using this
  have hmapS : ∀ {D : Type} [CommRing D] [Algebra κ D] (ψ : A →ₐ[κ] D), S D (P.map X ψ x₀) :=
    fun ψ => ((hA _ _).1).2 ⟨ψ, rfl⟩
  have exists_place_above₆ : ∀ I : Ideal B, I.IsMaximal →
      Module.finrank κ A ≤ m + Module.finrank κ ((I.map φ).restrictScalars κ) := by
    intro I hImax
    by_cases htop : I.map φ = ⊤
    · rw [htop, Submodule.restrictScalars_top, finrank_top]; omega
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal _ htop
    obtain ⟨s, hs⟩ := MaximalIdealFibreSum.pt_of_max (κ := κ) M
    have hts : ∀ r ∈ I, s (φ r) = 0 := fun r hr => hs _ (hIM (Ideal.mem_map_of_mem φ hr))
    have hker : ∀ b, b - algebraMap κ B (s (φ b)) ∈ I := by
      intro b
      have hle : I ≤ RingHom.ker (s.comp φ) := fun r hr => hts r hr
      have hne : RingHom.ker (s.comp φ) ≠ ⊤ := by
        intro e
        have : (1 : B) ∈ RingHom.ker (s.comp φ) := e ▸ Submodule.mem_top
        simp at this
      rw [hImax.eq_of_le hne hle]
      simp [RingHom.mem_ker]
    set π := Ideal.Quotient.mkₐ κ (I.map φ) with hπ
    have hπφ : π.comp φ = (Algebra.ofId κ (A ⧸ I.map φ)).comp (s.comp φ) := by
      ext b
      have h2 : φ (b - algebraMap κ B (s (φ b))) ∈ I.map φ := Ideal.mem_map_of_mem φ (hker b)
      rw [map_sub, AlgHom.commutes] at h2
      have h3 : π (φ b - algebraMap κ A (s (φ b))) = 0 := by
        rw [hπ, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact h2
      rw [map_sub, π.commutes, sub_eq_zero] at h3
      exact h3
    have hw : S.ker h (A ⧸ I.map φ)
        (P.map X π x₀ - P.map X ((Algebra.ofId κ (A ⧸ I.map φ)).comp s) x₀) := by
      show S _ _ ∧ Hom.app h _ _ = 0
      refine ⟨(hS _).2 _ _ (hmapS π) (hmapS _), ?_⟩
      rw [map_sub, hnat, hnat, ← hφ, FiniteSubgroupOrder.pmap_comp, FiniteSubgroupOrder.pmap_comp, hπφ, AlgHom.comp_assoc, sub_self]
    obtain ⟨γ, hγ⟩ := ((hC _ _).1).1 hw
    have hzS : S C z₀ ∧ Hom.app h _ z₀ = 0 := ((hC C z₀).1).2 ⟨AlgHom.id κ C, PointMapIdentity.pmap_id' z₀⟩
    have hv : S C (z₀ + P.map X ((Algebra.ofId κ C).comp s) x₀) := hadd C _ _ hzS.1 (hmapS _)
    obtain ⟨β, hβ⟩ := ((hA C _).1).1 hv
    have hβφ : β.comp φ = (Algebra.ofId κ C).comp (s.comp φ) := by
      apply (hB C (P.map Y (β.comp φ) y₀)).2
      rw [← FiniteSubgroupOrder.pmap_comp, hφ, ← hnat, hβ, map_add, hzS.2, zero_add, hnat, ← hφ, FiniteSubgroupOrder.pmap_comp,
        AlgHom.comp_assoc]
    have hβI : ∀ a ∈ I.map φ, β a = 0 := by
      intro a ha
      have hle : I.map φ ≤ RingHom.ker β := by
        rw [Ideal.map_le_iff_le_comap]; intro r hr
        rw [Ideal.mem_comap, RingHom.mem_ker]
        have := congrArg (fun F => F r) hβφ
        simp only [AlgHom.comp_apply] at this
        rw [this, hts r hr, map_zero]
      exact hle ha
    let βb : (A ⧸ I.map φ) →ₐ[κ] C := Ideal.Quotient.liftₐ (I.map φ) β hβI
    have hβπ : βb.comp π = β := by ext a; rfl
    have hround : γ.comp (βb.comp π) = π := by
      apply (hA _ (P.map X π x₀)).2
      rw [hβπ, ← FiniteSubgroupOrder.pmap_comp, hβ, map_add, hγ, FiniteSubgroupOrder.pmap_comp,
        show γ.comp ((Algebra.ofId κ C).comp s) = (Algebra.ofId κ (A ⧸ I.map φ)).comp s by
          rw [← AlgHom.comp_assoc, Subsingleton.elim (γ.comp (Algebra.ofId κ C)) (Algebra.ofId κ _)],
        sub_add_cancel]
    have hsurj : Function.Surjective γ := by
      intro q
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective κ (I.map φ) q
      exact ⟨βb (π a), congrArg (fun F => F a) hround⟩
    have hQ : Module.finrank κ (A ⧸ I.map φ) ≤ m := by
      have := LinearMap.finrank_range_le γ.toLinearMap
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hCr] at this
      exact this
    have hsum := Submodule.finrank_quotient_add_finrank ((I.map φ).restrictScalars κ)
    have hiso := (Submodule.Quotient.restrictScalarsEquiv κ (I.map φ)).finrank_eq
    omega
  have key := MaximalIdealFibreSum.fib_sum φ m exists_place_above₆ ⊥
  rw [Ideal.map_bot, Submodule.restrictScalars_bot, finrank_bot, Submodule.restrictScalars_bot, finrank_bot] at key
  rw [← hAr, ← hBr]
  omega
end FiniteSubgroupOrderBound
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing.TangentChainFactorization
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.IsogenyDegreeFrobenius _root_.IwahoriModel.KernelSplittingProjector
open _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace _root_.UnitaryVanishing _root_.UnitaryCusps.PlaceIdealPointEquiv
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {X Y : AbelianSchemeWithAction O κ g}
def TanAt (u : W) (X₀ : AbelianSchemeWithAction O κ g) : Prop := ∀ (M : ℕ) (X X' : AbelianSchemeWithAction O κ g) (π : Hom X₀.X X.X) (τ : L.FrobeniusTwistData₃ M X X')
  (d : X'.X.Lie), 1 ≤ M → IsLinearQuasiInvertible π → Module.finrank κ (L.TangentKernelAt u X' d τ.V) ≤ 1
variable (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0)
include K hl
variable {Y₁ Y₂ : AbelianSchemeWithAction O κ g} {u : W}
theorem chainQ' {u : W} {M : ℕ} {A A' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ M A A') {a₁ : Hom A'.X Y₁.X}
    {a₂ : Hom A'.X Y₂.X} (q₁ : IsLinearQuasiInvertible a₁) (q₂ : IsLinearQuasiInvertible a₂) (hM : 2 ≤ M) {X₀ : AbelianSchemeWithAction O κ g} (π₀ : Hom X₀.X A.X) (qπ₀ : IsLinearQuasiInvertible π₀) (hQ : TanAt L u X₀)
    (k₁ : (L.KernelAtPlace u a₁).le (L.KernelAtPlace u τ.V)) (k₂ : (L.KernelAtPlace u a₂).le (L.KernelAtPlace u τ.V)) (z₁ : ∀ x, L.KernelAtPlace u a₁ κ x → x = 0)
    (z₂ : ∀ x, L.KernelAtPlace u a₂ κ x → x = 0) : (L.KernelAtPlace u a₁).le (L.KernelAtPlace u a₂) ∨ (L.KernelAtPlace u a₂).le (L.KernelAtPlace u a₁) := by
  obtain ⟨d₀⟩ := (lieEx_holds κ g A'.X).1
  obtain ⟨e₁, h₁⟩ := exists_degreeAt₂ L K u a₁ q₁
  obtain ⟨e₂, h₂⟩ := exists_degreeAt₂ L K u a₂ q₂
  obtain ⟨e, he⟩ := exists_degreeAt₂ L K u τ.V (tv L K hl τ)
  obtain ⟨B, ⟨ρ⟩⟩ := (K.tw O W L g κ hl).1 (e₁ + e₂) A'
  obtain ⟨B₁, ⟨ρ₁⟩⟩ := (K.tw O W L g κ hl).1 1 A'
  obtain ⟨n', -, ho⟩ := (K.fs κ g A'.X d₀ _ _ he).1 g B.X ρ.F
  have hf : Module.finrank κ (L.TangentKernelAt u A' d₀ τ.V) ≤ 1 :=
    hQ M A A' π₀ τ d₀ (by omega) qπ₀
  have mem : ∀ v, TanIn d₀ ((L.KernelAtPlace u τ.V).ker ρ.F) v → v ∈ L.TangentKernelAt u A' d₀ τ.V := fun v hv =>
    (((K.dz O W L g κ hl u A' B₁ ρ₁ d₀).2.1 A τ.V (tv L K hl τ).1).1 v).2 fun h => (hv h).1
  exact ((K.fs κ g A'.X d₀ _ _ ho).2.2.2.2.1 ⟨IwahoriModel.IsogenyDegreeAtPlace.kernelAt_zero L u _ κ, map_zero _⟩
    (fun x hx => fr_inj L ρ hx.2)).1 (fun v v' hv hv' => IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.ind_no L K hl hf (mem v hv) (mem v' hv')) _ _ _ _ h₁ h₂
    (fun T _ _ x hx => ⟨k₁ T x hx, (fr_kill L K hl ρ d₀ h₁ (Nat.le_add_right _ _) z₁ T x hx).2⟩)
    (fun T _ _ x hx => ⟨k₂ T x hx, (fr_kill L K hl ρ d₀ h₂ (Nat.le_add_left _ _) z₂ T x hx).2⟩)
theorem dvd_or_dvd_of_kernel_points_iff (hQ : TanAt L u X) {r t : ℕ} {c : Cl.Pic X.X.A} {c₁ : Cl.Pic Y₁.X.A} {c₂ : Cl.Pic Y₂.X.A}
    {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (ht : ¬ L.l ∣ t) (_hR : L.HasHeightAndDimension X) (pX : IsPol X c t) (p₁ : IsPol Y₁ c₁ t)
    (p₂ : IsPol Y₂ c₂ t) (a₁ : L.AtW u r c c₁ f₁) (a₂ : L.AtW u r c c₂ f₂) 
    (H : ∀ x : X.X.P κ, L.IsPrimaryPoint X u x ∨ L.IsPrimaryPoint X (L.c u) x → (Hom.app f₁ _ x = 0 ↔ Hom.app f₂ _ x = 0)) :
    L.DividesAtPlace u f₁ f₂ ∨ L.DividesAtPlace u f₂ f₁ := by
  have q₁ : IsLinearQuasiInvertible f₁ := ((K.atPlace₃ O W L g κ u X Y₁ Y₁ c c₁ c₁).2 r f₁ a₁).1
  have q₂ : IsLinearQuasiInvertible f₂ := ((K.atPlace₃ O W L g κ u X Y₂ Y₂ c c₂ c₂).2 r f₂ a₂).1
  obtain ⟨d₁, h₁⟩ := exists_degreeAt₂ L K (L.c u) f₁ q₁
  obtain ⟨d₂, h₂⟩ := exists_degreeAt₂ L K (L.c u) f₂ q₂
  obtain ⟨M, hM⟩ : ∃ M, M = d₁ + d₂ + 2 := ⟨_, rfl⟩
  obtain ⟨X', ⟨τ⟩⟩ := (K.tw O W L g κ hl).1 M X
  obtain ⟨Y₁', ⟨τ₁⟩⟩ := (K.tw O W L g κ hl).1 M Y₁
  obtain ⟨Y₂', ⟨τ₂⟩⟩ := (K.tw O W L g κ hl).1 M Y₂
  obtain ⟨f₁', m₁⟩ := existenceProperty L K hl τ τ₁ f₁
  obtain ⟨f₂', m₂⟩ := existenceProperty L K hl τ τ₂ f₂
  have D₁ := twist_dvdAt_comp_verschiebung L K hl τ τ₂ ht pX p₁ a₁ a₂ m₂ h₁ (by omega) fun x hx h => (H x (Or.inr hx)).1 h
  have D₂ := twist_dvdAt_comp_verschiebung L K hl τ τ₁ ht pX p₂ a₂ a₁ m₁ h₂ (by omega) fun x hx h => (H x (Or.inr hx)).2 h
  obtain ⟨A, π, qπ, hk⟩ := quot_int L K u q₁ q₂.1
  obtain ⟨β₁, b₁, u₁, e₁⟩ : L.DividesAtPlace u π f₁ := (divides_iff_kernel_le L K qπ q₁.1).2 fun T _ _ y hy => ((hk T y).1 hy.1).1
  obtain ⟨β₂, b₂, u₂, e₂⟩ : L.DividesAtPlace u π f₂ := (divides_iff_kernel_le L K qπ q₂.1).2 fun T _ _ y hy => ⟨((hk T y).1 hy.1).2, hy.2⟩
  obtain ⟨A', ⟨τA⟩⟩ := (K.tw O W L g κ hl).1 M A
  obtain ⟨π', mπ⟩ := existenceProperty L K hl τ τA π
  obtain ⟨b₁', n₁⟩ := existenceProperty L K hl τA τ₁ b₁
  obtain ⟨b₂', n₂⟩ := existenceProperty L K hl τA τ₂ b₂
  have E₁ := tw_fac L K hl m₁ mπ n₁ e₁
  have E₂ := tw_fac L K hl m₂ mπ n₂ e₂
  have qπ' : IsLinearQuasiInvertible π' := q_cancel (tq L K hl τ) ((map_comm_frobenius_verschiebung L K hl mπ).1 ▸ q_comp qπ (tq L K hl τA))
  have qf₁ : IsLinearQuasiInvertible f₁' := q_cancel (tq L K hl τ) ((map_comm_frobenius_verschiebung L K hl m₁).1 ▸ q_comp q₁ (tq L K hl τ₁))
  have qf₂ : IsLinearQuasiInvertible f₂' := q_cancel (tq L K hl τ) ((map_comm_frobenius_verschiebung L K hl m₂).1 ▸ q_comp q₂ (tq L K hl τ₂))
  have qb₁ : IsLinearQuasiInvertible b₁' := q_cancel qπ' (E₁ ▸ q_comp (q_act X' (IwahoriModel.PlacesAboveResidueChar.ne_zero_of_unitAt L u u₁)) qf₁)
  have qb₂ : IsLinearQuasiInvertible b₂' := q_cancel qπ' (E₂ ▸ q_comp (q_act X' (IwahoriModel.PlacesAboveResidueChar.ne_zero_of_unitAt L u u₂)) qf₂)
  have lV := (tv L K hl τA).1
  have K₁ := tw_kill L K hl mπ qπ' q₁ u₂ e₁ E₂ D₁
  have K₂ := tw_kill L K hl mπ qπ' q₂ u₁ e₂ E₁ D₂
  have lb₁ : IsOrderLinearHom A'.i Y₁.i (Hom.comp b₁ τA.V) := (q_comp (tv L K hl τA) (q_cancel qπ (e₁ ▸ q_comp (q_act X (IwahoriModel.PlacesAboveResidueChar.ne_zero_of_unitAt L u u₁)) q₁))).1
  have lb₂ : IsOrderLinearHom A'.i Y₂.i (Hom.comp b₂ τA.V) := (q_comp (tv L K hl τA) (q_cancel qπ (e₂ ▸ q_comp (q_act X (IwahoriModel.PlacesAboveResidueChar.ne_zero_of_unitAt L u u₂)) q₂))).1
  have kV : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : A'.X.P T), L.IsPrimaryPoint A' u x → Hom.app (Hom.comp b₁ τA.V) _ x = 0 →
      Hom.app (Hom.comp b₂ τA.V) _ x = 0 → Hom.app τA.V _ x = 0 := fun T _ _ x hp h₁ h₂ =>
    int_triv L K q₁ q₂ qπ hk u₁ u₂ e₁ e₂ ⟨h₁, primaryAt_map_over_field L lV hp⟩ h₂
  have app0 : ∀ {Y Y' : AbelianSchemeWithAction O κ g} (τ' : L.FrobeniusTwistData₃ M Y Y') {b : Hom A.X Y.X} {b' : Hom A'.X Y'.X}, τA.Map τ' b b' →
      ∀ (T : Type) [CommRing T] [Algebra κ T] (x : A'.X.P T), Hom.app b' _ x = 0 → Hom.app (Hom.comp b τA.V) _ x = 0 :=
    fun τ' _ _ hm T _ _ x h => by rw [(map_comm_frobenius_verschiebung L K hl hm).2, Hom.comp_app, h, map_zero]
  have k₁ : (L.KernelAtPlace u b₁').le (L.KernelAtPlace u τA.V) := fun T _ _ x hx =>
    ⟨kV T x hx.2 (app0 τ₁ n₁ T x hx.1) ((divides_iff_kernel_le L K qb₁ lb₂).1 K₂ T x hx).1, hx.2⟩
  have k₂ : (L.KernelAtPlace u b₂').le (L.KernelAtPlace u τA.V) := fun T _ _ x hx =>
    ⟨kV T x hx.2 ((divides_iff_kernel_le L K qb₂ lb₁).1 K₁ T x hx).1 (app0 τ₂ n₂ T x hx.1), hx.2⟩
  have hk' : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T), Hom.app π _ x = 0 ↔ L.KernelAtPlace u f₂ T x ∧ Hom.app f₁ _ x = 0 :=
    fun T _ _ x => (hk T x).trans ⟨fun h => ⟨⟨h.2, h.1.2⟩, h.1.1⟩, fun h => ⟨⟨h.2, h.1.2⟩, h.1.1⟩⟩
  have z₁ : ∀ x, L.KernelAtPlace u b₁' κ x → x = 0 := fun x hx => tw_pts L K hl n₁
    (fun y hy => no_pts L K qπ hk u₁ e₁ (fun y p h => (H y (Or.inl p)).1 h) hy) hx
  have z₂ : ∀ x, L.KernelAtPlace u b₂' κ x → x = 0 := fun x hx => tw_pts L K hl n₂
    (fun y hy => no_pts L K qπ hk' u₂ e₂ (fun y p h => (H y (Or.inl p)).2 h) hy) hx
  rcases chainQ' L K hl τA qb₁ qb₂ (by omega) π qπ hQ k₁ k₂ z₁ z₂ with h | h
  · left
    have d := dividesAt_comp_right L qπ'.1 ((divides_iff_kernel_le L K qb₁ qb₂.1).2 h)
    rw [← E₁, ← E₂] at d
    exact tw_desc L K hl m₁ m₂ q₁ q₂.1 (dividesAt_trans L (dvR L qf₁.1 β₁) (dividesAt_trans L d (dvL L u₂)))
  · right
    have d := dividesAt_comp_right L qπ'.1 ((divides_iff_kernel_le L K qb₂ qb₁.1).2 h)
    rw [← E₁, ← E₂] at d
    exact tw_desc L K hl m₂ m₁ q₂ q₁.1 (dividesAt_trans L (dvR L qf₂.1 β₂) (dividesAt_trans L d (dvL L u₁)))
end UnitaryVanishing.TangentChainFactorization
namespace UnitaryVanishing
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
def TangentKernelOfReductionSystem : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 →
  ∀ (K' : Type) [Field K'] [NumberField K'] (v : AutomorphyLiftingStatement.Pl K') (w : W) (t : ℕ) (S : ReductionSystem κ g L w v t), DegOne v L.l →
  ¬ L.l ∣ t → ∀ p : S.P, L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L w (S.ob p) κ → L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L (L.c w) (S.ob p) κ →
  TangentChainFactorization.TanAt L w (S.ob p)
def FactorizationOfReductionSystem : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 →
  ∀ (K' : Type) [Field K'] [NumberField K'] (v : AutomorphyLiftingStatement.Pl K') (w : W) (t : ℕ) (S : ReductionSystem κ g L w v t), DegOne v L.l →
  ∀ (p : S.P) (r : ℕ) (Y₁ Y₂ : AbelianSchemeWithAction O κ g) (c₁ : Cl.Pic Y₁.X.A) (c₂ : Cl.Pic Y₂.X.A) (f₁ : Hom (S.ob p).X Y₁.X)
  (f₂ : Hom (S.ob p).X Y₂.X) (d : ℕ), ¬ L.l ∣ t → IsPol Y₁ c₁ t → IsPol Y₂ c₂ t → L.AtW w r (S.c p) c₁ f₁ →
  L.AtW w r (S.c p) c₂ f₂ → L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L w (S.ob p) κ → L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L (L.c w) (S.ob p) κ →
  L.HasKernelDegreeAtPlace w f₁ d → L.HasKernelDegreeAtPlace w f₂ d →
  (∀ x : (S.ob p).X.P κ, L.IsPrimaryPoint (S.ob p) w x ∨ L.IsPrimaryPoint (S.ob p) (L.c w) x → (Hom.app f₁ _ x = 0 ↔ Hom.app f₂ _ x = 0)) →
  IsoBy c₁ c₂ f₁ f₂
theorem factorizationOfReductionSystem₂_of (K : IwahoriModel.LocalIsogenyCalculus) (hQ : TangentKernelOfReductionSystem) : FactorizationOfReductionSystem := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl K' _ _ v w t S hdeg p r Y₁ Y₂ c₁ c₂ f₁ f₂ d ht p₁ p₂ a₁ a₂ hE' hE h₁ h₂ H
  have q₁ : IsLinearQuasiInvertible f₁ := ((K.atPlace₃ O W L g κ w (S.ob p) Y₁ Y₁ (S.c p) c₁ c₁).2 r f₁ a₁).1
  have q₂ : IsLinearQuasiInvertible f₂ := ((K.atPlace₃ O W L g κ w (S.ob p) Y₂ Y₂ (S.c p) c₂ c₂).2 r f₂ a₂).1
  have fw := (K.fw O W L g κ w r t (S.ob p) Y₁ Y₂ (S.c p) c₁ c₂ f₁ f₂ ht p₁ p₂).2 a₁ a₂
  have fin : L.DividesAtPlace w f₁ f₂ ∨ L.DividesAtPlace w f₂ f₁ → IsoBy c₁ c₂ f₁ f₂ := by
    rintro (h | h)
    · exact fw (Or.inl ⟨h, ((K.dg O W L g κ w (S.ob p) Y₁ Y₂ f₁ q₁).2.2.2.1 f₂ d d q₂ h₁ h₂ h).2 rfl⟩)
    · exact fw (Or.inl ⟨((K.dg O W L g κ w (S.ob p) Y₂ Y₁ f₂ q₂).2.2.2.1 f₁ d d q₁ h₂ h₁ h).2 rfl, h⟩)
  exact fin (TangentChainFactorization.dvd_or_dvd_of_kernel_points_iff L K hl (hQ O W L g κ hl K' v w t S hdeg ht p hE' hE) ht (S.rk p) (S.pol p) p₁ p₂ a₁ a₂ H)
end UnitaryVanishing
end
end
section
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
structure LocalIsogenyTheory : Prop where
  frCalc : FrCalc
  frEx : FrEx
  conjugatePlaceDvdReversal₂ : ConjugatePlaceDvdReversal
  genK : KernelsOnGeometricGenericFibre
  spPts : IntegralPointsReduction
  pointCountSpecializationInvariant₂ : PointCountSpecializationInvariant
  monoG : StepKernelEtaleOrMonogenic
  stepD : StepDetEqProdValuations
  stepI : StepMapTangentInjective
  stepS : StepDegreeOneIffFrobeniusKills
  stepV : StepHasNonzeroResiduePoint
  degC : FullChainDegrees
  monoC : ChainDegreesMonotoneUnderU
  sameC : StepDegreesEqOfShiftedKernels
  stepTypeClassification₂ : StepTypeClassification
  stepTypeBaseChange₂ : StepTypeBaseChange
  factorizationOfReductionSystem₂ : FactorizationOfReductionSystem
  chnRig : OrdinaryBlockMiddleRigidity
  rsysQ : ReductionSystemRanksAndTypes
  dfmEx : DeformationDataExists
  smK : SmK
  smC : SmC
  corankLeOne : StepCorankLeOne
  smP : SmP
  smZ : HasseZeroParameterDrop
  smE : SmE
  hasseW : HasseW
  smoothOfTangentBound₂ : SmoothOfTangentBound
  tanEx : TanEx
  etCrit : EtCrit
  assOf : AssociatedOfValuation
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace AlgebraMonogenicCriterion
structure AlgMono {T B : Type} [CommRing T] [IsLocalRing T] [CommRing B] [Algebra T B] (ε : B →ₐ[T] T) (l : ℕ)
    (P : T[X]) (e : AdjoinRoot P ≃ₐ[T] B) : Prop where
  monic : P.Monic
  deg : P.natDegree = l
  zero : P.coeff 0 = 0
  low : ∀ i < l, P.coeff i ∈ maximalIdeal T
  root : ε (e (AdjoinRoot.root P)) = 0

theorem isMono_of {T : Type} [CommRing T] [IsLocalRing T] {g : ℕ} (Y : AbS T g) (S : PointSubfunctor Y) (l : ℕ) {B : Type}
    [CommRing B] [Algebra T B] (x₀ : Y.P B)
    (hr : ∀ (A : Type) [CommRing A] [Algebra T A] (x : Y.P A),
      (S A x ↔ ∃ h : B →ₐ[T] A, P.map Y h x₀ = x) ∧ ∀ h h' : B →ₐ[T] A, P.map Y h x₀ = P.map Y h' x₀ → h = h')
    (ε : B →ₐ[T] T) (hε : P.map Y ε x₀ = 0) (P' : T[X]) (e : AdjoinRoot P' ≃ₐ[T] B) (hm : AlgMono ε l P' e) :
    IsMono Y S l P' (P.map Y e.symm.toAlgHom x₀) := by
  have key : ∀ (A : Type) [CommRing A] [Algebra T A] (h : AdjoinRoot P' →ₐ[T] A),
      P.map Y h (P.map Y e.symm.toAlgHom x₀) = P.map Y (h.comp e.symm.toAlgHom) x₀ := fun A _ _ h =>
    (IwahoriModel.ModuliPoints.IsogenyCompositionLemmas.pmap_comp h e.symm.toAlgHom x₀).symm
  have back : ∀ (A : Type) [CommRing A] [Algebra T A] (h : B →ₐ[T] A),
      (h.comp e.toAlgHom).comp e.symm.toAlgHom = h := fun A _ _ h => by
    ext b; simp
  refine ⟨hm.monic, hm.deg, hm.zero, hm.low, fun A _ _ x => ⟨?_, ?_, ?_⟩⟩
  · rw [(hr A x).1]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h.comp e.toAlgHom, by rw [key, back]⟩
    · rintro ⟨h, rfl⟩
      exact ⟨h.comp e.symm.toAlgHom, (key A h).symm⟩
  · intro h h' hh
    rw [key, key] at hh
    have := (hr A x).2 _ _ hh
    ext
    have h2 := congrArg (fun f : B →ₐ[T] A => f (e (AdjoinRoot.root P'))) this
    simpa using h2
  · intro h
    have h0 : P.map Y ((Algebra.ofId T A).comp ε) x₀ = 0 := by
      rw [IwahoriModel.ModuliPoints.IsogenyCompositionLemmas.pmap_comp, hε, map_zero]
    rw [key]
    constructor
    · intro hz
      have := (hr A x).2 _ _ (hz.trans h0.symm)
      have h2 := congrArg (fun f : B →ₐ[T] A => f (e (AdjoinRoot.root P'))) this
      simpa [hm.root] using h2
    · intro hz
      rw [← h0]
      have hh : h = (((Algebra.ofId T A).comp ε).comp e.toAlgHom) := AdjoinRoot.algHom_ext (by simp [hz, hm.root])
      have : h.comp e.symm.toAlgHom = (Algebra.ofId T A).comp ε := by rw [hh, back]
      rw [this]
end AlgebraMonogenicCriterion
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IsLocalRing Polynomial
noncomputable section
namespace UnitaryVanishing
namespace MonogenicFromGenerator

theorem repr_mem {T : Type} [CommRing T] {B : Type} [CommRing B] [Algebra T B] {ι : Type} (b : Module.Basis ι T B)
    (J : Ideal T) (x : B) (hx : x ∈ Ideal.map (algebraMap T B) J) (i : ι) : b.repr x i ∈ J := by
  rw [← Submodule.restrictScalars_mem T, ← Ideal.smul_top_eq_map] at hx
  refine Submodule.smul_induction_on hx (fun a ha y _ => ?_) (fun x y hx hy => ?_)
  · simpa using J.mul_mem_right _ ha
  · simpa using J.add_mem hx hy

theorem fromGen {T : Type} [CommRing T] [IsLocalRing T] {B : Type} [CommRing B] [Algebra T B]
    [Module.Finite T B] [Module.Free T B] (ε : B →ₐ[T] T) (t : B) (ht0 : ε t = 0) (hadj : Algebra.adjoin T {t} = ⊤)
    (N : ℕ) (hN : t ^ N ∈ Ideal.map (algebraMap T B) (maximalIdeal T)) :
    ∃ (P : T[X]) (e : AdjoinRoot P ≃ₐ[T] B), AlgebraMonogenicCriterion.AlgMono ε (Module.finrank T B) P e := by
  set f := Algebra.lmul T B t
  set P := f.charpoly
  have hmo : P.Monic := LinearMap.charpoly_monic f
  have hdeg : P.natDegree = Module.finrank T B := LinearMap.charpoly_natDegree f
  have hP : Polynomial.aeval t P = 0 := by
    have h1 := LinearMap.aeval_self_charpoly f
    have h2 : Polynomial.aeval (Algebra.lmul T B t) P = Algebra.lmul T B (Polynomial.aeval t P) :=
      (Polynomial.aeval_algHom_apply (Algebra.lmul T B) t P)
    have h3 := congrArg (fun φ : Module.End T B => φ 1) (h2.symm.trans h1)
    simpa using h3
  set φ := AdjoinRoot.liftAlgHom P (Algebra.ofId T B) t (by rw [← hP, Polynomial.aeval_def]; rfl)
  have hsurj : Function.Surjective φ := by
    have : Algebra.adjoin T {t} ≤ φ.range :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨AdjoinRoot.root P, AdjoinRoot.liftAlgHom_root _ _ _ _⟩)
    intro y
    exact this (hadj ▸ Algebra.mem_top : y ∈ Algebra.adjoin T {t})
  have hinj : Function.Injective φ := by
    set pb := AdjoinRoot.powerBasis' hmo
    set n := Module.finrank T B
    have hd : pb.dim = n := by rw [AdjoinRoot.powerBasis'_dim, hdeg]
    set e1 := (pb.basis.reindex (finCongr hd)).equivFun
    set e2 := (Module.finBasisOfFinrankEq T B rfl).equivFun
    set G := e2.toLinearMap ∘ₗ φ.toLinearMap ∘ₗ e1.symm.toLinearMap
    have hG : Function.Surjective G := e2.surjective.comp (hsurj.comp e1.symm.surjective)
    have hGi := OrzechProperty.injective_of_surjective_endomorphism G hG
    intro x y hxy
    have : G (e1 x) = G (e1 y) := by simp [G, hxy]
    exact e1.injective (hGi this)
  refine ⟨P, AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩, hmo, hdeg, ?_, ?_, ?_⟩
  · have := congrArg ε hP
    rw [map_zero, ← Polynomial.aeval_algHom_apply, ht0] at this
    rw [Polynomial.coeff_zero_eq_aeval_zero]
    simpa using this
  · intro i hi
    set bB := Module.finBasisOfFinrankEq T B (rfl : Module.finrank T B = Module.finrank T B)
    set M := LinearMap.toMatrix bB bB f
    have hPM : P = M.charpoly := (LinearMap.charpoly_toMatrix f bB).symm
    have hnil : IsNilpotent (M.map (residue T)) := by
      refine ⟨N, ?_⟩
      rw [← Matrix.map_pow, show M ^ N = LinearMap.toMatrix bB bB (f ^ N) from (LinearMap.toMatrix_pow bB f N).symm.symm]
      ext j k
      simp only [Matrix.map_apply, Matrix.zero_apply, LinearMap.toMatrix_apply]
      rw [residue_eq_zero_iff]
      apply repr_mem bB _ _ _ j
      have : (f ^ N) (bB k) = t ^ N * bB k := by
        rw [show f ^ N = Algebra.lmul T B (t ^ N) by simp [f, map_pow]]
        rfl
      rw [this]; exact Ideal.mul_mem_right _ _ hN
    have hX := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil).eq_zero
    rw [sub_eq_zero, Fintype.card_fin, Matrix.charpoly_map] at hX
    have := congrArg (fun p : (ResidueField T)[X] => p.coeff i) hX
    simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow, if_neg (ne_of_lt hi)] at this
    rw [hPM]; exact (residue_eq_zero_iff _).1 this
  · show ε (φ (AdjoinRoot.root P)) = 0
    rw [AdjoinRoot.liftAlgHom_root, ht0]

theorem augmentation_cotangent_le_line {T : Type} [CommRing T] [IsLocalRing T] [IsNoetherianRing T] {κ : Type} [Field κ] [Algebra T κ]
    (hκ : ∀ a : T, algebraMap T κ a = 0 ↔ a ∈ maximalIdeal T) {B : Type} [CommRing B] [Algebra T B]
    [Module.Finite T B] (ε : B →ₐ[T] T)
    (ht : ∀ f₁ f₂ : B →ₐ[T] DualNumber κ, (∀ b, (f₁ b).fst = algebraMap T κ (ε b)) →
      (∀ b, (f₂ b).fst = algebraMap T κ (ε b)) →
      ∃ a₁ a₂ : κ, (a₁ ≠ 0 ∨ a₂ ≠ 0) ∧ ∀ b, a₁ * (f₁ b).snd + a₂ * (f₂ b).snd = 0) :
    ∃ t, ε t = 0 ∧ ∀ x, ε x = 0 → ∃ c : T, x - c • t ∈ RingHom.ker ε ^ 2 ⊔ Ideal.map (algebraMap T B) (maximalIdeal T) := by
  set K : Ideal B := RingHom.ker ε ^ 2 ⊔ Ideal.map (algebraMap T B) (maximalIdeal T)
  set I' : Submodule T B := (RingHom.ker ε).restrictScalars T
  set K' : Submodule T I' := (K.restrictScalars T).comap I'.subtype
  have hE : ∀ b : B, b - algebraMap T B (ε b) ∈ I' := fun b => by
    show b - algebraMap T B (ε b) ∈ RingHom.ker ε
    simp [RingHom.mem_ker]
  have htor : Module.IsTorsionBySet T (I' ⧸ K') (maximalIdeal T) := by
    intro q ⟨a, ha⟩
    induction q using Submodule.Quotient.induction_on with
    | H y =>
      show a • Submodule.Quotient.mk y = 0
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      show a • (y : B) ∈ K
      rw [Algebra.smul_def]
      exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha))
  letI : Field (T ⧸ maximalIdeal T) := Ideal.Quotient.field _
  letI : Module (T ⧸ maximalIdeal T) (I' ⧸ K') := htor.module
  haveI : IsScalarTower T (T ⧸ maximalIdeal T) (I' ⧸ K') := htor.isScalarTower
  haveI : IsNoetherian T B := inferInstance
  haveI : Module.Finite T (I' ⧸ K') := inferInstance
  haveI : Module.Finite (T ⧸ maximalIdeal T) (I' ⧸ K') := Module.Finite.of_restrictScalars_finite T _ _
  haveI : Module.Free (T ⧸ maximalIdeal T) (I' ⧸ K') := Module.Free.of_divisionRing _ _
  set σ0 : (T ⧸ maximalIdeal T) →+* κ := Ideal.Quotient.lift _ (algebraMap T κ) (fun a ha => (hκ a).2 ha)
  have hσ : ∀ a : T, σ0 (Ideal.Quotient.mk _ a) = algebraMap T κ a := fun a => rfl
  have key : ∀ lam : (I' ⧸ K') →ₗ[T] (T ⧸ maximalIdeal T), ∃ f : B →ₐ[T] DualNumber κ,
      (∀ b, (f b).fst = algebraMap T κ (ε b)) ∧ ∀ b, (f b).snd = σ0 (lam (Submodule.Quotient.mk ⟨_, hE b⟩)) := by
    intro lam
    set ν : B → κ := fun b => σ0 (lam (Submodule.Quotient.mk ⟨_, hE b⟩))
    have νsmul : ∀ (a : T) (q : I' ⧸ K'), σ0 (lam (a • q)) = algebraMap T κ a * σ0 (lam q) := by
      intro a q
      rw [LinearMap.map_smul lam a q, Algebra.smul_def, map_mul]; rfl
    have νadd : ∀ b c, ν (b + c) = ν b + ν c := by
      intro b c
      have : (⟨(b + c) - algebraMap T B (ε (b + c)), hE _⟩ : I') = ⟨_, hE b⟩ + ⟨_, hE c⟩ :=
        Subtype.ext (by simp only [map_add, Submodule.coe_add]; ring)
      show σ0 (lam (Submodule.Quotient.mk ⟨_, hE (b + c)⟩)) = _
      rw [this, Submodule.Quotient.mk_add, map_add, map_add]
    have νalg : ∀ a : T, ν (algebraMap T B a) = 0 := by
      intro a
      have : (⟨algebraMap T B a - algebraMap T B (ε (algebraMap T B a)), hE _⟩ : I') = 0 := Subtype.ext (by simp)
      simp only [ν, this, Submodule.Quotient.mk_zero, map_zero]
    have νmul : ∀ b c, ν (b * c) = algebraMap T κ (ε b) * ν c + algebraMap T κ (ε c) * ν b := by
      intro b c
      have hp : (b - algebraMap T B (ε b)) * (c - algebraMap T B (ε c)) ∈ I' := by
        show _ ∈ RingHom.ker ε
        exact Ideal.mul_mem_left _ _ (hE c)
      have hsq : (⟨_, hp⟩ : I') ∈ K' := by
        show _ ∈ K
        exact Ideal.mem_sup_left (by rw [pow_two]; exact Ideal.mul_mem_mul (hE b) (hE c))
      have : (⟨b * c - algebraMap T B (ε (b * c)), hE _⟩ : I') = ⟨_, hp⟩ + (ε b) • ⟨_, hE c⟩ + (ε c) • ⟨_, hE b⟩ :=
        Subtype.ext (by simp only [map_mul, Submodule.coe_add, Submodule.coe_smul, Algebra.smul_def]; ring)
      simp only [ν, this, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero K').2 hsq, zero_add, map_add,
        Submodule.Quotient.mk_smul, νsmul]
    refine ⟨{ toFun := fun b => TrivSqZeroExt.inl (algebraMap T κ (ε b)) + TrivSqZeroExt.inr (ν b)
              map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_, commutes' := ?_ }, fun b => ?_, fun b => ?_⟩
    · have := νalg 1
      rw [map_one] at this
      ext <;> simp [this]
    · intro b c
      ext
      · simp
      · simp [TrivSqZeroExt.snd_mul, νmul, smul_eq_mul, MulOpposite.smul_eq_mul_unop]; ring
    · have := νalg 0
      rw [map_zero] at this
      ext <;> simp [this]
    · intro b c
      ext
      · simp
      · simp [νadd]
    · intro a
      ext
      · simp [TrivSqZeroExt.algebraMap_eq_inl']
      · simp [TrivSqZeroExt.algebraMap_eq_inl', νalg]
    · simp
    · simp [ν]
  have hrank : Module.finrank (T ⧸ maximalIdeal T) (I' ⧸ K') ≤ 1 := by
    by_contra hlt
    push Not at hlt
    set bQ := Module.finBasis (T ⧸ maximalIdeal T) (I' ⧸ K')
    set j₀ : Fin (Module.finrank (T ⧸ maximalIdeal T) (I' ⧸ K')) := ⟨0, by omega⟩
    set j₁ : Fin (Module.finrank (T ⧸ maximalIdeal T) (I' ⧸ K')) := ⟨1, by omega⟩
    have hj : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
    obtain ⟨f₁, hf₁, hs₁⟩ := key ((bQ.coord j₀).restrictScalars T)
    obtain ⟨f₂, hf₂, hs₂⟩ := key ((bQ.coord j₁).restrictScalars T)
    obtain ⟨a₁, a₂, hne, hsum⟩ := ht f₁ f₂ hf₁ hf₂
    have lift : ∀ j, ∃ b : B, (Submodule.Quotient.mk ⟨_, hE b⟩ : I' ⧸ K') = bQ j := by
      intro j
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (bQ j)
      refine ⟨y, ?_⟩
      have hy0 : ε (y : B) = 0 := y.2
      have : (⟨(y : B) - algebraMap T B (ε y), hE y⟩ : I') = y := Subtype.ext (by simp [hy0])
      rw [this, hy]
    obtain ⟨c₀, e₀⟩ := lift j₀
    obtain ⟨c₁, e₁⟩ := lift j₁
    have h0 := hsum c₀
    have h1 := hsum c₁
    rw [hs₁, hs₂, e₀] at h0
    rw [hs₁, hs₂, e₁] at h1
    simp [Module.Basis.coord_apply, Finsupp.single_apply, hj, hj.symm] at h0 h1
    rcases hne with h | h
    · exact h h0
    · exact h h1
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 hrank
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine ⟨y, y.2, fun x hx => ?_⟩
  have hxI : x ∈ I' := hx
  obtain ⟨cb, hc⟩ := hv (Submodule.Quotient.mk ⟨x, hxI⟩)
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective cb
  refine ⟨c, ?_⟩
  rw [Module.IsTorsionBySet.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hc
  have hK : ((c • y - ⟨x, hxI⟩ : I') : B) ∈ K := hc
  have : x - c • (y : B) = -((c • y - ⟨x, hxI⟩ : I') : B) := by simp
  rw [this]; exact K.neg_mem hK

theorem supPow {B : Type} [CommRing B] (I J : Ideal B) (h : I ≤ J ⊔ I ^ 2) : ∀ k, I ≤ J ⊔ I ^ (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    calc I ≤ J ⊔ I ^ (k + 1) := ih
      _ = J ⊔ I ^ k * I := by rw [pow_succ]
      _ ≤ J ⊔ I ^ k * (J ⊔ I ^ 2) := sup_le_sup_left (Ideal.mul_mono_right h) _
      _ = J ⊔ (I ^ k * J ⊔ I ^ (k + 2)) := by rw [Ideal.mul_sup, ← pow_add]
      _ ≤ J ⊔ I ^ (k + 1 + 1) := sup_le le_sup_left (sup_le (le_sup_of_le_left Ideal.mul_le_right) le_sup_right)

theorem genAdj {T : Type} [CommRing T] [IsLocalRing T] [IsNoetherianRing T] {B : Type} [CommRing B] [Algebra T B]
    [Module.Finite T B] (ε : B →ₐ[T] T) (t : B) (ht0 : ε t = 0)
    (htan : ∀ x, ε x = 0 → ∃ c : T, x - c • t ∈ RingHom.ker ε ^ 2 ⊔ Ideal.map (algebraMap T B) (maximalIdeal T))
    (hnil : ∀ x, ε x = 0 → ∃ n : ℕ, x ^ n ∈ Ideal.map (algebraMap T B) (maximalIdeal T)) :
    Algebra.adjoin T {t} = ⊤ := by
  set mB := Ideal.map (algebraMap T B) (maximalIdeal T)
  set I := RingHom.ker ε
  set J := Ideal.span {t} ⊔ mB
  have h1 : I ≤ J ⊔ I ^ 2 := fun x hx => by
    obtain ⟨c, hc⟩ := htan x hx
    have : x = c • t + (x - c • t) := by abel
    rw [this]
    refine Ideal.add_mem _ (le_sup_left (a := J) (Ideal.mem_sup_left ?_)) ?_
    · rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self t)
    · have h' : x - c • t ∈ mB ⊔ I ^ 2 := by rw [sup_comm]; exact hc
      exact sup_le_sup_right (le_sup_right : mB ≤ J) _ h'
  have hfg : I.FG := by
    haveI : IsNoetherianRing B := isNoetherian_of_tower T inferInstance
    exact IsNoetherian.noetherian I
  have hrad : I ≤ mB.radical := fun x hx => hnil x hx
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad hfg
  have hIJ : I ≤ J := by
    have := supPow I J h1 N
    exact this.trans (sup_le le_rfl ((Ideal.pow_le_pow_right (Nat.le_succ N)).trans (hN.trans le_sup_right)))
  set A := Algebra.adjoin T {t}
  have htA : t ∈ A := Algebra.subset_adjoin rfl
  have hstep : ∀ k (b : B), ∃ a ∈ A, ∃ b', b - a - t ^ k * b' ∈ mB := by
    intro k
    induction k with
    | zero => exact fun b => ⟨0, A.zero_mem, b, by simp⟩
    | succ k ih =>
      intro b
      obtain ⟨a, ha, b', hb'⟩ := ih b
      have hi : b' - algebraMap T B (ε b') ∈ I := by simp [I, RingHom.mem_ker]
      obtain ⟨y, hy, z', hz', hyz⟩ := Submodule.mem_sup.1 (hIJ hi)
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.1 hy
      refine ⟨a + algebraMap T B (ε b') * t ^ k, A.add_mem ha (A.mul_mem (A.algebraMap_mem _) (A.pow_mem htA k)), u, ?_⟩
      have : b - (a + algebraMap T B (ε b') * t ^ k) - t ^ (k + 1) * u = (b - a - t ^ k * b') + t ^ k * z' := by
        linear_combination (-(t ^ k)) * hyz
      rw [this]
      exact mB.add_mem hb' (mB.mul_mem_left _ hz')
  obtain ⟨M, hM⟩ := hnil t ht0
  have hsm : ∀ x ∈ mB, x ∈ (maximalIdeal T • ⊤ : Submodule T B) := fun x hx => by
    rw [Ideal.smul_top_eq_map]; exact hx
  have hle : (⊤ : Submodule T B) ≤ Subalgebra.toSubmodule A ⊔ maximalIdeal T • ⊤ := by
    intro b _
    obtain ⟨a, ha, b', hb'⟩ := hstep M b
    have : b = a + (b - a - t ^ M * b' + t ^ M * b') := by ring
    rw [this]
    exact Submodule.add_mem_sup ha ((maximalIdeal T • ⊤ : Submodule T B).add_mem (hsm _ hb')
      (hsm _ (mB.mul_mem_right _ hM)))
  have := Submodule.le_of_le_smul_of_le_jacobson_bot (Module.Finite.fg_top)
    (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge hle
  exact eq_top_iff.2 fun b _ => this Submodule.mem_top

theorem nilI {T : Type} [CommRing T] [IsLocalRing T] {κ : Type} [Field κ] [IsAlgClosed κ] [Algebra T κ]
    (hκ : ∀ a : T, algebraMap T κ a = 0 ↔ a ∈ maximalIdeal T) {B : Type} [CommRing B] [Algebra T B]
    [Module.Finite T B] (ε : B →ₐ[T] T) (hc : ∀ f : B →ₐ[T] κ, f = (Algebra.ofId T κ).comp ε) (x : B) (hx : ε x = 0) :
    ∃ n : ℕ, x ^ n ∈ Ideal.map (algebraMap T B) (maximalIdeal T) := by
  by_contra hn
  have hxr : x ∉ (Ideal.map (algebraMap T B) (maximalIdeal T)).radical := fun h => hn h
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf] at hxr
  push Not at hxr
  obtain ⟨p, ⟨hle, hp⟩, hxp⟩ : ∃ p : Ideal B, (Ideal.map (algebraMap T B) (maximalIdeal T) ≤ p ∧ p.IsPrime) ∧ x ∉ p :=
    hxr
  have hcm : Ideal.comap (algebraMap T B) p = maximalIdeal T := by
    refine le_antisymm (le_maximalIdeal (Ideal.comap_ne_top _ hp.ne_top)) fun a ha => ?_
    exact hle (Ideal.mem_map_of_mem _ ha)
  haveI : (Ideal.comap (algebraMap T B) p).IsMaximal := hcm ▸ inferInstance
  haveI : Algebra.IsIntegral T B := Algebra.IsIntegral.of_finite T B
  haveI : p.IsMaximal := CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap p ‹_›
  letI : Field (B ⧸ p) := Ideal.Quotient.field p
  letI : Field (T ⧸ Ideal.comap (algebraMap T B) p) := Ideal.Quotient.field _
  letI : Algebra (T ⧸ Ideal.comap (algebraMap T B) p) κ := (Ideal.Quotient.lift _ (algebraMap T κ) fun a ha =>
    (hκ a).2 (hcm ▸ ha)).toAlgebra
  haveI : Algebra.IsIntegral (T ⧸ Ideal.comap (algebraMap T B) p) (B ⧸ p) := inferInstance
  set φ := IsAlgClosed.lift (R := T ⧸ Ideal.comap (algebraMap T B) p) (M := κ) (S := B ⧸ p)
  have hcom : ∀ a : T, (φ.toRingHom.comp (Ideal.Quotient.mk p)) (algebraMap T B a) = algebraMap T κ a := by
    intro a
    show φ (Ideal.Quotient.mk p (algebraMap T B a)) = algebraMap T κ a
    have : Ideal.Quotient.mk p (algebraMap T B a) = algebraMap (T ⧸ Ideal.comap (algebraMap T B) p) (B ⧸ p)
      (Ideal.Quotient.mk _ a) := rfl
    rw [this, φ.commutes]; rfl
  let F : B →ₐ[T] κ := { toRingHom := φ.toRingHom.comp (Ideal.Quotient.mk p), commutes' := hcom }
  have h1 := DFunLike.congr_fun (hc F) x
  have h2 : F x = φ (Ideal.Quotient.mk p x) := rfl
  rw [h2, AlgHom.comp_apply, hx, map_zero] at h1
  have h3 : Ideal.Quotient.mk p x = 0 := φ.toRingHom.injective (h1.trans (map_zero _).symm)
  exact hxp (Ideal.Quotient.eq_zero_iff_mem.1 h3)

theorem algMono {T : Type} [CommRing T] [IsLocalRing T] [IsNoetherianRing T] {κ : Type} [Field κ] [IsAlgClosed κ] [Algebra T κ]
    (hκ : ∀ a : T, algebraMap T κ a = 0 ↔ a ∈ maximalIdeal T) {B : Type} [CommRing B] [Algebra T B]
    [Module.Finite T B] [Module.Free T B] (ε : B →ₐ[T] T)
    (hc : ∀ f : B →ₐ[T] κ, f = (Algebra.ofId T κ).comp ε)
    (ht : ∀ f₁ f₂ : B →ₐ[T] DualNumber κ, (∀ b, (f₁ b).fst = algebraMap T κ (ε b)) →
      (∀ b, (f₂ b).fst = algebraMap T κ (ε b)) →
      ∃ a₁ a₂ : κ, (a₁ ≠ 0 ∨ a₂ ≠ 0) ∧ ∀ b, a₁ * (f₁ b).snd + a₂ * (f₂ b).snd = 0) :
    ∃ (P : T[X]) (e : AdjoinRoot P ≃ₐ[T] B), AlgebraMonogenicCriterion.AlgMono ε (Module.finrank T B) P e := by
  obtain ⟨t, ht0, htan⟩ := augmentation_cotangent_le_line hκ ε ht
  have hnil : ∀ x, ε x = 0 → ∃ n : ℕ, x ^ n ∈ Ideal.map (algebraMap T B) (maximalIdeal T) :=
    fun x hx => nilI hκ ε hc x hx
  obtain ⟨N, hN⟩ := hnil t ht0
  exact fromGen ε t ht0 (genAdj ε t ht0 htan hnil) N hN
end MonogenicFromGenerator
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel _root_.UnitaryShimuraModels.FiniteSubgroupOrder
namespace TangentDependenceBaseChange
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ}

theorem primaryKernel_baseChange_iff {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] {Y Z : AbelianSchemeWithAction O R g} {Y₀ Z₀ : AbelianSchemeWithAction O R' g}
    {a : Y₀.X.A ⟶ Y.X.A} {b : Z₀.X.A ⟶ Z.X.A} (ha : IsActionBaseChange (algebraMap R R') Y Y₀ a) (hb : IsActionBaseChange (algebraMap R R') Z Z₀ b)
    {ρ : Hom Y.X Z.X} {ρ' : Hom Y₀.X Z₀.X} (hm : Hom.m ρ' ≫ b = a ≫ Hom.m ρ) (w : W)
    (A : Type) [CommRing A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A] (x : Y₀.X.P A) :
    L.KernelAtPlace w ρ' A x ↔ L.KernelAtPlace w ρ A (bx bcPt_holds ha.bc A x) := by
  have e1 := app_algebraPointBaseChange bcPt_holds ha.bc hb.bc A ρ ρ' hm x
  have e2 : ∀ c, orderActionOnPoints Y.i c (bx bcPt_holds ha.bc A x) = bx bcPt_holds ha.bc A (orderActionOnPoints Y₀.i c x) :=
    fun c => app_algebraPointBaseChange bcPt_holds ha.bc ha.bc A _ _ (ha.lin c) x
  have inj := algebraPointBaseChange_injective bcPt_holds ha.bc A
  have injZ := algebraPointBaseChange_injective bcPt_holds hb.bc A
  constructor
  · rintro ⟨h1, n, h2, h3⟩
    exact ⟨by rw [e1, h1, map_zero], n, by rw [← map_nsmul, h2, map_zero], by rw [e2, h3, map_zero]⟩
  · rintro ⟨h1, n, h2, h3⟩
    exact ⟨injZ (by rw [← e1, h1, map_zero]), n, inj (by rw [map_nsmul, h2, map_zero]), inj (by rw [← e2, h3, map_zero])⟩
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} {T : Type} [CommRing T]
  [IsDomain T] [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)]
  [FaithfulSMul T Ω] {w : W}

theorem tanDep (K : LocalIsogenyCalculus) (hl : (L.l : T) ∈ maximalIdeal T) (Y Z : AbelianSchemeWithAction O T g) (ρ : Hom Y.X Z.X) (hd : L.HasKernelDegreeAtPlace w ρ 1)
    (h0 : ∀ x : Y.X.P (ResidueField 𝒪), L.KernelAtPlace w ρ _ x → x = 0) {B : Type} [CommRing B] [Algebra T B]
    (x₀ : Y.X.P B) (hr : ∀ (A : Type) [CommRing A] [Algebra T A] (x : Y.X.P A),
      (L.KernelAtPlace w ρ A x ↔ ∃ h : B →ₐ[T] A, P.map Y.X h x₀ = x) ∧ ∀ h h' : B →ₐ[T] A, P.map Y.X h x₀ = P.map Y.X h' x₀ → h = h')
    (f₁ f₂ : B →ₐ[T] DualNumber (ResidueField 𝒪)) :
    ∃ a₁ a₂ : ResidueField 𝒪, (a₁ ≠ 0 ∨ a₂ ≠ 0) ∧ ∀ b, a₁ * (f₁ b).snd + a₂ * (f₂ b).snd = 0 := by
  set σ := algebraMap T (ResidueField 𝒪)
  have hB := K.bc O W L g T (ResidueField 𝒪) σ
  obtain ⟨Y₀, a, ha⟩ := hB.1 Y
  obtain ⟨Z₀, b, hb⟩ := hB.1 Z
  obtain ⟨bh, hbh⟩ := UnitaryShimuraModels.bcHom_holds T (ResidueField 𝒪) σ g g Y.X Y₀.X a Z.X Z₀.X b ha.bc hb.bc
  have hm := (hbh ρ).1
  have hO := IwahoriModel.OrderAtPlaceMultiplicativity.order_kernelAt_baseChange L σ ha hb hm w hd
  have hl₀ : (L.l : ResidueField 𝒪) = 0 := EtaleKernelFrobenius.res_l_zero hl
  obtain ⟨d⟩ := (UnitaryShimuraModels.lieEx_holds (ResidueField 𝒪) g Y₀.X).1
  obtain ⟨A, iA, aA, y₀, -, -, -, hrep0⟩ := id hO
  obtain ⟨ε₀, hε₀⟩ := ((hrep0 (ResidueField 𝒪) 0).1).1 (PrimaryKernelSubgroup.zero_mem_primaryKernel L w (bh ρ) (ResidueField 𝒪))
  letI : Algebra T A := ((algebraMap (ResidueField 𝒪) A).comp σ).toAlgebra
  haveI : IsScalarTower T (ResidueField 𝒪) A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hk0 : L.KernelAtPlace w ρ A (bx bcPt_holds ha.bc A y₀) :=
    (primaryKernel_baseChange_iff ha hb hm w A y₀).1 (((hrep0 A y₀).1).2 ⟨AlgHom.id _ A, IwahoriModel.ModuliPoints.IsogenyCompositionLemmas.pmap_id y₀⟩)
  obtain ⟨θ, hθ⟩ := ((hr A _).1).1 hk0
  have step : ∀ f : B →ₐ[T] DualNumber (ResidueField 𝒪), ∃ G : A →ₐ[ResidueField 𝒪] DualNumber (ResidueField 𝒪),
      (∀ u, (G u).fst = ε₀ u) ∧ f = (G.restrictScalars T).comp θ := by
    intro f
    have hx : L.KernelAtPlace w ρ _ (P.map Y.X f x₀) := ((hr _ _).1).2 ⟨f, rfl⟩
    obtain ⟨y, hy⟩ := bx_surjective bcPt_holds ha.bc (DualNumber (ResidueField 𝒪)) (P.map Y.X f x₀)
    obtain ⟨G, hG⟩ := ((hrep0 _ y).1).1 ((primaryKernel_baseChange_iff ha hb hm w _ y).2 (hy ▸ hx))
    refine ⟨G, fun u => ?_, ?_⟩
    · set φ := (TrivSqZeroExt.fstHom (ResidueField 𝒪) (ResidueField 𝒪) (ResidueField 𝒪)).comp G
      have hz : L.KernelAtPlace w (bh ρ) _ (P.map Y₀.X φ y₀) := ((hrep0 _ _).1).2 ⟨φ, rfl⟩
      have hz0 := h0 _ ((primaryKernel_baseChange_iff ha hb hm w _ _).1 hz)
      have hz1 : P.map Y₀.X φ y₀ = P.map Y₀.X ε₀ y₀ := by
        rw [hε₀]; exact algebraPointBaseChange_injective bcPt_holds ha.bc _ (by rw [hz0, map_zero])
      have := (hrep0 _ 0).2 _ _ hz1
      exact DFunLike.congr_fun this u
    · refine (hr _ 0).2 _ _ ?_
      rw [IwahoriModel.ModuliPoints.IsogenyCompositionLemmas.pmap_comp, hθ, ← algebraPointBaseChange_map, hG, hy]
  obtain ⟨G₁, hG₁, rfl⟩ := step f₁
  obtain ⟨G₂, hG₂, rfl⟩ := step f₂
  obtain ⟨a₁, a₂, hne, hs⟩ := TangentDependenceOverField.depField d (L.KernelAtPlace w (bh ρ)) y₀ (hrep0 _ 0).2 (fun h => ((hrep0 _ _).1).2 ⟨h, rfl⟩)
    ε₀ hε₀ (fun v v' hv hv' => TangentKernelLine.tan_line hl₀ w d (bh ρ) hO v v' hv hv') G₁ G₂ hG₁ hG₂
  exact ⟨a₁, a₂, hne, fun u => hs (θ u)⟩
end TangentDependenceBaseChange
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace MonogenicKernelExistence
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} {T : Type} [CommRing T]
  [IsDomain T] [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)]
  [FaithfulSMul T Ω] {E : PlaceEmbeddings L T} {w : W}

theorem resZero (a : T) : algebraMap T (ResidueField 𝒪) a = 0 ↔ a ∈ maximalIdeal T := by
  rw [IsScalarTower.algebraMap_apply T 𝒪 (ResidueField 𝒪), ResidueField.algebraMap_eq, residue_eq_zero_iff,
    mem_maximalIdeal, mem_nonunits_iff, mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]

theorem monoEx (K : LocalIsogenyCalculus) (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hl : (L.l : T) ∈ maximalIdeal T)
    (Y Z : AbelianSchemeWithAction O T g) (ρ : Hom Y.X Z.X) (hq : IsLinearQuasiInvertible ρ) (hd : L.HasKernelDegreeAtPlace w ρ 1)
    (h0 : ∀ x : Y.X.P (ResidueField 𝒪), L.KernelAtPlace w ρ _ x → x = 0) :
    ∃ P x₀, IsMono Y.X (L.KernelAtPlace w ρ) L.l P x₀ := by
  obtain ⟨B, iB, aB, x₀, hfin, hfree, hrank, hrep⟩ := id hd
  obtain ⟨ε, hε⟩ := ((hrep T 0).1).1 (PrimaryKernelSubgroup.zero_mem_primaryKernel L w ρ T)
  have hc : ∀ f : B →ₐ[T] ResidueField 𝒪, f = (Algebra.ofId T (ResidueField 𝒪)).comp ε := by
    intro f
    have hk : L.KernelAtPlace w ρ _ (P.map Y.X f x₀) := ((hrep _ _).1).2 ⟨f, rfl⟩
    have hz : P.map Y.X ((Algebra.ofId T (ResidueField 𝒪)).comp ε) x₀ = 0 := by
      rw [IwahoriModel.ModuliPoints.IsogenyCompositionLemmas.pmap_comp, hε, map_zero]
    exact (hrep _ 0).2 _ _ ((h0 _ hk).trans hz.symm)
  have : IsAlgClosed (ResidueField 𝒪) := ValuationSubring.isAlgClosed_residueField 𝒪
  obtain ⟨P', e, hm⟩ := MonogenicFromGenerator.algMono (κ := ResidueField 𝒪) (resZero (𝒪 := 𝒪)) ε hc
    (fun f₁ f₂ _ _ => TangentDependenceBaseChange.tanDep K hl Y Z ρ hd h0 x₀ hrep f₁ f₂)
  rw [hrank, pow_one] at hm
  exact ⟨P', _, AlgebraMonogenicCriterion.isMono_of Y.X (L.KernelAtPlace w ρ) L.l x₀ hrep ε hε P' e hm⟩
end MonogenicKernelExistence
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel

theorem reductionSystemQ_of_factorization (_K : IwahoriModel.LocalIsogenyCalculus) (hR : IwahoriModel.ReductionSystemSubspaces) (_hL : IwahoriModel.LatticesOfHeckeType) (hQ : FactorizationOfReductionSystem) : ReductionSystemRanksAndTypes := by
  intro O _ _ _ _ _ W _ L g κ _ _ K' _ _ u w t S hl hdeg hnt p
  have hw := hR O W L g κ K' u w t S hl hdeg hnt
  have e2 : primaryTorsionPointCard L w (S.ob p) κ = L.l ^ (2 * Rank.r - Module.finrank (DefiniteUnitaryGroup.Ew K' u) (S.W₂ p)) :=
    UnitaryCusps.KernelLatticeInclusion.primaryTorsionPointCard_eq_pow_sub_finrank_conn hdeg (S.sp₁ p)
  have e1 : primaryTorsionPointCard L (L.c w) (S.ob p) κ = L.l ^ Module.finrank (DefiniteUnitaryGroup.Ew K' u) (S.W₁ p) :=
    UnitaryCusps.KernelLatticeInclusion.primaryTorsionPointCard_eq_pow_finrank_perp hdeg (S.sp₂ p)
  refine ⟨e2, e1, fun δ δ' r φ φ' hB hB' hφ hφ' => ⟨?_, ?_, fun hdim hs => ?_⟩⟩
  · exact UnitaryCusps.KernelLatticeInclusion.kernel_le_iff_lattice_image_subset hdeg hφ hφ' (hw (S.act p δ)).2.1 (hw (S.act p δ')).2.1 ((hw p).1 δ).2 ((hw p).1 δ').2
  · exact UnitaryCusps.KernelLatticeInclusion.conj_kernel_le_iff_lattice_inter_subset hdeg hφ hφ' (hw (S.act p δ)).2.2.1 (hw (S.act p δ')).2.2.1 ((hw p).1 δ).1 ((hw p).1 δ').1
  have hd : Rank.r - 1 ≤ 2 * Rank.r - Module.finrank (DefiniteUnitaryGroup.Ew K' u) (S.W₂ p) ∧
      Rank.r - 1 ≤ Module.finrank (DefiniteUnitaryGroup.Ew K' u) (S.W₁ p) := by
    by_cases hO : L.IsOrdinaryAtPlace₂ w (S.ob p)
    · obtain ⟨hW12, hfin⟩ := (hw p).2.2.2.2.1 hO
      rw [← hW12, hfin]; omega
    · obtain ⟨-, h1, h2⟩ := (hw p).2.2.2.2.2 hO
      omega
  have hl1 : 1 ≤ L.l := L.prime.one_lt.le
  obtain ⟨a, ha⟩ := IwahoriModel.AdelicLattices.AdaptedLatticeKernels.exists_val hdeg.2 hB
  have ha' : Valued.v ((L.l : DefiniteUnitaryGroup.Ew K' u) ^ (2 * Rank.r * r) * (δ'⁻¹).val.det) = WithZero.exp (-(a : ℤ)) := by
    rw [← ha, map_mul, map_mul, IwahoriModel.AdelicLattices.AdaptedLatticeKernels.v_inv_det, IwahoriModel.AdelicLattices.AdaptedLatticeKernels.v_inv_det, hs.2.2]
  refine hQ O W L g κ hl K' u w t S hdeg p r (S.ob (S.act p δ)) (S.ob (S.act p δ')) (S.c _) (S.c _) φ φ' a hnt
    (S.pol _) (S.pol _) hφ.atPlace₃ hφ'.atPlace₃ (by rw [e2]; exact Nat.pow_le_pow_right hl1 hd.1)
    (by rw [e1]; exact Nat.pow_le_pow_right hl1 hd.2) (hφ.dg a ha).1 (hφ'.dg a ha').1 ?_
  rintro x (hx | hx)
  · obtain ⟨n, hn, -⟩ := id hx
    obtain ⟨y, -, rfl⟩ := (S.sp₁ p).surj n x hx hn
    rw [IwahoriModel.AdelicLattices.AdaptedLatticeKernels.ker₁ hφ (hw (S.act p δ)).2.1 ((hw p).1 δ).2,
      IwahoriModel.AdelicLattices.AdaptedLatticeKernels.ker₁ hφ' (hw (S.act p δ')).2.1 ((hw p).1 δ').2, hs.2.1]
  · obtain ⟨n, hn, -⟩ := id hx
    obtain ⟨y, -, rfl⟩ := (S.sp₂ p).surj n x hx hn
    rw [IwahoriModel.AdelicLattices.AdaptedLatticeKernels.ker₂ hφ (hw (S.act p δ)).2.2.1, IwahoriModel.AdelicLattices.AdaptedLatticeKernels.ker₂ hφ' (hw (S.act p δ')).2.2.1]
    exact IwahoriModel.AdelicLattices.AdaptedLatticeKernels.dual_same ((hw p).1 δ).1 ((hw p).1 δ').1 hs.1 _

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
namespace OrdinaryTangentKernel
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem tanAt_of_ordinary (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0) {w : W} {X₀ : AbelianSchemeWithAction O κ g} (hR₀ : L.HasHeightAndDimension X₀) (hO : L.IsOrdinaryAtPlace₂ w X₀) :
    TangentChainFactorization.TanAt L w X₀ := by
  intro M X X' π τ d hM hq
  have hR : L.HasHeightAndDimension X := ((rank_calculus_of_localIsogenyCalculus K O W L g κ hl X₀).2 hR₀).1 X π hq
  have hOX : L.IsOrdinaryAtPlace₂ w X := ((ModuliPoints.nilpotent_calculus_of_localIsogenyCalculus K O W L g κ hl w X₀ hR₀).2.2.2.2.2.1 X π hq).2.1.1 hO
  have nX := ModuliPoints.nilpotent_calculus_of_localIsogenyCalculus K O W L g κ hl w X hR
  rcases Nat.lt_or_ge M 2 with h | h
  · obtain rfl : M = 1 := by omega
    rw [((nX.2.1 X' τ d).2.1).1 hOX]
    simp
  · exact nX.2.2.2.2.2.2.1 M X' τ hOX d h
end OrdinaryTangentKernel
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
def TanQRn : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 →
  ∀ (K' : Type) [Field K'] [NumberField K'] (v : AutomorphyLiftingStatement.Pl K') (w : W) (t : ℕ) (S : ReductionSystem κ g L w v t), DegOne v L.l →
  ¬ L.l ∣ t → ∀ p : S.P, ¬ L.IsOrdinaryAtPlace₂ w (S.ob p) → L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L w (S.ob p) κ →
  L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L (L.c w) (S.ob p) κ → TangentChainFactorization.TanAt L w (S.ob p)
theorem tangentKernelOfReductionSystem_of (K : IwahoriModel.LocalIsogenyCalculus) (hN : TanQRn) : TangentKernelOfReductionSystem := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl K' _ _ v w t S hdeg ht p hE' hE
  by_cases hO : L.IsOrdinaryAtPlace₂ w (S.ob p)
  · exact OrdinaryTangentKernel.tanAt_of_ordinary K hl (S.rk p) hO
  · exact hN O W L g κ hl K' v w t S hdeg ht p hO hE' hE
theorem factorizationOfReductionSystem₂_ofN (K : IwahoriModel.LocalIsogenyCalculus) (hN : TanQRn) : FactorizationOfReductionSystem := factorizationOfReductionSystem₂_of K (tangentKernelOfReductionSystem_of K hN)
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
namespace OrderMonotoneFrobeniusTwist
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.IsogenyDegreeFrobenius _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace UnitaryVanishing.TangentKernelTwoVectors _root_.IwahoriModel.DifferentialTangentAction
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem order_le {g' : ℕ} {X : AbS κ g} {Y : AbS κ g'} {S : PointSubfunctor X} {T : PointSubfunctor Y} (hS : S.IsGrp) (hT : T.IsGrp)
    (h : Hom X Y) (hST : ∀ (A : Type) [CommRing A] [Algebra κ A] (x : X.P A), S A x → T A (Hom.app h _ x))
    {n m k : ℕ} (hn : Ord X S n) (hm : Ord X (S.ker h) m) (hk : Ord Y T k) : n ≤ m * k :=
  UnitaryVanishing.FiniteSubgroupOrderBound.order_le_order_ker_mul hS hT h hST hn hm hk
theorem ord_mono {X : AbS κ g} {S T : PointSubfunctor X} (hST : S.le T) {n k : ℕ} (hn : Ord X S n) (hk : Ord X T k) : n ≤ k := by
  obtain ⟨A, _, _, xA, hAf, -, hAr, hA⟩ := hn
  obtain ⟨B, _, _, xB, hBf, -, hBr, hB⟩ := hk
  have hxA : S A xA := ((hA A xA).1).2 ⟨AlgHom.id κ A, DerivedPatching.IsogenyCompositionLemmas.pmap_id xA⟩
  obtain ⟨q, hq⟩ := ((hB A xA).1).1 (hST A xA hxA)
  have hs : Function.Surjective q :=
    DerivedPatching.IsogenyCompositionLemmas.surj_of_univ q (fun Z _ _ h h' e => (hA Z (P.map X h xA)).2 h h' e) hq
  rw [← hAr, ← hBr]
  have h1 := LinearMap.finrank_range_le q.toLinearMap
  rwa [LinearMap.range_eq_top.2 hs, finrank_top] at h1
theorem ord_pos {X : AbS κ g} {S : PointSubfunctor X} {n : ℕ} (h0 : S κ 0) (hn : Ord X S n) : 1 ≤ n := by
  obtain ⟨A, _, _, x₀, hf, hfree, hr, hA⟩ := hn
  obtain ⟨q, -⟩ := ((hA κ 0).1).1 h0
  have : Nontrivial A := q.toRingHom.domain_nontrivial
  rw [← hr]; exact Module.finrank_pos
theorem ord_eq {X : AbS κ g} {S : PointSubfunctor X} {n k : ℕ} (hn : Ord X S n) (hk : Ord X S k) : n = k :=
  le_antisymm (ord_mono (fun _ _ _ _ h => h) hn hk) (ord_mono (fun _ _ _ _ h => h) hk hn)
theorem quot_lev (K : LocalIsogenyCalculus) {u : W} {k n : ℕ} {X X' : AbelianSchemeWithAction O κ g} {Y : AbS κ g} (h : Hom X.X Y)
    (φ : L.FrobeniusTwistData₃ k X X') (hφ : IsOrderLinearHom X.i X'.i φ.F) (hO : Ord X.X ((L.KernelAtPlace u h).ker φ.F) n)
    (hact : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T) (b : O), Hom.app h _ x = 0 → Hom.app h _ (orderActionOnPoints X.i b x) = 0) :
    ∃ (Q : AbelianSchemeWithAction O κ g) (π : Hom X.X Q.X) (e : ℕ), IsLinearQuasiInvertible π ∧
      (∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T), Hom.app π _ x = 0 ↔ (L.KernelAtPlace u h).ker φ.F T x) ∧
      L.HasKernelDegreeAtPlace u π e ∧ n = L.l ^ e := by
  have hG := grp_ker (ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L u h) φ.F
  have hkill : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T), (L.KernelAtPlace u h).ker φ.F T x →
      (L.l ^ k) • x = 0 ∧ ∀ b, (L.KernelAtPlace u h).ker φ.F T (orderActionOnPoints X.i b x) := by
    intro T _ _ x hx
    refine ⟨?_, fun b => ⟨⟨hact T x b hx.1.1, IwahoriModel.EtaleTwistKernel.primaryAt_action (L := L) hx.1.2 b⟩, ?_⟩⟩
    · have := congrArg (fun ψ => Hom.app ψ _ x) φ.VF
      simp only [Hom.comp_app, hx.2, map_zero, SplitPlaceIdempotents.mul, Hom.app_nsmul, Hom.app_id] at this
      exact this.symm
    · rw [IwahoriModel.KernelSplittingProjector.app_act hφ b x, hx.2]; simp [orderActionOnPoints]
  obtain ⟨Q, π, π', hπl, hπ', hker⟩ := K.qt O g κ X ((L.KernelAtPlace u h).ker φ.F) n (L.l ^ k) hG hO (pow_pos L.prime.pos _) hkill
  have hq : IsLinearQuasiInvertible π := ⟨hπl, π', L.l ^ k, pow_pos L.prime.pos _, hπ'⟩
  obtain ⟨e, he⟩ := exists_degreeAt₂ L K u π hq
  have hKW : L.KernelAtPlace u π = (L.KernelAtPlace u h).ker φ.F := by
    funext T i1 i2 x
    exact propext ⟨fun h' => (hker T x).1 h'.1, fun h' => ⟨(hker T x).2 h', h'.1.2⟩⟩
  refine ⟨Q, π, e, hq, hker, he, ord_eq hO ?_⟩
  unfold SplitPlaceIdempotents.HasKernelDegreeAtPlace at he; rw [hKW] at he; exact he
theorem tw_cast {n n' : ℕ} (h : n = n') {X Y : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ n X Y) :
    ∃ τ' : L.FrobeniusTwistData₃ n' X Y, τ'.F = τ.F ∧ τ'.V = τ.V := by
  subst h; exact ⟨τ, rfl, rfl⟩
theorem twist_isQ_and_degree (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0) {u : W} {n e : ℕ} {X X' Y Y' : AbelianSchemeWithAction O κ g} (hR : L.HasHeightAndDimension X)
    {τ : L.FrobeniusTwistData₃ n X X'} {τ' : L.FrobeniusTwistData₃ n Y Y'} {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (m : τ.Map τ' f f') (hf : IsLinearQuasiInvertible f)
    (hd : L.HasKernelDegreeAtPlace u f e) : IsLinearQuasiInvertible f' ∧ L.HasKernelDegreeAtPlace u f' e := by
  have qf' : IsLinearQuasiInvertible f' := IwahoriModel.OrderActionQuasiInverse.q_cancel (tq L K hl τ) ((map_comm_frobenius_verschiebung L K hl m).1 ▸ IwahoriModel.OrderActionQuasiInverse.q_comp hf (tq L K hl τ'))
  obtain ⟨e', he'⟩ := exists_degreeAt₂ L K u f' qf'
  have hRY : L.HasHeightAndDimension Y := ((rank_calculus_of_localIsogenyCalculus K O W L g κ hl X).2 hR).1 Y f hf
  have hFX := (((rank_calculus_of_localIsogenyCalculus K O W L g κ hl X).2 hR).2.2 u n X' τ).1
  have hFY := (((rank_calculus_of_localIsogenyCalculus K O W L g κ hl Y).2 hRY).2.2 u n Y' τ').1
  have e1 := (K.dg O W L g κ u X Y Y' f hf).2.2.1 τ'.F _ _ (tq L K hl τ') hd hFY
  have e2 := (K.dg O W L g κ u X X' Y' τ.F (tq L K hl τ)).2.2.1 f' _ _ qf' hFX he'
  rw [(map_comm_frobenius_verschiebung L K hl m).1] at e1
  have := (K.dg O W L g κ u X Y' Y' (Hom.comp f' τ.F) (IwahoriModel.OrderActionQuasiInverse.q_comp (tq L K hl τ) qf')).2.1 _ _ e1 e2
  refine ⟨qf', ?_⟩
  have h' : e' = e := by omega
  exact h' ▸ he'
theorem pow_le_order_ker_verschiebung_inf_ker_frobenius (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0) {u : W} {M s : ℕ} {A A' A'' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ M A A')
    (d : A'.X.Lie) (hs : s ≤ Module.finrank κ (L.TangentKernelAt u A' d τ.V)) (ρ : L.FrobeniusTwistData₃ 1 A' A'') {n : ℕ}
    (hO : Ord A'.X ((L.KernelAtPlace u τ.V).ker ρ.F) n) : L.l ^ s ≤ n := by
  have hfin : Module.Finite κ (L.TangentKernelAt u A' d τ.V) := inferInstance
  let B := Module.finBasis κ (L.TangentKernelAt u A' d τ.V)
  let b : Fin s → d.V := fun i => (B (Fin.castLE hs i) : d.V)
  have hb : LinearIndependent κ b :=
    (B.linearIndependent.comp _ (Fin.castLE_injective hs)).map' (L.TangentKernelAt u A' d τ.V).subtype (Submodule.ker_subtype _)
  have hbU : ∀ i, b i ∈ L.TangentKernelAt u A' d τ.V := fun i => (B _).2
  have hG := grp_ker (ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L u τ.V) ρ.F
  have hLie : L.TangentKernelAt u A' d ρ.F = L.LieAlgebraPart u A' d :=
    (((K.dz O W L g κ hl u A' A'' ρ d).2.1 A'' ρ.F (ModuliPoints.TwistFrobeniusVerschiebung.twist_frobenius_linear L K hl ρ)).2).1 (IwahoriModel.OrderActionQuasiInverse.dividesAt_refl L u ρ.F)
  have hT : ∀ i, TanIn d ((L.KernelAtPlace u τ.V).ker ρ.F) (b i) := by
    intro i
    have h1 := (mem_tangentKernelAt_iff L hl A' d τ.V u (b i)).1 (hbU i)
    have hF : b i ∈ L.TangentKernelAt u A' d ρ.F := by
      rw [hLie]; exact (inf_le_left : L.TangentKernelAt u A' d τ.V ≤ _) (hbU i)
    have h2 := (mem_tangentKernelAt_iff L hl A' d ρ.F u (b i)).1 hF
    intro hs'
    exact ⟨h1 hs', (h2 hs').1⟩
  exact DerivedPatching.tangent_lowerBound_holds κ L.l g n s A'.X d _ b L.prime hl hG hO hb hT
theorem tw_F (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0) {j k : ℕ} {X X' Y Y' Y'' : AbelianSchemeWithAction O κ g} (φ : L.FrobeniusTwistData₃ k X X') (τX : L.FrobeniusTwistData₃ j X Y)
    (τX' : L.FrobeniusTwistData₃ j X' Y') {f' : Hom Y.X Y'.X} (m : τX.Map τX' φ.F f') (φ' : L.FrobeniusTwistData₃ k Y Y'') :
    ∃ θ : Hom Y'.X Y''.X, Hom.comp θ f' = φ'.F := by
  obtain ⟨τ1, -, hF1, -⟩ := ((K.tw O W L g κ hl).2.2 k X X' φ).2.2.2.2.2.1 j Y' τX'
  obtain ⟨τ2, -, hF2, -⟩ := ((K.tw O W L g κ hl).2.2 j X Y τX).2.2.2.2.2.1 k Y'' φ'
  obtain ⟨τ2', hF2', -⟩ := tw_cast (Nat.add_comm j k) τ2
  obtain ⟨θ, -, -, -, hθF, -⟩ := ((K.tw O W L g κ hl).2.2 (k + j) X Y' τ1).2.2.2.2.1 Y'' τ2'
  refine ⟨θ, IwahoriModel.OrderActionQuasiInverse.cancel (tq L K hl τX).2 ?_⟩
  rw [Hom.comp_assoc, ← (map_comm_frobenius_verschiebung L K hl m).1, ← hF1, hθF, hF2', hF2]
end OrderMonotoneFrobeniusTwist
end UnitaryVanishing
end
end
