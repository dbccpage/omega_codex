import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleHasseInvariant
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.HasseMatrixIsogeny
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyCriterion
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.AdmissibleClopen
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.RelationCalculus
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace HomBaseChangeLift
variable {T T' : Type} [CommRing T] [CommRing T'] {g g' g'' : ℕ}

theorem lift_ex {σ : T →+* T'} {X : AbS T g} {X' : AbS T' g} {Y : AbS T g'} {Y' : AbS T' g'} {gX : X'.A ⟶ X.A}
    {gY : Y'.A ⟶ Y.A} (hX : IsBC σ X X' gX) (hY : IsBC σ Y Y' gY) (φ : Hom X Y) :
    ∃ φ' : Hom X' Y', Hom.m φ' ≫ gY = gX ≫ Hom.m φ := by
  obtain ⟨b, hb⟩ := bcHom_holds T T' σ g g' X X' gX Y Y' gY hX hY
  exact ⟨b φ, (hb φ).1⟩

theorem lift_uniq {σ : T →+* T'} {X : AbS T g} {X' : AbS T' g} {Y : AbS T g'} {Y' : AbS T' g'} {gX : X'.A ⟶ X.A}
    {gY : Y'.A ⟶ Y.A} (hX : IsBC σ X X' gX) (hY : IsBC σ Y Y' gY) {φ : Hom X Y} {a b : Hom X' Y'}
    (ha : Hom.m a ≫ gY = gX ≫ Hom.m φ) (hb : Hom.m b ≫ gY = gX ≫ Hom.m φ) : a = b := by
  obtain ⟨c, hc⟩ := bcHom_holds T T' σ g g' X X' gX Y Y' gY hX hY
  rw [(hc φ).2 a ha, (hc φ).2 b hb]

theorem lift_nsmul {σ : T →+* T'} {X : AbS T g} {X' : AbS T' g} {gX : X'.A ⟶ X.A} (hX : IsBC σ X X' gX) (n : ℕ)
    {w : Hom X' X'} (h : Hom.m w ≫ gX = gX ≫ Hom.m (n • Hom.id X)) : w = n • Hom.id X' := by
  obtain ⟨c, hc⟩ := bcHom_holds T T' σ g g X X' gX X X' gX hX hX
  have e : c (Hom.id X) = Hom.id X' := ((hc _).2 (Hom.id X') (by
    show 𝟙 _ ≫ gX = gX ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])).symm
  rw [(hc _).2 w h, map_nsmul, e]

theorem lift_comp {X X' Y Y' Z Z' : SmallScheme₄} {a : X ⟶ Y} {a' : X' ⟶ Y'} {b : Y ⟶ Z} {b' : Y' ⟶ Z'} {gX : X' ⟶ X}
    {gY : Y' ⟶ Y} {gZ : Z' ⟶ Z} (h : a' ≫ gY = gX ≫ a) (h' : b' ≫ gZ = gY ≫ b) :
    (a' ≫ b') ≫ gZ = gX ≫ a ≫ b := by
  rw [Category.assoc, h', reassoc_of% h]

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D}

theorem lift_pack {σ : T →+* T'} {u : NaiveModuliObject i' T} {u' : NaiveModuliObject i' T'} {v : NaiveModuliObject i T} {v' : NaiveModuliObject i T'}
    {G : u'.X.A ⟶ u.X.A} {G' : v'.X.A ⟶ v.X.A} (hu : u.IsNaiveObjectBaseChange σ u' G) (hv : v.IsNaiveObjectBaseChange σ v' G') {φ : Hom u.X v.X}
    {ψ : Hom v.X u.X} {n : ℕ} (o₁ : IsOrderLinearHom u.ι v.ι φ) (o₂ : IsOrderLinearHom v.ι u.ι ψ) (e₁ : Hom.comp ψ φ = n • Hom.id _)
    (e₂ : Hom.comp φ ψ = n • Hom.id _) :
    ∃ (φ' : Hom u'.X v'.X) (ψ' : Hom v'.X u'.X), Hom.m φ' ≫ G' = G ≫ Hom.m φ ∧ Hom.m ψ' ≫ G = G' ≫ Hom.m ψ ∧
      IsOrderLinearHom u'.ι v'.ι φ' ∧ IsOrderLinearHom v'.ι u'.ι ψ' ∧ Hom.comp ψ' φ' = n • Hom.id _ ∧ Hom.comp φ' ψ' = n • Hom.id _ := by
  obtain ⟨φ', h₁⟩ := lift_ex hu.1 hv.1 φ
  obtain ⟨ψ', h₂⟩ := lift_ex hv.1 hu.1 ψ
  refine ⟨φ', ψ', h₁, h₂, fun b => ?_, fun b => ?_, lift_nsmul hu.1 n ?_, lift_nsmul hv.1 n ?_⟩
  · refine lift_uniq hu.1 hv.1 (φ := Hom.comp φ (End.h (u.ι b))) (lift_comp (hu.2.1 b) h₁) ?_
    rw [o₁ b]
    exact lift_comp h₁ (hv.2.1 b)
  · refine lift_uniq hv.1 hu.1 (φ := Hom.comp ψ (End.h (v.ι b))) (lift_comp (hv.2.1 b) h₂) ?_
    rw [o₂ b]
    exact lift_comp h₂ (hu.2.1 b)
  · rw [← e₁]
    exact lift_comp h₁ h₂
  · rw [← e₂]
    exact lift_comp h₂ h₁

theorem differential_matrix_baseChange {σ : T →+* T'} {X : AbS T g} {X' : AbS T' g} {Y : AbS T g} {Y' : AbS T' g} {gX : X'.A ⟶ X.A}
    {gY : Y'.A ⟶ Y.A} (hY : IsBC σ Y Y' gY) {Φ : Hom X Y} {Φ' : Hom X' Y'} (h : Hom.m Φ' ≫ gY = gX ≫ Hom.m Φ)
    {e₁ : X.Lie} {e₂ : Y.Lie} {e₁' : X'.Lie} {e₂' : Y'.Lie} {b₁ b₂ : Fin g → _} {b₁' : Fin g → e₁'.V}
    {b₂' : Fin g → e₂'.V} {Dφ : e₁.V →ₗ[T] e₂.V} {N : Matrix (Fin g) (Fin g) T} (t₁ : IsTangentBaseChange σ e₁ e₁' gX b₁ b₁')
    (t₂ : IsTangentBaseChange σ e₂ e₂' gY b₂ b₂') (hD : Lie.IsDifferentialOf e₁ e₂ Φ Dφ) (hN : ∀ j, Dφ (b₁ j) = ∑ l, N l j • b₂ l) :
    ∃ Dφ' : e₁'.V →ₗ[T'] e₂'.V, Lie.IsDifferentialOf e₁' e₂' Φ' Dφ' ∧ ∀ j, Dφ' (b₁' j) = ∑ l, (N.map σ) l j • b₂' l := by
  obtain ⟨Dφ', hD', -⟩ := lieD_holds T' g g X' Y' e₁' e₂' Φ'
  refine ⟨Dφ', hD', ?_⟩
  have t₃ : IsTangentBaseChange σ e₂ e₂' gY (fun j => Dφ (b₁ j)) (fun j => Dφ' (b₁' j)) :=
    Om.tangentBaseChange_iff_forall.2 fun j => Om.tan_D h hD hD' (Om.tangentBaseChange_iff_forall.1 t₁ j)
  exact Om.tan_lin hY t₃ t₂ (fun j l => N l j) hN
end HomBaseChangeLift
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace HomBaseChangeLift
open _root_.IwahoriModel.SG.HasseInvariantCharts
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}

def IsogPtU (S : Sh i s₀) (S' : Sh i' s₀) (δ : D.G) (a : S'.X ⟶ S.X) (m n : ℕ) : Prop :=
  ∀ (T : Type) [CommRing T] (x : Sp T ⟶ S'.X) (s : R →+* T) (u : NaiveModuliObject i' T) (u' : NaiveModuliObject i T)
    (U : S'.X.Opens), IsAffineOpen U → ⊤ ≤ x ⁻¹ᵁ U → x ≫ S'.c = S'.pt s u → x ≫ a ≫ S.c = S.pt s u' →
    ∃ (φ : Hom u.X u'.X) (ψ : Hom u'.X u.X), IsOrderLinearHom u.ι u'.ι φ ∧ IsOrderLinearHom u'.ι u.ι ψ ∧ Hom.comp ψ φ = n • Hom.id _ ∧
      Hom.comp φ ψ = n • Hom.id _ ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (σ : T →+* Ω) (v : NaiveModuliObject i' Ω) (v' : NaiveModuliObject i Ω)
        (g : v.X.A ⟶ u.X.A) (g' : v'.X.A ⟶ u'.X.A) (φΩ : Hom v.X v'.X) (p p' : InfiniteLevelPoint D ((σ.comp s).comp s₀))
        (θ : Hom p.X v.X) (θ' : Hom p'.X v'.X), Function.Injective (σ.comp s) → u.IsNaiveObjectBaseChange σ v g → u'.IsNaiveObjectBaseChange σ v' g' →
        Hom.m φΩ ≫ g' = g ≫ Hom.m φ →
        Rel δ p p' → IsLevelImageBy i' p v θ → IsLevelImageBy i p' v' θ' →
        ∀ y, Hom.app φΩ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app θ' _ (p'.μ.η (m • y))

def IntAway (D : Dat k) (R : Type) [CommRing R] (δ : D.G) : Prop :=
  ∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ

def HeckeMapAffineIsogeny : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (a : S'.X ⟶ S.X),
  Function.Injective s₀ → i.Ok s₀ → i'.Ok s₀ → IsUnit (i.m : R) → IsUnit (i'.m : R) →
  Smooth S.f → Smooth S'.f → (∀ b ∈ i'.K, δ⁻¹ * b * δ ∈ i.K) → IntAway D R δ → HeckePointDescription S S' δ a →
  IsAffineHom a ∧ IsogCl S S' δ a

def ThetaLocU : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (ω : Coc S.X)
  (o : HodgeBundleLieFrames S ω) (p₁ p₂ : S'.X ⟶ S.X), Function.Injective s₀ → i.Ok s₀ → i'.Ok s₀ → IsUnit (i.m : R) →
  IsUnit (i'.m : R) → Smooth S.f → Smooth S'.f → i'.K ≤ i.K → (∀ a ∈ i'.K, δ⁻¹ * a * δ ∈ i.K) → IntAway D R δ →
  HeckePointDescription S S' 1 p₁ → HeckePointDescription S S' δ p₂ →
  ∃ θ : ∀ a a', Γ(S'.X, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')ˣ,
    ThetaDetU o p₁ p₂ θ ∧ ThetaRel S' o (Iso.refl _) p₁ p₂ θ δ

def DetAt {S : Sh i s₀} {ω : Coc S.X} (o : HodgeBundleLieFrames S ω) {Y : SmallScheme₄} (p₁ p₂ : Y ⟶ S.X) (a a' : ω.I)
    (θ : Γ(Y, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')) : Prop :=
  ∀ (T : Type) [CommRing T] (y : Sp T ⟶ Y) (h : ⊤ ≤ y ⁻¹ᵁ (p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a'))
    (φ₁ : Γ(S.X, ω.U a) →+* T) (φ₂ : Γ(S.X, ω.U a') →+* T) (v₁ v₂ : NaiveModuliObject i T) (e₁ : v₁.X.Lie) (e₂ : v₂.X.Lie)
    (g₁ : v₁.X.A ⟶ (o.u a).X.A) (g₂ : v₂.X.A ⟶ (o.u a').X.A) (b₁ : Module.Basis (Fin D.g) T e₁.V)
    (b₂ : Module.Basis (Fin D.g) T e₂.V),
    y ≫ p₁ = spm φ₁ ≫ (ω.aff a).fromSpec → y ≫ p₂ = spm φ₂ ≫ (ω.aff a').fromSpec →
    (o.u a).IsNaiveObjectBaseChange φ₁ v₁ g₁ → (o.u a').IsNaiveObjectBaseChange φ₂ v₂ g₂ → IsTangentBaseChange φ₁ (o.d a) e₁ g₁ (o.f a) b₁ → IsTangentBaseChange φ₂ (o.d a') e₂ g₂ (o.f a') b₂ →
    ∃ (φ : Hom v₁.X v₂.X) (ψ : Hom v₂.X v₁.X) (m : ℕ) (Dφ : e₁.V →ₗ[T] e₂.V) (N : Matrix (Fin D.g) (Fin D.g) T),
      IsOrderLinearHom v₁.ι v₂.ι φ ∧ Hom.comp ψ φ = m • Hom.id _ ∧ IsUnit (m : T) ∧
      Lie.IsDifferentialOf e₁ e₂ φ Dφ ∧ (∀ j, Dφ (b₁ j) = ∑ l, N l j • b₂ l) ∧ evalAt _ _ h θ = N.det

def RelAt {S : Sh i s₀} (S' : Sh i' s₀) {ω : Coc S.X} (o : HodgeBundleLieFrames S ω) (p₁ p₂ : S'.X ⟶ S.X) (δ : D.G) (m : ℕ) (a a' : ω.I)
    (θ : Γ(S'.X, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (y : Sp Ω ⟶ S'.X)
    (h : ⊤ ≤ y ⁻¹ᵁ (p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')) (φ₁ : Γ(S.X, ω.U a) →+* Ω) (φ₂ : Γ(S.X, ω.U a') →+* Ω)
    (v₁ v₂ : NaiveModuliObject i Ω) (e₁ : v₁.X.Lie) (e₂ : v₂.X.Lie) (g₁ : v₁.X.A ⟶ (o.u a).X.A) (g₂ : v₂.X.A ⟶ (o.u a').X.A)
    (b₁ : Module.Basis (Fin D.g) Ω e₁.V) (b₂ : Module.Basis (Fin D.g) Ω e₂.V) (s : R →+* Ω) (p p' : InfiniteLevelPoint D (s.comp s₀))
    (u' : NaiveModuliObject i' Ω) (t₁ : Hom p.X v₁.X) (t₂ : Hom p'.X v₂.X),
    y ≫ p₁ = spm φ₁ ≫ (ω.aff a).fromSpec → y ≫ p₂ = spm φ₂ ≫ (ω.aff a').fromSpec →
    (o.u a).IsNaiveObjectBaseChange φ₁ v₁ g₁ → (o.u a').IsNaiveObjectBaseChange φ₂ v₂ g₂ → IsTangentBaseChange φ₁ (o.d a) e₁ g₁ (o.f a) b₁ → IsTangentBaseChange φ₂ (o.d a') e₂ g₂ (o.f a') b₂ →
    y ≫ p₁ ≫ S.f = spm s → Function.Injective s → IsImageAtLevel i' p u' → y ≫ (Iso.refl S'.X).hom ≫ S'.c = S'.pt s u' → Rel δ p p' →
    IsLevelImageBy i p v₁ t₁ → IsLevelImageBy i p' v₂ t₂ →
    ∃ (φ : Hom v₁.X v₂.X) (Dφ : e₁.V →ₗ[Ω] e₂.V) (N : Matrix (Fin D.g) (Fin D.g) Ω),
      (∀ x, Hom.app φ _ (Hom.app t₁ _ (p.μ.η (δ • x))) = Hom.app t₂ _ (p'.μ.η (m • x))) ∧
      Lie.IsDifferentialOf e₁ e₂ φ Dφ ∧ (∀ j, Dφ (b₁ j) = ∑ l, N l j • b₂ l) ∧ evalAt _ _ h θ = N.det

section Down
variable {T T' : Type} [CommRing T] [CommRing T'] {B : Type} [CommRing B]

theorem exists_baseChange_cancel_tangent {r : B →+* T} {σ : T →+* T'} {u : NaiveModuliObject i B} {v : NaiveModuliObject i T} {w : NaiveModuliObject i T'} {gv : v.X.A ⟶ u.X.A}
    {g : w.X.A ⟶ u.X.A} (h1 : u.IsNaiveObjectBaseChange r v gv) (h2 : u.IsNaiveObjectBaseChange (σ.comp r) w g) {d : u.X.Lie} {e : v.X.Lie} {e' : w.X.Lie}
    {I : Type} {f : I → d.V} {b : I → e.V} {b' : I → e'.V} (t1 : IsTangentBaseChange r d e gv f b)
    (t2 : IsTangentBaseChange (σ.comp r) d e' g f b') : ∃ G : w.X.A ⟶ v.X.A, v.IsNaiveObjectBaseChange σ w G ∧ IsTangentBaseChange σ e e' G b b' := by
  have sp : spm (σ.comp r) = spm σ ≫ spm r := Cl.specMap_comp_eq₁₃ r σ
  have w0 : g ≫ u.X.f = (w.X.f ≫ spm σ) ≫ spm r := by rw [h2.1.pb.w, sp, Category.assoc]
  let G := h1.1.pb.lift g (w.X.f ≫ spm σ) w0
  have hg : G ≫ gv = g := h1.1.pb.lift_fst _ _ _
  have hf : G ≫ v.X.f = w.X.f ≫ spm σ := h1.1.pb.lift_snd _ _ _
  obtain ⟨e1⟩ := h1.2.2.1
  obtain ⟨e2⟩ := h2.2.2.1
  have hb : v.IsNaiveObjectBaseChange σ w G := ⟨IsBC.cancel h1.1 (by rw [hg]; exact h2.1) hf, fun b => by
      apply h1.1.pb.hom_ext
      · rw [Category.assoc, hg, Category.assoc, h1.2.1 b, ← Category.assoc, hg]; exact h2.2.1 b
      · rw [Category.assoc, hf, ← Category.assoc, Hom.over, Category.assoc, Hom.over, hf],
    ⟨(Scheme.Modules.pullback G).mapIso e1.symm ≪≫ (Scheme.Modules.pullbackComp G gv).app _ ≪≫
      (Scheme.Modules.pullbackCongr hg).app _ ≪≫ e2⟩,
    fun j => Adm.pt_lift h1 hg hf (w.u.P j) (v.u.P j) (u.u.P j) (h2.2.2.2.1 j) (h1.2.2.2.1 j),
    fun r => Adm.pt_lift h1 hg hf (w.Q r) (v.Q r) (u.Q r) (h2.2.2.2.2 r) (h1.2.2.2.2 r)⟩
  exact ⟨G, hb, Om.tan_cancel h1.1 hb.1 t1 (by rw [hg]; exact t2)⟩
end Down

theorem exists_isLevelImageBy_of_iso₂ {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {p : InfiniteLevelPoint D s} {u u' : NaiveModuliObject i Ω} {θ : Hom p.X u.X} (h : IsLevelImageBy i p u θ)
    (e : u.Iso u') : ∃ θ', IsLevelImageBy i p u' θ' := by
  obtain ⟨ι, hι, l, q, a1, a2⟩ := e
  obtain ⟨hθ, hl, hp, h1, h2⟩ := h
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  have hL' : Inv u'.u.pol := u'.u.pol_isInvertible
  refine ⟨Hom.comp ι θ, by simp only [Hom.comp_m]; infer_instance, HeckeRelationCalculus.oLinear_comp hl l,
    (_root_.UnitaryShimuraModels.Lvc.lIso_pb_iff_pbc_cl_eq hL' (Cl.invertible_tensorPower p.inv _)).2 ?_, fun j => ?_, fun j => ?_⟩
  · rw [Hom.comp_m, ← (_root_.UnitaryShimuraModels.Lvc.lIso_pb_iff_pbc_cl_eq hL (Cl.invertible_tensorPower p.inv _)).1 hp, ← (_root_.UnitaryShimuraModels.Lvc.lIso_pb_iff_pbc_cl_eq hL' hL).1 q, Cl.picPullback_comp]
  · rw [Hom.comp_m, ← Category.assoc, h1]; exact (Category.assoc _ _ _).trans (congrArg _ (a1 j))
  · rw [Hom.comp_m, ← Category.assoc, h2]; exact (Category.assoc _ _ _).trans (congrArg _ (a2 j))

theorem sandwich {T : Type} [CommRing T] {g : ℕ} {X Y Z : AbS T g} {φA : Hom Z X} {ψA : Hom X Z} {φB : Hom Z Y}
    {ψB : Hom Y Z} {n₁ n₂ : ℕ} (hA : Hom.comp φA ψA = n₁ • Hom.id _) (hB : Hom.comp ψB φB = n₂ • Hom.id _) :
    Hom.comp (Hom.comp φA ψB) (Hom.comp φB ψA) = (n₂ * n₁) • Hom.id _ := by
  have e : Hom.comp (Hom.comp φA ψB) (Hom.comp φB ψA) = Hom.comp φA (Hom.comp (Hom.comp ψB φB) ψA) := Hom.ext' (by
    simp only [Hom.comp_m, Category.assoc])
  rw [e, hB, LevelGroupActionPolarization.comp_nsmul_left, LevelGroupActionPolarization.id_comp, LevelGroupActionPolarization.comp_nsmul_right, hA, mul_smul]
end HomBaseChangeLift
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace HomBaseChangeLift
open _root_.IwahoriModel.SG.HasseInvariantCharts
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}
  {S : Sh i s₀} {S' : Sh i' s₀} {ω : Coc S.X} {T : Type} [CommRing T]

theorem over_of (o : HodgeBundleLieFrames S ω) (a : ω.I) {r : Γ(S.X, ω.U a) →+* T} {x : Sp T ⟶ S.X}
    (h : spm r ≫ (ω.aff a).fromSpec = x) : x ≫ S.f = spm (r.comp (o.str a)) := by
  have e : (ω.aff a).fromSpec ≫ S.f = spm (o.str a) := by
    show _ ≫ S.c ≫ S.π = _
    rw [← Category.assoc, o.hu, S.pt_over]
  rw [← h, Category.assoc, e]
  exact (Cl.specMap_comp_eq₁₃ _ _).symm

theorem pt_of (o : HodgeBundleLieFrames S ω) (a : ω.I) {r : Γ(S.X, ω.U a) →+* T} {x : Sp T ⟶ S.X} {v : NaiveModuliObject i T}
    {g : v.X.A ⟶ (o.u a).X.A} (h : spm r ≫ (ω.aff a).fromSpec = x) (B : (o.u a).IsNaiveObjectBaseChange r v g) :
    x ≫ S.c = S.pt (r.comp (o.str a)) v := by
  rw [S.pt_bc (o.str a) r (o.u a) v g B, ← o.hu, ← h, Category.assoc]

theorem fac {X Y : SmallScheme₄} {U : X.Opens} (hU : IsAffineOpen U) {B : Type} [CommRing B] {ι : Sp B ⟶ Y} {p : Y ⟶ X}
    {y : Sp T ⟶ Y} {σ : B →+* T} {r : Γ(X, U) →+* B} {φ : Γ(X, U) →+* T} (hσ : spm σ ≫ ι = y)
    (e : spm r ≫ hU.fromSpec = ι ≫ p) (hy : y ≫ p = spm φ ≫ hU.fromSpec) : σ.comp r = φ :=
  Om.ring_ext hU (by rw [Cl.specMap_comp_eq₁₃ r σ, Category.assoc, e, ← Category.assoc, hσ, hy])

theorem loc (ob : ObjectBaseChange₂) (hs : IsUnit (s₀ D.dis)) (o : HodgeBundleLieFrames S ω) {p₁ p₂ : S'.X ⟶ S.X} (f₁ : p₁ ≫ S.f = S'.f)
    (f₂ : p₂ ≫ S.f = S'.f) {δ : D.G} {m₁ n₁ m₂ n₂ : ℕ} (hm : 0 < m₁) (hd : m₁ ∣ n₁) (u₁ : IsUnit (n₁ : R))
    (u₂ : IsUnit (n₂ : R)) (c₁ : IsogPtU S S' 1 p₁ m₁ n₁) (c₂ : IsogPtU S S' δ p₂ m₂ n₂) (a a' : ω.I)
    (hV : IsAffineOpen (p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')) :
    ∃ θ : Γ(S'.X, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')ˣ, DetAt o p₁ p₂ a a' (θ : Γ(S'.X, _)) ∧
      RelAt S' o p₁ p₂ δ (n₁ / m₁ * m₂) a a' (θ : Γ(S'.X, _)) := by
  have tV : ⊤ ≤ hV.fromSpec ⁻¹ᵁ (p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a') := by
    rw [hV.fromSpec_preimage_self]
  have l₁ : ⊤ ≤ (hV.fromSpec ≫ p₁) ⁻¹ᵁ ω.U a := Om.top_le_fromSpec hV inf_le_left
  have l₂ : ⊤ ≤ (hV.fromSpec ≫ p₂) ⁻¹ᵁ ω.U a' := Om.top_le_fromSpec hV inf_le_right
  obtain ⟨r₁, e₁⟩ : ∃ r : Γ(S.X, ω.U a) →+* Γ(S'.X, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a'),
    spm r ≫ (ω.aff a).fromSpec = hV.fromSpec ≫ p₁ := ⟨_, Om.ev_spec _ (ω.aff a) l₁⟩
  obtain ⟨r₂, e₂⟩ : ∃ r : Γ(S.X, ω.U a') →+* Γ(S'.X, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a'),
    spm r ≫ (ω.aff a').fromSpec = hV.fromSpec ≫ p₂ := ⟨_, Om.ev_spec _ (ω.aff a') l₂⟩
  obtain ⟨z, hz⟩ : ∃ z, z = r₁.comp (o.str a) := ⟨_, rfl⟩
  have hz₂ : r₂.comp (o.str a') = z := SpecialisationMapLemmas.eq_of_specMap_eq₃ (by
    rw [hz, ← over_of o a' e₂, ← over_of o a e₁, Category.assoc, Category.assoc, f₁, f₂])
  obtain ⟨v₁, d₁, g₁, b₁, B₁, t₁⟩ := chart_data ob hs o a r₁
  obtain ⟨v₂, d₂, g₂, b₂, B₂, t₂⟩ := chart_data ob hs o a' r₂
  have q₁ := pt_of o a e₁ B₁
  have q₂ := pt_of o a' e₂ B₂
  rw [← hz] at q₁
  rw [hz₂] at q₂
  rw [Category.assoc] at q₁ q₂
  obtain ⟨u, hu⟩ := S'.pt_surj z (hV.fromSpec ≫ S'.c) (by
    have := over_of o a e₁
    rw [← hz, Category.assoc, f₁] at this
    rw [Category.assoc]; exact this)
  obtain ⟨φA, ψA, oA, oA', eA, eA', FA⟩ := c₁ _ hV.fromSpec z u v₁ _ hV tV hu.symm q₁
  obtain ⟨φB, ψB, oB, oB', eB, eB', FB⟩ := c₂ _ hV.fromSpec z u v₂ _ hV tV hu.symm q₂
  have O₁ : IsOrderLinearHom v₁.ι v₂.ι (Hom.comp φB ψA) := HeckeRelationCalculus.oLinear_comp oA' oB
  have O₂ : IsOrderLinearHom v₂.ι v₁.ι (Hom.comp φA ψB) := HeckeRelationCalculus.oLinear_comp oB' oA
  have E₁ : Hom.comp (Hom.comp φA ψB) (Hom.comp φB ψA) = (n₂ * n₁) • Hom.id _ := sandwich eA' eB
  have E₂ : Hom.comp (Hom.comp φB ψA) (Hom.comp φA ψB) = (n₂ * n₁) • Hom.id _ := by
    rw [mul_comm]; exact sandwich eB' eA
  obtain ⟨Dφ, hD, -⟩ := lieD_holds _ _ _ v₁.X v₂.X d₁ d₂ (Hom.comp φB ψA)
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin D.g) (Fin D.g) _, ∀ j, Dφ (b₁ j) = ∑ l, N l j • b₂ l :=
    ⟨Matrix.of fun l j => b₂.repr (Dφ (b₁ j)) l, fun j => (b₂.sum_repr _).symm⟩
  have un : IsUnit ((n₂ * n₁ : ℕ) : Γ(S'.X, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')) := by
    have := (u₂.mul u₁).map z
    simpa using this
  have hU : IsUnit N.det := HasseMatrixExistence.det_unit un E₁ hD hN
  refine ⟨hU.unit, ?_, ?_⟩
  · intro T _ y h φ₁ φ₂ w₁ w₂ x₁ x₂ G₁ G₂ c₁' c₂' y₁ y₂ B₁' B₂' T₁ T₂
    have hσ := Om.ev_spec y hV h
    obtain rfl := fac (ω.aff a) hσ e₁ y₁
    obtain rfl := fac (ω.aff a') hσ e₂ y₂
    obtain ⟨H₁, C₁, τ₁⟩ := exists_baseChange_cancel_tangent B₁ B₁' t₁ T₁
    obtain ⟨H₂, C₂, τ₂⟩ := exists_baseChange_cancel_tangent B₂ B₂' t₂ T₂
    obtain ⟨Φ, Ψ, lΦ, -, oΦ, -, eΦ, -⟩ := lift_pack C₁ C₂ O₁ O₂ E₁ E₂
    obtain ⟨D', hD', hN'⟩ := differential_matrix_baseChange C₂.1 lΦ τ₁ τ₂ hD hN
    refine ⟨Φ, Ψ, n₂ * n₁, D', N.map (Om.ev y _ h), oΦ, eΦ, ?_, hD', hN', ?_⟩
    · have := un.map (Om.ev y _ h)
      simpa using this
    · show Om.ev y _ h (hU.unit : Γ(S'.X, _)) = _
      rw [IsUnit.unit_spec]
      exact RingHom.map_det _ N
  · intro Ω _ _ _ y h φ₁ φ₂ w₁ w₂ x₁ x₂ G₁ G₂ c₁' c₂' s p p' u' t₁' t₂' y₁ y₂ B₁' B₂' T₁ T₂ ys hj hLv hcu hRel L₁ L₂
    have hσ := Om.ev_spec y hV h
    obtain rfl := fac (ω.aff a) hσ e₁ y₁
    obtain rfl := fac (ω.aff a') hσ e₂ y₂
    obtain ⟨H₁, C₁, τ₁⟩ := exists_baseChange_cancel_tangent B₁ B₁' t₁ T₁
    obtain ⟨H₂, C₂, τ₂⟩ := exists_baseChange_cancel_tangent B₂ B₂' t₂ T₂
    have sv : (Om.ev y _ h).comp z = s := SpecialisationMapLemmas.eq_of_specMap_eq₃ (by
      rw [← ys, hz, ← RingHom.comp_assoc]
      exact (over_of o a (by rw [← y₁])).symm)
    subst sv
    obtain ⟨w, Gw, Cw⟩ := (ob k D _ Ω (Om.ev y _ h)).1 i' u
    have hw : S'.pt ((Om.ev y _ h).comp z) u' = S'.pt ((Om.ev y _ h).comp z) w := by
      rw [S'.pt_bc z _ u w Gw Cw, hu, ← hcu]
      simp only [Iso.refl_hom, Category.id_comp]
      rw [← Category.assoc, hσ]
    obtain ⟨θ₀, hθ₀⟩ := hLv
    obtain ⟨θw, Lw⟩ := exists_isLevelImageBy_of_iso₂ (θ := θ₀) hθ₀ ((S'.pt_iff _ u' w).1 hw)
    obtain ⟨αφ, αψ, lA, lA', -, -, eα, -⟩ := lift_pack Cw C₁ oA oA' eA eA'
    obtain ⟨βφ, -, lB, -, -, -, -, -⟩ := lift_pack Cw C₂ oB oB' eB eB'
    have FA' := FA Ω (Om.ev y _ h) w w₁ Gw H₁ αφ p p θw t₁' hj Cw C₁ lA (HeckeRelationCalculus.rel_refl p) Lw L₁
    have FB' := FB Ω (Om.ev y _ h) w w₂ Gw H₂ βφ p p' θw t₂' hj Cw C₂ lB hRel Lw L₂
    have lΦ : Hom.m (Hom.comp βφ αψ) ≫ H₂ = H₁ ≫ Hom.m (Hom.comp φB ψA) := lift_comp lA' lB
    obtain ⟨D', hD', hN'⟩ := differential_matrix_baseChange C₂.1 lΦ τ₁ τ₂ hD hN
    refine ⟨Hom.comp βφ αψ, D', N.map (Om.ev y _ h), fun x => ?_, hD', hN', ?_⟩
    · obtain ⟨c, hc⟩ := hd
      have cd : n₁ / m₁ = c := by rw [hc]; exact Nat.mul_div_cancel_left _ hm
      obtain ⟨v, hv⟩ : ∃ v : D.V, m₁ • v = δ • x := ⟨(m₁ : ℚ)⁻¹ • δ • x, by
        rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), one_smul]⟩
      have A := FA' v
      rw [one_smul, hv] at A
      have C : n₁ • v = c • δ • x := by rw [hc, mul_comm, mul_smul, hv]
      have E : n₁ • Hom.app θw _ (p.μ.η v) = c • Hom.app θw _ (p.μ.η (δ • x)) := by
        rw [← map_nsmul, ← map_nsmul, C, map_nsmul, map_nsmul]
      rw [Hom.comp_app, ← A, ← Hom.comp_app αψ, eα, Hom.app_nsmul_id, E, map_nsmul, FB' x, cd, mul_smul]
      simp only [map_nsmul]
    · show Om.ev y _ h (hU.unit : Γ(S'.X, _)) = _
      rw [IsUnit.unit_spec]
      exact RingHom.map_det _ N
end HomBaseChangeLift
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace HomBaseChangeLift
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}

theorem aff_inf (S : Sh i s₀) {U V : S.X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) : IsAffineOpen (U ⊓ V) := by
  have q : IsFiniteOverQuasiProjective S.f := by
    obtain ⟨m, M, h, j, hh, hj, hq, e⟩ := S.qp
    have := S.cl
    exact ⟨m, M, S.c ≫ h, j, inferInstance, hj, hq, by rw [Category.assoc, e]⟩
  have := (HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj q).2
  have e : terminal.from S.X = S.f ≫ terminal.from _ := terminal.hom_ext _ _
  have : IsSeparated (terminal.from S.X) := by rw [e]; infer_instance
  exact hU.inf hV
end HomBaseChangeLift
open HomBaseChangeLift in
theorem theta_local_of_heckeMapAffineIsogeny (ob : ObjectBaseChange₂) (hI : HeckeMapAffineIsogeny) : ThetaLocU := by
  intro k _ _ D i i' δ R _ _ _ s₀ S S' ω o p₁ p₂ hs hi hi' hm hm' sm sm' hK hK' hA h₁ h₂
  obtain ⟨a₁, m₁, n₁, hm₁, hn₁, hd, u₁, c₁⟩ := hI k D i i' 1 R s₀ S S' p₁ hs hi hi' hm hm' sm sm' (fun b hb => by simpa using hK hb)
    ⟨1, one_pos, by simp, fun y hy => by simpa using hy⟩ h₁
  obtain ⟨a₂, m₂, n₂, hm₂, -, -, u₂, c₂⟩ := hI k D i i' δ R s₀ S S' p₂ hs hi hi' hm hm' sm sm' hK' hA h₂
  choose θ e₁ e₂ using fun a a' => loc ob hi.2.2 o h₁.1 h₂.1 hm₁ hd u₁ u₂ c₁ c₂ a a'
    (aff_inf S' ((ω.aff a).preimage p₁) ((ω.aff a').preimage p₂))
  refine ⟨θ, fun T _ y a a' => e₁ a a' T y, n₁ / m₁ * m₂, ?_, fun Ω _ _ _ y a a' => e₂ a a' Ω y⟩
  exact Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hn₁ hd) hm₁) hm₂
end IwahoriModel.SG
end
end
