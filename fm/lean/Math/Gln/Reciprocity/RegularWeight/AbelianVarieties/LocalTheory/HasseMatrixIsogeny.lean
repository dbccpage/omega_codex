import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.HasseInvariantIsogeny
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleHasseInvariant
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HasseInvariant
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleFrames
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.IffIsoOverLocalRing
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HomomorphismBaseChange
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.RelationCalculus
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ForgetLevel
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.CountablyManyConjugates
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace HasseMatrixExistence
open _root_.MiddleDegreeVanishing.SG.FrobeniusIsogenyKernel (frob_gen frob_isog)
variable {T : Type} [CommRing T] {g : ℕ}

theorem lie_nsmul {X : AbS T g} (d : X.Lie) (n : ℕ) :
    Lie.IsDifferentialOf d d (n • Hom.id X) (n • (LinearMap.id : d.V →ₗ[T] d.V)) := by
  intro A _ _ I h a v
  rw [Hom.app_nsmul_id, ← map_nsmul, ← TensorProduct.tmul_smul]
  rfl

theorem nat_unit {ℓ m : ℕ} (hp : ℓ.Prime) (hT : (ℓ : T) = 0) (hm : ¬ ℓ ∣ m) : IsUnit (m : T) := by
  obtain ⟨a, b, h⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
  have e := congrArg (Int.cast : ℤ → T) h
  push_cast at e
  rw [hT, mul_zero, zero_add] at e
  exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact e)

theorem mat_comp {W Z : Type} [AddCommGroup W] [Module T W] [AddCommGroup Z] [Module T Z] {n : ℕ}
    (B : W →ₗ[T] Z) {w x : Fin n → W} {y : Fin n → Z} {N P : Matrix (Fin n) (Fin n) T}
    (hN : ∀ j, w j = ∑ l, N l j • x l) (hP : ∀ j, B (x j) = ∑ l, P l j • y l) :
    ∀ j, B (w j) = ∑ l, (P * N) l j • y l := fun j => by
  rw [hN, map_sum]
  simp only [map_smul, hP, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

theorem mat_col {W : Type} [AddCommGroup W] [Module T W] {n : ℕ} {y : Fin n → W} (h : LinearIndependent T y)
    {A B : Matrix (Fin n) (Fin n) T} (e : ∀ j, ∑ l, A l j • y l = ∑ l, B l j • y l) : A = B :=
  Matrix.transpose_injective (Om.mat_eq h e)

theorem det_unit {X Y : AbS T g} {e : X.Lie} {e' : Y.Lie} {b : Module.Basis (Fin g) T e.V}
    {b' : Module.Basis (Fin g) T e'.V} {N : Matrix (Fin g) (Fin g) T} {φ : Hom X Y} {ψ : Hom Y X} {m : ℕ}
    {Dφ : e.V →ₗ[T] e'.V} (hm : IsUnit (m : T)) (h : Hom.comp ψ φ = m • Hom.id X) (hD : Lie.IsDifferentialOf e e' φ Dφ)
    (hN : ∀ j, Dφ (b j) = ∑ l, N l j • b' l) : IsUnit N.det := by
  obtain ⟨Dψ, hDψ, -⟩ := lieD_holds T g g Y X e' e ψ
  have hc : Dψ ∘ₗ Dφ = m • LinearMap.id := (lieD_holds T g g X X e e (Hom.comp ψ φ)).unique
    (Om.isDifferential_comp₄ hD hDψ) (by rw [h]; exact lie_nsmul e m)
  let P : Matrix (Fin g) (Fin g) T := Matrix.of fun l j => b.repr (Dψ (b' j)) l
  have hP : ∀ j, Dψ (b' j) = ∑ l, P l j • b l := fun j => (b.sum_repr _).symm
  have hPN : P * N = (m : T) • (1 : Matrix (Fin g) (Fin g) T) := mat_col b.linearIndependent fun j => by
    rw [← mat_comp Dψ hN hP j]
    have := LinearMap.congr_fun hc (b j)
    simp only [LinearMap.comp_apply] at this
    rw [this]
    simp [Matrix.one_apply, Nat.cast_smul_eq_nsmul]
  have hd := congrArg Matrix.det hPN
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hd
  exact isUnit_of_mul_isUnit_right (hd ▸ hm.pow _)

theorem frob_nat {ℓ : ℕ} (hp : ℓ.Prime) (hT : (ℓ : T) = 0) {σ : T →+* T} {X Y X' Y' : AbS T g} {gX : X'.A ⟶ X.A}
    {gY : Y'.A ⟶ Y.A} (hB : IsBC σ Y Y' gY) {F : Hom X X'} {F₂ : Hom Y Y'} {φ : Hom X Y} {φ' : Hom X' Y'}
    (hF : IsFrob gX ℓ F) (hF₂ : IsFrob gY ℓ F₂) (hc : Hom.m φ' ≫ gY = gX ≫ Hom.m φ) :
    Hom.comp F₂ φ = Hom.comp φ' F := by
  apply Hom.ext'
  show Hom.m φ ≫ Hom.m F₂ = Hom.m F ≫ Hom.m φ'
  apply hB.pb.hom_ext
  · apply Om.hom_ext_aff
    intro W _ x
    obtain ⟨ρ, hρ⟩ : ∃ ρ : T →+* W, x ≫ X.f = spm ρ := ⟨(Spec.preimage (x ≫ X.f)).hom, (Spec.map_preimage _).symm⟩
    have hW : (ℓ : W) = 0 := by rw [← map_natCast ρ, hT, map_zero]
    let σW : W →+* W := powCharRingHom W ℓ 1 hp hW
    have hσW : ∀ y, σW y = y ^ ℓ := fun y => by simp [σW, powCharRingHom_apply]
    have e1 := Om.frob_pt hF ρ σW hσW x hρ
    have e2 := Om.frob_pt hF₂ ρ σW hσW (x ≫ Hom.m φ) (by rw [Category.assoc, Hom.over, hρ])
    calc x ≫ (Hom.m φ ≫ Hom.m F₂) ≫ gY = (x ≫ Hom.m φ) ≫ Hom.m F₂ ≫ gY := by simp only [Category.assoc]
      _ = (spm σW ≫ x) ≫ Hom.m φ := by rw [e2, Category.assoc]
      _ = (x ≫ Hom.m F ≫ gX) ≫ Hom.m φ := by rw [e1]
      _ = x ≫ (Hom.m F ≫ Hom.m φ') ≫ gY := by simp only [Category.assoc, hc]
  · simp only [Category.assoc, Hom.over]

theorem v_nat {X Y X' Y' : AbS T g} {F : Hom X X'} {F₂ : Hom Y Y'} {V : Hom X' X} {V₂ : Hom Y' Y} {φ : Hom X Y}
    {φ' : Hom X' Y'} {n : ℕ} (hFi : IsIsog F) (hV : Hom.comp V F = n • Hom.id X)
    (hV₂ : Hom.comp V₂ F₂ = n • Hom.id Y) (hn : Hom.comp F₂ φ = Hom.comp φ' F) :
    Hom.comp V₂ φ' = Hom.comp φ V := by
  have a1 : Hom.comp (Hom.comp V₂ φ') F = n • φ := by
    rw [Hom.comp_assoc, ← hn, ← Hom.comp_assoc, hV₂, Hom.nsmul_id_comp]
  have a2 : Hom.comp (Hom.comp φ V) F = n • φ := by
    rw [Hom.comp_assoc, hV, Hom.comp_nsmul_id]
  obtain ⟨χ, -, hχ⟩ := factor_holds T g g g X X' Y F (n • φ) hFi (fun A _ _ x hx => by
    rw [← a2, Hom.comp_app, hx, map_zero])
  rw [hχ _ a1, ← hχ _ a2]

theorem exists_isHasseMatrix {ℓ : ℕ} (hp : ℓ.Prime) (hT : (ℓ : T) = 0) (X : AbS T g) (e : X.Lie)
    (b : Module.Basis (Fin g) T e.V) : ∃ M, IsHasseMatrix ℓ X e b M := by
  let σ : T →+* T := powCharRingHom T ℓ 1 hp hT
  have hσ : ∀ y, σ y = y ^ ℓ := fun y => by simp [σ, powCharRingHom_apply]
  obtain ⟨X', gA, hB⟩ := bcEx_holds T T σ g X
  obtain ⟨F, V, hF, hV⟩ := frob_gen hp hT hσ hB
  obtain ⟨⟨e'⟩, -⟩ := lieEx_holds T g X'
  obtain ⟨c, hc⟩ := Om.tan_ex hB e e' b
  obtain ⟨DV, hDV, -⟩ := lieD_holds T g g X' X e' e V
  exact ⟨Matrix.of fun l j => b.repr (DV (c j)) l, σ, X', gA, F, V, e', c, DV, hσ, hB, hF, hV, hc, hDV,
    fun j => (b.sum_repr _).symm⟩

theorem hasseMatrix_det_isogeny {ℓ : ℕ} (hp : ℓ.Prime) (hT : (ℓ : T) = 0) (X Y : AbS T g) (e : X.Lie) (e' : Y.Lie)
    (b : Module.Basis (Fin g) T e.V) (b' : Module.Basis (Fin g) T e'.V) (M M' N : Matrix (Fin g) (Fin g) T)
    (φ : Hom X Y) (ψ : Hom Y X) (m : ℕ) (Dφ : e.V →ₗ[T] e'.V) (hX : IsHasseMatrix ℓ X e b M) (hY : IsHasseMatrix ℓ Y e' b' M')
    (hψ : Hom.comp ψ φ = m • Hom.id X) (hm : ¬ ℓ ∣ m) (hD : Lie.IsDifferentialOf e e' φ Dφ)
    (hN : ∀ j, Dφ (b j) = ∑ l, N l j • b' l) : M.det = N.det ^ (ℓ - 1) * M'.det := by
  obtain ⟨σ, X', gA, F, V, e₁, c, DV, hσ, hB, hF, hV, hTn, hDV, hM⟩ := hX
  obtain ⟨σ₂, Y', gY, F₂, V₂, e₂, c₂, DV₂, hσ₂, hB₂, hF₂, hV₂, hT₂, hDV₂, hM₂⟩ := hY
  obtain rfl : σ₂ = σ := RingHom.ext fun y => by rw [hσ, hσ₂]
  obtain ⟨bH, hbH⟩ := bcHom_holds T T σ₂ g g X X' gA Y Y' gY hB hB₂
  have hc := (hbH φ).1
  have hvn := v_nat (frob_isog hp hT hσ hB hF) hV hV₂ (frob_nat hp hT hB₂ hF hF₂ hc)
  obtain ⟨Dφ', hDφ', -⟩ := lieD_holds T g g X' Y' e₁ e₂ (bH φ)
  have hcomp : DV₂ ∘ₗ Dφ' = Dφ ∘ₗ DV := (lieD_holds T g g X' Y e₁ e' (Hom.comp V₂ (bH φ))).unique
    (Om.isDifferential_comp₄ hDφ' hDV₂) (by rw [hvn]; exact Om.isDifferential_comp₄ hDV hD)
  have tD : IsTangentBaseChange σ₂ e' e₂ gY (fun j => Dφ (b j)) (fun j => Dφ' (c j)) :=
    Om.tangentBaseChange_iff_forall.2 fun j => Om.tan_D hc hD hDφ' (Om.tangentBaseChange_iff_forall.1 hTn j)
  have tl := Om.tan_lin hB₂ tD hT₂ (fun j l => N l j) hN
  let Nσ : Matrix (Fin g) (Fin g) T := σ₂.mapMatrix N
  have hL := mat_comp DV₂ (N := Nσ) (w := fun j => Dφ' (c j)) tl hM₂
  have hR := mat_comp Dφ (N := M) (w := fun j => DV (c j)) hM hN
  have heq : M' * Nσ = N * M := mat_col b'.linearIndependent fun j => by
    rw [← hL j, ← hR j]; exact LinearMap.congr_fun hcomp (c j)
  have hd := congrArg Matrix.det heq
  have hσd : Nσ.det = N.det ^ ℓ := by
    simp only [Nσ]
    rw [← RingHom.map_det, hσ₂]
  rw [Matrix.det_mul, Matrix.det_mul, hσd] at hd
  obtain ⟨q, rfl⟩ : ∃ q, ℓ = q + 1 := ⟨ℓ - 1, by have := hp.pos; omega⟩
  refine (det_unit (nat_unit hp hT hm) hψ hD hN).mul_left_cancel ?_
  rw [Nat.add_sub_cancel, ← hd, pow_succ]
  ring
end HasseMatrixExistence

theorem hasse_isogeny_holds : HasseIsog := fun _ _ _ _ hp hT =>
  ⟨HasseMatrixExistence.exists_isHasseMatrix hp hT, HasseMatrixExistence.hasseMatrix_det_isogeny hp hT⟩
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField
open scoped TensorProduct
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace HasseMatrixBaseChange
open _root_.MiddleDegreeVanishing.SG.FrobeniusIsogenyKernel (frob_isog)
open HasseMatrixExistence
section bc
variable {T T₁ : Type} [CommRing T] [CommRing T₁] {g : ℕ}

theorem hasseMatrix_baseChange {p : ℕ} (hp : p.Prime) (hp1 : (p : T₁) = 0) {ψ : T →+* T₁} {X : AbS T g} {X₁ : AbS T₁ g}
    {a : X₁.A ⟶ X.A} (hb : IsBC ψ X X₁ a) {e : X.Lie} {e₁ : X₁.Lie} {b : Module.Basis (Fin g) T e.V}
    {b₁ : Module.Basis (Fin g) T₁ e₁.V} (ht : IsTangentBaseChange ψ e e₁ a b b₁) {H : Matrix (Fin g) (Fin g) T}
    {H₁ : Matrix (Fin g) (Fin g) T₁} (h : IsHasseMatrix p X e b H) (h₁ : IsHasseMatrix p X₁ e₁ b₁ H₁) : H₁ = ψ.mapMatrix H := by
  obtain ⟨σ, X', gA, F, V, e', b', Dm, hσ, hB, hF, hV, hT, hD, hH⟩ := h
  obtain ⟨σ₁, X₁', gA₁, F₁, V₁, e₁', b₁', Dm₁, hσ₁, hB₁, hF₁, hV₁, hT₁, hD₁, hH₁⟩ := h₁
  have hFi₁ : IsIsog F₁ := frob_isog hp hp1 hσ₁ hB₁ hF₁
  have hcomm : ψ.comp σ = σ₁.comp ψ := RingHom.ext fun y => by simp [hσ, hσ₁, map_pow]
  have hc₂ : IsBC (ψ.comp σ) X X₁' (gA₁ ≫ a) := hcomm ▸ AbelianSchemeRigidity.IsBC.comp' hb hB₁
  have w : (gA₁ ≫ a) ≫ X.f = (X₁'.f ≫ spm ψ) ≫ spm σ := by
    have h0 := hc₂.pb.w
    rw [Cl.specMap_comp_eq₁₃] at h0
    rw [Category.assoc X₁'.f]; exact h0
  let g' := hB.pb.lift (gA₁ ≫ a) (X₁'.f ≫ spm ψ) w
  have hg1 : g' ≫ gA = gA₁ ≫ a := hB.pb.lift_fst _ _ _
  have hg2 : g' ≫ X'.f = X₁'.f ≫ spm ψ := hB.pb.lift_snd _ _ _
  have hg : IsBC ψ X' X₁' g' := AbelianSchemeRigidity.IsBC.cancel g' hB hc₂ hg1 hg2
  have hFs : Hom.m F₁ ≫ g' = a ≫ Hom.m F := by
    apply hB.pb.hom_ext
    · rw [Category.assoc, hg1, Category.assoc]
      apply Om.hom_ext_aff
      intro W _ x
      obtain ⟨ρ, hρ⟩ : ∃ ρ : T₁ →+* W, x ≫ X₁.f = spm ρ :=
        ⟨(Spec.preimage (x ≫ X₁.f)).hom, (Spec.map_preimage _).symm⟩
      have hpW : (p : W) = 0 := by rw [← map_natCast ρ, hp1, map_zero]
      let σW : W →+* W := powCharRingHom W p 1 hp hpW
      have hσW : ∀ y, σW y = y ^ p := fun y => by simp [σW, powCharRingHom_apply]
      have e1 := Om.frob_pt hF₁ ρ σW hσW x hρ
      have e2 := Om.frob_pt hF (ρ.comp ψ) σW hσW (x ≫ a) (by
        rw [Category.assoc, hb.pb.w, ← Category.assoc, hρ, Cl.specMap_comp_eq₁₃])
      calc x ≫ Hom.m F₁ ≫ gA₁ ≫ a = (x ≫ Hom.m F₁ ≫ gA₁) ≫ a := by simp only [Category.assoc]
        _ = spm σW ≫ x ≫ a := by rw [e1, Category.assoc]
        _ = x ≫ a ≫ Hom.m F ≫ gA := by rw [← e2]; simp only [Category.assoc]
    · rw [Category.assoc, hg2, ← Category.assoc, Hom.over, Category.assoc, Hom.over]
      exact hb.pb.w.symm
  obtain ⟨bH, hbH⟩ := bcHom_holds T T₁ ψ g g X' X₁' g' X X₁ a hg hb
  have hker : ∀ (A : Type) [CommRing A] [Algebra T₁ A] (x : X₁.P A), Hom.app F₁ _ x = 0 →
      Hom.app (p • Hom.id X₁) _ x = 0 := fun A _ _ x hx => by
    rw [← hV₁, Hom.comp_app, hx, map_zero]
  obtain ⟨χ, -, hχ⟩ := factor_holds T₁ g g g X₁ X₁' X₁ F₁ (p • Hom.id X₁) hFi₁ hker
  have e3 : Hom.comp (bH V) F₁ = p • Hom.id X₁ := by
    obtain ⟨bX, hbX⟩ := bcHom_holds T T₁ ψ g g X X₁ a X X₁ a hb hb
    have u1 : Hom.m (Hom.comp (bH V) F₁) ≫ a = a ≫ Hom.m (p • Hom.id X) := by
      rw [← hV, Hom.comp_m, Hom.comp_m, Category.assoc, (hbH V).1, ← Category.assoc, hFs, Category.assoc]
    rw [(hbX _).2 _ u1, ← (hbX _).2 _ (Om.nsmul_id_comp_baseChange hb p)]
  have hVs : Hom.m V₁ ≫ a = g' ≫ Hom.m V := by
    rw [hχ V₁ hV₁, ← hχ (bH V) e3]; exact (hbH V).1
  have tt : IsTangentBaseChange ψ e' e₁' g' b' b₁' := Om.tan_cancel hB hg hT (by rw [hg1, hcomm]; exact Om.tan_comp ht hT₁)
  have tD : IsTangentBaseChange ψ e e₁ a (fun j => Dm (b' j)) (fun j => Dm₁ (b₁' j)) :=
    Om.tangentBaseChange_iff_forall.2 fun j => Om.tan_D hVs hD hD₁ (Om.tangentBaseChange_iff_forall.1 tt j)
  have := Om.tan_lin hb tD ht (fun j l => H l j) hH
  refine mat_col b₁.linearIndependent fun j => (hH₁ j).symm.trans ((this j).trans ?_)
  rfl

theorem lie_id {X : AbS T g} (d : X.Lie) : Lie.IsDifferentialOf d d (Hom.id X) (LinearMap.id : d.V →ₗ[T] d.V) := by
  have := lie_nsmul d 1
  rwa [one_smul, one_smul] at this

theorem hasseMatrix_det_change_frame {ℓ : ℕ} (hp : ℓ.Prime) (hT : (ℓ : T) = 0) (hHI : HasseIsog) {X : AbS T g} {e : X.Lie}
    {b b' : Module.Basis (Fin g) T e.V} {m : Matrix (Fin g) (Fin g) T} (hm : ∀ j, b j = ∑ l, m j l • b' l)
    {M M' : Matrix (Fin g) (Fin g) T} (h : IsHasseMatrix ℓ X e b M) (h' : IsHasseMatrix ℓ X e b' M') :
    M.det = m.det ^ (ℓ - 1) * M'.det := by
  have := (hHI T g ℓ hp hT).2 X X e e b b' M M' m.transpose (Hom.id X) (Hom.id X) 1 LinearMap.id h h'
    (by rw [one_smul]; exact Hom.ext' (Category.id_comp _)) (fun h₁ => hp.one_lt.ne' (Nat.dvd_one.1 h₁))
    (lie_id e) hm
  rwa [Matrix.det_transpose] at this
end bc
section chart
open _root_.IwahoriModel.SG.Om
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}
  {B T T₁ : Type} [CommRing B] [CommRing T] [CommRing T₁] {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} {S : Sh i s₀}
  {ω : Coc S.X} {Z : SmallScheme₄} {b : Z ⟶ S.X}

theorem baseChange_of_levelBaseChange [IsLocalRing T₁] {φ : T →+* T₁} {u : NaiveModuliObject i T} {v : NaiveModuliObject i T₁} {g : v.X.A ⟶ u.X.A}
    (h : Md.NaiveObjectBaseChange φ u v g) : u.IsNaiveObjectBaseChange φ v g :=
  ⟨h.b.bc, h.ι, (Polarisation.locIsoOnBase_iff_nonempty_iso_of_isLocalRing _ _ _).1
    ((Cl.locIso_iff _ (Cl.invertible_pullback _ u.u.pol_isInvertible) v.u.pol_isInvertible).2 h.b.li), h.b.P, h.Q⟩

def chartOfLieFrames (o : HodgeBundleLieFrames S ω) (a : ω.I) : LieFrameChart S (ω.aff a) :=
  LieFrameChart.mk (o.str a) (by
    have := S.pt_over (o.str a) (o.u a)
    rw [← o.hu a, Category.assoc] at this
    exact this) ⟨o.u a, o.d a, o.f a⟩ (o.hu a) ⟨(o.f a).linearIndependent, by rw [(o.f a).span_eq]; simp⟩

def frameBasis {V : Type} [AddCommGroup V] [Module T V] {n : ℕ} {f : Fin n → V} (h : Fr f (0 : Module.End T V) 0) :
    Module.Basis (Fin n) T V :=
  Module.Basis.mk h.1 (by rw [h.2]; simp)

theorem frameBasis_coe {V : Type} [AddCommGroup V] [Module T V] {n : ℕ} {f : Fin n → V}
    (h : Fr f (0 : Module.End T V) 0) : ⇑(frameBasis h) = f := Module.Basis.coe_mk _ _

def chartMap {a : ω.I} (hZ : IsAffineOpen (b ⁻¹ᵁ ω.U a)) : Γ(S.X, ω.U a) →+* Γ(Z, b ⁻¹ᵁ ω.U a) :=
  ev (hZ.fromSpec ≫ b) (ω.U a) (fun _ _ => (top_le_fromSpec hZ le_rfl) trivial)

theorem over_chart {a : ω.I} (hZ : IsAffineOpen (b ⁻¹ᵁ ω.U a)) (ψ : Γ(Z, b ⁻¹ᵁ ω.U a) →+* T) :
    spm (ψ.comp (chartMap hZ)) ≫ (ω.aff a).fromSpec = (spm ψ ≫ hZ.fromSpec) ≫ b := by
  rw [SpecialisationMapLemmas.specMap_comp₂₄, Category.assoc, chartMap, ev_spec _ (ω.aff a), Category.assoc]

structure HasseData (ℓ : ℕ) (o : HodgeBundleLieFrames S ω) (a : ω.I) (φ : Γ(S.X, ω.U a) →+* Γ(Z, b ⁻¹ᵁ ω.U a)) : Type 1 where
  v : NaiveModuliObject i Γ(Z, b ⁻¹ᵁ ω.U a)
  e : v.X.Lie
  g : v.X.A ⟶ (chartOfLieFrames o a).C.u.X.A
  f : Module.Basis (Fin D.g) Γ(Z, b ⁻¹ᵁ ω.U a) e.V
  H : Matrix (Fin D.g) (Fin D.g) Γ(Z, b ⁻¹ᵁ ω.U a)
  fr : IsFr (chartOfLieFrames o a).C φ v e g f
  hm : IsHasseMatrix ℓ v.X e f H

theorem hasseMatrix_eq_mapMatrix {p : ℕ} (hp : p.Prime) (hp1 : (p : T₁) = 0) {C : LieVectorFamily i B} {φ : B →+* T} {v : NaiveModuliObject i T} {e : v.X.Lie}
    {g : v.X.A ⟶ C.u.X.A} {f : Module.Basis (Fin D.g) T e.V} (h : IsFr C φ v e g f)
    {H : Matrix (Fin D.g) (Fin D.g) T} (hH : IsHasseMatrix p v.X e f H) {ψ : T →+* T₁} {v₂ : NaiveModuliObject i T₁} {e₂ : v₂.X.Lie}
    {g₂ : v₂.X.A ⟶ C.u.X.A} {f₂ : Module.Basis (Fin D.g) T₁ e₂.V} (h₂ : IsFr C (ψ.comp φ) v₂ e₂ g₂ f₂)
    {H₂ : Matrix (Fin D.g) (Fin D.g) T₁} (hH₂ : IsHasseMatrix p v₂.X e₂ f₂ H₂) : H₂ = ψ.mapMatrix H := by
  obtain ⟨G, hG, nG⟩ := baseChange_upToIso_cancel h.1 h₂.1 rfl
  exact hasseMatrix_baseChange hp hp1 nG.b.bc (tan_cancel h.1.b.bc nG.b.bc h.2 (by rw [hG]; exact h₂.2)) hH hH₂

theorem hasseMatrix_det_chart_comparison (ob : ObjectBaseChange₂) (hHI : HasseIsog) {ℓ : ℕ} (hp : ℓ.Prime) (hs : IsUnit (s₀ D.dis)) (o : HodgeBundleLieFrames S ω)
    (a a' : ω.I) {hZ : IsAffineOpen (b ⁻¹ᵁ ω.U a)} {hZ' : IsAffineOpen (b ⁻¹ᵁ ω.U a')} (d : HasseData ℓ o a (chartMap hZ))
    (d' : HasseData ℓ o a' (chartMap hZ')) [IsLocalRing T] (hT : (ℓ : T) = 0) (ψ : Γ(Z, b ⁻¹ᵁ ω.U a) →+* T)
    (ψ' : Γ(Z, b ⁻¹ᵁ ω.U a') →+* T) (hy : spm ψ ≫ hZ.fromSpec = spm ψ' ≫ hZ'.fromSpec)
    (h₀ : ⊤ ≤ (spm (ψ.comp (chartMap hZ)) ≫ (ω.aff a).fromSpec) ⁻¹ᵁ (ω.U a ⊓ ω.U a')) :
    ψ d.H.det = evalAt _ _ h₀ (ω.c a a' : Γ(S.X, ω.U a ⊓ ω.U a')) ^ (ℓ - 1) * ψ' d'.H.det := by
  have x1 := over_chart hZ ψ
  have x2 := over_chart hZ' ψ'
  rw [← hy] at x2
  have hx := x1.trans x2.symm
  obtain ⟨v₂, e₂, g₂, b₂, hI, hBC⟩ := fr_ex ob (chartOfLieFrames o a).C (ψ.comp (chartMap hZ))
  obtain ⟨g₂', b₂', hI'⟩ := two_charts ob (chartOfLieFrames o a) (chartOfLieFrames o a') hx hI
  obtain ⟨m, hm, hdet⟩ := o.chg a a' T _ _ v₂ e₂ g₂ g₂' b₂ b₂' h₀ hBC (baseChange_of_levelBaseChange hI'.1) hx hI.2 hI'.2
  have f1 := fr_of hs (chartOfLieFrames o a) hI
  have f2 := fr_of hs (chartOfLieFrames o a') hI'
  obtain ⟨H₂, hH₂⟩ := (hHI T D.g ℓ hp hT).1 v₂.X e₂ (frameBasis f1)
  obtain ⟨H₂', hH₂'⟩ := (hHI T D.g ℓ hp hT).1 v₂.X e₂ (frameBasis f2)
  have e1 := hasseMatrix_det_change_frame hp hT hHI (b := frameBasis f1) (b' := frameBasis f2) (m := m)
    (by rw [frameBasis_coe, frameBasis_coe]; exact hm) hH₂ hH₂'
  have e2 := hasseMatrix_eq_mapMatrix hp hT d.fr d.hm (f₂ := frameBasis f1) (by rw [frameBasis_coe]; exact hI) hH₂
  have e3 := hasseMatrix_eq_mapMatrix hp hT d'.fr d'.hm (f₂ := frameBasis f2) (by rw [frameBasis_coe]; exact hI') hH₂'
  rw [RingHom.map_det, RingHom.map_det, ← e2, ← e3, e1, hdet]
end chart
end HasseMatrixBaseChange
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace HasseInvariantCharts
open HasseMatrixBaseChange _root_.IwahoriModel.SG.Om
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}
  {S : Sh i s₀} {ω : Coc S.X}

theorem chart_data (ob : ObjectBaseChange₂) (hs : IsUnit (s₀ D.dis)) (o : HodgeBundleLieFrames S ω) (a : ω.I) {T : Type} [CommRing T]
    (φ : Γ(S.X, ω.U a) →+* T) : ∃ (v : NaiveModuliObject i T) (e : v.X.Lie) (g : v.X.A ⟶ (o.u a).X.A)
      (b : Module.Basis (Fin D.g) T e.V), (o.u a).IsNaiveObjectBaseChange φ v g ∧ IsTangentBaseChange φ (o.d a) e g (o.f a) b := by
  obtain ⟨v, e, g, b, hI, hBC⟩ := fr_ex ob (chartOfLieFrames o a).C φ
  have f1 := fr_of hs (chartOfLieFrames o a) hI
  exact ⟨v, e, g, frameBasis f1, hBC, by rw [frameBasis_coe]; exact hI.2⟩

theorem compat (ob : ObjectBaseChange₂) (hs : IsUnit (s₀ D.dis)) (o : HodgeBundleLieFrames S ω) {Y : SmallScheme₄} {p₁ p₂ : Y ⟶ S.X}
    {θ : ∀ a a', Γ(Y, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')ˣ} (hθ : ThetaDetU o p₁ p₂ θ) {ℓ : ℕ} {κ : Type} [Field κ]
    (hp : ℓ.Prime) (hκ : (ℓ : κ) = 0) {Z : SmallScheme₄} (h : Z ⟶ Sp κ) (b : Z ⟶ S.X) (s : ∀ a, Γ(Z, b ⁻¹ᵁ ω.U a))
    (hsv : ∀ (T : Type) [CommRing T] (z : Sp T ⟶ Z) (a : ω.I) (ha : ⊤ ≤ z ⁻¹ᵁ (b ⁻¹ᵁ ω.U a))
        (φ : Γ(S.X, ω.U a) →+* T) (v : NaiveModuliObject i T) (e : v.X.Lie) (gv : v.X.A ⟶ (o.u a).X.A)
        (bs : Module.Basis (Fin D.g) T e.V) (M : Matrix (Fin D.g) (Fin D.g) T), z ≫ b = spm φ ≫ (ω.aff a).fromSpec →
        (o.u a).IsNaiveObjectBaseChange φ v gv → IsTangentBaseChange φ (o.d a) e gv (o.f a) bs → IsHasseMatrix ℓ v.X e bs M → evalAt _ _ ha (s a) = M.det)
    (T : Type) [CommRing T] (y : Sp T ⟶ Y) (z₁ z₂ : Sp T ⟶ Z) (q₁ : z₁ ≫ b = y ≫ p₁) (q₂ : z₂ ≫ b = y ≫ p₂)
    (a a' : ω.I) (h₁ : ⊤ ≤ z₁ ⁻¹ᵁ (b ⁻¹ᵁ ω.U a)) (h₂ : ⊤ ≤ z₂ ⁻¹ᵁ (b ⁻¹ᵁ ω.U a'))
    (h₃ : ⊤ ≤ y ⁻¹ᵁ (p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')) :
    evalAt _ _ h₁ (s a) = evalAt _ _ h₃ (θ a a' : Γ(Y, _)) ^ (ℓ - 1) * evalAt _ _ h₂ (s a') := by
  have hT : (ℓ : T) = 0 := by
    obtain ⟨t, -⟩ : ∃ t : κ →+* T, z₁ ≫ h = spm t :=
      ⟨(Spec.preimage (z₁ ≫ h)).hom, (Spec.map_preimage _).symm⟩
    rw [← map_natCast t, hκ, map_zero]
  have k₁ : ⊤ ≤ (z₁ ≫ b) ⁻¹ᵁ ω.U a := h₁
  have k₂ : ⊤ ≤ (z₂ ≫ b) ⁻¹ᵁ ω.U a' := h₂
  have x₁ := ev_spec (z₁ ≫ b) (ω.aff a) k₁
  have x₂ := ev_spec (z₂ ≫ b) (ω.aff a') k₂
  obtain ⟨v₁, d₁, g₁, b₁, bc₁, tb₁⟩ := chart_data ob hs o a (ev (z₁ ≫ b) (ω.U a) k₁)
  obtain ⟨v₂, d₂, g₂, b₂, bc₂, tb₂⟩ := chart_data ob hs o a' (ev (z₂ ≫ b) (ω.U a') k₂)
  obtain ⟨φ, ψ, m, Dφ, N, -, hψ, hm, hD, hN, hθe⟩ := hθ T y a a' h₃ _ _ v₁ v₂ d₁ d₂ g₁ g₂ b₁ b₂
    (by rw [x₁, q₁]) (by rw [x₂, q₂]) bc₁ bc₂ tb₁ tb₂
  obtain ⟨M₁, hM₁⟩ := (hasse_isogeny_holds T D.g ℓ hp hT).1 v₁.X d₁ b₁
  obtain ⟨M₂, hM₂⟩ := (hasse_isogeny_holds T D.g ℓ hp hT).1 v₂.X d₂ b₂
  rw [hsv T z₁ a h₁ _ v₁ d₁ g₁ b₁ M₁ x₁.symm bc₁ tb₁ hM₁, hsv T z₂ a' h₂ _ v₂ d₂ g₂ b₂ M₂ x₂.symm bc₂ tb₂ hM₂, hθe]
  by_cases hl : ℓ ∣ m
  · obtain ⟨c, rfl⟩ := hl
    have h0 : IsUnit (0 : T) := by simpa [Nat.cast_mul, hT] using hm
    have := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 h0)
    exact Subsingleton.elim _ _
  · exact (hasse_isogeny_holds T D.g ℓ hp hT).2 v₁.X v₂.X d₁ d₂ b₁ b₂ M₁ M₂ N φ ψ m Dφ hM₁ hM₂ hψ hl hD hN
end HasseInvariantCharts
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace IwahoriModel.SG.IsogenyThroughLevelPoints
open _root_.UnitaryShimuraModels
open _root_.IwahoriModel.SG.Hf
open _root_.UnitaryShimuraModels.Hf hiding Cond Full IsLocalBaseChange Par Pn ExtraTorsionCombination Qc_tors cL cond_desc cond_of_rel eta_Qc ex_c full_of_adm full_of_sh g_nsmul nsmul_inv sec_app yv exists_sub_mem_lattice_of_nsmul_mem
open _root_.IwahoriModel.SG.Lvc
open _root_.UnitaryShimuraModels.Lvc hiding Mid kernelEq_of_admissible exists_level_of_admissible den_one eta_eq eta_tors exists_twist mem_polarisationKernel_marking_iff₂ torsion_of_mem_polarisationKernel₂ iso_iff_mid kottwitzCondition_of_iso₃ admissible_of_level mid_rel nsmul_inv rel_mid sim_one t_pos
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i j : Lev D} {Ω : Type} [Field Ω] {M : ℕ} {hM : 0 < M}

theorem cond_rel (isog : IsogOf) (fac : Factor) (rc : RelCalc) [IsAlgClosed Ω] [CharZero Ω] {s : 𝓞 k →+* Ω}
    {δ : D.G} {m c₁ c₂ : ℕ} {c : ℚ} (hm : 0 < m) (h1 : ∀ y ∈ D.Λ, m • δ⁻¹ • y ∈ D.Λ) (hc : D.Sim δ c) (hc0 : 0 < c)
    (hc₂ : 0 < c₂) (he : (c₁ : ℚ) * c = m ^ 2 * c₂) (hd : c₁ ∣ M) (P : Par (i.full M hM) j)
    (e1 : P.q = Fin.natAdd i.r) (e2 : ∀ c, P.Y c = m • δ⁻¹ • yv D M c) (e3 : P.M = M) (e4 : P.n₁ = c₁ * j.t)
    (e5 : P.n₂ = c₂ * i.t) {p p' : InfiniteLevelPoint D s} {u : NaiveModuliObject (i.full M hM) Ω} {v : NaiveModuliObject j Ω} {θ : Hom p.X u.X}
    {θ' : Hom p'.X v.X} (hr : Rel δ p p') (hu : IsLevelImageBy _ p u θ) (hv : IsLevelImageBy j p' v θ') :
    ∃ Φ, Cond P u v Φ ∧ ∀ y, Hom.app Φ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app θ' _ (p'.μ.η (m • y)) := by
  obtain ⟨φ, f1, ⟨ψ, n, hn, f2⟩, f3, f4⟩ := (rc k D Ω s).2.2.2.2.1 δ p p' m hr hm h1
  have f5 := f4 c c₁ c₂ hc hc0 hc₂ he
  obtain ⟨_, a1, a2, -, a4⟩ := hu
  obtain ⟨_, b1, b2, b3, b4⟩ := hv
  obtain ⟨χ, hχ⟩ := ex_inv fac θ
  obtain ⟨χ', hχ'⟩ := ex_inv fac θ'
  have k1 : ∀ {Z : SmallScheme₄} (t : Z ⟶ Sp Ω) x, Hom.app θ t (Hom.app χ t x) = x := fun t x => Subtype.ext (by simp [hχ])
  have k1' : ∀ {Z : SmallScheme₄} (t : Z ⟶ Sp Ω) x, Hom.app χ t (Hom.app θ t x) = x := fun t x => Subtype.ext (by simp [hχ])
  have k2 : ∀ {Z : SmallScheme₄} (t : Z ⟶ Sp Ω) x, Hom.app χ' t (Hom.app θ' t x) = x := fun t x => Subtype.ext (by simp [hχ'])
  have key : ∀ c, (Hom.app (Hom.comp θ' (Hom.comp φ χ)) _ (TorsionPointCombination P.q u c)).1 = (p'.μ.η (P.Y c)).1 ≫ Hom.m θ' := by
    intro c
    have := eta_Qc u ((Hom.app θ _).comp p.μ.η) a4 c
    rw [e2, ← f3, smul_inv_smul, Hom.app_val, e1, ← this]
    simp [hχ]
  have eq : ∀ {y z}, y - z ∈ D.Λ → p'.μ.η y = p'.μ.η z := fun h => by rwa [← sub_eq_zero, ← map_sub, p'.μ.ker]
  have z0 : (0 : p'.X.P Ω).1 ≫ Hom.m θ' = (0 : v.X.Pt (𝟙 _)).1 := by
    rw [← Hom.app_val, map_zero, zero_val, zero_val, specMap_algebraMap_eq_id]
  refine ⟨Hom.comp θ' (Hom.comp φ χ), ⟨HeckeRelationCalculus.oLinear_comp (HeckeRelationCalculus.oLinear_comp (fun b => Hom.ext' ?_) f1) b1,
    fun Z t x y => ?_, fun c l h => Subtype.ext ?_, fun c l h => Subtype.ext ?_, fun c h => Subtype.ext ?_,
    fun c h Z w hw => ⟨fun z => h ?_⟩, ?_⟩, fun y => ?_⟩
  · have := congrArg Hom.m (a1 b)
    simp only [Hom.comp_m, hχ] at this ⊢
    rw [IsIso.comp_inv_eq, Category.assoc, this, IsIso.inv_hom_id_assoc]
  · have := (HeckeRelationCalculus.sameCl_tensorPower_pullback_iff φ p'.inv p.inv _ _).1 f5 Z t (Hom.app χ t x) (Hom.app χ t y)
    have h2 := bilinear_app_of_locallyIso θ p.inv u.u.pol_isInvertible a2 t (Hom.app χ t x) (Hom.app χ t y)
    rw [k1, k1] at h2
    rw [Hom.comp_app, Hom.comp_app, Hom.comp_app, Hom.comp_app, bilinear_app_of_locallyIso θ' p'.inv _ b2, h2, e4, e5, smul_smul,
      mul_assoc, mul_comm, mul_smul, this, smul_smul, smul_smul]
    congr 1
    change i.t * j.t * c₁ = c₁ * j.t * i.t
    ring
  · rw [key, eq h, b3, specMap_algebraMap_eq_id]; exact Category.id_comp _
  · rw [key, eq h, b4, specMap_algebraMap_eq_id, Category.id_comp]
  · rw [key, (p'.μ.ker _).2 h, z0]
  · obtain ⟨O, hO⟩ := tors_open v.X _ (i.full M hM).hm (Nat.cast_ne_zero.2 (i.full M hM).hm.ne').isUnit
      (Hom.app (Hom.comp θ' (Hom.comp φ χ)) _ (TorsionPointCombination P.q u c)) (by rw [← map_nsmul, Qc_tors, map_zero])
    have := (hO _ (𝟙 _)).2 fun r _ => by rw [Subsingleton.elim r (w z)]; exact (hO Z w).1 hw ⟨z, rfl⟩
    rw [Category.id_comp, Category.id_comp, key, ← z0, cancel_mono] at this
    exact (p'.μ.ker _).1 (Subtype.ext this)
  · obtain ⟨ρ, hρ, -⟩ := fac Ω _ _ _ _ _ _ φ (M • Hom.id p.X) (isog Ω _ _ _ φ ψ n hn f2).1 fun T _ _ x hx => by
      obtain ⟨r, rfl⟩ := hd
      have := HeckeRelationCalculus.ker_of_sameCl φ p.inv p'.inv 1 c₁ c₂ p.ker f5 T x hx
      rw [one_mul] at this
      rw [app_nsmul_id, mul_comm, mul_smul, this, smul_zero]
    refine ⟨Hom.comp θ (Hom.comp ρ χ'), fun Z t x => ?_⟩
    simp only [Hom.comp_app]
    rw [k2, isQuasiInverse_iff.2 hρ, map_nsmul, k1, e3]
  · simp only [Hom.comp_app]
    rw [k1', f3]

theorem exists_level_rel_and_app_eq {s : 𝓞 k →+* Ω} [IsAlgClosed Ω] [CharZero Ω] {p p' : InfiniteLevelPoint D s} {α : Hom p.X p'.X} (h : Mid i p p' α) :
    ∃ a ∈ i.K, Rel a p p' ∧ ∀ y, Hom.app α _ (p.μ.η (a • y)) = p'.μ.η y := by
  obtain ⟨hα, l, q, a1, a2⟩ := h
  have q' : cl _ (invertible_tensorPower p.inv i.t) = cl _ (invertible_tensorPower (invertible_pullback (Hom.m α) p'.inv) i.t) := by
    rw [cl_tensorPower p.inv, cl_tensorPower (invertible_pullback _ p'.inv), cl_pullback₂ _ p'.inv, ← map_nsmul, q]
  obtain ⟨ε⟩ := cl_eq.1 q'
  obtain ⟨A, hA⟩ := exists_A D.Λ ((Hom.app α _).comp p.μ.η) p'.μ.η (fun b x => orderActionOnPoints p'.i b x)
    (fun y => (map_eq_zero_iff _ (app_inj α _)).trans (p.μ.ker y)) p'.μ.ker
    (fun b y => (congrArg (Hom.app α _) (p.μ.lin b y)).trans (app_orderActionOnPoints l b _)) p'.μ.lin
    (fun y => by
      obtain ⟨m, hm, hy⟩ := D.tors y
      obtain ⟨x, hx⟩ := app_surj α _ (p'.μ.η y)
      obtain ⟨z, rfl⟩ := p.μ.surj x m hm (app_inj α _ (by rw [map_nsmul, hx, eta_tors _ hy, map_zero]))
      exact ⟨z, hx⟩)
    (fun z => by
      obtain ⟨m, hm, hz⟩ := D.tors z
      exact p'.μ.surj _ m hm (by rw [← map_nsmul, AddMonoidHom.comp_apply, (p.μ.ker _).2 hz, map_zero]))
  simp only [AddMonoidHom.comp_apply] at hA
  obtain ⟨ζ, hζ, hw⟩ := p.μ.weil
  obtain ⟨ζ', hζ', hw'⟩ := p'.μ.weil
  obtain ⟨v, hv⟩ := exists_u ζ ζ' hζ hζ'
  obtain ⟨δ, d1, d2⟩ := D.G_full A v fun m y y' z z' hm hy hy' e e' => by
    rw [hA] at e e'
    have t1 : ∀ {y z}, m • y ∈ D.Λ → Hom.app α _ (p.μ.η z) = p'.μ.η y → m • p.μ.η z = 0 := fun hy e =>
      app_inj α _ (by rw [map_nsmul, e, eta_tors _ hy, map_zero])
    have t2 : ∀ {z}, m • p.μ.η z = 0 → m • z ∈ D.Λ := fun hz => by rwa [← map_nsmul, p.μ.ker] at hz
    have w := hw' m y y' hm hy hy'
    rw [← e, ← e', ← hv] at w
    have := (W.existsUnique_weilPairing_value p.inv hm (t1 hy e) (t1 hy' e')).unique (hw m z z' hm (t2 (t1 hy e)) (t2 (t1 hy' e')))
      (W.weilPairing_of_tensorPower_iso (invertible_pullback _ p'.inv) p.inv hm (t_pos i) ε (t1 hy e) (t1 hy' e') (W.pb α (t1 hy e) w))
    have := hζ (Units.ext this)
    rw [one_mul] at this
    exact this
  have fix : ∀ y, Hom.app α _ (p.μ.η y) = p'.μ.η y → δ • y - y ∈ D.Λ := fun y e =>
    (Submodule.Quotient.eq _).1 ((d2 y).trans ((hA y y).2 e))
  refine ⟨δ, ⟨d1, fun j => fix _ (a1 j), fun j => fix _ (a2 j)⟩, ⟨1, i.t, i.t, α, one_pos, t_pos i, t_pos i, l, ?_,
    fun y => ?_⟩, fun y => (hA _ _).1 (d2 y).symm⟩
  · rw [sameCl_iff_mum_cl_eq (invertible_tensorPower (invertible_pullback _ p'.inv) _) (invertible_tensorPower p.inv _), q']
  · rw [one_smul]; exact (hA _ _).1 (d2 y).symm

theorem infiniteLevelPoint_differ_by_level (fac : Factor) {s : 𝓞 k →+* Ω} [IsAlgClosed Ω] [CharZero Ω] {p p' : InfiniteLevelPoint D s} {u : NaiveModuliObject i Ω}
    {θ : Hom p.X u.X} {θ' : Hom p'.X u.X} (h : IsLevelImageBy i p u θ) (h' : IsLevelImageBy i p' u θ') :
    ∃ a ∈ i.K, Rel a p p' ∧ ∀ y, Hom.app θ _ (p.μ.η (a • y)) = Hom.app θ' _ (p'.μ.η y) := by
  obtain ⟨hθ, hl, hp, h1, h2⟩ := h
  obtain ⟨hθ', hl', hp', h1', h2'⟩ := h'
  obtain ⟨ψ, hψ⟩ := ex_inv fac θ'
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  replace hp := ((lIso_pb_iff_pbc_cl_eq hL (invertible_tensorPower p.inv _)).1 hp).trans (cl_tensorPower p.inv _ _)
  replace hp' := ((lIso_pb_iff_pbc_cl_eq hL (invertible_tensorPower p'.inv _)).1 hp').trans (cl_tensorPower p'.inv _ _)
  rw [isOrderLinearHom_iff] at hl hl'
  simp only [RosatiCalculusLemmas.specMap_algebraMap_eq_id₂, Category.id_comp] at h1 h2 h1' h2'
  have e : Hom.m (Hom.comp ψ θ) ≫ Hom.m θ' = Hom.m θ := by simp [hψ]
  have hm : Mid i p p' (Hom.comp ψ θ) := by
    refine ⟨by simp only [Hom.comp_m, hψ]; infer_instance, isOrderLinearHom_iff.2 fun b => ?_, ?_,
      fun j => Subtype.ext ?_, fun j => Subtype.ext ?_⟩
    · rw [← cancel_mono (Hom.m θ'), Category.assoc, Category.assoc, hl', e, reassoc_of% e, hl]
    · rw [← hp', picPullback_comp, e, hp]
    · rw [← cancel_mono (Hom.m θ'), Hom.app_val, Category.assoc, e, h1, h1']
    · rw [← cancel_mono (Hom.m θ'), Hom.app_val, Category.assoc, e, h2, h2']
  obtain ⟨a, ha, hr, hf⟩ := exists_level_rel_and_app_eq hm
  refine ⟨a, ha, hr, fun y => ?_⟩
  rw [← hf y, Hom.comp_app]
  exact Subtype.ext (by
    rw [Hom.app_val, Hom.app_val, Hom.app_val, Category.assoc, hψ, IsIso.inv_hom_id, Category.comp_id, Hom.app_val])

theorem indep (fac : Factor) (rc : RelCalc) {s : 𝓞 k →+* Ω} [IsAlgClosed Ω] [CharZero Ω] {δ : D.G}
    (hK : ∀ a ∈ j.K, δ⁻¹ * a * δ ∈ i.K) {p₀ p q₀ q : InfiniteLevelPoint D s} {u : NaiveModuliObject j Ω} {v : NaiveModuliObject i Ω} {θ₀ : Hom p₀.X u.X}
    {θ : Hom p.X u.X} {κ₀ : Hom q₀.X v.X} {κ : Hom q.X v.X} (h₁ : IsLevelImageBy j p₀ u θ₀) (h₂ : IsLevelImageBy j p u θ)
    (h₃ : IsLevelImageBy i q₀ v κ₀) (h₄ : IsLevelImageBy i q v κ) (r₀ : Rel δ p₀ q₀) (r : Rel δ p q) {m : ℕ} (φ : Hom u.X v.X)
    (H : ∀ y, Hom.app φ _ (Hom.app θ₀ _ (p₀.μ.η (δ • y))) = Hom.app κ₀ _ (q₀.μ.η (m • y))) (y : D.V) :
    Hom.app φ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app κ _ (q.μ.η (m • y)) := by
  obtain ⟨b, hb, rb, fb⟩ := infiniteLevelPoint_differ_by_level fac h₁ h₂
  obtain ⟨e, he, re, fe⟩ := infiniteLevelPoint_differ_by_level fac h₃ h₄
  have R := rc k D Ω s
  have r1 : Rel (δ⁻¹ * b * δ) q₀ q := R.2.1 _ _ _ _ _ (R.2.1 _ _ _ _ _ (R.2.2.1 _ _ _ r₀) rb) r
  have r2 := R.2.1 _ _ _ _ _ r1 (R.2.2.1 _ _ _ re)
  have e1 : δ⁻¹ * b * δ = e := by
    have := R.2.2.2.2.2 i _ q₀ (i.K.mul_mem (hK b hb) (i.K.inv_mem he)) r2
    exact mul_inv_eq_one.1 this
  rw [← fb, ← fe]
  have : b • δ • y = δ • e • y := by
    rw [← e1, smul_smul, smul_smul]; congr 1; group
  rw [this, H, g_nsmul]
end IwahoriModel.SG.IsogenyThroughLevelPoints
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace IwahoriModel.SG.IsogenyThroughLevelPoints
open _root_.UnitaryShimuraModels
open _root_.IwahoriModel.SG.Hf
open _root_.UnitaryShimuraModels.Hf hiding Cond Full IsLocalBaseChange Par Pn ExtraTorsionCombination Qc_tors cL cond_desc cond_of_rel eta_Qc ex_c full_of_adm full_of_sh g_nsmul nsmul_inv sec_app yv exists_sub_mem_lattice_of_nsmul_mem
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : _root_.IwahoriModel.SG.Dat k} {i j : _root_.IwahoriModel.SG.Lev D} {M : ℕ} {K : Type} [Field K] [CharZero K]
  {s₀ : 𝓞 k →+* K}

theorem gen_fam (A : Type) [CommRing A] [IsNoetherianRing A] [IsReduced A] :
    ∃ (ι : Type) (_ : Finite ι) (Ω : ι → Type) (_ : ∀ c, Field (Ω c)) (_ : ∀ c, IsAlgClosed (Ω c))
      (φ : ∀ c, A →+* Ω c), ∀ t, (∀ c, φ c t = 0) → t = 0 := by
  let ι := {p : PrimeSpectrum A // p.asIdeal ∈ minimalPrimes A}
  have fin : Finite ι := by
    have := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
    exact Finite.of_injective (fun c : ι => (⟨c.1.asIdeal, c.2⟩ : minimalPrimes A)) fun a b h =>
      Subtype.ext (PrimeSpectrum.ext (congrArg (fun x : minimalPrimes A => x.1) h))
  refine ⟨ι, fin, fun c => AlgebraicClosure c.1.asIdeal.ResidueField, fun _ => inferInstance, fun _ => inferInstance,
    fun c => (algebraMap _ _).comp (algebraMap A c.1.asIdeal.ResidueField), fun t ht => ?_⟩
  have h1 : t ∈ sInf (minimalPrimes A) := by
    refine Ideal.mem_sInf.2 fun {I} hI => ?_
    have : I.IsPrime := hI.1.1
    have h0 := ht ⟨⟨I, hI.1.1⟩, hI⟩
    have : algebraMap A I.ResidueField t = 0 :=
      (algebraMap _ (AlgebraicClosure I.ResidueField)).injective (by simpa using h0)
    have h2 : t ∈ _root_.RingHom.ker (algebraMap A I.ResidueField) := this
    rwa [Ideal.ker_algebraMap_residueField] at h2
  rw [minimalPrimes, Ideal.sInf_minimalPrimes] at h1
  obtain ⟨n, hn⟩ := h1
  exact _root_.IsReduced.eq_zero t ⟨n, by simpa using hn⟩

theorem lift_pt {X X' : SmallScheme₄} (π : X' ⟶ X) [IsFinite π] [Surjective π] {F : Type} [Field F] [IsAlgClosed F]
    (x : Sp F ⟶ X) : ∃ x' : Sp F ⟶ X', x' ≫ π = x := by
  let P := pullback x π
  have : IsFinite (pullback.fst x π) := MorphismProperty.pullback_fst _ _ inferInstance
  have : Surjective (pullback.fst x π) := MorphismProperty.pullback_fst _ _ inferInstance
  have : IsAffine P := isAffine_of_isAffineHom (pullback.fst x π)
  let B := Γ(P, ⊤)
  let e : Sp B ≅ P := P.isoSpec.symm
  obtain ⟨ρ, hρ⟩ := exists_ringHom_spm_eq (e.hom ≫ pullback.fst x π)
  have hf : ρ.Finite := by
    have : IsFinite (spm ρ) := by rw [hρ]; infer_instance
    exact (IsFinite.SpecMap_iff _).1 this
  have : Surjective (spm ρ) := by rw [hρ]; infer_instance
  have : Nontrivial B := by
    obtain ⟨q, -⟩ := (spm ρ).surjective (IsLocalRing.closedPoint F)
    exact ⟨0, 1, fun h => q.2.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ Ideal.zero_mem _))⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let _ : Field (B ⧸ m) := Ideal.Quotient.field m
  let _ : Algebra F (B ⧸ m) := ((Ideal.Quotient.mk m).comp ρ).toAlgebra
  have hint : Algebra.IsIntegral F (B ⧸ m) := by
    have : ((Ideal.Quotient.mk m).comp ρ).Finite :=
      _root_.RingHom.Finite.comp (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective) hf
    exact ⟨this.to_isIntegral⟩
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := F) (K := B ⧸ m)
  let f := RingEquiv.ofBijective (algebraMap F (B ⧸ m)) hb
  let r : B →+* F := f.symm.toRingHom.comp (Ideal.Quotient.mk m)
  have hr : r.comp ρ = _root_.RingHom.id F := by
    ext t
    exact f.symm_apply_apply t
  have h1 : spm r ≫ spm ρ = 𝟙 _ := by rw [← _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, hr, specMap_ringHom_id₅]
  have h2 : e.hom ≫ pullback.snd x π ≫ π = spm ρ ≫ x := by rw [hρ, Category.assoc, pullback.condition]
  refine ⟨spm r ≫ e.hom ≫ pullback.snd x π, ?_⟩
  simp only [Category.assoc]
  rw [h2, reassoc_of% h1]

structure HeckeInputs : Prop where
  bcE : AbelianSchemeBaseChangeExists
  bcH : HomBaseChange
  isog : IsogOf
  fac : Factor
  ob : _root_.IwahoriModel.SG.ObjectBaseChange₂
  rc : _root_.IwahoriModel.SG.RelCalc
  ac : _root_.IwahoriModel.SG.Act
  en : _root_.IwahoriModel.SG.Entry
  lc : _root_.IwahoriModel.SG.LevelStructureCalculus
  ds : _root_.UnitaryShimuraModels.HeckeMaps.Desc
  rg : Rigid

structure Cst (δ : D.G) (j : _root_.IwahoriModel.SG.Lev D) (M : ℕ) where
  m : ℕ
  n₀ : ℕ
  c₁ : ℕ
  c₂ : ℕ
  c : ℚ
  hm : 0 < m
  h1 : ∀ y ∈ D.Λ, m • δ⁻¹ • y ∈ D.Λ
  h2 : ∀ y ∈ D.Λ, n₀ • δ • y ∈ D.Λ
  hc : D.Sim δ c
  hc0 : 0 < c
  hc₂ : 0 < c₂
  he : (c₁ : ℚ) * c = m ^ 2 * c₂
  hd₁ : c₁ ∣ M
  hd₂ : n₀ * (j.n * j.m * m) ∣ M

variable {δ : D.G}
def Cst.par (d : Cst δ j M) (hM : 0 < M) (i : _root_.IwahoriModel.SG.Lev D) : Par (i.full M hM) j where
  q := Fin.natAdd i.r
  Y := fun c => d.m • δ⁻¹ • yv D M c
  M := M
  n₁ := d.c₁ * j.t
  n₂ := d.c₂ * i.t
  hM := hM
  h₂ := Nat.mul_pos d.hc₂ (by have := i.ht; omega)
  hP := fun l => ex_c d.hm hM d.h1 d.h2 d.hd₂ (by
    rw [mul_comm, mul_smul, _root_.IwahoriModel.SG.Hf.nsmul_inv _ (by have := j.hn; omega)]; exact nsmul_mem (D.e_mem l) _)
  hQ := fun s => ex_c d.hm hM d.h1 d.h2 d.hd₂ (by rw [mul_smul]; exact nsmul_mem (j.hx s) _)

theorem cst_ex (δ : D.G) (j : _root_.IwahoriModel.SG.Lev D) : ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M, M₀ ∣ M → Nonempty (Cst δ j M) := by
  obtain ⟨m, hm, h1⟩ := D.G_commensurable δ⁻¹
  obtain ⟨n₀, hn₀, h2⟩ := D.G_commensurable δ
  obtain ⟨c, uc, hc0, hc⟩ := D.G_sim δ
  have hc₂ : 0 < c.num.natAbs := Int.natAbs_pos.2 (Rat.num_ne_zero.2 hc0.ne')
  have he : ((m ^ 2 * c.den : ℕ) : ℚ) * c = m ^ 2 * (c.num.natAbs : ℕ) := by
    rw [Nat.cast_natAbs, abs_of_pos (Rat.num_pos.2 hc0), ← Rat.mul_den_eq_num]; push_cast; ring
  refine ⟨m ^ 2 * c.den * (n₀ * (j.n * j.m * m)), by have := c.den_pos; have := j.hm; have := j.hn; positivity,
    fun M hd => ⟨⟨m, n₀, m ^ 2 * c.den, c.num.natAbs, c, hm, h1, h2, ⟨uc, hc⟩, hc0, hc₂, he,
      (Dvd.intro _ rfl).trans hd, (Dvd.intro_left _ rfl).trans hd⟩⟩⟩

theorem cst_one (j : _root_.IwahoriModel.SG.Lev D) (hd : j.n * j.m ∣ M) : ∃ d : Cst (1 : D.G) j M, d.m = 1 :=
  ⟨⟨1, 1, 1, 1, 1, one_pos, fun y hy => by simpa using hy, fun y hy => by simpa using hy,
    ⟨_root_.AddEquiv.refl _, fun y y' => by simp⟩, one_pos, one_pos, by simp, one_dvd _, by simpa using hd⟩, rfl⟩

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {hM : 0 < M}
theorem Cst.cond (tl : HeckeInputs) (d : Cst δ j M) {s : 𝓞 k →+* Ω} {p p' : _root_.IwahoriModel.SG.InfiniteLevelPoint D s} {u : _root_.IwahoriModel.SG.NaiveModuliObject (i.full M hM) Ω} {v : _root_.IwahoriModel.SG.NaiveModuliObject j Ω}
    {θ : Hom p.X u.X} {θ' : Hom p'.X v.X} (hr : _root_.IwahoriModel.SG.Rel δ p p') (hu : _root_.IwahoriModel.SG.IsLevelImageBy _ p u θ) (hv : _root_.IwahoriModel.SG.IsLevelImageBy j p' v θ') :
    ∃ Φ, Cond (d.par hM i) u v Φ ∧
      ∀ y, _root_.UnitaryShimuraModels.AbS.Hom.app Φ _ (_root_.UnitaryShimuraModels.AbS.Hom.app θ _ (p.μ.η (δ • y))) = _root_.UnitaryShimuraModels.AbS.Hom.app θ' _ (p'.μ.η (d.m • y)) :=
  cond_rel tl.isog tl.fac tl.rc d.hm d.h1 d.hc d.hc0 d.hc₂ d.he d.hd₁ _ rfl (fun _ => rfl) rfl rfl rfl hr hu hv

theorem isUnit_natCast_of_pos₂ {T : Type} [CommRing T] (s : K →+* T) (n : ℕ) (hn : 0 < n) : IsUnit (n : T) := by
  simpa using ((Nat.cast_ne_zero (R := K)).2 hn.ne').isUnit.map s

theorem spread (tl : HeckeInputs) (hs₀ : Function.Injective s₀) {S₁ : _root_.IwahoriModel.SG.Sh (i.full M hM) s₀} {S₂ : _root_.IwahoriModel.SG.Sh j s₀} {b : S₁.X ⟶ S₂.X}
    (hb : _root_.IwahoriModel.SG.IsHeckeMap S₁ S₂ δ b) (d : Cst δ j M) {A : Type} [CommRing A] [IsNoetherianRing A] [IsReduced A]
    (z : Sp A ⟶ S₁.X) (s : K →+* A) (w : _root_.IwahoriModel.SG.NaiveModuliObject (i.full M hM) A) (v : _root_.IwahoriModel.SG.NaiveModuliObject j A) (hw : z ≫ S₁.c = S₁.pt s w)
    (hv : z ≫ b ≫ S₂.c = S₂.pt s v) : ∃ Φ, Cond (d.par hM i) w v Φ := by
  obtain ⟨ι, _, Ω, _, _, φ, hφ⟩ := gen_fam A
  refine cond_desc tl.bcE tl.bcH tl.isog tl.fac tl.ob _ (isUnit_natCast_of_pos₂ s) w v (full_of_sh tl.ob S₁ s w z hw) ι Ω φ hφ
    fun c => ?_
  haveI := cz ((φ c).comp s)
  have hz : z ≫ S₁.f = spm s := by rw [← Category.assoc, hw, S₁.pt_over]
  have hx : (spm (φ c) ≫ z) ≫ S₁.f = spm ((φ c).comp s) := by rw [Category.assoc, hz, _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃]
  obtain ⟨w', p, hw', hp⟩ := _root_.IwahoriModel.SG.HeckeLevelMaps.pts S₁ hs₀ tl.lc _ _ hx
  obtain ⟨q, hr⟩ := tl.ac k D _ _ p δ (_root_.IwahoriModel.SG.HeckeLevelMaps.isUnit_map_discriminant hs₀ _)
  obtain ⟨v', hv'⟩ := tl.en k D _ _ j q
  have e := hb.2 _ _ p q w' v' _ hr hp hv' hw'.symm
  obtain ⟨a, ha⟩ := LevelBaseChange.of_pt tl.ob S₁.toMod s w w' (σ := φ c) (by rw [hw', ← hw, Category.assoc])
  obtain ⟨a', ha'⟩ := LevelBaseChange.of_pt tl.ob S₂.toMod s v v' (σ := φ c) (by
    rw [← e, ← hv]; simp only [Category.assoc])
  obtain ⟨θ, hθ⟩ := hp
  obtain ⟨θ', hθ'⟩ := hv'
  obtain ⟨Φ', C, -⟩ := d.cond tl (u := w') (θ := θ) (θ' := θ') hr hθ hθ'
  exact ⟨w', v', a, a', Φ', ha, ha', C⟩

theorem geo (tl : HeckeInputs) (d : Cst δ j M) {S₁ : _root_.IwahoriModel.SG.Sh (i.full M hM) s₀} (x : Sp Ω ⟶ S₁.X) (s : K →+* Ω)
    {w : _root_.IwahoriModel.SG.NaiveModuliObject (i.full M hM) Ω} {v : _root_.IwahoriModel.SG.NaiveModuliObject j Ω} (hw : x ≫ S₁.c = S₁.pt s w) {Φ : Hom w.X v.X}
    (C : Cond (d.par hM i) w v Φ) {p q : _root_.IwahoriModel.SG.InfiniteLevelPoint D (s.comp s₀)} {θ : Hom p.X w.X} {θ' : Hom q.X v.X} (hr : _root_.IwahoriModel.SG.Rel δ p q)
    (hu : _root_.IwahoriModel.SG.IsLevelImageBy _ p w θ) (hv : _root_.IwahoriModel.SG.IsLevelImageBy j q v θ') (y : D.V) :
    _root_.UnitaryShimuraModels.AbS.Hom.app Φ _ (_root_.UnitaryShimuraModels.AbS.Hom.app θ _ (p.μ.η (δ • y))) = _root_.UnitaryShimuraModels.AbS.Hom.app θ' _ (q.μ.η (d.m • y)) := by
  obtain ⟨Φ₀, C₀, f⟩ := d.cond tl hr hu hv
  rw [C.uniq tl.bcE tl.isog tl.fac (isUnit_natCast_of_pos₂ s _ hM) (isUnit_natCast_of_pos₂ s _ (by have := j.hn; omega))
    (full_of_sh tl.ob S₁ s w x hw) C₀]
  exact f y
end IwahoriModel.SG.IsogenyThroughLevelPoints
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace IwahoriModel.SG.IsogenyThroughLevelPoints
open _root_.UnitaryShimuraModels
open _root_.IwahoriModel.SG.Hf
open _root_.UnitaryShimuraModels.Hf hiding Cond Full IsLocalBaseChange Par Pn ExtraTorsionCombination Qc_tors cL cond_desc cond_of_rel eta_Qc ex_c full_of_adm full_of_sh g_nsmul nsmul_inv sec_app yv exists_sub_mem_lattice_of_nsmul_mem
open _root_.IwahoriModel.SG.Lvc
open _root_.UnitaryShimuraModels.Lvc hiding Mid kernelEq_of_admissible exists_level_of_admissible den_one eta_eq eta_tors exists_twist mem_polarisationKernel_marking_iff₂ torsion_of_mem_polarisationKernel₂ iso_iff_mid kottwitzCondition_of_iso₃ admissible_of_level mid_rel nsmul_inv rel_mid sim_one t_pos
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} {M : ℕ} {hM : 0 < M} {K : Type} [Field K]
  [CharZero K] {s₀ : 𝓞 k →+* K} {δ : D.G}

def IsScaledRelativeIsogeny (S : Sh i s₀) (S' : Sh i' s₀) (δ : D.G) (m : ℕ) {T : Type} [CommRing T] (s : K →+* T) (u : NaiveModuliObject i' T)
    (v : NaiveModuliObject i T) (φ : Hom u.X v.X) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (σ : T →+* Ω) (s₁ : K →+* Ω), s₁ = σ.comp s →
    ∀ (uΩ : NaiveModuliObject i' Ω) (vΩ : NaiveModuliObject i Ω) (g : uΩ.X.A ⟶ u.X.A)
    (g' : vΩ.X.A ⟶ v.X.A) (φΩ : Hom uΩ.X vΩ.X) (p q : InfiniteLevelPoint D (s₁.comp s₀)) (θ : Hom p.X uΩ.X) (θ' : Hom q.X vΩ.X),
    S'.pt s₁ uΩ = spm σ ≫ S'.pt s u → S.pt s₁ vΩ = spm σ ≫ S.pt s v → LevelBaseChange σ u uΩ g → LevelBaseChange σ v vΩ g' →
    Hom.m φΩ ≫ g' = g ≫ Hom.m φ → Rel δ p q → IsLevelImageBy i' p uΩ θ → IsLevelImageBy i q vΩ θ' →
    ∀ y, Hom.app φΩ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app θ' _ (q.μ.η (m • y))

structure FiniteEtaleCoverData (S : Sh i s₀) (S' : Sh i' s₀) (δ : D.G) (a : S'.X ⟶ S.X) (M : ℕ) (hM : 0 < M) : Type 1 where
  tl : HeckeInputs
  hs₀ : Function.Injective s₀
  hK : ∀ b ∈ i'.K, δ⁻¹ * b * δ ∈ i.K
  ha : IsHeckeMap S' S δ a
  S₁ : Sh (i'.full M hM) s₀
  π : S₁.X ⟶ S'.X
  hπ : IsHeckeMap S₁ S' 1 π
  fin : IsFinite π
  et : Etale π
  sur : Surjective π
  d₁ : Cst (1 : D.G) i' M
  d₁m : d₁.m = 1
  d₂ : Cst δ i M

variable {S : Sh i s₀} {S' : Sh i' s₀} {a : S'.X ⟶ S.X}
theorem FiniteEtaleCoverData.hb (X : FiniteEtaleCoverData S S' δ a M hM) : IsHeckeMap X.S₁ S δ (X.π ≫ a) := by
  have := HeckeLevelMaps.comp X.hs₀ X.tl.en X.tl.ac X.tl.rc X.hπ X.ha
  rwa [one_mul] at this

variable {Ω : Type} [Field Ω]
theorem isLevelImageBy_of_iso {s : 𝓞 k →+* Ω} {p : InfiniteLevelPoint D s} {u u' : NaiveModuliObject i Ω} {θ : Hom p.X u.X} (h : IsLevelImageBy i p u θ) (e : u.Iso u') :
    ∃ θ', IsLevelImageBy i p u' θ' := by
  obtain ⟨ι, hι, l, q, a1, a2⟩ := e
  obtain ⟨hθ, hl, hp, h1, h2⟩ := h
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  have hL' : Inv u'.u.pol := u'.u.pol_isInvertible
  refine ⟨Hom.comp ι θ, by simp only [Hom.comp_m]; infer_instance, HeckeRelationCalculus.oLinear_comp hl l,
    (lIso_pb_iff_pbc_cl_eq hL' (invertible_tensorPower p.inv _)).2 ?_, fun j => ?_, fun j => ?_⟩
  · rw [Hom.comp_m, ← (lIso_pb_iff_pbc_cl_eq hL (invertible_tensorPower p.inv _)).1 hp, ← (lIso_pb_iff_pbc_cl_eq hL' hL).1 q, picPullback_comp]
  · rw [Hom.comp_m, ← Category.assoc, h1]; exact (Category.assoc _ _ _).trans (congrArg _ (a1 j))
  · rw [Hom.comp_m, ← Category.assoc, h2]; exact (Category.assoc _ _ _).trans (congrArg _ (a2 j))

theorem tors_ext (rg : Rigid) [IsAlgClosed Ω] [CharZero Ω] {g g' : ℕ} {X : AbS Ω g} {Y : AbS Ω g'} {Φ Φ' : Hom X Y}
    (H : ∀ (x : X.P Ω) (n : ℕ), 0 < n → n • x = 0 → Hom.app Φ _ x = Hom.app Φ' _ x) : Φ = Φ' :=
  sub_eq_zero.1 (rg.2.1 Ω g g' X Y (Φ - Φ') 2 Nat.prime_two ((Nat.cast_ne_zero (R := Ω)).2 two_ne_zero) fun n x hx => by
    rw [HeckeRelationCalculus.app_sub, H x _ (by positivity) hx, sub_self])

theorem rel_uniq (tl : HeckeInputs) [IsAlgClosed Ω] [CharZero Ω] {s : 𝓞 k →+* Ω} {p : InfiniteLevelPoint D s} {u : NaiveModuliObject i Ω} {g : ℕ}
    {Y : AbS Ω g} {θ : Hom p.X u.X} (h : IsLevelImageBy i p u θ) (δ : D.G) {Φ Φ' : Hom u.X Y}
    (H : ∀ y, Hom.app Φ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app Φ' _ (Hom.app θ _ (p.μ.η (δ • y)))) : Φ = Φ' := by
  refine tors_ext tl.rg fun x n hn hx => ?_
  have := h.1
  obtain ⟨χ, hχ⟩ := ex_inv tl.fac θ
  have k1 : ∀ {Z : SmallScheme₄} (t : Z ⟶ Sp Ω) x, Hom.app θ t (Hom.app χ t x) = x := fun t x => Subtype.ext (by simp [hχ])
  obtain ⟨y, hy⟩ := p.μ.surj (Hom.app χ _ x) n hn (by rw [← map_nsmul, hx, map_zero])
  have := H (δ⁻¹ • y)
  rwa [smul_inv_smul, hy, k1] at this

variable [IsAlgClosed Ω] [CharZero Ω]
theorem FiniteEtaleCoverData.ex3 (X : FiniteEtaleCoverData S S' δ a M hM) (x : Sp Ω ⟶ X.S₁.X) (s : K →+* Ω) {w : NaiveModuliObject (i'.full M hM) Ω} {u : NaiveModuliObject i' Ω}
    {v : NaiveModuliObject i Ω} (hw : x ≫ X.S₁.c = X.S₁.pt s w) (hu : x ≫ X.π ≫ S'.c = S'.pt s u)
    (hv : x ≫ X.π ≫ a ≫ S.c = S.pt s v) :
    ∃ (p q : InfiniteLevelPoint D (s.comp s₀)) (t : Hom p.X w.X) (θ : Hom p.X u.X) (κ : Hom q.X v.X), Rel δ p q ∧ IsLevelImageBy _ p w t ∧
      IsLevelImageBy i' p u θ ∧ IsLevelImageBy i q v κ := by
  have tl := X.tl
  have R := tl.rc k D Ω (s.comp s₀)
  obtain ⟨p, hp⟩ := ((tl.lc k D Ω _ _ (HeckeLevelMaps.isUnit_map_discriminant X.hs₀ s)).1 w).1 ((X.S₁.adm s w s.injective).1 ⟨x, hw⟩)
  obtain ⟨u₀, hu₀⟩ := tl.en k D Ω _ i' p
  have e₁ := X.hπ.2 Ω s p p w u₀ x (R.1 p) hp hu₀ hw
  have I₁ : u₀.Iso u := (S'.pt_iff s u₀ u).1 (by rw [← e₁, ← hu])
  obtain ⟨q, hr⟩ := tl.ac k D Ω _ p δ (HeckeLevelMaps.isUnit_map_discriminant X.hs₀ s)
  obtain ⟨v₀, hv₀⟩ := tl.en k D Ω _ i q
  have e₂ := X.hb.2 Ω s p q w v₀ x hr hp hv₀ hw
  have I₂ : v₀.Iso v := (S.pt_iff s v₀ v).1 (by rw [← e₂, ← hv]; simp only [Category.assoc])
  obtain ⟨t, ht⟩ := hp
  obtain ⟨θ₀, hθ₀⟩ := hu₀
  obtain ⟨κ₀, hκ₀⟩ := hv₀
  obtain ⟨θ, hθ⟩ := isLevelImageBy_of_iso hθ₀ I₁
  obtain ⟨κ, hκ⟩ := isLevelImageBy_of_iso hκ₀ I₂
  exact ⟨p, q, t, θ, κ, hr, ht, hθ, hκ⟩

theorem FiniteEtaleCoverData.ex2 (X : FiniteEtaleCoverData S S' δ a M hM) (x : Sp Ω ⟶ S'.X) (s : K →+* Ω) {u : NaiveModuliObject i' Ω} {v : NaiveModuliObject i Ω}
    (hu : x ≫ S'.c = S'.pt s u) (hv : x ≫ a ≫ S.c = S.pt s v) :
    ∃ (p q : InfiniteLevelPoint D (s.comp s₀)) (θ : Hom p.X u.X) (κ : Hom q.X v.X), Rel δ p q ∧ IsLevelImageBy i' p u θ ∧ IsLevelImageBy i q v κ := by
  have := X.fin
  have := X.sur
  obtain ⟨x', rfl⟩ := lift_pt X.π x
  have hs : x' ≫ X.S₁.f = spm s := by
    rw [← X.hπ.1, ← Category.assoc, Sh.f, ← Category.assoc, hu, S'.pt_over]
  obtain ⟨w, hw⟩ := X.S₁.pt_surj s (x' ≫ X.S₁.c) (by rw [Category.assoc]; exact hs)
  obtain ⟨p, q, -, θ, κ, r, -, h₁, h₂⟩ := X.ex3 x' s hw.symm (by simpa only [Category.assoc] using hu)
    (by simpa only [Category.assoc] using hv)
  exact ⟨p, q, θ, κ, r, h₁, h₂⟩

theorem FiniteEtaleCoverData.exists_scaledRelativeIsogeny_of_reduced (X : FiniteEtaleCoverData S S' δ a M hM) {A : Type} [CommRing A] [IsNoetherianRing A] [IsReduced A] (z : Sp A ⟶ X.S₁.X)
    (s : K →+* A) (u : NaiveModuliObject i' A) (v : NaiveModuliObject i A) (hu : z ≫ X.π ≫ S'.c = S'.pt s u)
    (hv : z ≫ X.π ≫ a ≫ S.c = S.pt s v) :
    ∃ (φ : Hom u.X v.X) (ψ : Hom v.X u.X), IsOrderLinearHom u.ι v.ι φ ∧ QI (M * M) φ ψ ∧ IsScaledRelativeIsogeny S S' δ (M * X.d₂.m) s u v φ := by
  have tl := X.tl
  have hz : z ≫ X.S₁.f = spm s := by
    rw [← X.hπ.1, Sh.f, ← Category.assoc, ← Category.assoc, Category.assoc z, hu, S'.pt_over]
  obtain ⟨w, hw⟩ := X.S₁.pt_surj s (z ≫ X.S₁.c) (by rw [Category.assoc]; exact hz)
  obtain ⟨Φ₁, C₁⟩ := spread tl X.hs₀ X.hπ X.d₁ z s w u hw.symm hu
  obtain ⟨Φ₂, C₂⟩ := spread tl X.hs₀ X.hb X.d₂ z s w v hw.symm (by simpa only [Category.assoc] using hv)
  obtain ⟨Ψ₁, q₁⟩ := C₁.qi
  obtain ⟨Ψ₂, q₂⟩ := C₂.qi
  obtain ⟨i1, i2⟩ := tl.isog A _ _ _ _ _ _ hM (isQuasiInverse_iff.1 q₁)
  have q₁' : QI M Ψ₁ Φ₁ := isQuasiInverse_iff.2 i2
  have q₁₁ : QI M Φ₁ Ψ₁ := q₁
  have q₂₂ : QI M Φ₂ Ψ₂ := q₂
  have e0 : ∀ {Z : SmallScheme₄} (t : Z ⟶ Sp A) x, Hom.app Φ₂ t (Hom.app Ψ₁ t (Hom.app Φ₁ t x)) = M • Hom.app Φ₂ t x :=
    fun t x => by rw [q₁₁, map_nsmul]
  refine ⟨Hom.comp Φ₂ Ψ₁, Hom.comp Φ₁ Ψ₂, fun b => ?_, fun Z t x => ?_, ?_⟩
  · refine (tl.fac A _ _ _ _ _ _ Φ₁ (Hom.comp (Hom.comp (Hom.comp Φ₂ Ψ₁) (End.h (u.ι b))) Φ₁) i1
      fun _ _ _ x hx => by rw [Hom.comp_app, hx, map_zero]).unique rfl (hom_ext_pts fun Z t x => ?_)
    have l₁ := congrArg (fun f => Hom.app f t x) (C₁.lin b)
    have l₂ := congrArg (fun f => Hom.app f t x) (C₂.lin b)
    simp only [Hom.comp_app] at l₁ l₂ ⊢
    rw [← l₁, e0, e0, l₂, map_nsmul]
  · simp only [Hom.comp_app]
    rw [q₂₂, map_nsmul, q₁', mul_smul]
  · rintro Ω _ _ _ σ _ rfl uΩ vΩ g g' φΩ p q θ θ' pu pv hl hl' e r hp hq y
    obtain ⟨wΩ, aw, haw⟩ := (tl.ob k D A Ω σ).1 _ w
    have hxw : (spm σ ≫ z) ≫ X.S₁.c = X.S₁.pt (σ.comp s) wΩ := by
      rw [X.S₁.pt_bc s σ w wΩ aw haw, hw, Category.assoc]
    obtain ⟨p₀, q₀, t₀, θ₀, κ₀, r₀, ht₀, hθ₀, hκ₀⟩ := X.ex3 (spm σ ≫ z) (σ.comp s) hxw
      (by rw [pu, ← hu, Category.assoc]) (by rw [pv, ← hv, Category.assoc])
    have R := tl.rc k D Ω (((σ.comp s)).comp s₀)
    obtain ⟨β₁, hβ₁⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ haw.1 hl.bc
    obtain ⟨β₂, hβ₂⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ haw.1 hl'.bc
    have C₁Ω := C₁.down tl.bcH (.of_baseChange₂ haw) hl (hβ₁ Φ₁).1
    have C₂Ω := C₂.down tl.bcH (.of_baseChange₂ haw) hl' (hβ₂ Φ₂).1
    have f₁ := geo tl X.d₁ _ _ hxw C₁Ω (R.1 p₀) ht₀ hθ₀
    have f₂ := geo tl X.d₂ _ _ hxw C₂Ω r₀ ht₀ hκ₀
    have e1 : Hom.comp (Hom.comp Φ₂ Ψ₁) Φ₁ = M • Φ₂ := hom_ext_pts fun Z t x => by
      simp only [Hom.comp_app]; rw [e0, HeckeRelationCalculus.app_nsmul_hom]
    have eL : Hom.comp φΩ (β₁ Φ₁) = M • β₂ Φ₂ := by
      rw [← map_nsmul]
      refine (hβ₂ (M • Φ₂)).2 _ ?_
      rw [Hom.comp_m, Category.assoc, e, reassoc_of% (hβ₁ Φ₁).1, ← Hom.comp_m, e1]
    refine indep tl.fac tl.rc X.hK hθ₀ hp hκ₀ hq r₀ r φΩ (fun y => ?_) y
    have a1 := f₁ (δ • y)
    simp only [one_smul, X.d₁m] at a1
    rw [← a1, ← Hom.comp_app, eL, HeckeRelationCalculus.app_nsmul_hom, f₂, mul_smul]
    simp only [map_nsmul]
end IwahoriModel.SG.IsogenyThroughLevelPoints
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace IwahoriModel.SG.IsogenyThroughLevelPoints
open _root_.UnitaryShimuraModels
open _root_.IwahoriModel.SG.Hf
open _root_.UnitaryShimuraModels.Hf hiding Cond Full IsLocalBaseChange Par Pn ExtraTorsionCombination Qc_tors cL cond_desc cond_of_rel eta_Qc ex_c full_of_adm full_of_sh g_nsmul nsmul_inv sec_app yv exists_sub_mem_lattice_of_nsmul_mem
open _root_.IwahoriModel.SG.Lvc
open _root_.UnitaryShimuraModels.Lvc hiding Mid kernelEq_of_admissible exists_level_of_admissible den_one eta_eq eta_tors exists_twist mem_polarisationKernel_marking_iff₂ torsion_of_mem_polarisationKernel₂ iso_iff_mid kottwitzCondition_of_iso₃ admissible_of_level mid_rel nsmul_inv rel_mid sim_one t_pos
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : _root_.IwahoriModel.SG.Dat k} {i i' : _root_.IwahoriModel.SG.Lev D} {M : ℕ} {hM : 0 < M} {K : Type} [Field K]
  [CharZero K] {s₀ : 𝓞 k →+* K} {δ : D.G}

variable {S : _root_.IwahoriModel.SG.Sh i s₀} {S' : _root_.IwahoriModel.SG.Sh i' s₀} {a : S'.X ⟶ S.X}

theorem past (ob : _root_.IwahoriModel.SG.ObjectBaseChange₂) {T T' T'' : Type} [CommRing T] [CommRing T'] [CommRing T''] {ρ : T →+* T'} {ξ : T' →+* T''}
    {j : _root_.IwahoriModel.SG.Lev D} {u : _root_.IwahoriModel.SG.NaiveModuliObject j T} {u' : _root_.IwahoriModel.SG.NaiveModuliObject j T'} {u'' : _root_.IwahoriModel.SG.NaiveModuliObject j T''} {g g₁} (h : LevelBaseChange (ξ.comp ρ) u u'' g)
    (h₁ : LevelBaseChange ρ u u' g₁) : ∃ b, LevelBaseChange ξ u' u'' b ∧ b ≫ g₁ = g := by
  obtain ⟨w, c, hc⟩ := (ob k D T' T'' ξ).1 _ u'
  obtain ⟨d, hd, e⟩ := h.exists_factor_of_levelBaseChange (h₁.comp (.of_baseChange₂ hc))
  exact ⟨d ≫ c, (LevelBaseChange.of_baseChange₂ hc).comp hd, by rw [Category.assoc, e]⟩

theorem aff_pull {A : Type} [CommRing A] {Y X' : SmallScheme₄} (y : Sp A ⟶ Y) [IsOpenImmersion y] (π : X' ⟶ Y) [IsFinite π]
    [Etale π] [Surjective π] [IsReduced X'] [IsLocallyNoetherian X'] :
    ∃ (A' : Type) (_ : CommRing A') (_ : IsNoetherianRing A') (_ : _root_.IsReduced A') (ρ : A →+* A') (z : Sp A' ⟶ X'),
      z ≫ π = spm ρ ≫ y ∧ IsFinite (spm ρ) ∧ Etale (spm ρ) ∧ Surjective (spm ρ) := by
  let P := pullback y π
  have : IsFinite (pullback.fst y π) := MorphismProperty.pullback_fst _ _ inferInstance
  have : Surjective (pullback.fst y π) := MorphismProperty.pullback_fst _ _ inferInstance
  have : Etale (pullback.fst y π) := MorphismProperty.pullback_fst _ _ inferInstance
  have : IsAffine P := isAffine_of_isAffineHom (pullback.fst y π)
  let e : Sp Γ(P, ⊤) ≅ P := P.isoSpec.symm
  obtain ⟨ρ, hρ⟩ := exists_ringHom_spm_eq (e.hom ≫ pullback.fst y π)
  have : IsOpenImmersion (e.hom ≫ pullback.snd y π) := inferInstance
  have hn := noeth_of (e.hom ≫ pullback.snd y π)
  have : IsReduced (Sp Γ(P, ⊤)) := isReduced_of_isOpenImmersion (e.hom ≫ pullback.snd y π)
  refine ⟨Γ(P, ⊤), inferInstance, hn, (affine_isReduced_iff _).1 this, ρ, e.hom ≫ pullback.snd y π, ?_,
    by rw [hρ]; infer_instance, by rw [hρ]; infer_instance, by rw [hρ]; infer_instance⟩
  rw [hρ, Category.assoc, Category.assoc, pullback.condition]

theorem epi_baseChange_of_finite_etale {T T' : Type} [CommRing T] [CommRing T'] {ρ : T →+* T'} {g₀ : ℕ} {X : AbS T g₀} {X' : AbS T' g₀} {b}
    (h : IsBC ρ X X' b) [IsFinite (spm ρ)] [Etale (spm ρ)] [Surjective (spm ρ)] : Epi b := by
  have : IsFinite b := MorphismProperty.of_isPullback h.pb.flip inferInstance
  have : Etale b := MorphismProperty.of_isPullback h.pb.flip inferInstance
  have : Surjective b := MorphismProperty.of_isPullback h.pb.flip inferInstance
  exact Flat.epi_of_flat_of_surjective b

def FiniteEtaleCoverData.IsogenyPairConditions (X : FiniteEtaleCoverData S S' δ a M hM) {T : Type} [CommRing T] (s : K →+* T) (u : _root_.IwahoriModel.SG.NaiveModuliObject i' T) (v : _root_.IwahoriModel.SG.NaiveModuliObject i T) (φ : Hom u.X v.X)
    (ψ : Hom v.X u.X) : Prop :=
  IsOrderLinearHom u.ι v.ι φ ∧ IsOrderLinearHom v.ι u.ι ψ ∧ _root_.UnitaryShimuraModels.AbS.Hom.comp ψ φ = (M * M) • _root_.UnitaryShimuraModels.AbS.Hom.id _ ∧ _root_.UnitaryShimuraModels.AbS.Hom.comp φ ψ = (M * M) • _root_.UnitaryShimuraModels.AbS.Hom.id _ ∧
    _root_.IwahoriModel.SG.IsogenyThroughLevelPoints.IsScaledRelativeIsogeny S S' δ (M * X.d₂.m) s u v φ

theorem FiniteEtaleCoverData.pkg (X : FiniteEtaleCoverData S S' δ a M hM) {A : Type} [CommRing A] (y : Sp A ⟶ S'.X) [IsOpenImmersion y] (s : K →+* A)
    (u : _root_.IwahoriModel.SG.NaiveModuliObject i' A) (v : _root_.IwahoriModel.SG.NaiveModuliObject i A) (hu : y ≫ S'.c = S'.pt s u) (hv : y ≫ a ≫ S.c = S.pt s v) :
    ∃ (φ : Hom u.X v.X) (ψ : Hom v.X u.X), X.IsogenyPairConditions s u v φ ψ := by
  have tl := X.tl
  have := X.fin
  have := X.et
  have := X.sur
  have := X.S₁.red
  have := S'.red
  have := (_root_.IwahoriModel.SG.HeckeLevelMaps.shimuraModel_locallyOfFiniteType_and_isSeparated S').1
  have := (_root_.IwahoriModel.SG.HeckeLevelMaps.shimuraModel_locallyOfFiniteType_and_isSeparated S').2
  have := (_root_.IwahoriModel.SG.HeckeLevelMaps.shimuraModel_locallyOfFiniteType_and_isSeparated X.S₁).1
  have : IsLocallyNoetherian S'.X := _root_.UnitaryShimuraModels.HeckeMaps.noeth S'.f
  have : IsLocallyNoetherian X.S₁.X := _root_.UnitaryShimuraModels.HeckeMaps.noeth X.S₁.f
  have hnA := noeth_of y
  have : IsReduced (Sp A) := isReduced_of_isOpenImmersion y
  have hrA : _root_.IsReduced A := (affine_isReduced_iff _).1 this
  obtain ⟨A', _, _, _, ρ, z, hz, _, _, _⟩ := aff_pull y X.π
  obtain ⟨u', gu, hu'⟩ := (tl.ob k D A A' ρ).1 _ u
  obtain ⟨v', gv, hv'⟩ := (tl.ob k D A A' ρ).1 _ v
  have pu := S'.pt_bc s ρ u u' gu hu'
  have pv := S.pt_bc s ρ v v' gv hv'
  obtain ⟨Φ', Ψ', hO, hQ, hF⟩ := X.exists_scaledRelativeIsogeny_of_reduced z (ρ.comp s) u' v'
    (by rw [reassoc_of% hz, hu, pu]) (by rw [reassoc_of% hz, hv, pv])
  obtain ⟨h⟩ := exists_homScheme u.X v.X _ u.u.pol_isInvertible u.u.pol_veryAmple _ v.u.pol_isInvertible
    v.u.pol_veryAmple
  obtain ⟨z₀, hz₀⟩ := h.r3 hu'.1 hv'.1 Φ'
  have hy : y ≫ S'.f = spm s := by rw [← Category.assoc, hu, S'.pt_over]
  have : LocallyOfFiniteType (spm s) := by rw [← hy]; infer_instance
  have := h.lft
  have := h.sep
  have : IsReduced (Sp A') := inferInstance
  have hsep : IsSeparated (h.π ≫ spm s) := inferInstance
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨b, hb⟩ := tl.ds K Ω (algebraMap K Ω) (Sp A') (Sp A) h.H (spm (ρ.comp s)) (spm s) (h.π ≫ spm s) (spm ρ) z₀
    (_root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃ _ _).symm (by rw [reassoc_of% (h.ovr hz₀), _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃]) hsep (by
      intro x₁ x₂ _ h12
      obtain ⟨ξ₁, rfl⟩ := exists_ringHom_spm_eq x₁
      obtain ⟨ξ₂, rfl⟩ := exists_ringHom_spm_eq x₂
      have eξ : ξ₂.comp ρ = ξ₁.comp ρ := _root_.UnitaryShimuraModels.Hf.specMap_injective₇ (by rw [_root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, h12])
      obtain ⟨uΩ, g, hg⟩ := (tl.ob k D A Ω (ξ₁.comp ρ)).1 _ u
      obtain ⟨vΩ, g', hg'⟩ := (tl.ob k D A Ω (ξ₁.comp ρ)).1 _ v
      have qu := S'.pt_bc s _ u uΩ g hg
      have qv := S.pt_bc s _ v vΩ g' hg'
      obtain ⟨p, q, θ, κ, r, hp, hq⟩ := X.ex2 (spm (ξ₁.comp ρ) ≫ y) ((ξ₁.comp ρ).comp s)
        (by rw [qu, Category.assoc, hu]) (by rw [qv, Category.assoc, hv])
      have side : ∀ ξ : A' →+* Ω, ξ.comp ρ = ξ₁.comp ρ → ∃ Φr : Hom uΩ.X vΩ.X,
          h.Rep (ξ₁.comp ρ) (spm ξ ≫ z₀) g g' Φr ∧
          ∀ y, _root_.UnitaryShimuraModels.AbS.Hom.app Φr _ (_root_.UnitaryShimuraModels.AbS.Hom.app θ _ (p.μ.η (δ • y))) = _root_.UnitaryShimuraModels.AbS.Hom.app κ _ (q.μ.η ((M * X.d₂.m) • y)) := by
        intro ξ e
        obtain ⟨b₁, hb₁, e₁⟩ := past tl.ob (e ▸ LevelBaseChange.of_baseChange₂ hg : LevelBaseChange (ξ.comp ρ) u uΩ g) (.of_baseChange₂ hu')
        obtain ⟨b₂, hb₂, e₂⟩ := past tl.ob (e ▸ LevelBaseChange.of_baseChange₂ hg' : LevelBaseChange (ξ.comp ρ) v vΩ g') (.of_baseChange₂ hv')
        obtain ⟨β, hβ⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hb₁.bc hb₂.bc
        refine ⟨β Φ', ?_, hF Ω ξ _ (by rw [← _root_.RingHom.comp_assoc, e]) uΩ vΩ b₁ b₂ _ p q θ κ ?_ ?_ hb₁ hb₂ (hβ Φ').1 r hp hq⟩
        · have := h.r5 hu'.1 hb₁.bc (hβ Φ').1 hz₀
          rwa [e₁, e₂, e] at this
        · rw [qu, pu, ← e, _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, Category.assoc]
        · rw [qv, pv, ← e, _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, Category.assoc]
      obtain ⟨Φa, ra, fa⟩ := side ξ₁ rfl
      obtain ⟨Φb, rb, fb⟩ := side ξ₂ eξ
      exact (h.r4 hg.1 hg'.1 ra rb).2 (rel_uniq tl hp δ fun y => by rw [fa, fb]))
  have : Epi (spm ρ) := Flat.epi_of_flat_of_surjective _
  have hs : b ≫ h.π = spm (_root_.RingHom.id A) := by
    rw [specMap_ringHom_id₅, ← cancel_epi (spm ρ), ← Category.assoc, hb, h.ovr hz₀, _root_.CategoryTheory.Category.comp_id]
  obtain ⟨φ, hφ⟩ := h.r2 (isBaseChange_refl _) (isBaseChange_refl _) b hs
  obtain ⟨β, hβ⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hu'.1 hv'.1
  have eΦ : β φ = Φ' := by
    have := h.r5 (isBaseChange_refl _) hu'.1 (hβ φ).1 hφ
    rw [hb, _root_.CategoryTheory.Category.comp_id, _root_.CategoryTheory.Category.comp_id] at this
    exact (h.r4 hu'.1 hv'.1 this hz₀).1 rfl
  have ebc : Hom.m Φ' ≫ gv = gu ≫ Hom.m φ := eΦ ▸ (hβ φ).1
  have := epi_baseChange_of_finite_etale hu'.1
  have hOφ : IsOrderLinearHom u.ι v.ι φ := fun c => by
    have l' := congrArg Hom.m (hO c)
    have hul := (LevelBaseChange.of_baseChange₂ hu').lin c
    have hvl := (LevelBaseChange.of_baseChange₂ hv').lin c
    simp only [Hom.comp_m] at l' ⊢
    refine Hom.ext' ?_
    simp only [Hom.comp_m]
    rw [← cancel_epi gu, ← reassoc_of% hul, ← ebc, ← reassoc_of% ebc, ← hvl, reassoc_of% l']
  obtain ⟨ι, _, Ωf, _, _, φf, hφf⟩ := gen_fam A
  obtain ⟨h'⟩ := exists_homScheme v.X u.X _ v.u.pol_isInvertible v.u.pol_veryAmple _ u.u.pol_isInvertible
    u.u.pol_veryAmple
  obtain ⟨ψ, hψ⟩ := exists_QI_of_baseChange tl.bcE tl.bcH tl.isog tl.fac φ h' (M * M) (Nat.mul_pos hM hM) ι Ωf φf hφf fun c => by
    obtain ⟨x', hx'⟩ := _root_.IwahoriModel.SG.IsogenyThroughLevelPoints.lift_pt (spm ρ) (spm (φf c))
    obtain ⟨ξ, rfl⟩ := exists_ringHom_spm_eq x'
    have e : ξ.comp ρ = φf c := _root_.UnitaryShimuraModels.Hf.specMap_injective₇ (by rw [_root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, hx'])
    obtain ⟨uc, ac, hac⟩ := (tl.ob k D A' (Ωf c) ξ).1 _ u'
    obtain ⟨vc, bc, hbc⟩ := (tl.ob k D A' (Ωf c) ξ).1 _ v'
    obtain ⟨β₁, hβ₁⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hac.1 hbc.1
    obtain ⟨β₂, hβ₂⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hbc.1 hac.1
    exact ⟨uc.X, vc.X, ac ≫ gu, bc ≫ gv, β₁ Φ', β₂ Ψ', e ▸ AbelianSchemeRigidity.IsBC.comp' hu'.1 hac.1,
      e ▸ AbelianSchemeRigidity.IsBC.comp' hv'.1 hbc.1, by rw [reassoc_of% (hβ₁ Φ').1, ebc, Category.assoc],
      _root_.UnitaryShimuraModels.Hf.QI.down hac.1 hbc.1 (hβ₁ Φ').1 (hβ₂ Ψ').1 hQ⟩
  obtain ⟨i1, i2⟩ := tl.isog A _ _ _ φ ψ _ (Nat.mul_pos hM hM) (isQuasiInverse_iff.1 hψ)
  refine ⟨φ, ψ, hOφ, fun c => ?_, isQuasiInverse_iff.1 hψ, i2, ?_⟩
  · refine (tl.fac A _ _ _ _ _ _ φ (_root_.UnitaryShimuraModels.AbS.Hom.comp (_root_.UnitaryShimuraModels.AbS.Hom.comp ψ (End.h (v.ι c))) φ) i1
      fun _ _ _ x hx => by rw [Hom.comp_app, hx, map_zero]).unique rfl (hom_ext_pts fun Z t x => ?_)
    have l₁ := congrArg (fun f => _root_.UnitaryShimuraModels.AbS.Hom.app f t x) (hOφ c)
    simp only [Hom.comp_app] at l₁ ⊢
    rw [hψ, ← l₁, hψ, map_nsmul]
  · rintro Ω' _ _ _ σ _ rfl uΩ vΩ g g' φΩ p q θ θ' qu qv hl hl' e r hp hq y
    obtain ⟨x', hx'⟩ := _root_.IwahoriModel.SG.IsogenyThroughLevelPoints.lift_pt (spm ρ) (spm σ)
    obtain ⟨ξ, rfl⟩ := exists_ringHom_spm_eq x'
    obtain rfl : ξ.comp ρ = σ := _root_.UnitaryShimuraModels.Hf.specMap_injective₇ (by rw [_root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, hx'])
    obtain ⟨b₁, hb₁, e₁⟩ := past tl.ob hl (.of_baseChange₂ hu')
    obtain ⟨b₂, hb₂, e₂⟩ := past tl.ob hl' (.of_baseChange₂ hv')
    refine hF Ω' ξ _ rfl uΩ vΩ b₁ b₂ φΩ p q θ θ' ?_ ?_ hb₁ hb₂ ?_ r hp hq y
    · exact qu.trans (by rw [pu, _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, Category.assoc])
    · exact qv.trans (by rw [pv, _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, Category.assoc])
    · refine hv'.1.pb.hom_ext ?_ ?_
      · rw [Category.assoc, e₂, e, Category.assoc, ebc, reassoc_of% e₁]
      · rw [Category.assoc, Category.assoc, hb₂.bc.pb.w, Hom.over, hb₁.bc.pb.w, ← Category.assoc, Hom.over]
end IwahoriModel.SG.IsogenyThroughLevelPoints
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace IwahoriModel.SG.IsogenyThroughLevelPoints
open _root_.UnitaryShimuraModels
open _root_.IwahoriModel.SG.Hf
open _root_.UnitaryShimuraModels.Hf hiding Cond Full IsLocalBaseChange Par Pn ExtraTorsionCombination Qc_tors cL cond_desc cond_of_rel eta_Qc ex_c full_of_adm full_of_sh g_nsmul nsmul_inv sec_app yv exists_sub_mem_lattice_of_nsmul_mem
open _root_.IwahoriModel.SG.Lvc
open _root_.UnitaryShimuraModels.Lvc hiding Mid kernelEq_of_admissible exists_level_of_admissible den_one eta_eq eta_tors exists_twist mem_polarisationKernel_marking_iff₂ torsion_of_mem_polarisationKernel₂ iso_iff_mid kottwitzCondition_of_iso₃ admissible_of_level mid_rel nsmul_inv rel_mid sim_one t_pos
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : _root_.IwahoriModel.SG.Dat k} {i i' : _root_.IwahoriModel.SG.Lev D} {M : ℕ} {hM : 0 < M} {K : Type} [Field K]
  [CharZero K] {s₀ : 𝓞 k →+* K} {δ : D.G}

variable {S : _root_.IwahoriModel.SG.Sh i s₀} {S' : _root_.IwahoriModel.SG.Sh i' s₀} {a : S'.X ⟶ S.X}
variable {T T' : Type} [CommRing T] [CommRing T'] {τ : T →+* T'}

open _root_.IwahoriModel.SG.Md in
theorem levelBaseChange_of_obj_baseChange {j : _root_.IwahoriModel.SG.Lev D} {u : _root_.IwahoriModel.SG.NaiveModuliObject j T} {u' : _root_.IwahoriModel.SG.NaiveModuliObject j T'} {b} (h : u.IsNaiveObjectBaseChange τ u' b) : NaiveObjectBaseChange τ u u' b :=
  ⟨⟨h.1, _root_.UnitaryShimuraModels.Md.PolarisedLocalBaseChange.picClass_sub_mem_of_pullback_iso h.2.2.1, h.2.2.2.1⟩, h.2.1, h.2.2.2.2⟩
open _root_.IwahoriModel.SG.Md in
theorem levelBaseChange_of_naiveBaseChange {j : _root_.IwahoriModel.SG.Lev D} {u : _root_.IwahoriModel.SG.NaiveModuliObject j T} {u' : _root_.IwahoriModel.SG.NaiveModuliObject j T'} {b} (h : NaiveObjectBaseChange τ u u' b) : LevelBaseChange τ u u' b :=
  ⟨h.b.bc, h.ι, fun _ _ _ e y z => Obj.pairing_baseChange h.b.bc _ _
    ((locIso_iff u'.u.f (invertible_pullback _ u.u.pol_isInvertible) u'.u.pol_isInvertible).2 h.b.li) e y z, h.b.P, h.Q⟩
open _root_.IwahoriModel.SG.Md in
theorem exists_levelBaseChange_of_pt_eq (ob : _root_.IwahoriModel.SG.ObjectBaseChange₂) {j : _root_.IwahoriModel.SG.Lev D} {R : Type} [CommRing R] (S : _root_.IwahoriModel.SG.Mod j R) (s : R →+* T) (u : _root_.IwahoriModel.SG.NaiveModuliObject j T)
    (u' : _root_.IwahoriModel.SG.NaiveModuliObject j T') (h : S.pt (τ.comp s) u' = spm τ ≫ S.pt s u) : ∃ b, NaiveObjectBaseChange τ u u' b := by
  obtain ⟨v, c, hc⟩ := (ob k D T T' τ).1 j u
  obtain ⟨θ, hθ⟩ := NaiveObjectBaseChange.iso_iff.1 ((S.pt_iff _ u' v).1 (h.trans (S.pt_bc s τ u v c hc).symm))
  exact ⟨_, (levelBaseChange_of_obj_baseChange hc).comp hθ (_root_.RingHom.id_comp _)⟩
open _root_.IwahoriModel.SG.Md in
theorem levelBaseChange_factor {T'' : Type} [CommRing T''] {ρ : T →+* T'} {ξ : T' →+* T''} {j : _root_.IwahoriModel.SG.Lev D} {u : _root_.IwahoriModel.SG.NaiveModuliObject j T} {u' : _root_.IwahoriModel.SG.NaiveModuliObject j T'}
    {u'' : _root_.IwahoriModel.SG.NaiveModuliObject j T''} {g g₁} (h : NaiveObjectBaseChange (ξ.comp ρ) u u'' g) (h₁ : NaiveObjectBaseChange ρ u u' g₁) : ∃ b, NaiveObjectBaseChange ξ u' u'' b ∧ b ≫ g₁ = g := by
  obtain ⟨b, e, hb⟩ := h₁.b.cancel (ψ := ξ) h.b rfl
  have pb := h₁.b.bc.pb
  refine ⟨b, ⟨hb, fun c => pb.hom_ext ?_ ?_, fun t => pb.hom_ext ?_ ?_⟩, e⟩
  · rw [Category.assoc, e, Category.assoc, h₁.ι, reassoc_of% e, h.ι]
  · have w := hb.bc.pb.w
    change (Hom.m (End.h _) ≫ b) ≫ _ = (b ≫ Hom.m (End.h _)) ≫ _
    rw [Category.assoc, Category.assoc, Hom.over, w, ← Category.assoc, Hom.over]
  · rw [Category.assoc, e, h.Q, Category.assoc, h₁.Q, _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, Category.assoc]
  · have w := hb.bc.pb.w
    rw [Category.assoc, Category.assoc, w, ← Category.assoc, (u''.Q t).2, (u'.Q t).2]
    simp

theorem baseChange_hom_unique₂ (bcH : HomBaseChange) {g₁ g₂ : ℕ} {X : AbS T g₁} {Y : AbS T g₂} {X' : AbS T' g₁} {Y' : AbS T' g₂} {a b}
    (hX : IsBC τ X X' a) (hY : IsBC τ Y Y' b) {Φ : Hom X Y} {Φ₁ Φ₂ : Hom X' Y'} (h₁ : Hom.m Φ₁ ≫ b = a ≫ Hom.m Φ)
    (h₂ : Hom.m Φ₂ ≫ b = a ≫ Hom.m Φ) : Φ₁ = Φ₂ := by
  obtain ⟨β, hβ⟩ := bcH _ _ _ _ _ _ _ _ _ _ _ hX hY
  exact ((hβ Φ).2 _ h₁).trans ((hβ Φ).2 _ h₂).symm

theorem IsScaledRelativeIsogeny.down {m : ℕ} {s : K →+* T} {u : _root_.IwahoriModel.SG.NaiveModuliObject i' T} {v : _root_.IwahoriModel.SG.NaiveModuliObject i T} {φ : Hom u.X v.X} (H : _root_.IwahoriModel.SG.IsogenyThroughLevelPoints.IsScaledRelativeIsogeny S S' δ m s u v φ)
    {u' : _root_.IwahoriModel.SG.NaiveModuliObject i' T'} {v' : _root_.IwahoriModel.SG.NaiveModuliObject i T'} {b c} {φ' : Hom u'.X v'.X} (hu : LevelBaseChange τ u u' b) (hv : LevelBaseChange τ v v' c)
    (pu : S'.pt (τ.comp s) u' = spm τ ≫ S'.pt s u) (pv : S.pt (τ.comp s) v' = spm τ ≫ S.pt s v)
    (e : Hom.m φ' ≫ c = b ≫ Hom.m φ) : _root_.IwahoriModel.SG.IsogenyThroughLevelPoints.IsScaledRelativeIsogeny S S' δ m (τ.comp s) u' v' φ' := by
  rintro Ω _ _ _ σ _ rfl uΩ vΩ g g' φΩ p q θ θ' qu qv hl hl' e'
  exact H Ω (σ.comp τ) _ rfl uΩ vΩ (g ≫ b) (g' ≫ c) φΩ p q θ θ' (qu.trans (by rw [pu, _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, Category.assoc]))
    (qv.trans (by rw [pv, _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, Category.assoc])) (hu.comp hl) (hv.comp hl')
    (by rw [← Category.assoc, e', Category.assoc, e, Category.assoc])

theorem FiniteEtaleCoverData.IsogenyPairConditions.down (X : FiniteEtaleCoverData S S' δ a M hM) {s : K →+* T} {u : _root_.IwahoriModel.SG.NaiveModuliObject i' T} {v : _root_.IwahoriModel.SG.NaiveModuliObject i T} {φ : Hom u.X v.X}
    {ψ : Hom v.X u.X} (H : X.IsogenyPairConditions s u v φ ψ) {u' : _root_.IwahoriModel.SG.NaiveModuliObject i' T'} {v' : _root_.IwahoriModel.SG.NaiveModuliObject i T'} {b c} {φ' : Hom u'.X v'.X}
    {ψ' : Hom v'.X u'.X} (hu : LevelBaseChange τ u u' b) (hv : LevelBaseChange τ v v' c) (pu : S'.pt (τ.comp s) u' = spm τ ≫ S'.pt s u)
    (pv : S.pt (τ.comp s) v' = spm τ ≫ S.pt s v) (e : Hom.m φ' ≫ c = b ≫ Hom.m φ) (e' : Hom.m ψ' ≫ b = c ≫ Hom.m ψ) :
    X.IsogenyPairConditions (τ.comp s) u' v' φ' ψ' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  have lin : ∀ {j j' : _root_.IwahoriModel.SG.Lev D} {u : _root_.IwahoriModel.SG.NaiveModuliObject j T} {v : _root_.IwahoriModel.SG.NaiveModuliObject j' T} {u' : _root_.IwahoriModel.SG.NaiveModuliObject j T'} {v' : _root_.IwahoriModel.SG.NaiveModuliObject j' T'} {b c} {φ : Hom u.X v.X}
      {φ' : Hom u'.X v'.X}, LevelBaseChange τ u u' b → LevelBaseChange τ v v' c → Hom.m φ' ≫ c = b ≫ Hom.m φ → IsOrderLinearHom u.ι v.ι φ →
      IsOrderLinearHom u'.ι v'.ι φ' := fun {j j' u v u' v' b c φ φ'} h h' e H d => Hom.ext' (h'.bc.pb.hom_ext (by
    have := congrArg Hom.m (H d)
    simp only [Hom.comp_m, Category.assoc] at this ⊢
    rw [e, reassoc_of% (h.lin d), this, h'.lin, reassoc_of% e]) (by rw [Hom.over, Hom.over]))
  exact ⟨lin hu hv e h1, lin hv hu e' h2, isQuasiInverse_iff.1 (QI.down hu.bc hv.bc e e' (isQuasiInverse_iff.2 h3)),
    isQuasiInverse_iff.1 (QI.down hv.bc hu.bc e' e (isQuasiInverse_iff.2 h4)), h5.down hu hv pu pv e⟩

theorem FiniteEtaleCoverData.scaledRelativeIsogeny_unique (X : FiniteEtaleCoverData S S' δ a M hM) {m : ℕ} {B : Type} [CommRing B] [IsNoetherianRing B] [_root_.IsReduced B]
    (y : Sp B ⟶ S'.X) (s : K →+* B) {u : _root_.IwahoriModel.SG.NaiveModuliObject i' B} {v : _root_.IwahoriModel.SG.NaiveModuliObject i B} (hu : y ≫ S'.c = S'.pt s u)
    (hv : y ≫ a ≫ S.c = S.pt s v) {φ φ' : Hom u.X v.X} (H : _root_.IwahoriModel.SG.IsogenyThroughLevelPoints.IsScaledRelativeIsogeny S S' δ m s u v φ) (H' : _root_.IwahoriModel.SG.IsogenyThroughLevelPoints.IsScaledRelativeIsogeny S S' δ m s u v φ') :
    φ = φ' := by
  have tl := X.tl
  obtain ⟨ι, _, Ω, _, _, φf, hφf⟩ := gen_fam B
  refine hom_ext_fam Ω φf hφf fun c Z t' x => ?_
  have := cz ((φf c).comp s)
  obtain ⟨uc, ac, hac⟩ := (tl.ob k D B (Ω c) (φf c)).1 _ u
  obtain ⟨vc, bc, hbc⟩ := (tl.ob k D B (Ω c) (φf c)).1 _ v
  obtain ⟨β, hβ⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hac.1 hbc.1
  have qu := S'.pt_bc s _ u uc ac hac
  have qv := S.pt_bc s _ v vc bc hbc
  obtain ⟨p, q, θ, κ, r, hp, hq⟩ := X.ex2 (spm (φf c) ≫ y) ((φf c).comp s)
    (by rw [qu, Category.assoc, hu]) (by rw [qv, Category.assoc, hv])
  have e : β φ = β φ' := rel_uniq tl hp δ fun y => by
    rw [H (Ω c) (φf c) _ rfl uc vc ac bc _ p q θ κ qu qv (.of_baseChange₂ hac) (.of_baseChange₂ hbc) (hβ φ).1 r hp hq,
      H' (Ω c) (φf c) _ rfl uc vc ac bc _ p q θ κ qu qv (.of_baseChange₂ hac) (.of_baseChange₂ hbc) (hβ φ').1 r hp hq]
  obtain ⟨x, rfl⟩ := Obj.exists_pu_eq hac.1 t' _ rfl x
  rw [← pushPoint_app hac.1 hbc.1 (hβ φ).1, ← pushPoint_app hac.1 hbc.1 (hβ φ').1, e]
end IwahoriModel.SG.IsogenyThroughLevelPoints
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace IwahoriModel.SG.IsogenyThroughLevelPoints
open _root_.UnitaryShimuraModels
open _root_.IwahoriModel.SG.Hf
open _root_.UnitaryShimuraModels.Hf hiding Cond Full IsLocalBaseChange Par Pn ExtraTorsionCombination Qc_tors cL cond_desc cond_of_rel eta_Qc ex_c full_of_adm full_of_sh g_nsmul nsmul_inv sec_app yv exists_sub_mem_lattice_of_nsmul_mem
open _root_.IwahoriModel.SG.Lvc
open _root_.UnitaryShimuraModels.Lvc hiding Mid kernelEq_of_admissible exists_level_of_admissible den_one eta_eq eta_tors exists_twist mem_polarisationKernel_marking_iff₂ torsion_of_mem_polarisationKernel₂ iso_iff_mid kottwitzCondition_of_iso₃ admissible_of_level mid_rel nsmul_inv rel_mid sim_one t_pos
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} {M : ℕ} {hM : 0 < M} {K : Type} [Field K]
  [CharZero K] {s₀ : 𝓞 k →+* K} {δ : D.G}
open _root_.IwahoriModel.SG.Md
variable {S : Sh i s₀} {S' : Sh i' s₀} {a : S'.X ⟶ S.X}
variable {T T' : Type} [CommRing T] [CommRing T'] {τ : T →+* T'}

def FiniteEtaleCoverData.Good (X : FiniteEtaleCoverData S S' δ a M hM) {R : Type} [CommRing R] (w : Sp R ⟶ S'.X) (s : K →+* R) (u : NaiveModuliObject i' R)
    (v : NaiveModuliObject i R) (φ : Hom u.X v.X) (ψ : Hom v.X u.X) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (y : Sp A ⟶ S'.X) (_ : IsOpenImmersion y) (r : A →+* R) (sA : K →+* A) (uA : NaiveModuliObject i' A)
    (vA : NaiveModuliObject i A) (φA : Hom uA.X vA.X) (ψA : Hom vA.X uA.X) (g₁ : u.X.A ⟶ uA.X.A) (g₂ : v.X.A ⟶ vA.X.A),
    spm r ≫ y = w ∧ r.comp sA = s ∧ y ≫ S'.c = S'.pt sA uA ∧ y ≫ a ≫ S.c = S.pt sA vA ∧ X.IsogenyPairConditions sA uA vA φA ψA ∧
      NaiveObjectBaseChange r uA u g₁ ∧ NaiveObjectBaseChange r vA v g₂ ∧ Hom.m φ ≫ g₂ = g₁ ≫ Hom.m φA ∧ Hom.m ψ ≫ g₁ = g₂ ≫ Hom.m ψA

theorem FiniteEtaleCoverData.good_ex (X : FiniteEtaleCoverData S S' δ a M hM) {R : Type} [CommRing R] (w : Sp R ⟶ S'.X) (s : K →+* R) (u : NaiveModuliObject i' R)
    (v : NaiveModuliObject i R) (hu : w ≫ S'.c = S'.pt s u) (hv : w ≫ a ≫ S.c = S.pt s v) {A : Type} [CommRing A]
    (y : Sp A ⟶ S'.X) [IsOpenImmersion y] (r : A →+* R) (e : spm r ≫ y = w) : ∃ φ ψ, X.Good w s u v φ ψ := by
  have tl := X.tl
  obtain ⟨sA, hsA⟩ := exists_ringHom_spm_eq (y ≫ S'.f)
  obtain ⟨uA, huA⟩ := S'.pt_surj sA (y ≫ S'.c) (by rw [Category.assoc]; exact hsA.symm)
  obtain ⟨vA, hvA⟩ := S.pt_surj sA (y ≫ a ≫ S.c) (by
    rw [hsA, ← X.ha.1]; simp only [Sh.f, Category.assoc])
  obtain ⟨φA, ψA, P⟩ := X.pkg y sA uA vA huA.symm hvA.symm
  have es : r.comp sA = s := specMap_injective₇ (by
    rw [Cl.specMap_comp_eq₁₃, hsA, ← Category.assoc, e, Sh.f, ← Category.assoc, hu, S'.pt_over])
  obtain ⟨g₁, h₁⟩ := exists_levelBaseChange_of_pt_eq tl.ob S'.toMod sA uA u (τ := r) (by
    rw [es, ← hu, huA, ← e, Category.assoc])
  obtain ⟨g₂, h₂⟩ := exists_levelBaseChange_of_pt_eq tl.ob S.toMod sA vA v (τ := r) (by
    rw [es, ← hv, hvA, ← e]; simp only [Category.assoc])
  obtain ⟨β, hβ⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ h₁.b.bc h₂.b.bc
  obtain ⟨β', hβ'⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ h₂.b.bc h₁.b.bc
  exact ⟨β φA, β' ψA, A, _, y, inferInstance, r, sA, uA, vA, φA, ψA, g₁, g₂, e, es, huA.symm, hvA.symm, P, h₁, h₂,
    (hβ φA).1, (hβ' ψA).1⟩

theorem FiniteEtaleCoverData.good_down (X : FiniteEtaleCoverData S S' δ a M hM) {w : Sp T ⟶ S'.X} {s : K →+* T} {u : NaiveModuliObject i' T} {v : NaiveModuliObject i T}
    {φ : Hom u.X v.X} {ψ : Hom v.X u.X} (G : X.Good w s u v φ ψ) {u' : NaiveModuliObject i' T'} {v' : NaiveModuliObject i T'} {b c}
    {φ' : Hom u'.X v'.X} {ψ' : Hom v'.X u'.X} (hu : NaiveObjectBaseChange τ u u' b) (hv : NaiveObjectBaseChange τ v v' c) (e : Hom.m φ' ≫ c = b ≫ Hom.m φ)
    (e' : Hom.m ψ' ≫ b = c ≫ Hom.m ψ) : X.Good (spm τ ≫ w) (τ.comp s) u' v' φ' ψ' := by
  obtain ⟨A, _, y, _, r, sA, uA, vA, φA, ψA, g₁, g₂, e₀, es, h₁, h₂, P, l₁, l₂, b₁, b₂⟩ := G
  exact ⟨A, _, y, inferInstance, τ.comp r, sA, uA, vA, φA, ψA, b ≫ g₁, c ≫ g₂, by rw [Cl.specMap_comp_eq₁₃, Category.assoc, e₀],
    by rw [← es]; rfl, h₁, h₂, P, l₁.comp hu rfl, l₂.comp hv rfl, by rw [reassoc_of% e, b₁, Category.assoc],
    by rw [reassoc_of% e', b₂, Category.assoc]⟩

theorem hom_eq_of_baseChange_triangle₂ (bcH : HomBaseChange) {g₁ g₂ : ℕ} {A B : Type} [CommRing A] [CommRing B] {r : A →+* T}
    {X₁ : AbS A g₁} {Y₁ : AbS A g₂} {X : AbS T g₁} {Y : AbS T g₂} {XB : AbS B g₁} {YB : AbS B g₂} {b c cB dB d₁ d₂}
    (hX : IsBC r X₁ X b) (hY : IsBC r Y₁ Y c) (e₁ : d₁ ≫ cB = b) (e₂ : d₂ ≫ dB = c) {Φ₁ : Hom X₁ Y₁} {ΦB : Hom XB YB}
    {Φ Θ : Hom X Y} (h₁ : Hom.m Φ ≫ c = b ≫ Hom.m Φ₁) (h₂ : Hom.m ΦB ≫ dB = cB ≫ Hom.m Φ₁)
    (h₃ : Hom.m Θ ≫ d₂ = d₁ ≫ Hom.m ΦB) : Φ = Θ :=
  baseChange_hom_unique₂ bcH hX hY h₁ (by rw [← e₂, reassoc_of% h₃, h₂, reassoc_of% e₁])

theorem FiniteEtaleCoverData.good_pair_unique (X : FiniteEtaleCoverData S S' δ a M hM) {R : Type} [CommRing R] {w : Sp R ⟶ S'.X} {s : K →+* R} {u : NaiveModuliObject i' R}
    {v : NaiveModuliObject i R} {φ φ' : Hom u.X v.X} {ψ ψ' : Hom v.X u.X} (G : X.Good w s u v φ ψ) (G' : X.Good w s u v φ' ψ') :
    φ = φ' ∧ ψ = ψ' := by
  have tl := X.tl
  obtain ⟨A₁, _, y₁, _, r₁, s₁, u₁, v₁, φ₁, ψ₁, g₁, g₂, e₁, es₁, hu₁, hv₁, P₁, l₁, l₂, b₁, b₂⟩ := G
  obtain ⟨A₂, _, y₂, _, r₂, s₂, u₂, v₂, φ₂, ψ₂, g₁', g₂', e₂, es₂, hu₂, hv₂, P₂, l₁', l₂', b₁', b₂'⟩ := G'
  have := S'.red
  have := (HeckeLevelMaps.shimuraModel_locallyOfFiniteType_and_isSeparated S').1
  have := (HeckeLevelMaps.shimuraModel_locallyOfFiniteType_and_isSeparated S').2
  have : IsLocallyNoetherian S'.X := _root_.UnitaryShimuraModels.HeckeMaps.noeth S'.f
  have f₁ : y₁ ≫ S'.f = spm s₁ := by rw [← Category.assoc, hu₁, S'.pt_over]
  have f₂ : y₂ ≫ S'.f = spm s₂ := by rw [← Category.assoc, hu₂, S'.pt_over]
  have : IsAffineHom (y₂ ≫ S'.f) := by rw [f₂]; infer_instance
  have : IsAffineHom y₂ := IsAffineHom.of_comp y₂ S'.f
  have : IsAffine (pullback y₁ y₂) := isAffine_of_isAffineHom (pullback.fst y₁ y₂)
  obtain ⟨B, _, ⟨e⟩⟩ := _root_.UnitaryShimuraModels.Md.aff_iso (pullback y₁ y₂)
  obtain ⟨ρ₁, hρ₁⟩ := exists_ringHom_spm_eq (e.hom ≫ pullback.fst _ _)
  obtain ⟨ρ₂, hρ₂⟩ := exists_ringHom_spm_eq (e.hom ≫ pullback.snd _ _)
  obtain ⟨κ, hκ⟩ := exists_ringHom_spm_eq (pullback.lift (spm r₁) (spm r₂) (e₁.trans e₂.symm) ≫ e.inv)
  have k₁ : κ.comp ρ₁ = r₁ := specMap_injective₇ (by rw [Cl.specMap_comp_eq₁₃, hκ, hρ₁]; simp; exact pullback.lift_fst _ _ _)
  have k₂ : κ.comp ρ₂ = r₂ := specMap_injective₇ (by rw [Cl.specMap_comp_eq₁₃, hκ, hρ₂]; simp; exact pullback.lift_snd _ _ _)
  have ey : spm ρ₁ ≫ y₁ = spm ρ₂ ≫ y₂ := by rw [hρ₁, hρ₂, Category.assoc, Category.assoc, pullback.condition]
  have : IsOpenImmersion (spm ρ₁ ≫ y₁) := by rw [hρ₁]; infer_instance
  have : IsNoetherianRing B := noeth_of (spm ρ₁ ≫ y₁)
  have : IsReduced (Sp B) := isReduced_of_isOpenImmersion (spm ρ₁ ≫ y₁)
  have : _root_.IsReduced B := (affine_isReduced_iff _).1 this
  have es : ρ₂.comp s₂ = ρ₁.comp s₁ := specMap_injective₇ (by
    rw [Cl.specMap_comp_eq₁₃, Cl.specMap_comp_eq₁₃, ← f₁, ← f₂, reassoc_of% ey])
  obtain ⟨uB, c₁, hc₁⟩ := (tl.ob k D A₁ B ρ₁).1 _ u₁
  obtain ⟨vB, d₁, hd₁⟩ := (tl.ob k D A₁ B ρ₁).1 _ v₁
  have pu₁ := S'.pt_bc s₁ ρ₁ u₁ uB c₁ hc₁
  have pv₁ := S.pt_bc s₁ ρ₁ v₁ vB d₁ hd₁
  have pu₂ : S'.pt (ρ₂.comp s₂) uB = spm ρ₂ ≫ S'.pt s₂ u₂ := by rw [es, pu₁, ← hu₁, ← hu₂, reassoc_of% ey]
  have pv₂ : S.pt (ρ₂.comp s₂) vB = spm ρ₂ ≫ S.pt s₂ v₂ := by rw [es, pv₁, ← hv₁, ← hv₂, reassoc_of% ey]
  obtain ⟨c₂, hc₂⟩ := exists_levelBaseChange_of_pt_eq tl.ob S'.toMod s₂ u₂ uB pu₂
  obtain ⟨d₂, hd₂⟩ := exists_levelBaseChange_of_pt_eq tl.ob S.toMod s₂ v₂ vB pv₂
  have Nc₁ := levelBaseChange_of_obj_baseChange hc₁
  have Nd₁ := levelBaseChange_of_obj_baseChange hd₁
  obtain ⟨β₁, hβ₁⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ Nc₁.b.bc Nd₁.b.bc
  obtain ⟨β₂, hβ₂⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hc₂.b.bc hd₂.b.bc
  obtain ⟨γ₁, hγ₁⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ Nd₁.b.bc Nc₁.b.bc
  obtain ⟨γ₂, hγ₂⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hd₂.b.bc hc₂.b.bc
  have Q₁ := FiniteEtaleCoverData.IsogenyPairConditions.down X P₁ (levelBaseChange_of_naiveBaseChange Nc₁) (levelBaseChange_of_naiveBaseChange Nd₁) pu₁ pv₁ (hβ₁ φ₁).1 (hγ₁ ψ₁).1
  have Q₂ := FiniteEtaleCoverData.IsogenyPairConditions.down X P₂ (levelBaseChange_of_naiveBaseChange hc₂) (levelBaseChange_of_naiveBaseChange hd₂) pu₂ pv₂ (hβ₂ φ₂).1 (hγ₂ ψ₂).1
  rw [es] at Q₂
  have hB₁ : (spm ρ₁ ≫ y₁) ≫ S'.c = S'.pt (ρ₁.comp s₁) uB := by rw [pu₁, ← hu₁, Category.assoc]
  have hB₂ : (spm ρ₁ ≫ y₁) ≫ a ≫ S.c = S.pt (ρ₁.comp s₁) vB := by rw [pv₁, ← hv₁, Category.assoc]
  have eφ : β₁ φ₁ = β₂ φ₂ := X.scaledRelativeIsogeny_unique _ _ hB₁ hB₂ Q₁.2.2.2.2 Q₂.2.2.2.2
  obtain ⟨i1, -⟩ := tl.isog B _ _ _ _ _ _ (Nat.mul_pos hM hM) Q₁.2.2.1
  have eψ : γ₁ ψ₁ = γ₂ ψ₂ := (tl.fac B _ _ _ _ _ _ (β₁ φ₁) (Hom.comp (γ₁ ψ₁) (β₁ φ₁)) i1
    fun _ _ _ x hx => by rw [Hom.comp_app, hx, map_zero]).unique rfl (by rw [eφ, Q₂.2.2.1, ← Q₁.2.2.1, eφ])
  obtain ⟨t₁, et₁, ht₁⟩ := Nc₁.b.cancel (ψ := κ) l₁.b k₁
  obtain ⟨t₂, et₂, ht₂⟩ := hc₂.b.cancel (ψ := κ) l₁'.b k₂
  obtain ⟨t₃, et₃, ht₃⟩ := Nd₁.b.cancel (ψ := κ) l₂.b k₁
  obtain ⟨t₄, et₄, ht₄⟩ := hd₂.b.cancel (ψ := κ) l₂'.b k₂
  obtain rfl : t₁ = t₂ := ht₁.uniq i'.hn (isUnit_natCast_of_pos₂ s _ (by have := i'.hn; omega)) ht₂
  obtain rfl : t₃ = t₄ := ht₃.uniq i.hn (isUnit_natCast_of_pos₂ s _ (by have := i.hn; omega)) ht₄
  obtain ⟨ζ, hζ⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ ht₁.bc ht₃.bc
  obtain ⟨ζ', hζ'⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ ht₃.bc ht₁.bc
  refine ⟨?_, ?_⟩
  · rw [hom_eq_of_baseChange_triangle₂ tl.bcH l₁.b.bc l₂.b.bc et₁ et₃ b₁ (hβ₁ φ₁).1 (hζ _).1,
      hom_eq_of_baseChange_triangle₂ tl.bcH l₁'.b.bc l₂'.b.bc et₂ et₄ b₁' (hβ₂ φ₂).1 (hζ _).1, eφ]
  · rw [hom_eq_of_baseChange_triangle₂ tl.bcH l₂.b.bc l₁.b.bc et₃ et₁ b₂ (hγ₁ ψ₁).1 (hζ' _).1,
      hom_eq_of_baseChange_triangle₂ tl.bcH l₂'.b.bc l₁'.b.bc et₄ et₂ b₂' (hγ₂ ψ₂).1 (hζ' _).1, eψ]
end IwahoriModel.SG.IsogenyThroughLevelPoints
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace IwahoriModel.SG.IsogenyThroughLevelPoints
open _root_.UnitaryShimuraModels
open _root_.IwahoriModel.SG.Hf
open _root_.UnitaryShimuraModels.Hf hiding Cond Full IsLocalBaseChange Par Pn ExtraTorsionCombination Qc_tors cL cond_desc cond_of_rel eta_Qc ex_c full_of_adm full_of_sh g_nsmul nsmul_inv sec_app yv exists_sub_mem_lattice_of_nsmul_mem
open _root_.IwahoriModel.SG.Lvc
open _root_.UnitaryShimuraModels.Lvc hiding Mid kernelEq_of_admissible exists_level_of_admissible den_one eta_eq eta_tors exists_twist mem_polarisationKernel_marking_iff₂ torsion_of_mem_polarisationKernel₂ iso_iff_mid kottwitzCondition_of_iso₃ admissible_of_level mid_rel nsmul_inv rel_mid sim_one t_pos
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} {M : ℕ} {hM : 0 < M} {K : Type} [Field K]
  [CharZero K] {s₀ : 𝓞 k →+* K} {δ : D.G}
open _root_.IwahoriModel.SG.Md
open _root_.UnitaryShimuraModels.Md (Ch cov affineChart_exists_glue fr)
variable {S : Sh i s₀} {S' : Sh i' s₀} {a : S'.X ⟶ S.X}
variable {T : Type} [CommRing T] {Y : SmallScheme₄} {x : Sp T ⟶ Y} (tl : HeckeInputs) (c : ∀ p, Ch x p ⊤) {j j' : Lev D}
  {u : NaiveModuliObject j T} {v : NaiveModuliObject j' T} {up : ∀ p, NaiveModuliObject j (c p).C} {vp : ∀ p, NaiveModuliObject j' (c p).C} {a₁ : ∀ p, (up p).X.A ⟶ u.X.A}
  {a₂ : ∀ p, (vp p).X.A ⟶ v.X.A}
include tl

theorem ext_gen (h₁ : ∀ p, NaiveObjectBaseChange (c p).φ u (up p) (a₁ p)) (h₂ : ∀ p, NaiveObjectBaseChange (c p).φ v (vp p) (a₂ p)) {Φ₁ Φ₂ : Hom u.X v.X}
    {Φ : ∀ p, Hom (up p).X (vp p).X} (e₁ : ∀ p, Hom.m (Φ p) ≫ a₂ p = a₁ p ≫ Hom.m Φ₁)
    (e₂ : ∀ p, Hom.m (Φ p) ≫ a₂ p = a₁ p ≫ Hom.m Φ₂) : Φ₁ = Φ₂ := by
  obtain ⟨h⟩ := exists_homScheme u.X v.X _ u.u.pol_isInvertible u.u.pol_veryAmple _ v.u.pol_isInvertible
    v.u.pol_veryAmple
  obtain ⟨z₁, hz₁⟩ := h.r3 (isBaseChange_refl _) (isBaseChange_refl _) Φ₁
  obtain ⟨z₂, hz₂⟩ := h.r3 (isBaseChange_refl _) (isBaseChange_refl _) Φ₂
  refine (h.r4 (isBaseChange_refl _) (isBaseChange_refl _) hz₁ hz₂).1 ((cov c).hom_ext _ _ fun p => ?_)
  have r₁ : h.Rep (c p).φ (spm (c p).φ ≫ z₁) (a₁ p) (a₂ p) (Φ p) := by
    simpa using h.r5 (isBaseChange_refl _) (h₁ p).b.bc (e₁ p) hz₁
  have r₂ : h.Rep (c p).φ (spm (c p).φ ≫ z₂) (a₁ p) (a₂ p) (Φ p) := by
    simpa using h.r5 (isBaseChange_refl _) (h₁ p).b.bc (e₂ p) hz₂
  exact (h.r4 (h₁ p).b.bc (h₂ p).b.bc r₁ r₂).2 rfl

theorem glue_gen (h₁ : ∀ p, NaiveObjectBaseChange (c p).φ u (up p) (a₁ p)) (h₂ : ∀ p, NaiveObjectBaseChange (c p).φ v (vp p) (a₂ p))
    (Φ : ∀ p, Hom (up p).X (vp p).X)
    (H : ∀ p q (C : Type) [CommRing C] (α : (c p).C →+* C) (β : (c q).C →+* C) (u' : NaiveModuliObject j C) (v' : NaiveModuliObject j' C) (b b' d d')
      (Φα Φβ : Hom u'.X v'.X), spm α ≫ spm (c p).φ = spm β ≫ spm (c q).φ → NaiveObjectBaseChange α (up p) u' b → NaiveObjectBaseChange β (up q) u' b' →
      NaiveObjectBaseChange α (vp p) v' d → NaiveObjectBaseChange β (vp q) v' d' → Hom.m Φα ≫ d = b ≫ Hom.m (Φ p) → Hom.m Φβ ≫ d' = b' ≫ Hom.m (Φ q) →
      Φα = Φβ) : ∃ Φ₀ : Hom u.X v.X, ∀ p, Hom.m (Φ p) ≫ a₂ p = a₁ p ≫ Hom.m Φ₀ := by
  obtain ⟨h⟩ := exists_homScheme u.X v.X _ u.u.pol_isInvertible u.u.pol_veryAmple _ v.u.pol_isInvertible
    v.u.pol_veryAmple
  choose z hz using fun p => h.r3 (h₁ p).b.bc (h₂ p).b.bc (Φ p)
  obtain ⟨n, hn⟩ := affineChart_exists_glue c z fun p q C _ α β e => by
    have eτ : β.comp (c q).φ = α.comp (c p).φ := specMap_injective₇ (by rw [Cl.specMap_comp_eq₁₃, Cl.specMap_comp_eq₁₃, e])
    obtain ⟨u', b₀, hb₀⟩ := (tl.ob k D T C (α.comp (c p).φ)).1 _ u
    obtain ⟨v', d₀, hd₀⟩ := (tl.ob k D T C (α.comp (c p).φ)).1 _ v
    obtain ⟨b, hb, eb⟩ := levelBaseChange_factor (levelBaseChange_of_obj_baseChange hb₀) (h₁ p)
    obtain ⟨d, hd, ed⟩ := levelBaseChange_factor (levelBaseChange_of_obj_baseChange hd₀) (h₂ p)
    obtain ⟨b', hb', eb'⟩ := levelBaseChange_factor (eτ ▸ levelBaseChange_of_obj_baseChange hb₀ : NaiveObjectBaseChange (β.comp (c q).φ) u u' b₀) (h₁ q)
    obtain ⟨d', hd', ed'⟩ := levelBaseChange_factor (eτ ▸ levelBaseChange_of_obj_baseChange hd₀ : NaiveObjectBaseChange (β.comp (c q).φ) v v' d₀) (h₂ q)
    obtain ⟨κ, hκ⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hb.b.bc hd.b.bc
    obtain ⟨κ', hκ'⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hb'.b.bc hd'.b.bc
    have E := H p q C α β u' v' b b' d d' _ _ e hb hb' hd hd' (hκ (Φ p)).1 (hκ' (Φ q)).1
    have ra := h.r5 (h₁ p).b.bc hb.b.bc (hκ (Φ p)).1 (hz p)
    have rb := h.r5 (h₁ q).b.bc hb'.b.bc (hκ' (Φ q)).1 (hz q)
    rw [eb, ed] at ra
    rw [eb', ed', eτ] at rb
    exact (h.r4 (levelBaseChange_of_obj_baseChange hb₀).b.bc (levelBaseChange_of_obj_baseChange hd₀).b.bc ra rb).2 E
  have hs : n ≫ h.π = spm (RingHom.id T) := (cov c).hom_ext _ _ fun p => by
    change spm (c p).φ ≫ _ = spm (c p).φ ≫ _
    rw [reassoc_of% (hn p), h.ovr (hz p), specMap_ringHom_id₅, Category.comp_id]
  obtain ⟨Φ₀, r⟩ := h.r2 (isBaseChange_refl _) (isBaseChange_refl _) n hs
  refine ⟨Φ₀, fun p => ?_⟩
  obtain ⟨κ, hκ⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ (h₁ p).b.bc (h₂ p).b.bc
  have r' := h.r5 (isBaseChange_refl _) (h₁ p).b.bc (hκ Φ₀).1 r
  rw [hn, Category.comp_id, Category.comp_id] at r'
  have := (h.r4 (h₁ p).b.bc (h₂ p).b.bc r' (hz p)).1 rfl
  rw [← this]
  exact (hκ Φ₀).1

theorem lin_up (h₁ : ∀ p, NaiveObjectBaseChange (c p).φ u (up p) (a₁ p)) (h₂ : ∀ p, NaiveObjectBaseChange (c p).φ v (vp p) (a₂ p)) {φ₀ : Hom u.X v.X}
    {φ : ∀ p, Hom (up p).X (vp p).X} (e : ∀ p, Hom.m (φ p) ≫ a₂ p = a₁ p ≫ Hom.m φ₀)
    (H : ∀ p, IsOrderLinearHom (up p).ι (vp p).ι (φ p)) : IsOrderLinearHom u.ι v.ι φ₀ := fun b => by
  refine ext_gen tl c h₁ h₂ (Φ := fun p => Hom.comp (φ p) (End.h ((up p).ι b))) (fun p => ?_) (fun p => ?_)
  · have := (levelBaseChange_of_naiveBaseChange (h₁ p)).lin b
    simp only [Hom.comp_m, Category.assoc] at this ⊢
    rw [e, reassoc_of% this]
  · have l := congrArg Hom.m (H p b)
    have := (levelBaseChange_of_naiveBaseChange (h₂ p)).lin b
    simp only [Hom.comp_m, Category.assoc] at l this ⊢
    rw [reassoc_of% l, this, reassoc_of% (e p)]

theorem comp_up (h₁ : ∀ p, NaiveObjectBaseChange (c p).φ u (up p) (a₁ p)) {φ₀ : Hom u.X v.X}
    {ψ₀ : Hom v.X u.X} {φ : ∀ p, Hom (up p).X (vp p).X} {ψ : ∀ p, Hom (vp p).X (up p).X} (n : ℕ)
    (e : ∀ p, Hom.m (φ p) ≫ a₂ p = a₁ p ≫ Hom.m φ₀) (e' : ∀ p, Hom.m (ψ p) ≫ a₁ p = a₂ p ≫ Hom.m ψ₀)
    (H : ∀ p, Hom.comp (ψ p) (φ p) = n • Hom.id _) : Hom.comp ψ₀ φ₀ = n • Hom.id _ := by
  refine ext_gen tl c h₁ h₁ (Φ := fun p => Hom.comp (ψ p) (φ p)) (fun p => ?_) (fun p => ?_)
  · simp only [Hom.comp_m, Category.assoc]
    rw [e', reassoc_of% (e p)]
  · obtain ⟨κ, hκ⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ (h₁ p).b.bc (h₁ p).b.bc
    have e1 : κ (Hom.id _) = Hom.id _ := ((hκ _).2 _ (by
      change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
      simp)).symm
    rw [H, ← e1, ← map_nsmul]
    exact (hκ _).1
end IwahoriModel.SG.IsogenyThroughLevelPoints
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
namespace LevelQuotientFiniteness

theorem fin_of {G Δ : Type} [Group G] [Group Δ] (H : Subgroup G) [H.FiniteIndex] (π : G →* Δ)
    (hs : Function.Surjective π) (hk : ∀ a, π a = 1 ↔ a ∈ H) : Finite Δ := by
  have e : π.ker = H := Subgroup.ext fun a => by rw [MonoidHom.mem_ker, hk]
  have : π.ker.FiniteIndex := e ▸ inferInstance
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective π hs).toEquiv

theorem fin_lev (hLF : LevFin) {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} (h : i'.K ≤ i.K)
    {Δ : Type} [Group Δ] (π : i.K →* Δ) (hs : Function.Surjective π) (hk : ∀ a, π a = 1 ↔ a.1 ∈ i'.K) :
    Finite Δ :=
  haveI := hLF k D i i' h
  fin_of (i'.K.subgroupOf i.K) π hs fun a => by rw [hk, Subgroup.mem_subgroupOf]

end LevelQuotientFiniteness
open LevelQuotientFiniteness

theorem correspondence_existence_holds (hHR : HeckeR) (hGA : GalAct) (ob : ObjectBaseChange₂) (hTG : ThetaGlob) (hSu : HeckeMapSurjective) (hCR : HeckeCompR)
    (hLF : LevFin) : CorEx := by
  intro k _ _ D i i' i'' δ R _ _ _ s₀ S S' S'' ω o l hinj hok hok' hfullLevelValid hm hm' hm'' h1 h2 hn1 hn2 hd1 hd2 hMδ hsm hsm' hsm'' hord
  have c1 : ∀ a ∈ i'.K, (1 : D.G)⁻¹ * a * 1 ∈ i.K := fun a ha => by simpa using h1 ha
  have c3 : ∀ a ∈ i''.K, δ⁻¹⁻¹ * a * δ⁻¹ ∈ i'.K := fun a ha => by simpa using hd2 a ha
  have c4 : ∀ a ∈ i''.K, (1 : D.G)⁻¹ * a * 1 ∈ i.K := fun a ha => by simpa using h1 (h2 ha)
  have a1 : ∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • (1 : D.G) • y ∈ D.Λ ∧ M • (1 : D.G)⁻¹ • y ∈ D.Λ :=
    ⟨1, Nat.one_pos, by simp, fun y hy => by simp [hy]⟩
  have ainv : ∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ⁻¹ • y ∈ D.Λ ∧ M • δ⁻¹⁻¹ • y ∈ D.Λ := by
    obtain ⟨M, hM0, hMu, hMl⟩ := hMδ
    exact ⟨M, hM0, hMu, fun y hy => ⟨(hMl y hy).2, by simpa using (hMl y hy).1⟩⟩
  obtain ⟨p₁, f₁, fin₁, et₁, pt₁, -⟩ := hHR k D i i' 1 R s₀ S S' hinj hok hok' c1 (Or.inl inferInstance) hm hm' hsm hsm' a1
  obtain ⟨p₂, f₂, fin₂, et₂, pt₂, -⟩ := hHR k D i i' δ R s₀ S S' hinj hok hok' hd1 (Or.inl inferInstance) hm hm' hsm hsm' hMδ
  obtain ⟨q, fq, isFinite_q, etale_q₂, ptq, -⟩ := hHR k D i' i'' δ⁻¹ R s₀ S' S'' hinj hok' hfullLevelValid c3 (Or.inl inferInstance) hm' hm'' hsm' hsm'' ainv
  obtain ⟨c, fc, -, -, ptc, -⟩ := hHR k D i i'' 1 R s₀ S S'' hinj hok hfullLevelValid c4 (Or.inl inferInstance) hm hm'' hsm hsm'' a1
  have hp₁ : HeckePointDescription S S' 1 p₁ := ⟨f₁, pt₁⟩
  have hp₂ : HeckePointDescription S S' δ p₂ := ⟨f₂, pt₂⟩
  have hq : HeckePointDescription S' S'' δ⁻¹ q := ⟨fq, ptq⟩
  have hqc : q ≫ p₂ = c := hCR k D R s₀ i'' i' i S'' S' S δ⁻¹ δ 1 q p₂ c hinj hfullLevelValid hok' hok hq hp₂ ⟨fc, ptc⟩
    (by simp [one_mem])
  have surjective_fst₂ := hSu k D i i' 1 R s₀ S S' p₁ hinj hok hok' hm hm' c1 fin₁ et₁ hp₁
  have surjective_snd := hSu k D i i' δ R s₀ S S' p₂ hinj hok hok' hm hm' hd1 fin₂ et₂ hp₂
  have surjective_q₂ := hSu k D i' i'' δ⁻¹ R s₀ S' S'' q hinj hok' hfullLevelValid hm' hm'' c3 isFinite_q etale_q₂ hq
  obtain ⟨Δ, _, π, σ, πs, πk, gal, hσ⟩ := hGA k D i i' R s₀ S S' p₁ hinj hok hok' hm hm' hsm hsm' h1 hn1 hp₁
  obtain ⟨Γ', _, π', σ', πs', πk', gal', -⟩ := hGA k D i i'' R s₀ S S'' (q ≫ p₂) hinj hok hfullLevelValid hm hm'' hsm hsm''
    (h2.trans h1) hn2 (hqc ▸ ⟨fc, ptc⟩)
  have finΔ := fin_lev hLF h1 π πs πk
  have finΓ := fin_lev hLF (h2.trans h1) π' πs' πk'
  obtain ⟨θ, cL, cR, dU, rel⟩ := hTG k D i i' δ R s₀ S S' ω o p₁ p₂ hinj hok hok' hm hm' hsm hsm' h1 hd1 hp₁ hp₂ hMδ
  let Δ' : Subgroup Δ := (i.K.comap ((MulAut.conj δ⁻¹).toMonoidHom.comp i.K.subtype)).map π
  have inv₂ : ∀ d ∈ Δ', σ d ≫ p₂ = p₂ := by
    rintro _ ⟨a, ha, rfl⟩
    have ha' : δ⁻¹ * a.1 * δ ∈ i.K := by simpa using ha
    refine hCR k D R s₀ i' i' i S' S' S a.1⁻¹ δ δ (σ (π a)) p₂ p₂ hinj hok' hok' hok (hσ a) hp₂ hp₂ ?_
    simpa [mul_assoc] using i.K.inv_mem ha'
  let C : UniformisedCompactification.Cor l S.f ω :=
    { Y := S'.X, p₁ := p₁, p₂ := p₂, ov := by rw [f₂, f₁], fin₁ := fin₁, et₁ := et₁, fin₂ := fin₂, et₂ := et₂,
      surjective_fst₂ := surjective_fst₂, surjective_snd := surjective_snd, Δ := Δ, finΔ := finΔ, σ := σ, gal := gal, Δ' := Δ', inv₂ := inv₂,
      Y' := S''.X, q := q, isFinite_q := isFinite_q, etale_q₂ := etale_q₂, surjective_q₂ := surjective_q₂, Γ := Γ', finΓ := finΓ, σ' := σ', gal' := gal',
      ord := hord Γ' π' πs' πk', θ := θ, θ₁ := cL, θ₂ := cR }
  refine ⟨C, Iso.refl _, π, ?_, ?_, πs, πk, fun a => ?_, fun a ha => ⟨a, by simpa using ha, rfl⟩, ?_, rel, ?_⟩
  · show HeckePointDescription S S' 1 (𝟙 S'.X ≫ p₁); rw [Category.id_comp]; exact hp₁
  · show HeckePointDescription S S' δ (𝟙 S'.X ≫ p₂); rw [Category.id_comp]; exact hp₂
  · show HeckePointDescription S' S' (a.1⁻¹) (𝟙 S'.X ≫ σ (π a) ≫ 𝟙 S'.X); rw [Category.id_comp, Category.comp_id]; exact hσ a
  · intro T _ y a a' h φ₁ φ₂ v₁ v₂ e₁ e₂ g₁ g₂ b₁ b₂ x₁ x₂ u₁ u₂ t₁ t₂
    obtain ⟨φ, -, -, Dφ, N, k₁, -, -, k₄, k₅, k₆⟩ := dU T y a a' h φ₁ φ₂ v₁ v₂ e₁ e₂ g₁ g₂ b₁ b₂ x₁ x₂ u₁ u₂ t₁ t₂
    exact ⟨φ, Dφ, N, k₁, k₄, k₅, k₆⟩
  · intro ℓ κ _ _ ρ Z h b s hp hκ _ _ _ hsv T _ y z₁ z₂ q₁ q₂ _ a a' h₁ h₂ h₃
    exact HasseInvariantCharts.compat ob hok.2.2 o dU hp hκ h b s hsv T y z₁ z₂ q₁ q₂ a a' h₁ h₂ h₃
end IwahoriModel.SG
end
end
