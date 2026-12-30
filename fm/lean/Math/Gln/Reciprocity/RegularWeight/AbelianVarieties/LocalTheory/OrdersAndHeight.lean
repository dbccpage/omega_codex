import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.PreimageOrder
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.KernelOrderDegree
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HomomorphismBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option linter.style.haveILetI false
noncomputable section
namespace IwahoriModel.OrderAtPlaceMultiplicativity
open _root_.MiddleDegreeVanishing.PreimageOrderFiniteFlat (ord_pre_field)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteSubgroupOrder _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.KernelSplittingProjector

theorem ord_pos {R : Type} [Field R] {g : ℕ} {X : AbS R g} {S : PointSubfunctor X} {d : ℕ} (h0 : S R 0)
    (h : Ord X S d) : 0 < d := by
  obtain ⟨𝒯, _, _, x₀, hf, hfr, rk, r⟩ := h
  obtain ⟨u, _⟩ := ((r R 0).1).1 h0
  haveI : Nontrivial 𝒯 := u.toRingHom.domain_nontrivial
  haveI := hf
  haveI := hfr
  rw [← rk]; exact Module.finrank_pos

variable {O : Type} [CommRing O] [StarRing O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W)

section field
variable {κ : Type} [Field κ] {g : ℕ}

theorem mult_field (w : W) {X Y Z : AbelianSchemeWithAction O κ g} {f : Hom X.X Y.X} {f' : Hom Y.X Z.X} (hf : IsLinearQuasiInvertible f) (hf' : IsLinearQuasiInvertible f')
    {N₁ N₂ N₃ : ℕ} (h₁ : Ord X.X (L.KernelAtPlace w f) N₁) (h₂ : Ord Y.X (L.KernelAtPlace w f') N₂)
    (h₃ : Ord X.X (L.KernelAtPlace w (Hom.comp f' f)) N₃) : N₃ = N₁ * N₂ := by
  obtain ⟨ψ, m, hm, hψ⟩ := hf.2
  obtain ⟨ψ', m', hm', hψ'⟩ := hf'.2
  obtain ⟨ψ'', m'', hm'', hψ''⟩ := (q_comp hf hf').2
  have hn : 0 < m'' * m' := Nat.mul_pos hm'' hm'
  obtain ⟨c, hc⟩ := exists_proj L w hn
  obtain ⟨e, he⟩ := hc.sq
  have e2 : (1 - c) * (1 - c) - (1 - c) = e * (m'' * m' : ℕ) := by linear_combination he
  have hk : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T), Hom.app (Hom.comp f' f) _ x = 0 → (m'' * m') • x = 0 :=
    fun T _ _ x hx => by rw [mul_comm, mul_smul, ker_kill hψ'' T x hx, smul_zero]
  have hk' : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : Y.X.P T), Hom.app f' _ x = 0 → (m'' * m') • x = 0 :=
    fun T _ _ x hx => by rw [mul_smul, ker_kill hψ' T x hx, smul_zero]
  have hkf : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T), Hom.app f _ x = 0 → (m'' * m') • x = 0 :=
    fun T _ _ x hx => hk T x (by rw [Hom.comp_app, hx]; exact map_zero _)
  obtain ⟨H, hH⟩ := ord_fix hf hkf e2
  obtain ⟨D, hD⟩ := ord_ker hf
  have a1 := ker_split L hc hf.1 hkf hD h₁ hH
  obtain ⟨⟨f1, fl1, _⟩, _⟩ := isogOf_holds κ g X.X Y.X f ψ m hm hψ
  have hP := ord_pre_field X.X Y.X f D N₂ hD (L.KernelAtPlace w f') h₂
  have a2 := pre_split L hc hf.1 hk hk' hP h₃ hH
  have hH0 : 0 < H := ord_pos (S := KernelAwayFromPlace c f) ⟨map_zero _, map_zero _⟩ hH
  rw [a1] at a2
  apply Nat.eq_of_mul_eq_mul_right hH0
  rw [← a2]; ring

theorem pow_smul_eq_zero_of_primaryAt_of_not_dvd {R : Type} [CommRing R] {g : ℕ} {w : W} {X : AbelianSchemeWithAction O R g} {S : SmallScheme₄} {t : S ⟶ Sp R} {x : X.X.Pt t}
    {a m : ℕ} (hm : ¬ L.l ∣ m) (hp : L.IsPrimaryPoint X w x) (hx : (L.l ^ a * m) • x = 0) : L.l ^ a • x = 0 := by
  obtain ⟨j, h1, _⟩ := hp
  have c1 : Nat.Coprime (addOrderOf x) m :=
    Nat.Coprime.coprime_dvd_left (addOrderOf_dvd_of_nsmul_eq_zero h1)
      (((Nat.Prime.coprime_iff_not_dvd L.prime).2 hm).pow_left j)
  exact addOrderOf_dvd_iff_nsmul_eq_zero.1 (c1.dvd_of_dvd_mul_right (addOrderOf_dvd_of_nsmul_eq_zero hx))

theorem ord_tors {Ω : Type} [Field Ω] [IsAlgClosed Ω] (X : AbS Ω g) {M : ℕ} (hM : 0 < M) :
    Ord X (fun _ _ _ x => Hom.app (M • Hom.id X) _ x = 0) (M ^ (2 * g)) := by
  have hβ : End.h (M : End X) = M • Hom.id X := by
    show (M : End X) = _
    rw [← nsmul_one]; rfl
  obtain ⟨⟨f1, fl1, _⟩, _⟩ := isogOf_holds Ω g X X (End.h (M : End X)) (Hom.id X) M hM
    (by rw [hβ, Hom.id_comp])
  haveI := f1
  haveI := fl1
  have h := ord_ker_deg X (M : End X)
  have hd : X.L.endDegree (End.h (M : End X)).1 = M ^ (2 * g) := by
    rw [SpecialisationDegrees.natCast_end]
    have := SpecialisationDegrees.smooth_X X
    exact GoodReductionJacobian.RelativeGroupLaw.endDegree_nsmul_idPoint_eq_pow Ω X.f X.L X.comm X.bundle g M hM
  rw [hd, hβ] at h
  exact h

theorem dvd_field [IsDomain O] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (w : W) {X Y : AbelianSchemeWithAction O Ω g} {f : Hom X.X Y.X} (hf : IsLinearQuasiInvertible f) {N : ℕ}
    (h₁ : Ord X.X (L.KernelAtPlace w f) N) : ∃ d, N = L.l ^ d := by
  obtain ⟨hl, ψ, n, hn, hψ⟩ := id hf
  have q := q_flip hn hl hψ
  obtain ⟨N₂, h₂⟩ := exists_order_kernelAt L w q.1
  obtain ⟨N₃, h₃⟩ := exists_order_kernelAt L w (q_comp hf q.1)
  have e := mult_field L w hf q.1 h₁ h₂ h₃
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' L.l L.prime.ne_one
  have hpos : 0 < L.l ^ a := pow_pos L.prime.pos a
  have h₄ : Ord X.X (L.KernelAtPlace w (L.mul X a)) N₃ := by
    refine ord_congr X.X (fun T _ _ x => ?_) h₃
    show (Hom.app _ _ x = 0 ∧ _) ↔ (Hom.app _ _ x = 0 ∧ _)
    rw [hψ, Hom.app_nsmul_id, Hom.app_nsmul_id]
    refine ⟨fun h => ⟨pow_smul_eq_zero_of_primaryAt_of_not_dvd L hm h.2 h.1, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    rw [mul_comm, mul_smul, h.1, smul_zero]
  have hq : IsLinearQuasiInvertible (X := X) (Y := X) (L.mul X a) := ⟨IsogenyAtPlaceCancellation.mul_lin L X a, quasiInvertible_nsmul_id hpos⟩
  obtain ⟨c, hc⟩ := exists_proj L w hpos
  obtain ⟨e', he'⟩ := hc.sq
  have hk : ∀ (T : Type) [CommRing T] [Algebra Ω T] (x : X.X.P T), Hom.app (L.mul X a) _ x = 0 → L.l ^ a • x = 0 :=
    fun T _ _ x hx => by rwa [Hom.app_nsmul_id] at hx
  have e2 : (1 - c) * (1 - c) - (1 - c) = e' * (L.l ^ a : ℕ) := by linear_combination he'
  obtain ⟨H, hH⟩ := ord_fix hq hk e2
  have a1 := ker_split L hc (IsogenyAtPlaceCancellation.mul_lin L X a) hk (ord_tors X.X hpos) h₄ hH
  have hdvd : N ∣ L.l ^ (a * (2 * g)) := by
    rw [pow_mul, a1, e]
    exact Dvd.dvd.mul_right (Dvd.intro _ rfl) _
  obtain ⟨d, _, rfl⟩ := (Nat.dvd_prime_pow L.prime).1 hdvd
  exact ⟨d, rfl⟩
end field

section bc
variable {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ}

theorem ord_bc' [Algebra R R'] [Nontrivial R'] {X : AbS R g} {X' : AbS R' g} {gX : X'.A ⟶ X.A}
    (hb : PointBaseChange) (hX : IsBC (algebraMap R R') X X' gX) {S : PointSubfunctor X} {S' : PointSubfunctor X'}
    (hK : ∀ (T : Type) [CommRing T] [Algebra R T] [Algebra R' T] [IsScalarTower R R' T] (x : X'.P T),
      S' T x ↔ S T (bx hb hX T x)) {d : ℕ} (hO : Ord X S d) : Ord X' S' d := by
  obtain ⟨𝒯, _, _, x₀, hfin, hfree, hrank, hrep⟩ := hO
  haveI := hfin
  haveI := hfree
  let inR : 𝒯 →ₐ[R] R' ⊗[R] 𝒯 := Algebra.TensorProduct.includeRight
  obtain ⟨x₀', hx₀'⟩ := bx_surjective hb hX (R' ⊗[R] 𝒯) (P.map X inR x₀)
  refine ⟨R' ⊗[R] 𝒯, inferInstance, inferInstance, x₀', inferInstance, inferInstance, ?_, ?_⟩
  · haveI : Nontrivial R := (algebraMap R R').domain_nontrivial
    rw [Module.finrank_baseChange]; exact hrank
  · intro T _ _
    letI : Algebra R T := ((algebraMap R' T).comp (algebraMap R R')).toAlgebra
    haveI : IsScalarTower R R' T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have key : ∀ h' : R' ⊗[R] 𝒯 →ₐ[R'] T,
        bx hb hX T (P.map X' h' x₀') = P.map X ((h'.restrictScalars R).comp inR) x₀ := by
      intro h'; rw [algebraPointBaseChange_map, hx₀', pmap_comp]
    intro x
    constructor
    · rw [hK]
      constructor
      · intro hk
        obtain ⟨h, hh⟩ := ((hrep T _).1).1 hk
        refine ⟨Algebra.TensorProduct.lift (Algebra.ofId R' T) h (fun _ _ => Commute.all _ _),
          algebraPointBaseChange_injective hb hX T ?_⟩
        rw [key, ← hh]; congr 1; ext t; simp [inR]
      · rintro ⟨h', rfl⟩
        rw [key]; exact ((hrep T _).1).2 ⟨_, rfl⟩
    · intro h₁ h₂ e
      have e' := congrArg (bx hb hX T) e
      rw [key, key] at e'
      have e'' := (hrep T (0 : X.P T)).2 _ _ e'
      exact Algebra.TensorProduct.ext (Subsingleton.elim _ _) e''

theorem order_kernelAt_baseChange (σ : R →+* R') [Nontrivial R'] {X Y : AbelianSchemeWithAction O R g} {X' Y' : AbelianSchemeWithAction O R' g} {a : X'.X.A ⟶ X.X.A}
    {b : Y'.X.A ⟶ Y.X.A} (hX : IsActionBaseChange σ X X' a) (hY : IsActionBaseChange σ Y Y' b) {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X}
    (hf : Hom.m f' ≫ b = a ≫ Hom.m f) (w : W) {d : ℕ} (h : Ord X.X (L.KernelAtPlace w f) d) : Ord X'.X (L.KernelAtPlace w f') d := by
  letI : Algebra R R' := σ.toAlgebra
  have hX' : IsBC (algebraMap R R') X.X X'.X a := hX.bc
  have hY' : IsBC (algebraMap R R') Y.X Y'.X b := hY.bc
  refine ord_bc' bcPt_holds hX' (fun T _ _ _ _ x => ?_) h
  have e1 := app_algebraPointBaseChange bcPt_holds hX' hY' T f f' hf x
  have e2 : ∀ c, orderActionOnPoints X.i c (bx bcPt_holds hX' T x) = bx bcPt_holds hX' T (orderActionOnPoints X'.i c x) :=
    fun c => app_algebraPointBaseChange bcPt_holds hX' hX' T _ _ (hX.lin c) x
  have inj := algebraPointBaseChange_injective bcPt_holds hX' T
  have injY := algebraPointBaseChange_injective bcPt_holds hY' T
  constructor
  · rintro ⟨h1, n, h2, h3⟩
    exact ⟨by rw [e1, h1, map_zero], n, by rw [← map_nsmul, h2, map_zero], by rw [e2, h3, map_zero]⟩
  · rintro ⟨h1, n, h2, h3⟩
    exact ⟨injY (by rw [← e1, h1, map_zero]), n, inj (by rw [map_nsmul, h2, map_zero]), inj (by rw [← e2, h3, map_zero]) ⟩

theorem exists_isActionBaseChange (σ : R →+* R') (X : AbelianSchemeWithAction O R g) : ∃ (X' : AbelianSchemeWithAction O R' g) (a : X'.X.A ⟶ X.X.A), IsActionBaseChange σ X X' a := by
  obtain ⟨X', gA, hb⟩ := bcEx_holds R R' σ g X.X
  obtain ⟨e, he⟩ := Obj.exists_endRingHom_baseChange bcHom_holds hb
  exact ⟨⟨X', e.comp X.i⟩, gA, hb, fun b => he _⟩

theorem hom_ext_of_isActionBaseChange (σ : R →+* R') {X Y : AbelianSchemeWithAction O R g} {X' Y' : AbelianSchemeWithAction O R' g} {a : X'.X.A ⟶ X.X.A}
    {b : Y'.X.A ⟶ Y.X.A} (hX : IsActionBaseChange σ X X' a) (hY : IsActionBaseChange σ Y Y' b) {u : Hom X.X Y.X} {u₁ u₂ : Hom X'.X Y'.X}
    (h₁ : Hom.m u₁ ≫ b = a ≫ Hom.m u) (h₂ : Hom.m u₂ ≫ b = a ≫ Hom.m u) : u₁ = u₂ := by
  obtain ⟨B, hB⟩ := bcHom_holds R R' σ g g X.X X'.X a Y.X Y'.X b hX.bc hY.bc
  rw [(hB u).2 u₁ h₁, (hB u).2 u₂ h₂]

theorem exists_hom_of_isActionBaseChange (σ : R →+* R') {X Y : AbelianSchemeWithAction O R g} {X' Y' : AbelianSchemeWithAction O R' g} {a : X'.X.A ⟶ X.X.A}
    {b : Y'.X.A ⟶ Y.X.A} (hX : IsActionBaseChange σ X X' a) (hY : IsActionBaseChange σ Y Y' b) (u : Hom X.X Y.X) :
    ∃ u' : Hom X'.X Y'.X, Hom.m u' ≫ b = a ≫ Hom.m u := by
  obtain ⟨B, hB⟩ := bcHom_holds R R' σ g g X.X X'.X a Y.X Y'.X b hX.bc hY.bc
  exact ⟨B u, (hB u).1⟩

theorem hom_comp_commute_baseChange {X₁ X₂ X₃ : AbS R g} {Y₁ Y₂ Y₃ : AbS R' g} {a₁ : Y₁.A ⟶ X₁.A} {a₂ : Y₂.A ⟶ X₂.A} {a₃ : Y₃.A ⟶ X₃.A}
    {u : Hom X₁ X₂} {v : Hom X₂ X₃} {u' : Hom Y₁ Y₂} {v' : Hom Y₂ Y₃} (hu : Hom.m u' ≫ a₂ = a₁ ≫ Hom.m u)
    (hv : Hom.m v' ≫ a₃ = a₂ ≫ Hom.m v) : Hom.m (Hom.comp v' u') ≫ a₃ = a₁ ≫ Hom.m (Hom.comp v u) := by
  show (Hom.m u' ≫ Hom.m v') ≫ a₃ = a₁ ≫ (Hom.m u ≫ Hom.m v)
  rw [Category.assoc, hv, ← Category.assoc, hu, Category.assoc]

theorem isLinearQuasiInvertible_of_isActionBaseChange (σ : R →+* R') {X Y : AbelianSchemeWithAction O R g} {X' Y' : AbelianSchemeWithAction O R' g} {a : X'.X.A ⟶ X.X.A}
    {b : Y'.X.A ⟶ Y.X.A} (hX : IsActionBaseChange σ X X' a) (hY : IsActionBaseChange σ Y Y' b) {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X}
    (hf : Hom.m f' ≫ b = a ≫ Hom.m f) (hq : IsLinearQuasiInvertible f) : IsLinearQuasiInvertible f' := by
  obtain ⟨hl, ψ, n, hn, hψ⟩ := hq
  refine ⟨fun c => ?_, ?_⟩
  · have e := hl c
    refine hom_ext_of_isActionBaseChange σ hX hY (u := Hom.comp f (End.h (X.i c))) (hom_comp_commute_baseChange (hX.lin c) hf) ?_
    rw [e]
    exact hom_comp_commute_baseChange hf (hY.lin c)
  · obtain ⟨ψ', h'⟩ := exists_hom_of_isActionBaseChange σ hY hX ψ
    refine ⟨ψ', n, hn, ?_⟩
    obtain ⟨B, hB⟩ := bcHom_holds R R' σ g g X.X X'.X a X.X X'.X a hX.bc hX.bc
    have e1 : Hom.comp ψ' f' = B (n • Hom.id X.X) := by
      rw [← hψ]
      exact (hB _).2 _ (hom_comp_commute_baseChange hf h')
    have e2 : B (Hom.id X.X) = Hom.id X'.X :=
      ((hB _).2 (Hom.id X'.X) ((Category.id_comp a).trans (Category.comp_id a).symm)).symm
    rw [e1, map_nsmul, e2]
end bc
end IwahoriModel.OrderAtPlaceMultiplicativity
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.style.haveILetI false
noncomputable section
namespace IwahoriModel.IsogenyDegreeAtPlace
open _root_.MiddleDegreeVanishing.PreimageOrderFiniteFlat (ord_zero)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteSubgroupOrder _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.KernelSplittingProjector _root_.IwahoriModel.OrderAtPlaceMultiplicativity

variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {g : ℕ}

def toCl (R : Type) [CommRing R] [IsLocalRing R] : R →+* AlgebraicClosure (IsLocalRing.ResidueField R) :=
  (algebraMap _ _).comp (IsLocalRing.residue R)

theorem pow_of_ord (w : W) {X Y : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} (hf : IsLinearQuasiInvertible f) {N : ℕ} (h : Ord X.X (L.KernelAtPlace w f) N) :
    ∃ d, N = L.l ^ d := by
  obtain ⟨X', a, hX⟩ := exists_isActionBaseChange (toCl R) X
  obtain ⟨Y', b, hY⟩ := exists_isActionBaseChange (toCl R) Y
  obtain ⟨f', hf'⟩ := exists_hom_of_isActionBaseChange (toCl R) hX hY f
  exact dvd_field L w (isLinearQuasiInvertible_of_isActionBaseChange (toCl R) hX hY hf' hf) (order_kernelAt_baseChange L (toCl R) hX hY hf' w h)

theorem mult_ord (w : W) {X Y Z : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} {f' : Hom Y.X Z.X} (hf : IsLinearQuasiInvertible f) (hf' : IsLinearQuasiInvertible f')
    {N₁ N₂ N₃ : ℕ} (h₁ : Ord X.X (L.KernelAtPlace w f) N₁) (h₂ : Ord Y.X (L.KernelAtPlace w f') N₂)
    (h₃ : Ord X.X (L.KernelAtPlace w (Hom.comp f' f)) N₃) : N₃ = N₁ * N₂ := by
  obtain ⟨X', a, hX⟩ := exists_isActionBaseChange (toCl R) X
  obtain ⟨Y', b, hY⟩ := exists_isActionBaseChange (toCl R) Y
  obtain ⟨Z', c, hZ⟩ := exists_isActionBaseChange (toCl R) Z
  obtain ⟨u, hu⟩ := exists_hom_of_isActionBaseChange (toCl R) hX hY f
  obtain ⟨v, hv⟩ := exists_hom_of_isActionBaseChange (toCl R) hY hZ f'
  exact mult_field L w (isLinearQuasiInvertible_of_isActionBaseChange (toCl R) hX hY hu hf) (isLinearQuasiInvertible_of_isActionBaseChange (toCl R) hY hZ hv hf') (order_kernelAt_baseChange L (toCl R) hX hY hu w h₁)
    (order_kernelAt_baseChange L (toCl R) hY hZ hv w h₂) (order_kernelAt_baseChange L (toCl R) hX hZ (hom_comp_commute_baseChange hu hv) w h₃)

theorem exists_degreeAt (w : W) {X Y : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} (hf : IsLinearQuasiInvertible f) : ∃ d, L.HasKernelDegreeAtPlace w f d := by
  obtain ⟨N, hN⟩ := exists_order_kernelAt L w hf
  obtain ⟨d, rfl⟩ := pow_of_ord L w hf hN
  exact ⟨d, hN⟩

theorem degreeAt_unique (w : W) {X Y : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} {d d' : ℕ} (h : L.HasKernelDegreeAtPlace w f d) (h' : L.HasKernelDegreeAtPlace w f d') : d = d' :=
  Nat.pow_right_injective L.prime.two_le (ord_unique X.X h h')

theorem degreeAt_comp (w : W) {X Y Z : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} {f' : Hom Y.X Z.X} (hf : IsLinearQuasiInvertible f) (hf' : IsLinearQuasiInvertible f') {d d' : ℕ}
    (h : L.HasKernelDegreeAtPlace w f d) (h' : L.HasKernelDegreeAtPlace w f' d') : L.HasKernelDegreeAtPlace w (Hom.comp f' f) (d + d') := by
  obtain ⟨N, hN⟩ := exists_order_kernelAt L w (q_comp hf hf')
  have e := mult_ord L w hf hf' h h' hN
  show Ord _ _ _
  rw [pow_add, ← e]
  exact hN

theorem ord_one_triv {X : AbS R g} {S : PointSubfunctor X} (h0 : ∀ (T : Type) [CommRing T] [Algebra R T], S T 0) (h : Ord X S 1)
    (T : Type) [CommRing T] [Algebra R T] (x : X.P T) (hx : S T x) : x = 0 := by
  obtain ⟨𝒯, _, _, x₀, hf, hfr, rk, r⟩ := h
  haveI := hf
  haveI := hfr
  have hrk : Module.rankAtStalk (R := R) 𝒯 = 1 := by
    rw [Module.rankAtStalk_eq_finrank_of_free, rk]; rfl
  have bij := Module.algebraMap_bijective_of_rankAtStalk hrk
  obtain ⟨h, hh⟩ := ((r 𝒯 0).1).1 (h0 𝒯)
  have e : h = AlgHom.id R 𝒯 := by
    ext y
    obtain ⟨a, rfl⟩ := bij.2 y
    simp
  rw [e, pmap_id] at hh
  obtain ⟨u, rfl⟩ := ((r T x).1).1 hx
  rw [hh]; exact map_zero _

theorem kernelAt_zero (w : W) {X : AbelianSchemeWithAction O R g} {Y : AbS R g} (f : Hom X.X Y) (T : Type) [CommRing T] [Algebra R T] :
    L.KernelAtPlace w f T 0 :=
  ⟨map_zero _, 0, by simp, by simp only [pow_zero]; exact map_zero _⟩

theorem degreeAt_zero_iff_dvdAt_id (w : W) {X Y : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} (hf : IsLinearQuasiInvertible f) : L.HasKernelDegreeAtPlace w f 0 ↔ L.DividesAtPlace w f (Hom.id X.X) := by
  constructor
  · intro h
    rw [SplitPlaceIdempotents.HasKernelDegreeAtPlace, pow_zero] at h
    refine dividesAt_of_kernelAt_le (Y₂ := X) L hf fun T _ _ x hx => ?_
    rw [ord_one_triv (kernelAt_zero L w f) h T x hx]
    exact kernelAt_zero L w _ T
  · intro h
    have hle := kernelAt_le_of_dividesAt (Y₂ := X) L (fun b => by rw [Hom.id_comp, Hom.comp_id]) h
    rw [SplitPlaceIdempotents.HasKernelDegreeAtPlace, pow_zero]
    refine ord_congr X.X (fun T _ _ x => ⟨?_, fun hx => ?_⟩) (ord_zero X.X)
    · rintro rfl; exact kernelAt_zero L w f T
    · have h1 := (hle T x hx).1
      have h2 : Hom.app (Hom.id X.X) _ x = x := Subtype.ext (Category.comp_id _)
      rwa [h2] at h1

theorem degreeAt_zero_of_unitAt (w : W) (X : AbelianSchemeWithAction O R g) {b : O} (h : L.IsUnitAtPlace w b) : L.HasKernelDegreeAtPlace w (End.h (X.i b)) 0 :=
  (degreeAt_zero_iff_dvdAt_id L w (Y := X) (q_act X (ne_zero_of_unitAt L w h))).2 ⟨b, Hom.id X.X, h, rfl⟩

theorem degreeAt_le_of_dvdAt (w : W) {X Y Z : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} {f' : Hom X.X Z.X} (hf : IsLinearQuasiInvertible f) (hf' : IsLinearQuasiInvertible f') {d d' : ℕ}
    (h : L.HasKernelDegreeAtPlace w f d) (h' : L.HasKernelDegreeAtPlace w f' d') (hd : L.DividesAtPlace w f f') : d ≤ d' ∧ (d = d' → L.DividesAtPlace w f' f) := by
  obtain ⟨b, ρ, hb, e⟩ := hd
  have qb := q_act X (ne_zero_of_unitAt L w hb)
  have qc : IsLinearQuasiInvertible (Hom.comp ρ f) := e ▸ q_comp (Y := X) qb hf'
  have hρ : IsLinearQuasiInvertible ρ := q_cancel (Z := Z) hf qc
  obtain ⟨e₀, he⟩ := exists_degreeAt L w hρ
  have h₁ := degreeAt_comp L w (Y := X) qb hf' (degreeAt_zero_of_unitAt L w X hb) h'
  have h₂ := degreeAt_comp L w hf hρ h he
  rw [e] at h₁
  have a := degreeAt_unique L w h₁ h₂
  refine ⟨by omega, fun hdd => ?_⟩
  have e0 : e₀ = 0 := by omega
  rw [e0] at he
  obtain ⟨c, χ, hc, e'⟩ := (degreeAt_zero_iff_dvdAt_id L w hρ).1 he
  refine ⟨c, Hom.comp χ (End.h (Z.i b)), hc, ?_⟩
  rw [hf.1 c, Hom.comp_assoc, ← hf'.1 b, e, ← Hom.comp_assoc, ← e', Hom.id_comp]
end IwahoriModel.IsogenyDegreeAtPlace

namespace IwahoriModel
open _root_.IwahoriModel.IsogenyDegreeAtPlace in
theorem degreeAtPlaceCalculus_holds : DegreeAtPlaceCalculus := by
  intro O _ _ _ _ _ W _ L g R _ _ _ w X Y Z f hf
  exact ⟨exists_degreeAt L w hf, fun d d' => degreeAt_unique L w, fun f' d d' hf' h h' => degreeAt_comp L w hf hf' h h',
    fun f' d d' hf' h h' hd => degreeAt_le_of_dvdAt L w hf hf' h h' hd, degreeAt_zero_iff_dvdAt_id L w hf, fun b hb => degreeAt_zero_of_unitAt L w X hb⟩
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.EtaleTwistKernel
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteSubgroupOrder _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.IsogenyDegreeFrobenius
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]

theorem primaryAt_hom_apply {R : Type} [CommRing R] {w : W} {X Y : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} (hf : IsOrderLinearHom X.i Y.i f) {S : SmallScheme₄}
    {t : S ⟶ Sp R} {x : X.X.Pt t} (h : L.IsPrimaryPoint X w x) : L.IsPrimaryPoint Y w (Hom.app f _ x) := by
  obtain ⟨n, h1, h2⟩ := h
  exact ⟨n, by rw [← map_nsmul, h1, map_zero], by rw [← KernelSplittingProjector.app_act hf, h2, map_zero]⟩

theorem primaryAt_nsmul {R : Type} [CommRing R] {w : W} {X : AbelianSchemeWithAction O R g} {S : SmallScheme₄} {t : S ⟶ Sp R} {x : X.X.Pt t}
    (h : L.IsPrimaryPoint X w x) (n : ℕ) : L.IsPrimaryPoint X w (n • x) := by
  obtain ⟨m, h1, h2⟩ := h
  exact ⟨m, by rw [smul_comm, h1, smul_zero], by simp only [orderActionOnPoints] at h2 ⊢; rw [map_nsmul, h2, smul_zero]⟩

theorem primaryAt_sub {R : Type} [CommRing R] {w : W} {X : AbelianSchemeWithAction O R g} {S : SmallScheme₄} {t : S ⟶ Sp R} {x y : X.X.Pt t}
    (h : L.IsPrimaryPoint X w x) (h' : L.IsPrimaryPoint X w y) : L.IsPrimaryPoint X w (x - y) := by
  obtain ⟨m, h1, h2⟩ := h
  obtain ⟨n, h3, h4⟩ := h'
  refine ⟨m + n, ?_, ?_⟩
  · rw [smul_sub, pow_add, mul_smul, smul_comm, h1, mul_comm, mul_smul, smul_comm, h3]; simp
  · rw [show orderActionOnPoints X.i ((1 - L.e w) ^ (m + n)) (x - y) = Hom.app (End.h (X.i ((1 - L.e w) ^ (m + n)))) _ (x - y) from rfl,
      map_sub]
    have a1 : orderActionOnPoints X.i ((1 - L.e w) ^ (m + n)) x = 0 := by
      rw [pow_add, mul_comm, pt_mul, h2]; exact map_zero _
    have a2 : orderActionOnPoints X.i ((1 - L.e w) ^ (m + n)) y = 0 := by
      rw [pow_add, pt_mul, h4]; exact map_zero _
    exact (congrArg₂ _ a1 a2).trans (sub_zero _)

theorem primaryAt_action {R : Type} [CommRing R] {w : W} {X : AbelianSchemeWithAction O R g} {S : SmallScheme₄} {t : S ⟶ Sp R} {x : X.X.Pt t}
    (h : L.IsPrimaryPoint X w x) (b : O) : L.IsPrimaryPoint X w (orderActionOnPoints X.i b x) :=
  primaryAt_hom_apply L (X := X) (Y := X) (f := End.h (X.i b)) (fun b' => by rw [← act_mul, ← act_mul, mul_comm]) h

theorem eq_zero_of_unitAt_of_primaryAt {w : W} {X : AbelianSchemeWithAction O κ g} {b : O} (hb : L.IsUnitAtPlace w b) {x : X.X.P κ} (hx : L.IsPrimaryPoint X w x)
    (h : orderActionOnPoints X.i b x = 0) : x = 0 := by
  have h0 : Ord X.X (L.KernelAtPlace w (End.h (X.i b))) 1 := by simpa [SplitPlaceIdempotents.HasKernelDegreeAtPlace] using IsogenyDegreeAtPlace.degreeAt_zero_of_unitAt L w X hb
  exact IsogenyDegreeAtPlace.ord_one_triv (IsogenyDegreeAtPlace.kernelAt_zero L w _) h0 κ x ⟨h, hx⟩

variable {L}
theorem frob_inj {n : ℕ} {X X' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ n X X') {x : X.X.P κ} (h : Hom.app τ.F _ x = 0) : x = 0 := by
  have hpos : 0 < L.l ^ n := pow_pos L.prime.pos n
  have bij : Function.Bijective τ.σ := ⟨RingHom.injective _, fun y => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y hpos
    exact ⟨z, by rw [τ.hσ, hz]⟩⟩
  let ε : κ →+* κ := (RingEquiv.ofBijective τ.σ bij).symm.toRingHom
  have hε : ε.comp τ.σ = RingHom.id κ := RingHom.ext fun y => (RingEquiv.ofBijective τ.σ bij).symm_apply_apply y
  have a1 := τ.frob κ τ.σ x τ.hσ
  have a2 := τ.frob κ τ.σ 0 τ.hσ
  rw [map_zero] at a2
  rw [h] at a1
  have e1 : spm τ.σ ≫ x.1 = spm τ.σ ≫ (0 : X.X.P κ).1 := a1.symm.trans a2
  have e2 : spm ε ≫ spm τ.σ = 𝟙 _ := by
    have : spm (ε.comp τ.σ) = spm ε ≫ spm τ.σ := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [← this, hε]
    simp [spm]
  apply Subtype.ext
  have := congrArg (fun q => spm ε ≫ q) e1
  simp only [← Category.assoc, e2, Category.id_comp] at this
  exact this

variable (L)

theorem comp_eq_mul_action_of_comp_eq_mul_action {X Y : AbelianSchemeWithAction O κ g} {r : ℕ} {φ : Hom X.X Y.X} {ρ : Hom Y.X X.X} {b : O} (hφ : IsLinearQuasiInvertible φ)
    (e : Hom.comp (L.mul X r) (End.h (X.i b)) = Hom.comp ρ φ) :
    Hom.comp φ ρ = Hom.comp (L.mul Y r) (End.h (Y.i b)) := by
  apply cancel hφ.2
  calc Hom.comp (Hom.comp φ ρ) φ = Hom.comp φ (Hom.comp ρ φ) := Hom.comp_assoc _ _ _
    _ = Hom.comp φ (Hom.comp (L.mul X r) (End.h (X.i b))) := by rw [e]
    _ = Hom.comp (Hom.comp φ (L.mul X r)) (End.h (X.i b)) := (Hom.comp_assoc _ _ _).symm
    _ = Hom.comp (Hom.comp (L.mul Y r) φ) (End.h (X.i b)) := by rw [mul_left L φ r]
    _ = Hom.comp (L.mul Y r) (Hom.comp φ (End.h (X.i b))) := Hom.comp_assoc _ _ _
    _ = Hom.comp (L.mul Y r) (Hom.comp (End.h (Y.i b)) φ) := by rw [hφ.1 b]
    _ = _ := (Hom.comp_assoc _ _ _).symm

variable (K : LocalIsogenyCalculus)
include K

theorem dvdAt_of_etale_kernel (w : W) {X Y Z : AbelianSchemeWithAction O κ g} {f : Hom X.X Y.X} {h : Hom X.X Z.X} (hf : IsLinearQuasiInvertible f) (hh : IsOrderLinearHom X.i Z.i h)
    {d : ℕ} (hd : L.HasKernelDegreeAtPlace w f d) (hc : L.l ^ d ≤ Nat.card {x : X.X.P κ // L.KernelAtPlace w f κ x})
    (hk : ∀ x : X.X.P κ, L.KernelAtPlace w f κ x → Hom.app h _ x = 0) : L.DividesAtPlace w f h := by
  obtain ⟨dd⟩ := (UnitaryShimuraModels.lieEx_holds κ g X.X).1
  let S₂ : PointSubfunctor X.X := (L.KernelAtPlace w f).ker h
  obtain ⟨n', hn', ho⟩ := (K.fs κ g X.X dd (L.KernelAtPlace w f) (L.l ^ d) hd).1 g Z.X h
  have hcard := (K.fs κ g X.X dd S₂ n' ho).2.2.1
  have heq : Nat.card {x : X.X.P κ // S₂ κ x} = Nat.card {x : X.X.P κ // L.KernelAtPlace w f κ x} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => ⟨fun a => a.1, fun a => ⟨a, hk x a⟩⟩)
  have hn : n' = L.l ^ d := le_antisymm hn' (by omega)
  subst hn
  obtain ⟨lin, ψ, N, hN, hψ⟩ := id hf
  have hgrp : S₂.IsGrp := fun T _ _ => by
    refine ⟨⟨⟨map_zero _, ⟨0, by simp, by simp⟩⟩, map_zero _⟩, fun x y a b => ⟨⟨?_, primaryAt_sub L a.1.2 b.1.2⟩, ?_⟩⟩
    · rw [map_sub, a.1.1, b.1.1, sub_zero]
    · rw [map_sub, a.2, b.2, sub_zero]
  have hkill : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T), S₂ T x → N • x = 0 ∧ ∀ b, S₂ T (orderActionOnPoints X.i b x) := by
    intro T _ _ x a
    refine ⟨?_, fun b => ⟨⟨?_, primaryAt_action L a.1.2 b⟩, ?_⟩⟩
    · rw [← Hom.app_nsmul_id, ← hψ, Hom.comp_app, a.1.1, map_zero]
    · rw [KernelSplittingProjector.app_act lin, a.1.1]; exact map_zero _
    · rw [KernelSplittingProjector.app_act hh, a.2]; exact map_zero _
  obtain ⟨Y₂, π, π', hl, hπ', hπ⟩ := K.qt O g κ X S₂ (L.l ^ d) N hgrp ho hN hkill
  have hq : IsLinearQuasiInvertible π := ⟨hl, π', N, hN, hπ'⟩
  have h1 : L.DividesAtPlace w π f := dividesAt_of_kernelAt_le L hq fun T _ _ x a => ((hπ T x).1 a.1).1
  have h2 : L.HasKernelDegreeAtPlace w π d := ord_congr X.X (S := S₂) (S' := L.KernelAtPlace w π)
    (fun T _ _ x => ⟨fun a => ⟨(hπ T x).2 a, a.1.2⟩, fun a => (hπ T x).1 a.1⟩) ho
  have h3 := ((K.dg O W L g κ w X Y₂ Y π hq).2.2.2.1 f d d hf h2 hd h1).2 rfl
  exact dividesAt_of_kernelAt_le L hf fun T _ _ x a => ⟨((hπ T x).1 (kernelAt_le_of_dividesAt L hl h3 T x a).1).2, a.2⟩

theorem adj_pair {X Y : AbelianSchemeWithAction O κ g} {c : Cl.Pic X.X.A} {c' : Cl.Pic Y.X.A} {w : W} {r : ℕ} {φ : Hom X.X Y.X}
    {ψ : Hom Y.X X.X} (ha : L.AtW w r c c' φ) (hψ : Hom.comp ψ φ = L.mul X (2 * r)) :
    Adj c c' φ ψ ∧ Adj c' c ψ φ ∧ Hom.comp φ ψ = L.mul Y (2 * r) := by
  have hpos : 0 < L.l ^ (2 * r) := pow_pos L.prime.pos _
  have a1 := (K.adj κ g X.X Y.X c c').1 φ ψ _ hpos ha.mult hψ
  have q := q_flip hpos ha.lin hψ
  exact ⟨a1.1, ((K.adj κ g Y.X X.X c' c).1 ψ φ _ hpos a1.2 q.2).1, q.2⟩

theorem tw_et (hl : (L.l : κ) = 0) (w : W) {M : ℕ} {X X' Y Y' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ M X X') (τ' : L.FrobeniusTwistData₃ M Y Y')
    {ρ : Hom Y.X X.X} {ρ' : Hom Y'.X X'.X} (hρ : IsLinearQuasiInvertible ρ) (hm : τ'.Map τ ρ ρ') {d : ℕ} (hd : L.HasKernelDegreeAtPlace w ρ d)
    (hc : L.l ^ d ≤ Nat.card {x : Y.X.P κ // L.KernelAtPlace w ρ κ x}) (hk : ∀ x : Y.X.P κ, L.KernelAtPlace w ρ κ x → L.l ^ M • x = 0) :
    L.DividesAtPlace w ρ' τ'.V := by
  obtain ⟨dd⟩ := (UnitaryShimuraModels.lieEx_holds κ g Y.X).1
  obtain ⟨dd'⟩ := (UnitaryShimuraModels.lieEx_holds κ g Y'.X).1
  have TY := (K.tw O W L g κ hl).2.2 M Y Y' τ'
  have hF := (TY.2.2.2.2.2.2.2 X X' τ).2.2 ρ ρ' hm
  obtain ⟨hρ', hd'⟩ := degreeAt_twist L K w τ' τ hm hρ hd
  have fin := (K.fs κ g Y.X dd (L.KernelAtPlace w ρ) (L.l ^ d) hd).2.1
  have fin' := (K.fs κ g Y'.X dd' (L.KernelAtPlace w ρ') (L.l ^ d) hd').2.1
  have card' := (K.fs κ g Y'.X dd' (L.KernelAtPlace w ρ') (L.l ^ d) hd').2.2.1
  let Φ : {x : Y.X.P κ // L.KernelAtPlace w ρ κ x} → {x : Y'.X.P κ // L.KernelAtPlace w ρ' κ x} := fun x =>
    ⟨Hom.app τ'.F _ x.1, by
      refine ⟨?_, primaryAt_hom_apply L TY.1.1 x.2.2⟩
      rw [← Hom.comp_app, ← hF.1, Hom.comp_app, x.2.1, map_zero]⟩
  have hΦ : Function.Injective Φ := fun x y e => by
    have h0 : Hom.app τ'.F _ (x.1 - y.1) = 0 := by
      rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val e
    exact Subtype.ext (sub_eq_zero.1 (frob_inj τ' h0))
  have hb : Function.Bijective Φ := hΦ.bijective_of_nat_card_le (card'.trans hc)
  refine dvdAt_of_etale_kernel L K w hρ' TY.2.1.1 hd' (hc.trans (Nat.card_le_card_of_injective Φ hΦ)) fun x' a => ?_
  obtain ⟨x, hx⟩ := hb.2 ⟨x', a⟩
  have e : Hom.app τ'.F _ x.1 = x' := congrArg Subtype.val hx
  rw [← e, ← Hom.comp_app, τ'.VF, Hom.app_nsmul_id]
  exact hk x.1 x.2


theorem pow_smul_eq_zero_of_mem_ker_conj_place (hl : (L.l : κ) = 0) {w : W} {M r d t : ℕ} {X Y : AbelianSchemeWithAction O κ g} {c : Cl.Pic X.X.A} {c' : Cl.Pic Y.X.A}
    (ht : ¬ L.l ∣ t) (pX : IsPol X c t) {φ : Hom X.X Y.X} (ha : L.AtW w r c c' φ) {ρ : Hom Y.X X.X} {b : O}
    (hb : L.IsUnitAtPlace w b) (e : Hom.comp (L.mul X r) (End.h (X.i b)) = Hom.comp ρ φ) (hd : L.HasKernelDegreeAtPlace w ρ d)
    (hc : L.l ^ d ≤ Nat.card {x : Y.X.P κ // L.KernelAtPlace w ρ κ x}) (hk : ∀ x : Y.X.P κ, L.KernelAtPlace w ρ κ x → L.l ^ M • x = 0)
    {x : X.X.P κ} (hx : L.IsPrimaryPoint X (L.c w) x) (h0 : Hom.app φ _ x = 0) : L.l ^ r • x = 0 := by
  have hφ : IsLinearQuasiInvertible φ := IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace ha
  obtain ⟨ψ, hψ⟩ := ha.qi
  obtain ⟨-, aψ, -⟩ := adj_pair L K ha hψ
  have hρ : IsLinearQuasiInvertible ρ := q_cancel hφ (by rw [← e]; exact q_comp (q_act X (ne_zero_of_unitAt L w hb)) (q_mul L X r))
  obtain ⟨X', ⟨τ⟩⟩ := (K.tw O W L g κ hl).1 M X
  obtain ⟨Y', ⟨τ'⟩⟩ := (K.tw O W L g κ hl).1 M Y
  have TX := (K.tw O W L g κ hl).2.2 M X X' τ
  have TY := (K.tw O W L g κ hl).2.2 M Y Y' τ'
  obtain ⟨ρ', hm⟩ := (TY.2.2.2.2.2.2.2 X X' τ).1 ρ
  have hF := (TY.2.2.2.2.2.2.2 X X' τ).2.2 ρ ρ' hm
  obtain ⟨hρ', -⟩ := degreeAt_twist L K w τ' τ hm hρ hd
  obtain ⟨b₀, k₁, hb₀, e₁⟩ := tw_et L K hl w τ τ' hρ hm hd hc hk
  have e₂ : Hom.comp ρ k₁ = Hom.comp τ.V (End.h (X'.i b₀)) := by
    apply cancel hρ'.2
    calc Hom.comp (Hom.comp ρ k₁) ρ' = Hom.comp ρ (Hom.comp k₁ ρ') := Hom.comp_assoc _ _ _
      _ = Hom.comp ρ (Hom.comp τ'.V (End.h (Y'.i b₀))) := by rw [e₁]
      _ = Hom.comp (Hom.comp ρ τ'.V) (End.h (Y'.i b₀)) := (Hom.comp_assoc _ _ _).symm
      _ = Hom.comp (Hom.comp τ.V ρ') (End.h (Y'.i b₀)) := by rw [hF.2.1]
      _ = Hom.comp τ.V (Hom.comp ρ' (End.h (Y'.i b₀))) := Hom.comp_assoc _ _ _
      _ = Hom.comp τ.V (Hom.comp (End.h (X'.i b₀)) ρ') := by rw [hρ'.1 b₀]
      _ = _ := (Hom.comp_assoc _ _ _).symm
  have e₃ := comp_eq_mul_action_of_comp_eq_mul_action L hφ e
  have pX' : IsPol X' (Cl.pbc τ.gA c) t := DivisibilityAtPlaceDescent.isPolarisation_baseChange ⟨τ.bc, τ.lin⟩ pX
  have aF := (TX.2.2.2.1 c).2
  have hadj : Adj c' (Cl.pbc τ.gA c) (Hom.comp (End.h (X'.i (star b₀))) (Hom.comp τ.F ψ))
      (Hom.comp (Hom.comp φ τ.V) (End.h (X'.i b₀))) := fun T s y x' => by
    rw [Hom.comp_app, Hom.comp_app, Hom.comp_app, Hom.comp_app]
    have := pX'.ros (star b₀) T s (Hom.app τ.F s (Hom.app ψ s y)) x'
    rw [star_star] at this
    exact this.trans ((aF T s _ _).trans (aψ T s _ _))
  have hdiv : Hom.comp (Hom.comp φ τ.V) (End.h (X'.i b₀)) = L.l ^ r • Hom.comp (End.h (Y.i b)) k₁ := by
    calc _ = Hom.comp φ (Hom.comp τ.V (End.h (X'.i b₀))) := Hom.comp_assoc _ _ _
      _ = Hom.comp φ (Hom.comp ρ k₁) := by rw [e₂]
      _ = Hom.comp (Hom.comp φ ρ) k₁ := (Hom.comp_assoc _ _ _).symm
      _ = Hom.comp (L.mul Y r) (Hom.comp (End.h (Y.i b)) k₁) := by rw [e₃, Hom.comp_assoc]
      _ = _ := Hom.nsmul_id_comp _ _
  have hpos : 0 < L.l ^ r := pow_pos L.prime.pos r
  obtain ⟨k₂, hk₂⟩ := (K.adj κ g Y.X X'.X c' (Cl.pbc τ.gA c)).2.2.2 O X'.i t (L.l ^ r) _ _ _ pX' hpos
    (IsogenyAtPlaceCancellation.cop_pow ht r) hadj hdiv
  have e₄ : L.l ^ r • Hom.comp (End.h (X'.i (star b₀))) τ.F = Hom.comp k₂ φ := by
    apply tors_free hpos
    have h1 : Hom.comp (Hom.comp (End.h (X'.i (star b₀))) (Hom.comp τ.F ψ)) φ = L.l ^ r • Hom.comp k₂ φ := by
      rw [hk₂, Hom.nsmul_comp]
    rw [← h1]
    calc _ = L.l ^ (2 * r) • Hom.comp (End.h (X'.i (star b₀))) τ.F := by rw [smul_smul, ← pow_add, two_mul]
      _ = Hom.comp (Hom.comp (End.h (X'.i (star b₀))) τ.F) (L.mul X (2 * r)) := (Hom.comp_nsmul_id _ _).symm
      _ = Hom.comp (Hom.comp (End.h (X'.i (star b₀))) τ.F) (Hom.comp ψ φ) := by rw [hψ]
      _ = _ := by simp only [Hom.comp_assoc]
  have h1 : Hom.app (L.l ^ r • Hom.comp (End.h (X'.i (star b₀))) τ.F) _ x = 0 := by
    rw [e₄, Hom.comp_app, h0, map_zero]
  rw [Hom.app_nsmul, Hom.comp_app, ← map_nsmul, ← map_nsmul] at h1
  have h2 : Hom.app τ.F _ (orderActionOnPoints X.i (star b₀) (L.l ^ r • x)) = 0 := by
    rw [KernelSplittingProjector.app_act TX.1.1]; exact h1
  exact eq_zero_of_unitAt_of_primaryAt L ((unitAt_iff_unitAt_conj_star L w b₀).1 hb₀) (primaryAt_nsmul L hx _) (frob_inj τ h2)

end IwahoriModel.EtaleTwistKernel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.KernelTangentVectors
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteSubgroupOrder _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.IsogenyDegreeFrobenius _root_.IwahoriModel.EtaleTwistKernel _root_.IwahoriModel.DifferentialTangentAction
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]

theorem mem_tangentKernel_iff {X : AbelianSchemeWithAction O κ g} {d : X.X.Lie} {Y : AbS κ g} {h : Hom X.X Y} {w : W} {v : d.V} :
    v ∈ L.TangentKernelAt w X d h ↔ v ∈ L.LieAlgebraPart w X d ∧ ∀ (d' : Y.Lie) (D : d.V →ₗ[κ] d'.V), Lie.IsDifferentialOf d d' h D → D v = 0 := by
  simp only [SplitPlaceIdempotents.TangentKernelAt, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]

theorem isDerivative_nsmul {X Y : AbS κ g} {d : X.Lie} {d' : Y.Lie} {φ : Hom X Y} {D : d.V →ₗ[κ] d'.V} (h : Lie.IsDifferentialOf d d' φ D)
    (n : ℕ) : Lie.IsDifferentialOf d d' (n • φ) (n • D) := by
  induction n with
  | zero => rw [zero_smul, zero_smul]; exact isDifferential_zero d d'
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact isDifferential_add ih h

theorem lie_map (hl : (L.l : κ) = 0) {X Y : AbelianSchemeWithAction O κ g} {f : Hom X.X Y.X} (hf : IsOrderLinearHom X.i Y.i f) {d : X.X.Lie}
    {d' : Y.X.Lie} {D : d.V →ₗ[κ] d'.V} (hD : Lie.IsDifferentialOf d d' f D) {w : W} {v : d.V} (hv : v ∈ L.LieAlgebraPart w X d) :
    D v ∈ L.LieAlgebraPart w Y d' := by
  rw [mem_lieAlgebraPart_iff L hl Y d' w (actionDifferential Y.i d') (isDifferential_actionDifferential Y.i d')]
  have hv' := (mem_lieAlgebraPart_iff L hl X d w (actionDifferential X.i d) (isDifferential_actionDifferential X.i d) v).1 hv
  have h1 := isDifferential_comp₃ (isDifferential_actionDifferential X.i d (L.e w)) hD
  have h2 := isDifferential_comp₃ hD (isDifferential_actionDifferential Y.i d' (L.e w))
  rw [hf (L.e w)] at h1
  have := LinearMap.congr_fun (isDifferential_unique₃ h1 h2) v
  simp only [LinearMap.comp_apply, hv'] at this
  exact this.symm

variable (K : LocalIsogenyCalculus)
include K

theorem inv_step (hl : (L.l : κ) = 0) (rkc : RkCalc) (nil : NilCalc) (w : W) {n : ℕ} {X X' : AbelianSchemeWithAction O κ g}
    (τ : L.FrobeniusTwistData₃ n X X') (rk : L.HasHeightAndDimension X) (ord : L.IsOrdinaryAtPlace₂ w X) : L.HasHeightAndDimension X' ∧ L.IsOrdinaryAtPlace₂ w X' := by
  have q := ((K.tw O W L g κ hl).2.2 n X X' τ).1
  exact ⟨((rkc O W L g κ hl X).2 rk).1 X' τ.F q,
    (((nil O W L g κ hl w X rk).2.2.2.2.2.1 X' τ.F q).2.1).1 ord⟩

theorem tower (hl : (L.l : κ) = 0) (rkc : RkCalc) (nil : NilCalc) (w : W) (n : ℕ) : ∀ (X : AbelianSchemeWithAction O κ g), L.HasHeightAndDimension X →
    L.IsOrdinaryAtPlace₂ w X → ∃ (X' : AbelianSchemeWithAction O κ g) (τ : L.FrobeniusTwistData₃ n X X'), L.HasHeightAndDimension X' ∧ ∀ (d : X'.X.Lie) (d₀ : X.X.Lie)
      (D : d.V →ₗ[κ] d₀.V), Lie.IsDifferentialOf d d₀ τ.V D → ∀ v ∈ L.LieAlgebraPart w X' d, D v = 0 → v = 0 := by
  induction n with
  | zero =>
    intro X rk ord
    obtain ⟨X', ⟨τ⟩⟩ := (K.tw O W L g κ hl).1 0 X
    have T := (K.tw O W L g κ hl).2.2 0 X X' τ
    refine ⟨X', τ, (inv_step L K hl rkc nil w τ rk ord).1, fun d d₀ D hD v _ h0 => ?_⟩
    obtain ⟨E, hE⟩ := exists_isDifferential₂ d₀ d τ.F
    have h1 := isDifferential_comp₃ hD hE
    rw [T.2.2.1] at h1
    have h2 : Lie.IsDifferentialOf d d (L.mul X' 0) LinearMap.id := by
      simpa [SplitPlaceIdempotents.mul] using isDifferential_id₂ d
    have := LinearMap.congr_fun (isDifferential_unique₃ h1 h2) v
    simp only [LinearMap.comp_apply, h0, map_zero, LinearMap.id_apply] at this
    exact this.symm
  | succ n ih =>
    intro X rk ord
    obtain ⟨X₁, τ₁, rk₁, h₁⟩ := ih X rk ord
    have ord₁ := (inv_step L K hl rkc nil w τ₁ rk ord).2
    obtain ⟨X₂, ⟨τ₂⟩⟩ := (K.tw O W L g κ hl).1 1 X₁
    have T₁ := (K.tw O W L g κ hl).2.2 n X X₁ τ₁
    have T₂ := (K.tw O W L g κ hl).2.2 1 X₁ X₂ τ₂
    obtain ⟨τ'', -, -, hV⟩ := T₁.2.2.2.2.2.1 1 X₂ τ₂
    refine ⟨X₂, τ'', (inv_step L K hl rkc nil w τ₂ rk₁ ord₁).1, fun d d₀ D hD v hv h0 => ?_⟩
    have hb := (((nil O W L g κ hl w X₁ rk₁).2.1 X₂ τ₂ d).2.1).1 ord₁
    have hT : v ∈ L.TangentKernelAt w X₂ d τ₂.V := (mem_tangentKernel_iff L).2 ⟨hv, fun d' D₂ h2 => by
      obtain ⟨D₁, h1⟩ := exists_isDifferential₂ d' d₀ τ₁.V
      have e : D = D₁ ∘ₗ D₂ := isDifferential_unique₃ hD (by rw [hV]; exact isDifferential_comp₃ h2 h1)
      exact h₁ d' d₀ D₁ h1 _ (lie_map L hl T₂.2.1.1 h2 hv) (by rw [e] at h0; exact h0)⟩
    rw [hb] at hT
    exact (Submodule.mem_bot _).1 hT

theorem f0_zero (hl : (L.l : κ) = 0) (rkc : RkCalc) {w : W} {M : ℕ} {X X' Y : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ M X X')
    (rX : L.HasHeightAndDimension X) (rX' : L.HasHeightAndDimension X') (hinj : ∀ (d : X'.X.Lie) (d₀ : X.X.Lie) (D : d.V →ₗ[κ] d₀.V), Lie.IsDifferentialOf d d₀ τ.V D →
      ∀ v ∈ L.LieAlgebraPart w X' d, D v = 0 → v = 0) {f₀ : Hom X.X Y.X} {u : O} (hu : L.IsUnitAtPlace w u) {G : Hom X'.X Y.X}
    (e : Hom.comp f₀ (Hom.comp τ.V (End.h (X'.i u))) = L.l • G) (dX : X.X.Lie) :
    L.TangentKernelAt w X dX f₀ = L.LieAlgebraPart w X dX := by
  refine le_antisymm inf_le_left fun v hv => (mem_tangentKernel_iff L).2 ⟨hv, fun d' D hD => ?_⟩
  obtain ⟨dX'⟩ := (UnitaryShimuraModels.lieEx_holds κ g X'.X).1
  obtain ⟨DV, hV⟩ := exists_isDifferential₂ dX' dX τ.V
  obtain ⟨DG, hG⟩ := exists_isDifferential₂ dX' d' G
  have T := (K.tw O W L g κ hl).2.2 M X X' τ
  have key : ∀ x, D (DV (actionDifferential X'.i dX' u x)) = 0 := fun x => by
    have h1 := isDifferential_comp₃ (isDifferential_comp₃ (isDifferential_actionDifferential X'.i dX' u) hV) hD
    rw [e] at h1
    have h2 := LinearMap.congr_fun (isDifferential_unique₃ h1 (isDerivative_nsmul hG L.l)) x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h2
    rw [h2, ← Nat.cast_smul_eq_nsmul κ, hl, zero_smul]
  have two := ((rkc O W L g κ hl X).1 dX (fun w => (rX w).1)).2 rX w
  have two' := ((rkc O W L g κ hl X').1 dX' (fun w => (rX' w).1)).2 rX' w
  have : Module.Finite κ (L.LieAlgebraPart w X dX) := Module.finite_of_finrank_pos (by have := Rank.pos; omega)
  have : Module.Finite κ (L.LieAlgebraPart w X' dX') := Module.finite_of_finrank_pos (by have := Rank.pos; omega)
  let f : L.LieAlgebraPart w X' dX' →ₗ[κ] L.LieAlgebraPart w X dX := DV.restrict fun x hx => lie_map L hl T.2.1.1 hV hx
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx =>
    Subtype.ext (hinj dX' dX DV hV x.1 x.2 (congrArg Subtype.val hx))
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (two'.trans two.symm)).1 hf
  obtain ⟨⟨v', hv'⟩, e'⟩ := hs ⟨v, hv⟩
  have e₁ : DV v' = v := congrArg Subtype.val e'
  obtain ⟨c, hc, hcu⟩ := proj_unit L hl (actionDifferential X'.i dX') hu
  have hve := (mem_lieAlgebraPart_iff L hl X' dX' w (actionDifferential X'.i dX') (isDifferential_actionDifferential X'.i dX') v').1 hv'
  have h3 : actionDifferential X'.i dX' u v' = c • v' := by
    have := LinearMap.congr_fun hcu v'
    simpa [Module.End.mul_apply, hve] using this
  have h4 := key v'
  rw [h3, map_smul, map_smul, e₁] at h4
  exact (smul_eq_zero.1 h4).resolve_left hc
theorem two_le (hl : (L.l : κ) = 0) (rkc : RkCalc) (nil : NilCalc) {w : W} {r m t : ℕ} {X Y : AbelianSchemeWithAction O κ g}
    {c : Cl.Pic X.X.A} {c' : Cl.Pic Y.X.A} (ht : ¬ L.l ∣ t) (pX : IsPol X c t) (pY : IsPol Y c' t) (rX : L.HasHeightAndDimension X)
    (rY : L.HasHeightAndDimension Y) {φ : Hom X.X Y.X} (ha : L.AtW w r c c' φ) {ρ : Hom Y.X X.X} {b : O} (hb : L.IsUnitAtPlace (L.c w) b)
    (e : Hom.comp (L.mul X r) (End.h (X.i b)) = Hom.comp ρ φ) (hd : L.HasKernelDegreeAtPlace w φ (2 * Rank.r * r + m))
    (hk : ∀ x : Y.X.P κ, L.KernelAtPlace (L.c w) (L.mul Y 1) κ x → Hom.app ρ _ x = 0) (ho : L.IsOrdinaryAtPlace₂ w X) : Rank.r ≤ m := by
  have hφ : IsLinearQuasiInvertible φ := IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace ha
  obtain ⟨ψ, hψ⟩ := ha.qi
  obtain ⟨aφ, -, -⟩ := adj_pair L K ha hψ
  have hρ : IsLinearQuasiInvertible ρ := q_cancel hφ (by rw [← e]; exact q_comp (q_act X (ne_zero_of_unitAt L _ hb)) (q_mul L X r))
  obtain ⟨X', τ, rX', hinj⟩ := tower L K hl rkc nil w (2 * Rank.r) X rX ho
  have TX := (K.tw O W L g κ hl).2.2 (2 * Rank.r) X X' τ
  obtain ⟨dY⟩ := (UnitaryShimuraModels.lieEx_holds κ g Y.X).1
  have hS := (K.fs κ g Y.X dY (L.KernelAtPlace (L.c w) (L.mul Y 1)) (L.l ^ (2 * Rank.r)) (rY (L.c w)).1).2.2.2.2.2 L.l (2 * Rank.r) τ.σ g X.X X'.X
    τ.gA τ.F ρ L.prime hl τ.hσ τ.bc τ.frob le_rfl hk
  have hD : L.DividesAtPlace (Y₂ := X') (L.c w) (L.mul Y 1) (Hom.comp τ.F ρ) :=
    dividesAt_of_kernelAt_le L (q_mul L Y 1) fun T _ _ x a => ⟨(hS T x a).2, a.2⟩
  obtain ⟨b₂, k, hb₂, e₆⟩ := hD
  have hbb : L.IsUnitAtPlace (L.c w) (b₂ * b) := unitAt_mul₂ L _ hb₂ hb
  have hu : L.IsUnitAtPlace w (star (b₂ * b)) := by
    have := (unitAt_iff_unitAt_conj_star L (L.c w) (b₂ * b)).1 hbb
    rwa [L.cc] at this
  have hpos : ∀ n, 0 < L.l ^ n := fun n => pow_pos L.prime.pos n
  have e₅ : Hom.comp (End.h (X.i b)) ψ = L.l ^ r • ρ := by
    apply cancel hφ.2
    calc Hom.comp (Hom.comp (End.h (X.i b)) ψ) φ = Hom.comp (End.h (X.i b)) (Hom.comp ψ φ) := Hom.comp_assoc _ _ _
      _ = L.l ^ (2 * r) • End.h (X.i b) := by rw [hψ]; exact Hom.comp_nsmul_id _ _
      _ = L.l ^ r • Hom.comp (L.mul X r) (End.h (X.i b)) := by
        rw [Hom.nsmul_id_comp, smul_smul, ← pow_add, two_mul]
      _ = _ := by rw [e, Hom.nsmul_comp]
  have hdiv : Hom.comp (End.h (X'.i (b₂ * b))) (Hom.comp τ.F ψ) = L.l ^ (r + 1) • k := by
    calc _ = Hom.comp (Hom.comp (End.h (X'.i (b₂ * b))) τ.F) ψ := (Hom.comp_assoc _ _ _).symm
      _ = Hom.comp (Hom.comp τ.F (End.h (X.i (b₂ * b)))) ψ := by rw [TX.1.1 (b₂ * b)]
      _ = Hom.comp τ.F (Hom.comp (End.h (X.i b₂)) (Hom.comp (End.h (X.i b)) ψ)) := by
        rw [act_mul, Hom.comp_assoc, Hom.comp_assoc]
      _ = L.l ^ r • Hom.comp τ.F (Hom.comp (End.h (X.i b₂)) ρ) := by
        rw [e₅, Hom.comp_nsmul, Hom.comp_nsmul]
      _ = L.l ^ r • Hom.comp (Hom.comp τ.F ρ) (End.h (Y.i b₂)) := by
        rw [← hρ.1 b₂, Hom.comp_assoc]
      _ = L.l ^ r • Hom.comp k (L.mul Y 1) := by rw [e₆]
      _ = _ := by
        rw [Hom.comp_nsmul_id, smul_smul, pow_one, pow_succ]
  have pX' : IsPol X' (Cl.pbc τ.gA c) t := DivisibilityAtPlaceDescent.isPolarisation_baseChange ⟨τ.bc, τ.lin⟩ pX
  have aF := (TX.2.2.2.1 c)
  have a1 := (K.adj κ g X.X X'.X c (Cl.pbc τ.gA c)).1 τ.F τ.V _ (hpos (2 * Rank.r)) aF.1 τ.VF
  have aV := ((K.adj κ g X'.X X.X (Cl.pbc τ.gA c) c).1 τ.V τ.F _ (hpos (2 * Rank.r)) a1.2 TX.2.2.1).1
  have hadj : Adj (Cl.pbc τ.gA c) c' (Hom.comp φ (Hom.comp τ.V (End.h (X'.i (star (b₂ * b))))))
      (Hom.comp (End.h (X'.i (b₂ * b))) (Hom.comp τ.F ψ)) := fun T s x' y => by
    rw [Hom.comp_app, Hom.comp_app, Hom.comp_app, Hom.comp_app]
    have := pX'.ros (star (b₂ * b)) T s x' (Hom.app τ.F s (Hom.app ψ s y))
    rw [star_star] at this
    exact (aφ T s _ _).trans ((aV T s _ _).trans this)
  obtain ⟨k₃, hk₃⟩ := (K.adj κ g X'.X Y.X (Cl.pbc τ.gA c) c').2.2.2 O Y.i t (L.l ^ (r + 1)) _ _ k pY (hpos _)
    (IsogenyAtPlaceCancellation.cop_pow ht _) hadj hdiv
  have hfw := ((K.fw O W L g κ w (2 * r) t X X Y c c c' (L.mul X r) φ ht pX pY).1 (L.mul X r) ψ
    (IsogenyAtPlaceCancellation.mul_lin L X r) ha.lin (by rw [IsogenyAtPlaceCancellation.mul_mul', two_mul]) hψ (IsogenyAtPlaceCancellation.mult_mul L X c r) ha.mult).1
  obtain ⟨β, f₀, hβ, e₇⟩ := hfw.2 ⟨b, ρ, hb, e⟩
  have hf₀ : IsLinearQuasiInvertible f₀ := q_cancel (q_mul L X r) (by rw [← e₇]; exact q_comp (q_act X (ne_zero_of_unitAt L _ hβ)) hφ)
  obtain ⟨m', hm'⟩ := exists_degreeAt₂ L K w f₀ hf₀
  obtain ⟨X₃, ⟨τ₃⟩⟩ := (K.tw O W L g κ hl).1 r X
  have hr := (((rkc O W L g κ hl X).2 rX).2.2 w r X₃ τ₃).2.2
  have hsq := degreeAt_add_eq_of_square L K w (q_act X (ne_zero_of_unitAt L _ hβ)) hφ (q_mul L X r) hf₀ e₇ (IsogenyDegreeAtPlace.degreeAt_zero_of_unitAt L w X hβ) hd hr hm'
  have hmm : m' = m := by omega
  subst hmm
  have hV := TX.2.1.1
  have e₈ : Hom.comp f₀ (Hom.comp τ.V (End.h (X'.i (star (b₂ * b))))) = L.l • Hom.comp k₃ (End.h (X'.i β)) := by
    apply tors_free (hpos r)
    calc _ = Hom.comp (Hom.comp f₀ (L.mul X r)) (Hom.comp τ.V (End.h (X'.i (star (b₂ * b))))) := by
          rw [Hom.comp_assoc, Hom.nsmul_id_comp, Hom.comp_nsmul]
      _ = Hom.comp φ (Hom.comp (End.h (X.i β)) (Hom.comp τ.V (End.h (X'.i (star (b₂ * b)))))) := by
          rw [← e₇, Hom.comp_assoc]
      _ = Hom.comp φ (Hom.comp (Hom.comp τ.V (End.h (X'.i (star (b₂ * b))))) (End.h (X'.i β))) := by
          rw [← Hom.comp_assoc (End.h (X.i β)), ← hV β, Hom.comp_assoc, ← act_mul, mul_comm β (star (b₂ * b)), act_mul,
            ← Hom.comp_assoc τ.V]
      _ = Hom.comp (L.l ^ (r + 1) • k₃) (End.h (X'.i β)) := by rw [← hk₃]; simp only [Hom.comp_assoc]
      _ = _ := by rw [Hom.nsmul_comp, pow_succ, mul_smul]
  obtain ⟨dX⟩ := (UnitaryShimuraModels.lieEx_holds κ g X.X).1
  have hz := f0_zero L K hl rkc τ rX rX' hinj hu e₈ dX
  obtain ⟨X₁, ⟨τ₁⟩⟩ := (K.tw O W L g κ hl).1 1 X
  have q₁ := ((K.tw O W L g κ hl).2.2 1 X X₁ τ₁).1
  have hdv := ((K.dz O W L g κ hl w X X₁ τ₁ dX).2.1 Y f₀ hf₀.1).2.2 hz
  exact ((K.dg O W L g κ w X X₁ Y τ₁.F q₁).2.2.2.1 f₀ Rank.r m' hf₀ ((rX w).2 X₁ τ₁) hm' hdv).1
end IwahoriModel.KernelTangentVectors
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.style.haveILetI false
noncomputable section
namespace IwahoriModel.HeightAtPlaceOverField
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteSubgroupOrder _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.KernelSplittingProjector _root_.IwahoriModel.OrderAtPlaceMultiplicativity _root_.IwahoriModel.IsogenyDegreeAtPlace

variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W)

theorem exists_z (w : W) : ∃ z p q p' q' A B : O, (L.l : O) = z * p + (L.l : O) ^ 2 * q ∧
    1 - L.e w = z * p' + (L.l : O) * q' ∧ z = (L.l : O) * A + (1 - L.e w) * B := by
  obtain ⟨s, hs⟩ := idem_dvd L w
  obtain ⟨e, he⟩ : ∃ e, e = L.e w := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : O, l = (L.l : O) := ⟨_, rfl⟩
  rw [← he, ← hl] at hs
  rw [← he, ← hl]
  obtain ⟨E, hE⟩ : ∃ E, E = 3 * e ^ 2 - 2 * e ^ 3 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = s ^ 2 * (3 - 2 * e) * (1 + 2 * e) := ⟨_, rfl⟩
  have hA : E * (1 - E) = l ^ 2 * t := by
    rw [hE, ht]
    linear_combination (e * (1 - e) + l * s) * (3 - 2 * e) * (1 + 2 * e) * hs
  have hE2 : E - e = l * s * (2 * e - 1) := by
    linear_combination (2 * e - 1) * hs + hE
  refine ⟨l * E + (1 - E), E + l * (1 - E), -(l - 1) ^ 2 * t, 1 - E, (1 - l) * l * t + s * (2 * e - 1), E,
    (1 - e) * (1 + 2 * e), ?_, ?_, ?_⟩
  · linear_combination (-(l - 1) ^ 2) * hA
  · linear_combination (1 - l) * hA + hE2
  · linear_combination -hE

theorem gen_pow {z p q l : O} (h : l = z * p + l ^ 2 * q) (j : ℕ) : ∃ P Q, l = z * P + l ^ (j + 1) * Q := by
  induction j with
  | zero => exact ⟨0, 1, by ring⟩
  | succ j ih =>
    obtain ⟨P, Q, e⟩ := ih
    refine ⟨P + l ^ j * Q * p, l ^ (j + 1) * 0 + q * Q, ?_⟩
    linear_combination e + l ^ j * Q * h

theorem one_sub_mem (w : W) {I : Ideal O} {n : ℕ} (hl : (L.l : O) ∈ I) (hn : (1 - L.e w) ^ n ∈ I) : 1 - L.e w ∈ I := by
  obtain ⟨s, hs⟩ := idem_dvd L w
  have idem : IsIdempotentElem (Ideal.Quotient.mk I (1 - L.e w)) := by
    show _ * _ = _
    rw [← map_mul, Ideal.Quotient.eq]
    have h3 : (1 - L.e w) * (1 - L.e w) - (1 - L.e w) = (L.l : O) * (-s) := by linear_combination -hs
    rw [h3]; exact Ideal.mul_mem_right _ _ hl
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← idem.pow_succ_eq n, pow_succ, ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem.2 hn, zero_mul]

theorem card_place (w : W) : Nat.card (O ⧸ place L w) = L.l := by
  haveI : Fact L.l.Prime := ⟨L.prime⟩
  obtain ⟨s, hs⟩ := idem_dvd L w
  have he : Ideal.Quotient.mk (place L w) (L.e w) = 1 := by
    rw [← map_one (Ideal.Quotient.mk (place L w)), Ideal.Quotient.eq, ← neg_sub, neg_mem_iff]
    exact e_mem L w
  have hl : Ideal.Quotient.mk (place L w) (L.l : O) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (l_mem L w)
  have h0 : (1 : O ⧸ place L w) ≠ 0 := by
    intro h
    rw [← map_one (Ideal.Quotient.mk (place L w)), Ideal.Quotient.eq_zero_iff_mem, mem_place] at h
    obtain ⟨a, b, e⟩ := h
    refine L.e_ne w (a * L.e w + s * b) ?_
    linear_combination (L.e w) * e + b * hs
  have h1 : addOrderOf (1 : O ⧸ place L w) = L.l := by
    refine addOrderOf_eq_prime ?_ h0
    rw [nsmul_one, ← hl, map_natCast]
  rw [← h1]
  refine (addOrderOf_eq_card_of_forall_mem_zmultiples fun y => ?_).symm
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨n, b', e⟩ := L.split w b
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨n, ?_⟩
  have e1 := congrArg (Ideal.Quotient.mk (place L w)) e
  rw [map_mul, map_add, map_mul, map_mul, he, hl, mul_one, mul_one, zero_mul, add_zero, map_intCast] at e1
  rw [zsmul_one, e1]

theorem val_norm [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (w : W) {z p q p' q' A B : O} (hz : z ≠ 0)
    (h1 : (L.l : O) = z * p + (L.l : O) ^ 2 * q) (h2 : 1 - L.e w = z * p' + (L.l : O) * q')
    (h3 : z = (L.l : O) * A + (1 - L.e w) * B) : padicValNat L.l (Algebra.norm ℤ z).natAbs = 1 := by
  haveI : Fact L.l.Prime := ⟨L.prime⟩
  have hle : Ideal.span {z} ≤ place L w := by
    rw [Ideal.span_singleton_le_iff_mem, mem_place]
    exact ⟨A, B, h3⟩
  have hc := card_quot_span z hz
  have hn : (Algebra.norm ℤ z).natAbs ≠ 0 := fun h0 =>
    (Algebra.norm_ne_zero_iff.2 hz) (Int.natAbs_eq_zero.1 h0)
  haveI : Finite (O ⧸ Ideal.span {z}) := Nat.finite_of_card_ne_zero (by rw [hc]; exact hn)
  have hnat : ∀ y : O, L.l • Ideal.Quotient.mk (Ideal.span {z}) y = Ideal.Quotient.mk _ ((L.l : O) * y) := by
    intro y; rw [nsmul_eq_mul, map_mul, map_natCast]
  have hmem : ∀ a : O, z * a ∈ Ideal.span {z} := fun a => Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self z)
  have key := padic_quot L.l L.prime (Ideal.Quotient.factor hle).toAddMonoidHom ?_ ?_ ?_ ?_
  · rw [← hc, key, card_place, padicValNat_self]
  · intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ b, Ideal.Quotient.factor_mk hle b⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha : a ∈ place L w := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact (Ideal.Quotient.factor_mk hle a).symm.trans hx
    obtain ⟨u, v, rfl⟩ := (mem_place L).1 ha
    refine ⟨Ideal.Quotient.mk _ (u + q' * v), ?_⟩
    rw [hnat, Ideal.Quotient.eq]
    have e : (L.l : O) * u + (1 - L.e w) * v - (L.l : O) * (u + q' * v) = z * (p' * v) := by
      linear_combination v * h2
    rw [e]; exact hmem _
  · intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hnat]
    show Ideal.Quotient.factor hle (Ideal.Quotient.mk _ _) = 0
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (l_mem L w)
  · intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Ideal.Quotient.mk _ (q * b), ?_⟩
    rw [hnat, mul_smul, hnat, hnat, Ideal.Quotient.eq]
    have e : (L.l : O) * b - (L.l : O) * ((L.l : O) * (q * b)) = z * (p * b) := by
      linear_combination b * h1
    rw [e]; exact hmem _

variable [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O]

theorem height_field {Ω : Type} [Field Ω] [IsAlgClosed Ω] {g : ℕ} (w : W) (X : AbelianSchemeWithAction O Ω g) (hg : 0 < g)
    (hr : Rank.r * Module.finrank ℤ O = g) : Ord X.X (L.KernelAtPlace w (L.mul X 1)) (L.l ^ (2 * Rank.r)) := by
  haveI : Fact L.l.Prime := ⟨L.prime⟩
  obtain ⟨z, p, q, p', q', A, B, h1, h2, h3⟩ := exists_z L w
  have hl0 : (L.l : O) ≠ 0 := by
    intro h
    have h5 : (L.l : ℤ) • (1 : O) = 0 := by simpa using h
    rcases smul_eq_zero.1 h5 with h6 | h6
    · exact L.prime.ne_zero (by exact_mod_cast h6)
    · exact one_ne_zero h6
  have hz : z ≠ 0 := by
    rintro rfl
    have h5 : (L.l : O) * (1 - (L.l : O) * q) = 0 := by linear_combination h1
    have h6 := (mul_eq_zero.1 h5).resolve_left hl0
    exact L.e_ne w (L.e w * q) (by linear_combination (L.e w) * h6)
  obtain ⟨b', M, hM, hb⟩ := SpecialisationDegrees.exists_mul_eq_nat hz
  obtain ⟨a, m, hm, hMe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM.ne' L.l L.prime.ne_one
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => hm (h ▸ dvd_zero _)
  have hr0 : 0 < L.l ^ (a + 1) := pow_pos L.prime.pos _
  have hzb : (b' * L.l) * z = ((L.l ^ (a + 1) * m : ℕ) : O) := by
    have : (M : O) = ((L.l ^ a * m : ℕ) : O) := by rw [← hMe]
    push_cast at this ⊢
    linear_combination (L.l : O) * hb + (L.l : O) * this
  let β : End X.X := X.i z
  let γ : End X.X := X.i (b' * L.l)
  have g1 : γ * β = ((L.l ^ (a + 1) * m : ℕ) : End X.X) := by
    show X.i _ * X.i _ = _
    rw [← map_mul, hzb, map_natCast]
  have g2 : β * γ = ((L.l ^ (a + 1) * m : ℕ) : End X.X) := by
    show X.i _ * X.i _ = _
    rw [← map_mul, mul_comm, hzb, map_natCast]
  have hcop1 : Nat.Coprime L.l m := (Nat.Prime.coprime_iff_not_dvd L.prime).2 hm
  have hcop : Nat.Coprime (L.l ^ (a + 1)) m := hcop1.pow_left _
  obtain ⟨C, E, hC, hdeg, hCd, hEd⟩ : ∃ C E, Ord X.X (fun _ _ _ x => Hom.app (End.h β) _ x = 0 ∧ (L.l ^ (a + 1)) • x = 0) C ∧
      X.X.L.endDegree (End.h β).1 = C * E ∧ C ∣ (L.l ^ (a + 1)) ^ (2 * g) ∧ E ∣ m ^ (2 * g) := by
    by_cases hp : (L.l : Ω) = 0
    · have hmΩ : (m : Ω) ≠ 0 := by
        intro h0
        obtain ⟨a', b'', hab⟩ := Nat.isCoprime_iff_coprime.2 hcop1
        have := congrArg (Int.cast : ℤ → Ω) hab
        push_cast at this
        rw [hp, h0] at this
        simp at this
      obtain ⟨A', B', hA, hB, e, dA, dB⟩ := field_split β γ m (L.l ^ (a + 1)) hm0 hr0 hcop.symm hmΩ
        (by rw [mul_comm m]; exact g1) (by rw [mul_comm m]; exact g2)
      exact ⟨B', A', hB, by rw [e, mul_comm], dB, dA⟩
    · obtain ⟨A', B', hA, hB, e, dA, dB⟩ := field_split β γ (L.l ^ (a + 1)) m hr0 hm0 hcop
        (by push_cast; exact pow_ne_zero _ hp) g1 g2
      exact ⟨A', B', hA, e, dA, dB⟩
  rw [← pow_mul] at hCd
  obtain ⟨t, -, rfl⟩ := (Nat.dvd_prime_pow L.prime).1 hCd
  have hEp : ¬ L.l ∣ E := fun h => hm (L.prime.dvd_of_dvd_pow (h.trans hEd))
  have hE0 : E ≠ 0 := fun h => hEp (h ▸ dvd_zero _)
  have hC0 : L.l ^ t ≠ 0 := pow_ne_zero _ L.prime.ne_zero
  have v1 : padicValNat L.l (X.X.L.endDegree (End.h β).1) = t := by
    rw [hdeg, padicValNat.mul hC0 hE0, padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hEp, add_zero]
  have hn0 : (Algebra.norm ℤ z).natAbs ≠ 0 := fun h0 =>
    (Algebra.norm_ne_zero_iff.2 hz) (Int.natAbs_eq_zero.1 h0)
  have hdeg0 : X.X.L.endDegree (End.h β).1 ≠ 0 := by rw [hdeg]; exact mul_ne_zero hC0 hE0
  have hD := degCen_holds O Ω g X.X X.i z
  have v2 := congrArg (padicValNat L.l) hD
  rw [padicValNat.pow, padicValNat.pow, val_norm L w hz h1 h2 h3, v1] at v2
  have ht : t = 2 * Rank.r := by
    have hrk0 : 0 < Module.finrank ℤ O := Nat.pos_of_ne_zero fun h => by
      rw [h, mul_zero] at hr; omega
    apply Nat.eq_of_mul_eq_mul_left hrk0
    rw [v2, ← hr]; ring
  subst ht
  refine ord_congr X.X (fun T _ _ x => ?_) hC
  constructor
  · rintro ⟨k1, k2⟩
    have kz : z ∈ pointAnnihilator₂ X.i x := k1
    have kl : (L.l : O) ^ (a + 1) ∈ pointAnnihilator₂ X.i x := by
      show orderActionOnPoints _ _ _ = 0
      rw [← Nat.cast_pow, pt_nat, k2]
    obtain ⟨P, Q, e⟩ := gen_pow h1 a
    have ml : (L.l : O) ∈ pointAnnihilator₂ X.i x := by
      rw [e]; exact add_mem (Ideal.mul_mem_right _ _ kz) (Ideal.mul_mem_right _ _ kl)
    have me : 1 - L.e w ∈ pointAnnihilator₂ X.i x := by
      rw [h2]; exact add_mem (Ideal.mul_mem_right _ _ kz) (Ideal.mul_mem_right _ _ ml)
    have ml' : L.l ^ 1 • x = 0 := by
      rw [pow_one, ← pt_nat X.i]; exact ml
    refine ⟨by rw [Hom.app_nsmul_id]; exact ml', 1, ml', ?_⟩
    rw [pow_one]; exact me
  · rintro ⟨k1, n, -, k3⟩
    have ml' : L.l ^ 1 • x = 0 := by rwa [Hom.app_nsmul_id] at k1
    have ml : (L.l : O) ∈ pointAnnihilator₂ X.i x := by
      show orderActionOnPoints _ _ _ = 0
      rw [pt_nat, ← pow_one L.l, ml']
    have me := one_sub_mem L w (I := pointAnnihilator₂ X.i x) ml k3
    have kz : z ∈ pointAnnihilator₂ X.i x := by
      rw [h3]; exact add_mem (Ideal.mul_mem_right _ _ ml) (Ideal.mul_mem_right _ _ me)
    exact ⟨kz, by rw [pow_succ', mul_comm, mul_smul, ← pow_one L.l, ml', smul_zero]⟩
end IwahoriModel.HeightAtPlaceOverField

namespace IwahoriModel
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.OrderAtPlaceMultiplicativity _root_.IwahoriModel.IsogenyDegreeAtPlace _root_.IwahoriModel.HeightAtPlaceOverField in
theorem height_holds₂ : Height := by
  intro O _ _ _ _ _ W _ L g R _ _ _ w X hg hr
  have hq : IsLinearQuasiInvertible (X := X) (Y := X) (L.mul X 1) := ⟨IsogenyAtPlaceCancellation.mul_lin L X 1, quasiInvertible_nsmul_id (pow_pos L.prime.pos 1)⟩
  obtain ⟨d, h⟩ := exists_degreeAt L w hq
  obtain ⟨X', a, hX⟩ := exists_isActionBaseChange (toCl R) X
  have hm : Hom.m (L.mul X' 1) ≫ a = a ≫ Hom.m (L.mul X 1) := by
    obtain ⟨B, hB⟩ := bcHom_holds R _ (toCl R) g g X.X X'.X a X.X X'.X a hX.bc hX.bc
    have e2 : B (Hom.id X.X) = Hom.id X'.X :=
      ((hB _).2 (Hom.id X'.X) ((Category.id_comp a).trans (Category.comp_id a).symm)).symm
    have e3 : L.mul X' 1 = B (L.mul X 1) := by
      simp only [SplitPlaceIdempotents.mul]
      rw [map_nsmul, e2]
    rw [e3]
    exact (hB _).1
  have h' := order_kernelAt_baseChange L (toCl R) hX hX hm w h
  have e := Nat.pow_right_injective L.prime.two_le (_root_.UnitaryShimuraModels.FiniteSubgroupOrder.ord_unique X'.X h' (height_field L w X' hg hr))
  show Ord _ _ _
  rw [← e]
  exact h
end IwahoriModel
end
end
