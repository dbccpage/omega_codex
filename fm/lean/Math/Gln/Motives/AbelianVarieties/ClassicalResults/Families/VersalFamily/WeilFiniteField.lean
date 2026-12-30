import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.FrobeniusSemisimple

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Matrix Polynomial
open ShtukaTheory.Abelian (HomologyBasisIndex)
open MainClauses.AbelianCuspForms (Coord AbelianScheme IsBaseChange IsPowerMap)

namespace WeilFiniteFieldFibre

theorem cancel {R S U : Type} [CommRing R] [CommRing S] [CommRing U] {f : R →+* S} {h : S →+* U} {X : Over (Spec (.of R))} [GrpObj X]
    {Y : Over (Spec (.of S))} [GrpObj Y] {Z : Over (Spec (.of U))} [GrpObj Z] {pr : Y.left ⟶ X.left} {qr : Z.left ⟶ X.left}
    (hY : IsBaseChange f X Y pr) (hZ : IsBaseChange (h.comp f) X Z qr) :
    ∃ pr' : Z.left ⟶ Y.left, pr' ≫ pr = qr ∧ IsBaseChange h Y Z pr' := by
  have hs : sp (h.comp f) = sp h ≫ sp f := Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom h)
  have hp : IsPullback qr Z.hom X.hom (sp h ≫ sp f) := hs ▸ hZ.isPullback
  have hw : qr ≫ X.hom = (Z.hom ≫ sp h) ≫ sp f := hp.w.trans (Category.assoc _ _ _).symm
  have h1 := hY.isPullback.lift_fst qr (Z.hom ≫ sp h) hw
  have h2 := hY.isPullback.lift_snd qr (Z.hom ≫ sp h) hw
  generalize hY.isPullback.lift qr (Z.hom ≫ sp h) hw = pr' at h1 h2
  subst h1
  refine ⟨pr', rfl, IsPullback.of_right hp h2 hY.isPullback, fun T x y x' y' hx hy => hY.isPullback.hom_ext ?_ ?_⟩
  · have e1 := hY.mul _ x' y' (hY.down x') (hY.down y') rfl rfl
    have e2 := hZ.mul_left T (Over.mk ((T.hom ≫ sp h) ≫ sp f)) (𝟙 T.left)
      ((Category.id_comp _).trans ((Category.assoc _ _ _).trans (congrArg (T.hom ≫ ·) hs.symm))) x y (hY.down x') (hY.down y')
      ((Category.id_comp _).trans ((congrArg (· ≫ pr) hx).trans (Category.assoc _ _ _)))
      ((Category.id_comp _).trans ((congrArg (· ≫ pr) hy).trans (Category.assoc _ _ _)))
    exact e1.symm.trans ((Category.id_comp _).symm.trans (e2.trans (Category.assoc _ _ _).symm))
  · refine (Over.w (x' * y')).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg ((x * y).left ≫ ·) h2.symm)
    exact (congrArg (· ≫ sp h) (Over.w (x * y)).symm).trans (Category.assoc _ _ _)

theorem exists_factor {R k L : Type} [CommRing R] [Field k] [Finite k] [Field L] (i : k →+* L) (ψ : R →+* L)
    (h : ∀ r, ψ r ^ Nat.card k = ψ r) : ∃ ψ₀ : R →+* k, i.comp ψ₀ = ψ := by
  have hm : ∀ r, ∃ a, i a = ψ r := fun r =>
    (Polynomial.splits_X_pow_nat_card_sub_X (K := k)).mem_range_of_isRoot
      (FiniteField.X_pow_card_sub_X_ne_zero k Finite.one_lt_card) (i := i) (x := ψ r) (by simp [h r])
  choose u hu using hm
  exact ⟨{ toFun := u
           map_one' := i.injective (by rw [hu, map_one, map_one])
           map_mul' := fun a b => i.injective (by rw [map_mul, hu, hu, hu, map_mul])
           map_zero' := i.injective (by rw [hu, map_zero, map_zero])
           map_add' := fun a b => i.injective (by rw [map_add, hu, hu, hu, map_add]) }, RingHom.ext hu⟩

end WeilFiniteFieldFibre

theorem weilFinite (ℓ : ℕ) [Fact ℓ.Prime] : LWeilFinite ℓ := by
  intro g R k _ _ _ 𝒳 ψ F S τ M hℓ hτ hψ hM
  obtain ⟨ψ₀, rfl⟩ := WeilFiniteFieldFibre.exists_factor (algebraMap k (AlgebraicClosure k)) ψ fun r =>
    (hτ _).symm.trans (RingHom.congr_fun hψ r)
  obtain ⟨A₀, pr₀, h₀, -⟩ := MainClauses.AbelianCuspForms.base_change.1 R k ψ₀ 𝒳.X
  obtain ⟨pr, hpr, hB⟩ := WeilFiniteFieldFibre.cancel h₀ F.isBase
  obtain ⟨πs, -, -, hπs⟩ := MainClauses.AbelianCuspForms.frobenius_end k A₀
  have hπ₀ : IsPowerMap A₀ (πs 1) (Nat.card k) := pow_one (Nat.card k) ▸ (hπs 1).1
  obtain ⟨hpt, hup, hhom⟩ := MainClauses.AbelianCuspForms.base_hom _ _ _ _ _ _ _ pr pr hB hB
  obtain ⟨π, hπ, -⟩ := hup (πs 1)
  obtain ⟨e, he⟩ := hpt _ (algebraMap (AlgebraicClosure k) (AlgebraicClosure k))
  have hact : ∀ y : F.B.Pt, F.pt (y ≫ π) = sp τ ≫ F.pt y := fun y => by
    have h := hπ₀.2 _ _ τ hτ (e y)
    rw [Over.comp_left, he, Category.assoc, ← hπ] at h
    have h2 := congrArg (· ≫ pr₀) h
    refine (congrArg ((y ≫ π).left ≫ ·) hpr.symm).trans (Eq.trans ?_ (h2.trans ?_))
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pr₀) (Category.assoc _ _ _))
    · exact (Category.assoc _ _ _).trans (congrArg (sp τ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (y.left ≫ ·) hpr)))
  have hvec : ∀ a : HomologyBasisIndex g → ℚ_[ℓ], reindex finSumFinEquiv finSumFinEquiv (M.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) *ᵥ (a ∘ finSumFinEquiv.symm) =
      (M.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ a) ∘ finSumFinEquiv.symm := fun a => by
    rw [reindex_apply, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have hF : S.Induces S (· ≫ π) (reindex finSumFinEquiv finSumFinEquiv (M.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]))) := fun x => by
    obtain ⟨a, rfl⟩ : ∃ a : HomologyBasisIndex g → ℚ_[ℓ], a ∘ finSumFinEquiv.symm = x :=
      ⟨x ∘ finSumFinEquiv, by rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]⟩
    rw [hvec]
    exact F.isBase.hom_ext ((hM a).trans (hact _).symm)
  have hℓ' : (ℓ : AlgebraicClosure k) ≠ 0 := fun h => hℓ ((algebraMap k (AlgebraicClosure k)).injective (by
    rw [map_natCast, h, map_zero]))
  refine ⟨?_, ?_⟩
  · refine (LinearEquiv.isSemisimple_iff _ _ (LinearEquiv.funCongrLeft ℚ_[ℓ] ℚ_[ℓ] finSumFinEquiv.symm) ?_).2
      (frobenius_semisimple k A₀ F.B pr (πs 1) π hB hπ₀ hπ ℓ _ S _ hℓ' hF)
    exact LinearMap.ext fun a => (hvec a).symm
  · obtain ⟨p, _⟩ := CharP.exists k
    have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
    have : CharP (AlgebraicClosure k) p := charP_of_injective_algebraMap (algebraMap k _).injective p
    obtain ⟨n, hn, -⟩ := MainClauses.AbelianCuspForms.dimension _ F.B
    obtain ⟨P, -, -, hP⟩ := charpoly_holds _ p F.B n π hn ((hhom _ π hπ).1 hπ₀.1)
    refine ⟨P, ?_, (MainClauses.AbelianCuspForms.tree_of MainClauses.AbelianCuspForms.fromFermatFiles).weil_bound k A₀ F.B pr (πs 1) π P hB hπ₀ hπ hP⟩
    have h := (hP ℓ _ S _ hℓ' hF).1
    rw [charpoly_reindex] at h
    refine Polynomial.map_injective (PadicInt.Coe.ringHom (p := ℓ)) Subtype.val_injective ?_
    rw [← charpoly_map, Polynomial.map_map, RingHom.eq_intCast' ((PadicInt.Coe.ringHom (p := ℓ)).comp (Int.castRingHom _))]
    exact h

end AbelianMotives.ClassicalResults₂.VersalFamily
