import Gln.Results.AllFields.Purity.Companions
import Gln.Results.Clauses.IntegralRepresentations.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain Filter Matrix

namespace MainClauses.ArithmeticGeometry.Purity
open CharactersWithLocalConditions (Fld Qb)
open Model (Geometric Eigenvalues)
open _root_.MainClauses.ArithmeticGeometry.Field (IsChart IsLFunction inputs st_galois)

variable {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} {F : Type} [Field F] [NumberField F] {ℓ ℓ₁ r c : ℕ} [Fact ℓ.Prime] [Fact ℓ₁.Prime] {n : Fin c → ℕ}
  {ι : PadicAlgCl ℓ ≃+* ℂ} {ι₁ : PadicAlgCl ℓ₁ ≃+* ℂ} {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}
  {ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₁)} {τ : ∀ j, Gal(AlgebraicClosure F/F) →* GL (Fin (n j)) (PadicAlgCl ℓ)}
  {τ₁ : ∀ j, Gal(AlgebraicClosure F/F) →* GL (Fin (n j)) (PadicAlgCl ℓ₁)} {X : ∀ j, Data F (n j)}

theorem eigenvalues_sum (e : ∀ g, (ρ g).val.charpoly = ∏ j, (τ j g).val.charpoly) {𝔭} {b : Fin c → Multiset ℂ} (h : ∀ j, Eigenvalues ι (τ j) 𝔭 (b j)) :
    Eigenvalues ι ρ 𝔭 (Finset.univ.val.bind b) := fun 𝔓 p q g f => by
  rw [e, Polynomial.map_prod, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ => ((charpoly_monic _).map _).ne_zero)]
  exact Multiset.bind_congr fun j _ => h j 𝔓 p q g f

theorem companion_sum (e : ∀ g, (ρ g).val.charpoly = ∏ j, (τ j g).val.charpoly) (e₁ : ∀ g, (ρ₁ g).val.charpoly = ∏ j, (τ₁ j g).val.charpoly)
    (h : ∀ j, IsCompanion ι (τ j) ι₁ (τ₁ j)) : IsCompanion ι ρ ι₁ ρ₁ := (eventually_all.2 h).mono fun _ h => by
  choose b x y using h
  exact ⟨_, eigenvalues_sum e x, eigenvalues_sum e₁ y⟩

theorem isProduct (main : ∀ j, IsLFunction ε rec (X j).w (X j).ψ (X j).D (X j).m) (h : ∀ j, Belongs rec ι (τ j) (X j)) : IsProduct ε rec X := by
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F inputs
  obtain ⟨θ, t⟩ := (st_galois F k σ).2.2.2.1
  have : ContinuousMul ℂ := NonUnitalSeminormedRing.toContinuousMul
  have fe j := (h j).equation k σ θ t
  have sy j := symmetric t (fe j).factors.1
  have l j := (isLambda_iff (sy j)).1 (fe j).lambda
  have l' j := (isLambda_iff (symmetric (ρ := dual (τ j)) t (fe j).factors_dual.1)).1 (fe j).lambda_dual
  refine ⟨fun j => ⟨main j, (l j).1, (l' j).1⟩, fun s hs => ?_, fun s hs => ?_, fun s => ?_, fun s hs => ?_⟩
  · have := hasProd_prod (s := Finset.univ) fun j _ => (l j).2.1 s (hs j)
    rw [Finset.prod_div_distrib] at this
    simpa only [Finset.prod_inv_distrib] using this
  · have := hasProd_prod (s := Finset.univ) fun j _ => (l' j).2.1 s (by rw [Int.cast_neg]; exact hs j)
    rw [Finset.prod_div_distrib] at this
    simpa only [Finset.prod_inv_distrib, Int.cast_neg, neg_div, sub_neg_eq_add] using this
  · have fin (j) : (Function.mulSupport fun v => (X j).D.eps v s).Finite := by
      obtain ⟨_, _, _, d⟩ := (main j).completed
      exact (eventually_cofinite.1 d.rootNumber.1).subset fun v hv e => hv (congrFun e s)
    rw [finprod_prod_comm Finset.univ (fun v j => (X j).D.eps v s) fun j _ => fin j, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => ((fe j).equation s).trans (by rw [epsilon_eq (sy j)])
  · obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hs
    exact ⟨j, (l j).2.2 s hj⟩

theorem isMember {P : IsobaricReciprocityDirectSums.Split (PadicAlgCl ℓ) r n} (rep : P.Rep ρ τ) (h : ∀ j, IsIrreducible (τ j) ∧ Belongs rec ι (τ j) (X j)) : IsMember rec ι ρ X := by
  have geo (k : Fld) [NumberField k] (σ : k ≃+* F) (θ) (t : IsChart σ θ) (i : Qb ≃ₐ[k] AlgebraicClosure k) :
      IsGeometric ((ρ.comp θ.toMonoidHom).comp i.autCongr.symm.toMonoidHom) :=
    (IsobaricReciprocityDirectSums.st_geometric k ℓ r c n P _ (fun j => ((τ j).comp θ.toMonoidHom).comp i.autCongr.symm.toMonoidHom) fun _ => rep _).2
      fun j => (Field.geometric_iff st_galois t i).1 (h j).2.side.geometric.1
  refine ⟨?_, ⟨τ, fun g => ((IsobaricReciprocityDirectSums.st_charpoly _ _ _ _ P).2 _ _ (rep g)).1, h⟩, fun k _ σ θ t => ?_⟩
  · obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F inputs
    obtain ⟨θ, t⟩ := (st_galois F k σ).2.2.2.1
    obtain ⟨i⟩ := Etale.nonempty_equiv k
    exact (Field.geometric_iff st_galois t i).2 (geo k σ θ t i)
  · obtain ⟨i⟩ := Etale.nonempty_equiv k
    have rep' : P.Rep (ρ.comp θ.toMonoidHom) fun j => (τ j).comp θ.toMonoidHom := fun _ => rep _
    exact ⟨DualFunctionalEquation.finiteFactors_sum i rep' (geo k σ θ t i) fun j => ((h j).2.equation k σ θ t).factors.1.finite,
      DualFunctionalEquation.finiteFactors_sum i (DualFunctionalEquation.rep_dual rep') (DualFunctionalEquation.st_geometric k ℓ r _ (geo k σ θ t i)) fun j => ((h j).2.equation k σ θ t).factors_dual.1.finite⟩

theorem exists_split_conj {G E : Type} [Group G] [Field E] {P : IsobaricReciprocityDirectSums.Split E r n} {S S' : G →* GL (Fin r) E} {τ : ∀ j, G →* GL (Fin (n j)) E}
    (rep : P.Rep S τ) {T : GL (Fin r) E} (e : ∀ g, S' g = T * S g * T⁻¹) : ∃ P' : IsobaricReciprocityDirectSums.Split E r n, P'.Rep S' τ := by
  have cancel (i j) : P.p i * T⁻¹.val * (T.val * P.s j) = P.p i * P.s j := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc T⁻¹.val, T.inv_mul, Matrix.one_mul]
  refine ⟨⟨fun i => P.p i * T⁻¹.val, fun i => T.val * P.s i, fun i => (cancel i i).trans (P.one i), fun i j h => (cancel i j).trans (P.zero i j h), ?_⟩,
    fun g i => ⟨?_, ?_⟩⟩
  · have e := congrArg (T.val * · * T⁻¹.val) P.sum
    simp only [Finset.mul_sum, Finset.sum_mul, mul_one, T.mul_inv] at e
    exact (Finset.sum_congr rfl fun i _ => by simp only [Matrix.mul_assoc]).trans e
  · change P.p i * T⁻¹.val * (S' g).val = (τ i g).val * (P.p i * T⁻¹.val)
    rw [e, Matrix.mul_assoc, ← Units.val_mul, mul_assoc T, inv_mul_cancel_left, Units.val_mul, ← Matrix.mul_assoc, (rep g i).1, Matrix.mul_assoc]
  · change (S' g).val * (T.val * P.s i) = T.val * P.s i * (τ i g).val
    rw [e, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, Matrix.mul_assoc, (rep g i).2, Matrix.mul_assoc]

theorem st_systems : St_systems := fun crit pure a ε rec L F _ _ ℓ r _ ι U int => by
  have B := (IntegralRep.main F ℓ).basics
  obtain ⟨s⟩ := B.series U
  have all := ((crit F ℓ r).2 U).1.out 1 3
  have geo (j) : Geometric (s.factor j).toHom.toMonoidHom := all.1 int _ _ ((B.constituent U s _).2 ⟨j, .refl _ _, fun _ _ => rfl⟩)
  have irr (j) : IsIrreducible (s.factor j).toHom.toMonoidHom := s.irreducible j
  have char (g) : (U.toHom.toMonoidHom g).val.charpoly = ∏ j, ((s.factor j).toHom.toMonoidHom g).val.charpoly :=
    (IntegralRep.AdicJordanHolder.series_charpoly IntegralRep.flag_charpoly s g).1
  have size : ∑ j, s.dim j = r := by
    have e := congrArg Polynomial.natDegree (char 1)
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => charpoly_monic _] at e
    simpa only [charpoly_natDegree_eq_dim, Fintype.card_fin] using e.symm
  choose w hw using fun j => (Field.geometric F inputs st_galois L ℓ _ ι _ (geo j)).2 (irr j)
  choose X _ hX using fun j => pure a ε rec L F ℓ _ ι _ (w j) (geo j) (hw j)
  have one (ℓ₁ : ℕ) [Fact ℓ₁.Prime] (ι₁ : PadicAlgCl ℓ₁ ≃+* ℂ) : ∃ ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₁), Continuous ρ₁ ∧ IsSemisimple ρ₁ ∧
      ∀ ρ₂ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₁), Continuous ρ₂ → IsSemisimple ρ₂ →
        (IsCompanion ι U.toHom.toMonoidHom ι₁ ρ₂ ↔ ∃ T, ∀ g, ρ₂ g = T * ρ₁ g * T⁻¹) ∧ ((∃ T, ∀ g, ρ₂ g = T * ρ₁ g * T⁻¹) → IsMember rec ι₁ ρ₂ X) := by
    choose τ g₁ _ q using fun j => ((hX j).companions ℓ₁ ι₁).1
    have b j := ((hX j).companions ℓ₁ ι₁).2 _ (g₁ j) (q j)
    have b j := And.intro ((b j).side.cuspidal.2 ((hX j).own.side.cuspidal.1 (irr j))) (b j)
    obtain ⟨P, ρ₁, rep⟩ := IsobaricReciprocityDirectSums.st_assemble _ _ r _ _ τ size
    have ss := (IsobaricReciprocityDirectSums.st_semisimple _ _ r _ _ P ρ₁ τ rep fun j => (b j).1).1
    have g := (isMember rep b).geometric
    have comp {P : IsobaricReciprocityDirectSums.Split _ r s.dim} {ρ₂} (rep : P.Rep ρ₂ τ) := companion_sum char (fun g => ((IsobaricReciprocityDirectSums.st_charpoly _ _ _ _ P).2 _ _ (rep g)).1) q
    have R := modelsAdic.2 a ε rec L F ℓ₁ r ι₁
    obtain ⟨ψ, i, mt⟩ := R.automorphic ρ₁ g ss
    exact ⟨ρ₁, g.1, ss, fun ρ₂ c₂ s₂ => ⟨⟨fun q₂ => (R.representation_unique ρ₁ ρ₂ ψ i g.1 ss c₂ s₂ mt).1 (((comp rep).symm.trans q₂).matching mt),
      fun ⟨_, e⟩ => (exists_split_conj rep e).elim fun _ => comp⟩, fun ⟨_, e⟩ => (exists_split_conj rep e).elim fun _ rep => isMember rep b⟩⟩
  have mem (ℓ₁ : ℕ) [Fact ℓ₁.Prime] (ι₁ : PadicAlgCl ℓ₁ ≃+* ℂ) (ρ₂ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₁)) (c₂ : Continuous ρ₂)
      (s₂ : IsSemisimple ρ₂) (q : IsCompanion ι U.toHom.toMonoidHom ι₁ ρ₂) : IsMember rec ι₁ ρ₂ X :=
    (one ℓ₁ ι₁).elim fun _ h => (h.2.2 ρ₂ c₂ s₂).2 ((h.2.2 ρ₂ c₂ s₂).1.1 q)
  refine ⟨_, _, X, isProduct (fun j => (hX j).main) fun j => (hX j).own, ⟨⟨_, char, fun j => ⟨irr j, (hX j).own⟩⟩, ?_⟩,
    fun ℓ₁ _ ι₁ => (one ℓ₁ ι₁).imp fun _ h => ⟨h.1, h.2.1, fun ρ₂ c₂ s₂ => (h.2.2 ρ₂ c₂ s₂).1⟩, mem,
    fun ℓ₁ ℓ₂ _ _ ι₁ ι₂ ρ₁ ρ₂ c₁ s₁ q₁ c₂ s₂ q₂ k _ σ θ t v V₁ V₂ h₁ h₂ => ?_⟩
  · obtain ⟨ρ₁, c₁, s₁, h⟩ := one ℓ ι
    have q := (h ρ₁ c₁ s₁).1.2 ⟨1, fun g => by rw [one_mul, inv_one, mul_one]⟩
    exact q.trans q.symm
  · obtain ⟨i⟩ := Etale.nonempty_equiv k
    have g₁ := (mem ℓ₁ ι₁ ρ₁ c₁ s₁ q₁).geometric
    obtain ⟨ψ, iso, mt⟩ := (modelsAdic.2 a ε rec L F ℓ₁ r ι₁).automorphic ρ₁ g₁ s₁
    obtain ⟨A, h⟩ := ((Field.forms inputs L σ).isobaric r ψ).2.1.1 iso
    rw [← DualFunctionalEquation.comp_symm_comp i (MonoidHom.comp _ _)] at h₁ h₂
    exact isobaricIndependence k i ℓ₁ ℓ₂ ι₁ ι₂ r _ _ A ((Field.geometric_iff st_galois t i).1 g₁)
      ((Model.semisimple_iff i.autCongr.symm _).1.2 ((Model.semisimple_iff θ ρ₁).1.2 s₁)) ((Field.geometric_iff st_galois t i).1 (mem ℓ₂ ι₂ ρ₂ c₂ s₂ q₂).geometric)
      ((Model.semisimple_iff i.autCongr.symm _).1.2 ((Model.semisimple_iff θ ρ₂).1.2 s₂)) ((Field.matching_iff st_galois t i h).1 mt)
      ((Field.matching_iff st_galois t i h).1 ((q₁.symm.trans q₂).matching mt)) v V₁ V₂ h₁ h₂

theorem st_pieces : St_pieces := fun piece pure a ε rec L F _ _ ℓ r d _ ρ U int => by
  refine ⟨(piece F ℓ r d ρ U int).1, fun w h alt => ?_⟩
  obtain ⟨p, geo⟩ := (piece F ℓ r d ρ U int).2 w h
  refine ⟨(geo alt).1, fun ι => (pure a ε rec L F ℓ d ι _ w (geo alt).2 (p ι)).imp fun X hX => ⟨hX.1, hX.2, fun v away un s => ?_⟩⟩
  have B := (IntegralRep.main F ℓ).basics
  obtain ⟨g, 𝔓, ov, frob⟩ := B.frobenius v
  obtain ⟨Q, has, e⟩ := ((hX.2.own.side.factors _).2 rfl).1.away v away
  have := ov.1
  have := ov.2
  have := v.isMaximal
  obtain ⟨keeps, rfl⟩ := has 𝔓 (Ideal.IsMaximal.of_liesOver_isMaximal 𝔓 v.asIdeal) ov.2 g frob
  have top : FontaineMazurTheory.fixedVectors (dual U.toHom.toMonoidHom) (𝔓.inertia Gal(AlgebraicClosure F/F)) = ⊤ := Submodule.eq_top_iff'.2 fun x t ht => by
    rw [show dual U.toHom.toMonoidHom t = 1 from (congrArg (inverseTranspose _ d) (un 𝔓 ov t ht)).trans (map_one _), Units.val_one, one_mulVec]
  rw [e, IntegralRep.Rep.eulerFactor, B.unramified U v g un ⟨𝔓, ov, frob⟩,
    IntegralRep.CharpolyAlongFlags.charpoly_of_equiv (LinearEquiv.ofTop _ top) _ (dual U.toHom.toMonoidHom g⁻¹).val.mulVecLin fun _ => rfl,
    Matrix.charpoly_mulVecLin, DualFunctionalEquation.dual_val_eq, inv_inv, charpoly_transpose]
  rfl

end MainClauses.ArithmeticGeometry.Purity
