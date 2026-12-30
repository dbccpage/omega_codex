import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.FrobeniusLinearAlgebra
import Gln.Results.Clauses.AbelianVarieties.Assembly.HypothesesFromFaltings
import Gln.Results.Clauses.AbelianVarieties.Assembly.GeometricTheorems

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NeronModelInfra GoodReductionJacobian Matrix Polynomial
open MainClauses.AbelianCuspForms

theorem charpoly_holds : St_charpoly :=
  MainClauses.AbelianCuspForms.charpoly degree_form MainClauses.AbelianCuspForms.resultant MainClauses.AbelianCuspForms.integral sizes det_aeval
    (degree_size (rank_points MainClauses.AbelianCuspForms.infinitesimal rank_dvd dimension) (finite_subgroup MainClauses.AbelianCuspForms.count)
      kernel_size MainClauses.AbelianCuspForms.lift) MainClauses.AbelianCuspForms.lift MainClauses.AbelianCuspForms.count end_ring

theorem exists_kernel_component {k : Type} [Field k] [IsAlgClosed k] (A B : AbelianVariety k) (φ : A.X ⟶ B.X)
    (hφ : IsMonHom φ) : ∃ (C : AbelianVariety k) (j : C.X ⟶ A.X), IsMonHom j ∧ IsClosedImmersion j.left ∧ j ≫ φ = 1 ∧
      ∃ Z : Set A.Pt, Z.Finite ∧ ∀ y : A.Pt, y ≫ φ = 1 → ∃ s ∈ Z, ∃ a : C.Pt, y = s * (a ≫ j) := by
  have hG := (subgroup_law k A).2 B φ hφ
  have hm := PGroups.mem_kernel_iff φ
  generalize pullback.fst φ.left (1 : Over.mk (𝟙 (Spec (.of k))) ⟶ B.X).left = κ at hG hm
  obtain ⟨M, hM⟩ := (subgroup_law k A).1 _ κ hG
  have := hG.1
  obtain ⟨G₀, i, L₀, n, hi, hirr, hn, -, -, -, -, hadd, -, S, hS, hcov⟩ :=
    RelativeGroupLaw.exists_isClosedImmersion_smoothOfRelativeDimension_range_eq_connectedComponent_of_perfectField k M
  have hsm : Smooth (i ≫ κ ≫ A.X.hom) := SmoothOfRelativeDimension.smooth n _
  have hb : AbelianSchemePropertyBundle k (i ≫ κ ≫ A.X.hom) :=
    { smooth := hsm
      proper := inferInstance
      connectedFibres := fun s => by
        rw [Set.eq_univ_of_forall (s := (i ≫ κ ≫ A.X.hom).base ⁻¹' {s}) fun x =>
          Subsingleton.elim (α := PrimeSpectrum k) _ _]
        exact isConnected_univ
      hasGroupLaw := ⟨L₀⟩ }
  obtain ⟨h₁, h₂, hL⟩ := of_bundle.1 k G₀ _ L₀ hb
  let C : AbelianVariety k := @AbelianVariety.mk k _ (Over.mk (i ≫ κ ≫ A.X.hom)) L₀.grpObjOverMk h₁ h₂
  let _ : GrpObj C.X := C.grp
  let j : C.X ⟶ A.X := Over.homMk (i ≫ κ) (Category.assoc _ _ _)
  have hL' : law C.X = L₀ := hL
  have hj : IsMonHom j := ((law_spec k C.X).2.2 A.X j).2 (by
    rw [hL']
    intro T t x y
    have e : ∀ z : SchemeHomOver t (i ≫ κ ≫ A.X.hom), NeronModelInfra.schemeHomOverComp z (homAsPoint j) =
        NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp z
          (⟨i, rfl⟩ : SchemeHomOver (i ≫ κ ≫ A.X.hom) (κ ≫ A.X.hom)))
          (⟨κ, rfl⟩ : SchemeHomOver (κ ≫ A.X.hom) A.X.hom) := fun z => Subtype.ext (Category.assoc z.1 i κ).symm
    exact (e _).trans ((congrArg (fun z => NeronModelInfra.schemeHomOverComp z
      (⟨κ, rfl⟩ : SchemeHomOver (κ ≫ A.X.hom) A.X.hom)) (hadd t x y)).trans
      ((hM t _ _).trans (congrArg₂ ((law A.X).mul t) (e x).symm (e y).symm))))
  have key : ∀ t : Spec (.of k) ⟶ Spec (.of k), t = 𝟙 _ → ∃ Z : Set (Over.mk t ⟶ A.X), Z.Finite ∧
      ∀ y : Over.mk t ⟶ A.X, y ≫ φ = 1 → ∃ s ∈ Z, ∃ a : Over.mk t ⟶ C.X, y = s * (a ≫ j) := by
    rintro _ rfl
    let u : SchemeHomOver (𝟙 (Spec (.of k))) (κ ≫ A.X.hom) → (Over.mk (𝟙 (Spec (.of k))) ⟶ A.X) := fun s =>
      Over.homMk (s.1 ≫ κ) ((Category.assoc _ _ _).trans s.2)
    refine ⟨u '' S, hS.image u, fun y hy => ?_⟩
    obtain ⟨z, hz⟩ := PGroups.exists_lift κ _ y ((hm _ y).2 hy)
    obtain ⟨s, hs, a, ha⟩ := hcov z
    let a' : Over.mk (𝟙 (Spec (.of k))) ⟶ C.X := Over.homMk a.1 a.2
    refine ⟨u s, ⟨s, hs, rfl⟩, a', ((law_spec k A.X).1 _).1.1 ?_⟩
    refine hz.symm.trans (Eq.trans ?_ ((((law_spec k A.X).1 _).2.2 (u s)).2.2 (a' ≫ j)).symm)
    rw [ha]
    exact (hM _ _ _).trans (congrArg₂ ((law A.X).mul (𝟙 _)) rfl (Subtype.ext (Category.assoc a.1 i κ)))
  exact ⟨C, j, hj, inferInstanceAs (IsClosedImmersion (i ≫ κ)), (hm _ j).1 ⟨i, rfl⟩, key _ (Spec.map_id _)⟩

theorem exists_kernel_retraction {k : Type} [Field k] [IsAlgClosed k] (A : AbelianVariety k) (φ : A.X ⟶ A.X)
    (hφ : IsMonHom φ) : ∃ (e : A.X ⟶ A.X) (n : ℕ) (Z : Set A.Pt), IsMonHom e ∧ 0 < n ∧ e ≫ φ = 1 ∧ Z.Finite ∧
      ∀ y : A.Pt, y ≫ φ = 1 → y ≫ e = 1 → y ^ n ∈ Z := by
  obtain ⟨C, j, hj, hc, h0, Z, hZ, hcov⟩ := exists_kernel_component A A φ hφ
  obtain ⟨r, n, hr, hn, hjr⟩ := retraction_closed k A C j hj hc
  refine ⟨r ≫ j, n, (fun s => s ^ n * (s ≫ r ≫ j)⁻¹) '' Z, inferInstance, hn, ?_, hZ.image _, fun y hy he => ?_⟩
  · rw [Category.assoc, h0, MonObj.comp_one]
  · obtain ⟨s, hs, a, rfl⟩ := hcov y hy
    refine ⟨s, hs, ?_⟩
    have h1 : (a ≫ j) ≫ r ≫ j = (a ≫ j) ^ n := by
      rw [Category.assoc, ← Category.assoc j, hjr, ← Category.assoc, MonObj.comp_pow, Category.comp_id, MonObj.pow_comp]
    rw [MonObj.mul_comp, h1] at he
    rw [Commute.mul_pow (EndomorphismCharpoly.comm A _ _ _), eq_inv_of_mul_eq_one_right he]

theorem eq_zero_of_finite {ℓ n : ℕ} [Fact ℓ.Prime] {M : Type} [Group M] (S : Coord ℓ n M) (w : Fin n → ℚ_[ℓ]) {Z : Set M}
    (hZ : Z.Finite) (h : ∀ c : ℚ_[ℓ], S.p (.ofAdd (c • w)) ∈ Z) : w = 0 := by
  let f : Multiplicative ℚ_[ℓ] →* M := MonoidHom.mk' (fun c => S.p (.ofAdd (c.toAdd • w))) fun a b => by
    rw [toAdd_mul, add_smul, ofAdd_add, map_mul]
  have : Finite f.range := hZ.subset (by rintro _ ⟨c, rfl⟩; exact h _)
  have hN : (Nat.card f.range : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h1 : ∀ c : ℚ_[ℓ], f (.ofAdd c) = 1 := fun c => by
    have h2 := congrArg Subtype.val (pow_card_eq_one' (x := f.rangeRestrict (.ofAdd (c / Nat.card f.range))))
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hN] at h2
    exact h2
  funext i
  by_contra hi
  obtain ⟨d, hd⟩ := NormedField.exists_one_lt_norm ℚ_[ℓ]
  have h3 := (S.ker _).1 (h1 (d / w i)) i
  rw [toAdd_ofAdd, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi] at h3
  exact h3.not_gt hd

section
variable {k : Type} [Field k] {A₀ : AbelianVariety k} {B : AbelianVariety (AlgebraicClosure k)}
  {pr : B.X.left ⟶ A₀.X.left} {π₀ : A₀.X ⟶ A₀.X} {π : B.X ⟶ B.X}

theorem point_ext (hB : IsBaseChange (algebraMap _ _) A₀.X B.X pr) {y z : B.Pt} (h : y.left ≫ pr = z.left ≫ pr) : y = z :=
  Over.OverMorphism.ext (hB.isPullback.hom_ext h ((Over.w y).trans (Over.w z).symm))

theorem frobenius_iter_comp_pr {q : ℕ} (hB : IsBaseChange (algebraMap _ _) A₀.X B.X pr) (h₀ : IsPowerMap A₀ π₀ q)
    (hπ : π.left ≫ pr = pr ≫ π₀.left) {σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k} (hσ : ∀ x, σ x = x ^ q)
    (y : B.Pt) (m : ℕ) : (y ≫ RosatiTraceWeilBound.endPower π m).left ≫ pr =
      Spec.map (CommRingCat.ofHom ((σ ^ m : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
        AlgebraicClosure k →+* AlgebraicClosure k)) ≫ y.left ≫ pr := by
  obtain ⟨e, he⟩ := (base_hom _ _ _ _ _ _ _ pr pr hB hB).1 _ (algebraMap (AlgebraicClosure k) (AlgebraicClosure k))
  induction m with
  | zero =>
    have h : Spec.map (CommRingCat.ofHom ((σ ^ 0 : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
        AlgebraicClosure k →+* AlgebraicClosure k)) = 𝟙 _ := by
      rw [pow_zero]
      exact Spec.map_id _
    rw [h]
    exact (congrArg (fun z : B.Pt => z.left ≫ pr) (Category.comp_id y)).trans (Category.id_comp _).symm
  | succ m ih =>
    have h := h₀.2 _ _ (σ : AlgebraicClosure k →+* AlgebraicClosure k) hσ (e (y ≫ RosatiTraceWeilBound.endPower π m))
    rw [Over.comp_left, he, Category.assoc, ← hπ, ih] at h
    have h2 : Spec.map (CommRingCat.ofHom ((σ ^ (m + 1) : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
        AlgebraicClosure k →+* AlgebraicClosure k)) =
        Spec.map (CommRingCat.ofHom (σ : AlgebraicClosure k →+* AlgebraicClosure k)) ≫
        Spec.map (CommRingCat.ofHom ((σ ^ m : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
        AlgebraicClosure k →+* AlgebraicClosure k)) := by
      rw [← Spec.map_comp, pow_succ']
      rfl
    rw [h2]
    refine Eq.trans ?_ (h.trans (Category.assoc _ _ _).symm)
    exact (congrArg (fun z : B.Pt => z.left ≫ pr) (Category.assoc y (RosatiTraceWeilBound.endPower π m) π).symm).trans
      (Category.assoc _ _ _)

theorem exists_iter_comm [PerfectField k] {q : ℕ} (hB : IsBaseChange (algebraMap _ _) A₀.X B.X pr)
    (h₀ : IsPowerMap A₀ π₀ q) (hπ : π.left ≫ pr = pr ≫ π₀.left) {σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k}
    (hσ : ∀ x, σ x = x ^ q) (e : B.X ⟶ B.X) :
    ∃ m : ℕ, 0 < m ∧ ∀ y : B.Pt, (y ≫ RosatiTraceWeilBound.endPower π m) ≫ e = (y ≫ e) ≫ RosatiTraceWeilBound.endPower π m := by
  obtain ⟨H, hn, hf, hH⟩ := morphismStabiliserFiniteIndex_holds k A₀ A₀ B B pr pr hB hB e
  obtain ⟨-, s, hs, -⟩ := conjugate k _ A₀ B pr hB
  refine ⟨H.index, Nat.pos_of_ne_zero hf.index_ne_zero, fun y => point_ext hB ?_⟩
  obtain ⟨s₁, s₂⟩ := (hs (σ ^ H.index) _).1 rfl
  have h1 := hH _ (H.pow_index_mem σ) _ s₁ s₂
  have hid : ∀ z : B.Pt, z.left ≫ B.X.hom = 𝟙 (Spec (.of (AlgebraicClosure k))) := fun z =>
    (Over.w z).trans (Spec.map_id _)
  have h2 : (y ≫ RosatiTraceWeilBound.endPower π H.index).left ≫ s (σ ^ H.index) =
      Spec.map (CommRingCat.ofHom ((σ ^ H.index : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
        AlgebraicClosure k →+* AlgebraicClosure k)) ≫ y.left := by
    refine hB.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, s₁, frobenius_iter_comp_pr hB h₀ hπ hσ]
      exact (Category.assoc _ _ _).symm
    · rw [Category.assoc, s₂, ← Category.assoc, hid]
      exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
        ((congrArg (_ ≫ ·) (hid y).symm).trans (Category.assoc _ _ _).symm))
  rw [frobenius_iter_comp_pr hB h₀ hπ hσ, Over.comp_left, Category.assoc, ← h1, ← Category.assoc, h2]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
end

theorem frobenius_semisimple (k : Type) [Field k] [Finite k] (A₀ : AbelianVariety k)
    (B : AbelianVariety (AlgebraicClosure k)) (pr : B.X.left ⟶ A₀.X.left) (π₀ : A₀.X ⟶ A₀.X) (π : B.X ⟶ B.X)
    (hB : IsBaseChange (algebraMap _ _) A₀.X B.X pr) (h₀ : IsPowerMap A₀ π₀ (Nat.card k))
    (hπ : π.left ≫ pr = pr ≫ π₀.left) (ℓ n : ℕ) [Fact ℓ.Prime] (S : Coord ℓ n B.Pt) (F : Matrix (Fin n) (Fin n) ℚ_[ℓ])
    (hℓ : (ℓ : AlgebraicClosure k) ≠ 0) (hF : S.Induces S (· ≫ π) F) : Module.End.IsSemisimple (Matrix.toLin' F) := by
  obtain ⟨p, _⟩ := CharP.exists k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have : CharP (AlgebraicClosure k) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have := Fintype.ofFinite k
  obtain ⟨σ, hσ⟩ : ∃ σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k, ∀ x, σ x = x ^ Nat.card k :=
    ⟨FiniteField.frobeniusAlgEquivOfAlgebraic k _, fun x => by rw [Nat.card_eq_fintype_card]; rfl⟩
  obtain ⟨g, hg, -⟩ := dimension _ B
  have hm : IsMonHom π := ((base_hom _ _ _ _ _ _ _ pr pr hB hB).2.2 π₀ π hπ).1 h₀.1
  obtain ⟨P, hP, -, hch⟩ := charpoly_holds _ p B g π hg hm
  have hPF : aeval F P = 0 := by
    have h := Matrix.aeval_self_charpoly F
    rw [(hch ℓ n S F hℓ hF).1] at h
    exact (aeval_map_algebraMap ℚ_[ℓ] F P).symm.trans h
  obtain ⟨Q, hQ, nil⟩ := exists_int_squarefree (k := ℚ_[ℓ]) hP.ne_zero hPF
  obtain ⟨ev, h1, hX, hev⟩ := (end_ring _ B.X B.X (isCommMonObj_of_isProper_of_geometricallyIntegral B.X)).2.2 π hm
  have hx := EndomorphismCharpoly.induces_aeval B S π F hF ev h1 hX (fun G H => (hev G H).2.1) (fun G H => (hev G H).2.2) Q
  obtain ⟨e, N, Z, he, hN, hex, hZ, hfin⟩ := exists_kernel_retraction B (ev Q) (hev Q 0).1
  obtain ⟨E, hE⟩ : ∃ E, S.Induces S (· ≫ e) E :=
    TateLatticeCoordinates.exists_induces S S (MonoidHom.mk' (· ≫ e) fun a b => MonObj.mul_comp a b e)
  obtain ⟨m, hm0, hc⟩ := exists_iter_comm hB h₀ hπ hσ e
  have kill : ∀ (u : B.Pt → B.Pt) (U : Matrix (Fin n) (Fin n) ℚ_[ℓ]), S.Induces S u U → ∀ v, U *ᵥ v = 0 →
      ∀ c : ℚ_[ℓ], u (S.p (.ofAdd (c • v))) = 1 := fun u U hU v hv c => by
    rw [← hU, Matrix.mulVec_smul, hv, smul_zero, ofAdd_zero, _root_.map_one]
  refine isSemisimple_toLin'_of_retraction (E := E) (fun v hv => ?_) hQ nil hm0 ?_ ?_ fun v hv hv' => ?_
  · refine eq_zero_of_finite S v (Set.finite_singleton 1) fun c => point_ext hB ?_
    have := RosatiTraceWeilBound.isMonHom_iter π 1
    have h2 := frobenius_iter_comp_pr hB h₀ hπ hσ (S.p (.ofAdd (c • v))) 1
    have h3 := frobenius_iter_comp_pr hB h₀ hπ hσ 1 1
    have h4 : S.p (.ofAdd (c • v)) ≫ RosatiTraceWeilBound.endPower π 1 = 1 :=
      kill _ _ (RosatiTraceWeilBound.induces_iter hF 1) v (by rwa [pow_one]) c
    rw [MonObj.one_comp] at h3
    rw [h4, h3] at h2
    have : IsIso (CommRingCat.ofHom ((σ ^ 1 : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
        AlgebraicClosure k →+* AlgebraicClosure k)) := (ConcreteCategory.isIso_iff_bijective _).2 (σ ^ 1).bijective
    exact ((cancel_epi _).1 h2).symm
  · refine TateLatticeCoordinates.unique S S (fun y => (y ≫ RosatiTraceWeilBound.endPower π m) ≫ e) _ _ (fun x => ?_) fun x => ?_
    · rw [← Matrix.mulVec_mulVec, hE, RosatiTraceWeilBound.induces_iter hF m]
    · rw [← Matrix.mulVec_mulVec, RosatiTraceWeilBound.induces_iter hF m, hE]
      exact (hc _).symm
  · refine TateLatticeCoordinates.unique S S (fun _ => 1) _ _ (fun x => ?_) fun x => ?_
    · rw [← Matrix.mulVec_mulVec, hx, hE]
      exact (Category.assoc _ _ _).trans (by rw [hex, MonObj.comp_one])
    · rw [Matrix.zero_mulVec, ofAdd_zero, _root_.map_one]
  · refine eq_zero_of_finite S v hZ fun c => ?_
    have h2 := hfin _ (kill _ _ hx v hv (c / N)) (kill _ _ hE v hv' (c / N))
    rwa [← map_pow, ← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], smul_smul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN.ne')] at h2

end AbelianMotives.ClassicalResults₂
