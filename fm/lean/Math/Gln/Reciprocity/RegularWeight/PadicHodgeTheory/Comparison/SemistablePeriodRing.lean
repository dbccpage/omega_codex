import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GlobalReciprocity
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
import Mathlib
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.SemistableInvariants
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
section
open DworkFamily.St RegularReciprocity.St
noncomputable section
namespace RegularReciprocity.SemistablePeriodInvariants
variable {p n : ℕ} [Fact p.Prime]
structure Pack (p : ℕ) [Fact p.Prime] where
  A : Type
  cr : CommRing A
  z : ℤ_[p] →+* A
  M : Submonoid A
  s : Γ p → A →+* A
  hs : ∀ g, M ≤ M.comap (s g)
  hz : ∀ g a, s g (z a) = z a
  c : Γ p → A
instance (D : Pack p) : CommRing D.A := D.cr
def Pack.B (D : Pack p) : Type := Localization D.M
instance (D : Pack p) : CommRing D.B := inferInstanceAs (CommRing (Localization D.M))
instance (D : Pack p) : Algebra D.A D.B := inferInstanceAs (Algebra _ (Localization D.M))
instance (D : Pack p) : IsLocalization D.M D.B := inferInstanceAs (IsLocalization _ (Localization D.M))
instance (D : Pack p) : Algebra ℤ_[p] D.B := ((algebraMap D.A D.B).comp D.z).toAlgebra
def Pack.sB (D : Pack p) (g : Γ p) : D.B →ₐ[ℤ_[p]] D.B where
  toRingHom := IsLocalization.map (M := D.M) (T := D.M) _ (D.s g) (D.hs g)
  commutes' a := (IsLocalization.map_eq (D.hs g) (D.z a)).trans (congrArg _ (D.hz g a))
def Pack.sS (D : Pack p) (g : Γ p) : Polynomial D.B →ₐ[ℤ_[p]] Polynomial D.B :=
  Polynomial.eval₂AlgHom ((IsScalarTower.toAlgHom ℤ_[p] D.B (Polynomial D.B)).comp (D.sB g))
    (Polynomial.X + Polynomial.C (algebraMap D.A _ (D.c g))) fun _ => Commute.all _ _
def semistablePeriodData₂ (p : ℕ) [Fact p.Prime] : Pack p where
  A := Acris p
  cr := inferInstance
  z := (algebraMap (Ainf p) (Acris p)).comp (algebraMap ℤ_[p] (Ainf p))
  M := muMon p
  s g := extendToAcris (good_σ g)
  hs g := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨σA g x, ?_, (extendToAcris_algebraMap _ x).symm⟩
    exact (Submonoid.closure_le (S := (Submonoid.closure (muSet p)).comap (σA g))).2
      (fun y hy => Submonoid.subset_closure ((good_σ g).mu y hy)) hx
  hz g a := (extendToAcris_algebraMap _ _).trans (congrArg _ ((σA g).commutes a))
  c g := logTeichmuller (kummerCocycleTilt g)
def semistablePeriodDataAlt (p : ℕ) [Fact p.Prime] : Pack p where
  A := PadicHodge.Acris p
  cr := inferInstance
  z := (algebraMap (PadicHodge.Ainf p) (PadicHodge.Acris p)).comp (algebraMap ℤ_[p] (PadicHodge.Ainf p))
  M := PadicHodge.muMon p
  s g := PadicHodge.extA (PadicHodge.good_σ g)
  hs g := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨PadicHodge.σA g x, ?_, (PadicHodge.ainfExtension_algebraMap_of_good _ x).symm⟩
    exact (Submonoid.closure_le (S := (Submonoid.closure (PadicHodge.muSet p)).comap (PadicHodge.σA g))).2
      (fun y hy => Submonoid.subset_closure ((PadicHodge.good_σ g).mu y hy)) hx
  hz g a := (PadicHodge.ainfExtension_algebraMap_of_good _ _).trans (congrArg _ ((PadicHodge.σA g).commutes a))
  c g := PadicHodge.logT (PadicHodge.kummerCocycle₃ g)
theorem admissible_iff_semistablePeriodData (H : Subgroup (Γ p)) (ρ : LocalGaloisMatrixFunction p n) : Adm St.σS H ρ ↔ Adm (semistablePeriodData₂ p).sS H ρ := Iff.rfl
theorem adm2 (H : Subgroup (Γ p)) (ρ : LocalGaloisMatrixFunction p n) : PadicHodge.Adm PadicHodge.σS H ρ ↔ PadicHodge.Adm (semistablePeriodDataAlt p).sS H ρ := Iff.rfl
theorem admissible_iff_periodAdmissible (D : Pack p) (H : Subgroup (Γ p)) (ρ : LocalGaloisMatrixFunction p n) : Adm D.sS H ρ ↔ PadicHodge.Adm D.sS H ρ := Iff.rfl
theorem pack_eq : semistablePeriodData₂ p = semistablePeriodDataAlt p := rfl
theorem semistable_iff₂ (H : Subgroup (Γ p)) (ρ : LocalGaloisMatrixFunction p n) : IsSemistableRep H ρ ↔ PadicHodge.SSt H ρ :=
  and_congr (isRepL_iff p n H ρ) ((admissible_iff_semistablePeriodData H ρ).trans (((iff_of_eq (congrArg (fun D : Pack p => Adm D.sS H ρ) pack_eq)).trans
    (admissible_iff_periodAdmissible _ H ρ)).trans (adm2 H ρ).symm))
end RegularReciprocity.SemistablePeriodInvariants
end
end
section
open scoped Matrix
open Matrix
namespace RegularReciprocity.SemistablePeriodInvariants
variable {n d : ℕ}

theorem field_split {K : Type} [Field K] [CharZero K] (e : Matrix (Fin n) (Fin n) K) (he : e * e = e)
    (ht : e.trace = d) : ∃ (y : Matrix (Fin d) (Fin n) K) (c : Matrix (Fin n) (Fin d) K), y * e * c = 1 := by
  have hi : IsIdempotentElem (Matrix.toLin' e) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, he]
  have hp := LinearMap.IsIdempotentElem.isProj_range _ hi
  have h1 := hp.trace
  rw [Matrix.trace_toLin'_eq, ht] at h1
  have h2 : Module.finrank K (LinearMap.range (Matrix.toLin' e)) = Module.finrank K (Fin d → K) := by
    rw [Module.finrank_fin_fun]; exact_mod_cast h1.symm
  let u := LinearEquiv.ofFinrankEq _ _ h2
  refine ⟨LinearMap.toMatrix' (u.toLinearMap ∘ₗ hp.codRestrict),
    LinearMap.toMatrix' ((LinearMap.range (Matrix.toLin' e)).subtype ∘ₗ u.symm.toLinearMap), ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_one]
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply, LinearMap.id_apply]
  rw [hp.map_id _ (u.symm x).2, hp.codRestrict_apply_cod, u.apply_symm_apply]

theorem exists_isUnit_det_of_idempotent_trace {k F : Type} [Field k] [CharZero k] [CommRing F] [Algebra k F] [IsArtinianRing F]
    (e : Matrix (Fin n) (Fin n) F) (he : e * e = e) (ht : e.trace = d) :
    ∃ (y : Matrix (Fin d) (Fin n) F) (c : Matrix (Fin n) (Fin d) F), IsUnit (y * e * c).det := by
  have key : ∀ m : MaximalSpectrum F, ∃ (y : Matrix (Fin d) (Fin n) (F ⧸ m.asIdeal))
      (c : Matrix (Fin n) (Fin d) (F ⧸ m.asIdeal)), (y * e.map (Ideal.Quotient.mk m.asIdeal) : Matrix (Fin d) (Fin n) _) * c = (1 : Matrix (Fin d) (Fin d) _) := fun m => by
    have := m.isMaximal
    let := Ideal.Quotient.field m.asIdeal
    have : CharZero (F ⧸ m.asIdeal) := charZero_of_injective_algebraMap (algebraMap k _).injective
    refine field_split _ (by rw [← Matrix.map_mul, he]) ?_
    rw [← AddMonoidHom.map_trace, ht, map_natCast]
  choose y c h using key
  have hc : Pairwise (Function.onFun IsCoprime fun m : MaximalSpectrum F => m.asIdeal) := fun a b hab =>
    Ideal.isCoprime_iff_sup_eq.2 (a.isMaximal.coprime_of_ne b.isMaximal fun q => hab (MaximalSpectrum.ext q))
  choose y' hy using fun i j => Ideal.pi_quotient_surjective hc fun m => y m i j
  choose c' hc' using fun i j => Ideal.pi_quotient_surjective hc fun m => c m i j
  refine ⟨Matrix.of y', Matrix.of c', ?_⟩
  by_contra hn
  obtain ⟨m, hm, hx⟩ := exists_max_ideal_of_mem_nonunits hn
  have h3 : (Matrix.of y' * e * Matrix.of c').map (Ideal.Quotient.mk m) = 1 := by
    rw [Matrix.map_mul, Matrix.map_mul,
      show (Matrix.of y').map (Ideal.Quotient.mk m) = y ⟨m, hm⟩ from by ext i j; exact hy i j ⟨m, hm⟩,
      show (Matrix.of c').map (Ideal.Quotient.mk m) = c ⟨m, hm⟩ from by ext i j; exact hc' i j ⟨m, hm⟩]
    exact h ⟨m, hm⟩
  have h4 := (Ideal.Quotient.mk m).map_det (Matrix.of y' * e * Matrix.of c')
  rw [RingHom.mapMatrix_apply, h3, det_one, Ideal.Quotient.eq_zero_iff_mem.2 hx] at h4
  exact hm.ne_top (Ideal.Quotient.zero_eq_one_iff.1 h4)

theorem unit_part {k T : Type} [Field k] [CharZero k] [CommRing T] [Algebra k T] (R : Subalgebra k T)
    (a : Matrix (Fin d) (Fin n) T) (b : Matrix (Fin n) (Fin d) T) (hab : a * b = 1)
    (hR : ∀ i j, (b * a) i j ∈ R) (hi : ∀ x ∈ R, IsIntegral k x) :
    ∃ c : Matrix (Fin n) (Fin d) T, (∀ i j, c i j ∈ R) ∧ IsUnit (a * c) := by
  let F := Algebra.adjoin k (Set.range fun z : Fin n × Fin n => (b * a) z.1 z.2)
  have : Module.Finite k F := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _)
    (by rintro _ ⟨z, rfl⟩; exact hi _ (hR _ _))
  have : IsArtinianRing F := IsArtinianRing.of_finite k F
  have hle : F ≤ R := Algebra.adjoin_le (by rintro _ ⟨z, rfl⟩; exact hR _ _)
  let e : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => ⟨(b * a) i j, Algebra.subset_adjoin ⟨(i, j), rfl⟩⟩
  have em : e.map F.val.toRingHom = b * a := rfl
  obtain ⟨y, c, h⟩ := exists_isUnit_det_of_idempotent_trace (k := k) (d := d) e
    (Matrix.map_injective (f := F.val.toRingHom) Subtype.val_injective (by
      show (e * e).map _ = e.map _
      rw [Matrix.map_mul, em, Matrix.mul_assoc, ← Matrix.mul_assoc a, hab, Matrix.one_mul]))
    (Subtype.val_injective (by
      show F.val.toRingHom e.trace = F.val.toRingHom (d : F)
      rw [AddMonoidHom.map_trace, em, Matrix.trace_mul_comm, hab, map_natCast]; simp))
  refine ⟨c.map F.val.toRingHom, fun i j => hle (c i j).2, ?_⟩
  have h2 := h.map F.val.toRingHom
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul, em, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ a, det_mul] at h2
  exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right h2)
end RegularReciprocity.SemistablePeriodInvariants
end
section
open scoped Matrix TensorProduct
open Matrix DworkFamily.St
noncomputable section
namespace RegularReciprocity.SemistablePeriodInvariants
variable {p n d : ℕ} [Fact p.Prime]

structure CutOut {G : Type} (H : Set G) (ρ : G → GL (Fin n) (PadicAlgClosure p)) (τ : G → GL (Fin d) (PadicAlgClosure p))
    (A : Matrix (Fin d) (Fin n) (PadicAlgClosure p)) (B : Matrix (Fin n) (Fin d) (PadicAlgClosure p)) : Prop where
  one : A * B = 1
  lft : ∀ g ∈ H, A * (ρ g).val = (τ g).val * A
  rgt : ∀ g ∈ H, (ρ g).val * B = B * (τ g).val

theorem CutOut.eq {G : Type} {H : Set G} {ρ : G → GL (Fin n) (PadicAlgClosure p)} {τ : G → GL (Fin d) (PadicAlgClosure p)} {A B}
    (h : CutOut H ρ τ A B) {g} (hg : g ∈ H) : (τ g).val = A * (ρ g).val * B := by
  rw [h.lft g hg, Matrix.mul_assoc, h.one, Matrix.mul_one]

theorem CutOut.rep {G : Type} [Group G] [TopologicalSpace G] {H : Subgroup G} {ρ : G → GL (Fin n) (PadicAlgClosure p)}
    {τ : G → GL (Fin d) (PadicAlgClosure p)} {A B} (h : CutOut H ρ τ A B)
    (h1 : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) (h2 : ContinuousOn (fun g => (ρ g).val) H) :
    (∀ a ∈ H, ∀ b ∈ H, τ (a * b) = τ a * τ b) ∧ ContinuousOn (fun g => (τ g).val) H := by
  refine ⟨fun a ha b hb => Units.ext ?_, ContinuousOn.congr (f := fun g => A * (ρ g).val * B) ?_ fun g hg => h.eq hg⟩
  · rw [h.eq (H.mul_mem ha hb), h1 a ha b hb, Units.val_mul, ← Matrix.mul_assoc, h.lft a ha, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc A, ← h.eq hb, Units.val_mul]
  · exact ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).comp_continuousOn h2

theorem cut_of_sum {I : Type} {H : Subgroup AbsGaloisRat} {ρ : Rep p n} {e : I → ℕ} {σ : ∀ i, Rep p (e i)}
    (h : IsSum H ρ σ) (i : I) : ∃ A B, CutOut H ρ (σ i) A B := by
  classical
  obtain ⟨u, hu⟩ := h
  refine ⟨LinearMap.toMatrix' (LinearMap.proj i ∘ₗ u.toLinearMap),
    LinearMap.toMatrix' (u.symm.toLinearMap ∘ₗ LinearMap.single (PadicAlgClosure p) (fun i => Fin (e i) → PadicAlgClosure p) i), ?_, fun g hg => ?_, fun g hg => ?_⟩
  all_goals
    apply Matrix.toLin'.injective
    simp only [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    refine LinearMap.ext fun x => ?_
  · simp
  · simpa using hu g hg x i
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply, LinearMap.single_apply]
    rw [LinearEquiv.eq_symm_apply]
    funext k
    rw [hu g hg, u.apply_symm_apply]
    by_cases hk : k = i
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]

theorem exists_invariant_matrix_of_cutOut {T : Type} [CommRing T] [Algebra (PadicAlgClosure p) T] {σ : Γ p → T →ₐ[PadicAlgClosure p] T} {H : Subgroup (Γ p)}
    {ρ : LocalGaloisMatrixFunction p n} {τ : LocalGaloisMatrixFunction p d} {A B} (hc : CutOut H ρ τ A B)
    (hi : ∀ x, (∀ g ∈ H, σ g x = x) → IsIntegral (PadicAlgClosure p) x) 
    (h : ∃ W : GL (Fin n) T, ∀ g ∈ H, (ρ g).val.map (algebraMap _ _) * W.val.map (σ g) = W.val) :
    ∃ W : GL (Fin d) T, ∀ g ∈ H, (τ g).val.map (algebraMap _ _) * W.val.map (σ g) = W.val := by
  obtain ⟨V, hV⟩ := h
  let R : Subalgebra (PadicAlgClosure p) T := ⨅ g ∈ H, AlgHom.equalizer (σ g) (AlgHom.id _ _)
  have hR : ∀ x, x ∈ R ↔ ∀ g ∈ H, σ g x = x := fun x => by simp [R, Algebra.mem_iInf]
  set f := algebraMap (PadicAlgClosure p) T with hf
  have cst : ∀ g {a b : ℕ} (M : Matrix (Fin a) (Fin b) (PadicAlgClosure p)), (M.map f).map (σ g) = M.map f := fun g _ _ M => by
    ext i j; exact (σ g).commutes _
  have e1 : ∀ g ∈ H, (ρ g).val.map f * V.val.map (σ g) = V.val := hV
  have inv : ∀ g ∈ H, (V⁻¹.val * (B * A).map f * V.val).map (σ g) = V⁻¹.val * (B * A).map f * V.val := fun g hg => by
    have c1 : (ρ g).val.map f * (B * A).map f = (B * A).map f * (ρ g).val.map f := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.mul_assoc, hc.rgt g hg, Matrix.mul_assoc, Matrix.mul_assoc,
        hc.lft g hg]
    have c2 : V.val.map (σ g) * V⁻¹.val.map (σ g) = 1 := by
      rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    have c3 : V⁻¹.val * (ρ g).val.map f = V⁻¹.val.map (σ g) := by
      calc _ = V⁻¹.val * ((ρ g).val.map f * V.val.map (σ g)) * V⁻¹.val.map (σ g) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, c2, Matrix.mul_one]
        _ = _ := by rw [e1 g hg, Units.inv_mul, Matrix.one_mul]
    rw [Matrix.map_mul, Matrix.map_mul, cst, ← c3, Matrix.mul_assoc V⁻¹.val, c1, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ ((ρ g).val.map f), e1 g hg]
  obtain ⟨c, c1, u, hu⟩ := unit_part R (A.map f * V.val) (V⁻¹.val * B.map f)
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc V.val, Units.mul_inv, Matrix.one_mul, ← Matrix.map_mul, hc.one,
      Matrix.map_one _ (map_zero _) (map_one _)])
    (fun i j => (hR _).2 fun g hg => by
      have := congrFun (congrFun (inv g hg) i) j
      rw [Matrix.map_mul (L := B), ← Matrix.mul_assoc, Matrix.mul_assoc _ (A.map f)] at this
      exact this)
    fun x hx => hi x ((hR x).1 hx)
  refine ⟨u, fun g hg => ?_⟩
  have c2 : c.map (σ g) = c := by ext i j; exact (hR _).1 (c1 i j) g hg
  change (τ g).val.map f * u.val.map (σ g) = u.val
  rw [hu, Matrix.map_mul, Matrix.map_mul, cst, c2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul,
    ← hc.lft g hg, Matrix.map_mul, Matrix.mul_assoc (A.map f), e1 g hg]

end RegularReciprocity.SemistablePeriodInvariants
end
end
section
open scoped Matrix TensorProduct
open Matrix DworkFamily.St RegularReciprocity.St
noncomputable section
namespace RegularReciprocity.SemistablePeriodInvariants
variable {p n d : ℕ} [Fact p.Prime]

theorem deRham_of_cutOut {H : Subgroup (Γ p)} {ρ : LocalGaloisMatrixFunction p n} {τ : LocalGaloisMatrixFunction p d} {A B} (hc : CutOut H ρ τ A B)
    (h' : IsDeRhamLocalRep H ρ) : IsDeRhamLocalRep H τ :=
  have h := (isDeRhamRep_iff p n H ρ).1 h'
  (isDeRhamRep_iff p d H τ).2 ⟨⟨h.1.1, hc.rep h.1.2.1 h.1.2.2⟩, PadicHodge.W.IsAdmissibleOver.adm (exists_invariant_matrix_of_cutOut hc (PadicHodge.W.inv_int h.1.1) (PadicHodge.W.ad h.2))⟩
theorem crys_cut {H : Subgroup (Γ p)} {ρ : LocalGaloisMatrixFunction p n} {τ : LocalGaloisMatrixFunction p d} {A B} (hc : CutOut H ρ τ A B)
    (h' : IsCrystallineRep H ρ) : IsCrystallineRep H τ :=
  have h := (crys_iff p n H ρ).1 h'
  (crys_iff p d H τ).2 ⟨⟨h.1.1, hc.rep h.1.2.1 h.1.2.2⟩,
    PadicHodge.W.cris_T.2 (PadicHodge.W.IsAdmissibleOver.adm (exists_invariant_matrix_of_cutOut hc (PadicHodge.W.inv_int_T h.1.1) (PadicHodge.W.ad (PadicHodge.W.cris_T.1 h.2))))⟩
theorem semistable_of_cutOut {H : Subgroup (Γ p)} {ρ : LocalGaloisMatrixFunction p n} {τ : LocalGaloisMatrixFunction p d} {A B} (hc : CutOut H ρ τ A B)
    (h' : IsSemistableRep H ρ) : IsSemistableRep H τ :=
  have h := (semistable_iff₂ H ρ).1 h'
  (semistable_iff₂ H τ).2 ⟨⟨h.1.1, hc.rep h.1.2.1 h.1.2.2⟩, PadicHodge.W.IsAdmissibleOver.adm (exists_invariant_matrix_of_cutOut hc (inv_int_S h.1.1) (PadicHodge.W.ad h.2))⟩

theorem CutOut.pull {F F' : Fld} {ρ : Rep p n} {τ : Rep p d} {A B} (hc : CutOut (Gal F) ρ τ A B) (le : F ≤ F')
    (j : Qb →+* Ql p) (P : Ideal Zb) : CutOut (localGaloisSubgroup j F' P) (pullbackToLocalGalois j ρ) (pullbackToLocalGalois j τ) A B :=
  ⟨hc.one, fun _ hg => hc.lft _ (IntermediateField.fixingSubgroup_antitone le hg.2),
    fun _ hg => hc.rgt _ (IntermediateField.fixingSubgroup_antitone le hg.2)⟩

theorem geo_cut {k k' : Kind} {F : Fld} {μ : HTw p} {ρ : Rep p n} {τ : Rep p d} {A B} (hc : CutOut (Gal F) ρ τ A B)
    (h : Geo k F μ ρ) (hl : ∀ P, LocAt k F P ρ → LocAt k' F P τ) : ∃ ν, Geo k' F ν τ := by
  have hd : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ j, Ind j P → IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j τ) :=
    fun P h1 h2 j hj => deRham_of_cutOut (hc.pull le_rfl j P) ((h.loc P h1 h2).2 j hj).1
  have key : ∀ j : Qb →+* Ql p, ∃ M : Multiset ℤ, M.card = d ∧ ∀ P, Ind j P → HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j τ) 1 M := fun j => by
    obtain ⟨P, h1, h2, hj⟩ := (PadicHodge.trans p).ind j
    obtain ⟨M, m1, m2⟩ := ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((isDeRhamRep_iff p _ _ _).1 (hd P h1 h2 j hj))).2 1
    refine ⟨M, m1, fun P' hj' => ?_⟩
    obtain rfl : P' = P := Ideal.ext fun x => (hj' x).trans (hj x).symm
    exact (hasHodgeTateWeights_iff₂ p _ _ _ _ _).2 m2
  choose ν n1 n2 using key
  refine ⟨ν, hc.rep h.rep.1 h.rep.2, ?_, fun P h1 h2 => ⟨hl P (h.loc P h1 h2).1, fun j hj => ⟨hd P h1 h2 j hj, n2 j P hj⟩⟩, n1⟩
  obtain ⟨S, hS⟩ := h.unr
  refine ⟨S, fun P h1 h2 g hg => Units.ext ?_⟩
  rw [hc.eq hg.2, hS P h1 h2 g hg, Units.val_one, Matrix.mul_one, hc.one, Units.val_one]

theorem res_conj {j j' : Qb →+* Ql p} {γ : Γ p} (h : ∀ x, j' x = γ (j x)) (g : Γ p) :
    res j' g = res j (γ⁻¹ * g * γ) := by
  refine AlgEquiv.ext fun x => j'.injective ?_
  have a : j' (res j' g x) = g (j' x) := PadicHodge.res_spec j' g x
  have b : j (res j (γ⁻¹ * g * γ) x) = (γ⁻¹ * g * γ) (j x) := PadicHodge.res_spec j _ x
  rw [a, h, h, b]; simp
end RegularReciprocity.SemistablePeriodInvariants

namespace RegularReciprocity
open SemistablePeriodInvariants
theorem hPartD : GeometricSummands .dR := fun _ _ _ _ _ _ _ _ _ _ _ hs h => by
  choose A B hc using cut_of_sum hs
  choose ν hν using fun i => geo_cut (k' := .dR) (hc i) h fun _ _ => trivial
  exact ⟨ν, hν⟩

theorem hPartC : GeometricSummands .pcr := fun _ _ _ _ _ _ _ _ _ _ _ hs h => by
  choose A B hc using cut_of_sum hs
  choose ν hν using fun i => geo_cut (k' := .pcr) (hc i) h fun P ⟨F', a, b, c⟩ =>
    ⟨F', a, b, fun j hj => crys_cut ((hc i).pull a j P) (c j hj)⟩
  exact ⟨ν, hν⟩

theorem hPartS' : GeometricSummands .pst := fun _ _ _ _ _ _ _ _ _ _ _ hs h => by
  choose A B hc using cut_of_sum hs
  choose ν hν using fun i => geo_cut (k' := .pst) (hc i) h fun P ⟨F', a, b, c⟩ =>
    ⟨F', a, b, fun j hj => semistable_of_cutOut ((hc i).pull a j P) (c j hj)⟩
  exact ⟨ν, hν⟩

theorem bergerUp : GlobalPotSemistableOfBerger := fun b p _ n F μ ρ hF h => by
  refine ⟨h.rep, h.unr, fun P h1 h2 => ⟨?_, (h.loc P h1 h2).2⟩, h.card⟩
  obtain ⟨j, hj⟩ := (PadicHodge.trans p).ex P h1 h2
  obtain ⟨U, le, hU⟩ := b p n _ _ ((h.loc P h1 h2).2 j hj).1
  obtain ⟨F', a, c, e⟩ := (PadicHodge.trans p).exact P j F hj hF U le hU.1.1
  refine ⟨F', a, c, fun j' hj' => ?_⟩
  obtain ⟨γ, hγ⟩ := (PadicHodge.trans p).conj P j j' hj hj'
  refine (semistable_iff₂ _ _).2 (((PadicHodge.local_admissibility_laws p).res n U (localGaloisSubgroup j' F' P) (pullbackToLocalGalois j ρ) (pullbackToLocalGalois j' ρ) 1 γ
    ((PadicHodge.trans p).op P j' F' hj' c).1 (fun g hg => ?_) fun g _ => ?_).2.1 ((semistable_iff₂ _ _).1 hU))
  · rw [← e]
    change res j (γ⁻¹ * g * γ) ∈ DecompositionGroupAt P ⊓ Gal F'
    rw [← res_conj hγ]; exact hg
  · simp only [pullbackToLocalGalois, res_conj hγ, one_mul, inv_one, mul_one]

theorem hPartS (b : BergerDeRhamPotSemistable) : GeometricSummands .pst := fun p _ n F I _ d μ ρ σ hF hs h => by
  obtain ⟨ν, hν⟩ := hPartD p n F I d μ ρ σ hF hs
    ⟨h.rep, h.unr, fun P h1 h2 => ⟨trivial, (h.loc P h1 h2).2⟩, h.card⟩
  exact ⟨ν, fun i => bergerUp b p _ F _ _ hF (hν i)⟩
end RegularReciprocity
end
end
