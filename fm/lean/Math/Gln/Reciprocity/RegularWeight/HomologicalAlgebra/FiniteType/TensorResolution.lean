import Mathlib
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CompactSupports.FiniteKernels
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
section
open CategoryTheory MonoidalCategory
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.KerImHomotopyInvariance

section yon
variable {C : Type*} [Category C] [Abelian C] {R : Type*} [Ring R] [Linear R C]

def linearYonedaHomotopyEquiv {P Q : ChainComplex C ℕ} (e : HomotopyEquiv P Q) (Y : C) :
    HomotopyEquiv (Q.linearYonedaObj R Y) (P.linearYonedaObj R Y) := by
  let F := ((linearYoneda R C).obj Y).rightOp
  let e' := F.mapHomotopyEquiv e
  exact
  { hom := (HomologicalComplex.unopFunctor _ _).map e'.hom.op
    inv := (HomologicalComplex.unopFunctor _ _).map e'.inv.op
    homotopyHomInvId := (Homotopy.unop e'.homotopyInvHomId).trans (Homotopy.ofEq (by simp; rfl))
    homotopyInvHomId := (Homotopy.unop e'.homotopyHomInvId).trans (Homotopy.ofEq (by simp; rfl)) }

theorem linearYonedaHomotopyEquiv_hom_f {P Q : ChainComplex C ℕ} (e : HomotopyEquiv P Q) (Y : C) (i : ℕ) (x : Q.X i ⟶ Y) :
    ((linearYonedaHomotopyEquiv e Y : HomotopyEquiv (Q.linearYonedaObj R Y) _).hom.f i).hom x = e.hom.f i ≫ x := rfl
end yon

variable {R : Type} [Ring R]

abbrev KernelModRange {A B D : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup D] [Module R D]
    (f : A →ₗ[R] B) (g : B →ₗ[R] D) : Type :=
  LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype

theorem sc_range_eq (S : ShortComplex (ModuleCat.{0} R)) :
    LinearMap.range S.moduleCatToCycles = (LinearMap.range S.f.hom).comap (LinearMap.ker S.g.hom).subtype := by
  ext x
  simp [ShortComplex.moduleCatToCycles, Submodule.mem_comap]
  constructor
  · rintro ⟨y, hy⟩; exact ⟨y, by rw [← hy]; rfl⟩
  · rintro ⟨y, hy⟩; exact ⟨y, Subtype.ext hy⟩

def scIso (S : ShortComplex (ModuleCat.{0} R)) : S.homology ≃ₗ[R] KernelModRange S.f.hom S.g.hom :=
  (S.moduleCatHomologyIso).toLinearEquiv ≪≫ₗ Submodule.quotEquivOfEq _ _ (sc_range_eq S)

variable {k G : Type} [CommRing k] [Group G]

instance ihomEpi (V : Rep.{0} k G) [Module.Projective k V.V] : (ihom V).PreservesEpimorphisms := by
  constructor
  intro A B f hf
  rw [Rep.epi_iff_surjective] at hf ⊢
  intro y
  obtain ⟨x, hx⟩ := Module.projective_lifting_property f.hom.toLinearMap (y : V.V →ₗ[k] B.V) hf
  exact ⟨x, hx⟩

theorem proj_tensor (V P : Rep.{0} k G) [Module.Projective k V.V] [Projective P] : Projective (V ⊗ P) :=
  (ihom.adjunction V).map_projective P inferInstance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem qIso_of {K : ChainComplex (Rep.{0} k G) ℕ} {X : Rep.{0} k G} (ε : K.X 0 ⟶ X) (hε : K.d 1 0 ≫ ε = 0)
    (h0 : ∀ x, ε.hom x = 0 → ∃ y, (K.d 1 0).hom y = x) (hs : Function.Surjective ε.hom)
    (hn : ∀ n x, (K.d (n + 1) n).hom x = 0 → ∃ y, (K.d (n + 2) (n + 1)).hom y = x) :
    QuasiIso ((K.toSingle₀Equiv X).symm ⟨ε, hε⟩) where
  quasiIsoAt m := by
    induction m with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ (by simp) rfl rfl]
      constructor
      · apply (forget₂ _ (ModuleCat k)).reflects_exact_of_faithful
        rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        exact h0 x (by simpa [ChainComplex.toSingle₀Equiv] using hx)
      · rw [Rep.epi_iff_surjective]
        simpa [ChainComplex.toSingle₀Equiv] using hs
    | succ m _ =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
        HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp) (by simp)]
      apply (forget₂ _ (ModuleCat k)).reflects_exact_of_faithful
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      exact hn m x hx


variable (k G) in
abbrev kStd := Rep.standardComplex.forget₂ToModuleCat k G
variable (k G) in
abbrev eStd := Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv k G

theorem hom_succ_zero (n : ℕ) : (eStd k G).hom.f (n + 1) = 0 :=
  (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)).eq_of_tgt _ _

theorem std_succ (n : ℕ) (x : (kStd k G).X (n + 1)) :
    ((kStd k G).d (n + 2) (n + 1)).hom (((eStd k G).homotopyHomInvId.hom (n + 1) (n + 2)).hom x) +
      ((eStd k G).homotopyHomInvId.hom n (n + 1)).hom (((kStd k G).d (n + 1) n).hom x) + x = 0 := by
  have h := (eStd k G).homotopyHomInvId.comm (n + 1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, HomologicalComplex.comp_f, hom_succ_zero, Limits.zero_comp] at h
  have := congrArg (fun f => f.hom x) h
  simp only [ModuleCat.hom_zero, ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.zero_apply, LinearMap.add_apply,
    LinearMap.comp_apply, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply] at this
  rw [this]; abel

theorem std_zero (x : (kStd k G).X 0) :
    ((eStd k G).inv.f 0).hom ((Rep.standardComplex.ε k G).hom x) =
      ((kStd k G).d 1 0).hom (((eStd k G).homotopyHomInvId.hom 0 1).hom x) + x := by
  have h := (eStd k G).homotopyHomInvId.comm 0
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, HomologicalComplex.comp_f,
    Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv_f_0_eq, zero_add] at h
  have := congrArg (fun f => f.hom x) h
  simp at this
  rw [← this]; rfl

theorem std_sec (r : k) : (Rep.standardComplex.ε k G).hom (((eStd k G).inv.f 0).hom r) = r := by
  have h := (eStd k G).homotopyInvHomId.comm 0
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, HomologicalComplex.comp_f,
    Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv_f_0_eq, zero_add,
    (HomologicalComplex.isZero_single_obj_X _ _ _ 1 (by simp)).eq_of_tgt ((eStd k G).homotopyInvHomId.hom 0 1) 0,
    Limits.zero_comp, zero_add] at h
  have := congrArg (fun f => f.hom r) h
  simp at this
  exact this
section lt
variable {M A B D : Type} [AddCommGroup M] [Module k M] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup D] [Module k D]
theorem exists_lTensor_eq_of_homotopy (f : A →ₗ[k] B) (g : B →ₗ[k] D) (h : B →ₗ[k] A) (t : D →ₗ[k] B) (H : ∀ b, t (g b) = f (h b) + b)
    (y : TensorProduct k M B) (hy : LinearMap.lTensor M g y = 0) : ∃ z, LinearMap.lTensor M f z = y := by
  have e : t ∘ₗ g = f ∘ₗ h + LinearMap.id := LinearMap.ext fun b => by simp [H]
  have e' := congrArg (fun u => LinearMap.lTensor M u y) e
  simp only [LinearMap.lTensor_comp, LinearMap.lTensor_add, LinearMap.lTensor_id, LinearMap.comp_apply,
    LinearMap.add_apply, LinearMap.id_apply, hy, map_zero] at e'
  exact ⟨-(LinearMap.lTensor M h y), by rw [map_neg, neg_eq_iff_eq_neg, eq_neg_iff_add_eq_zero]; exact e'.symm⟩
theorem lt_exS (f : A →ₗ[k] B) (g : B →ₗ[k] D) (h : B →ₗ[k] A) (h' : D →ₗ[k] B) (H : ∀ b, f (h b) + h' (g b) + b = 0)
    (y : TensorProduct k M B) (hy : LinearMap.lTensor M g y = 0) : ∃ z, LinearMap.lTensor M f z = y := by
  have e : f ∘ₗ h + h' ∘ₗ g + LinearMap.id = 0 := LinearMap.ext fun b => by simp [H]
  have e' := congrArg (fun u => LinearMap.lTensor M u y) e
  simp only [LinearMap.lTensor_comp, LinearMap.lTensor_add, LinearMap.lTensor_id, LinearMap.comp_apply,
    LinearMap.add_apply, LinearMap.id_apply, hy, map_zero, LinearMap.lTensor_zero, LinearMap.zero_apply, add_zero] at e'
  exact ⟨-(LinearMap.lTensor M h y), by rw [map_neg, neg_eq_iff_add_eq_zero]; exact e'⟩
end lt

theorem lTensor_hom (V A B : Rep.{0} k G) (f : A ⟶ B) (x : (V ⊗ A).V) :
    (V ◁ f).hom x = LinearMap.lTensor V.V f.hom.toLinearMap x := rfl

variable (V : Rep.{0} k G) [Module.Projective k V.V]

abbrev tStd : ChainComplex (Rep.{0} k G) ℕ := ((tensorLeft V).mapHomologicalComplex _).obj (Rep.standardComplex k G)

theorem tStd_d (i j : ℕ) : (tStd V).d i j = V ◁ (Rep.standardComplex k G).d i j := rfl

theorem tStd_dε : (tStd V).d 1 0 ≫ V ◁ Rep.standardComplex.ε k G = 0 := by
  exact (MonoidalCategory.whiskerLeft_comp V _ _).symm.trans (by
    rw [Rep.standardComplex.d_comp_ε, MonoidalPreadditive.whiskerLeft_zero])

def tRes : ProjectiveResolution (V ⊗ Rep.trivial k G k) where
  complex := tStd V
  projective _ := proj_tensor V _
  π := ((tStd V).toSingle₀Equiv _).symm ⟨V ◁ Rep.standardComplex.ε k G, tStd_dε V⟩
  quasiIso := qIso_of _ _
    (fun x hx => exists_lTensor_eq_of_homotopy (M := V.V) ((kStd k G).d 1 0).hom (Rep.standardComplex.ε k G).hom.toLinearMap
      ((eStd k G).homotopyHomInvId.hom 0 1).hom ((eStd k G).inv.f 0).hom (std_zero) x hx)
    (LinearMap.lTensor_surjective _ fun r => ⟨((eStd k G).inv.f 0).hom r, std_sec r⟩)
    (fun n x hx => lt_exS (M := V.V) ((kStd k G).d (n + 2) (n + 1)).hom ((kStd k G).d (n + 1) n).hom
      ((eStd k G).homotopyHomInvId.hom (n + 1) (n + 2)).hom ((eStd k G).homotopyHomInvId.hom n (n + 1)).hom
      (std_succ n) x hx)
section hq
variable {R : Type} [Ring R] {ι : Type} {c : ComplexShape ι}

abbrev HqK (K : HomologicalComplex (ModuleCat.{0} R) c) (j : ι) : Type :=
  KernelModRange (K.d (c.prev j) j).hom (K.d j (c.next j)).hom

theorem map_ker {K L : HomologicalComplex (ModuleCat.{0} R) c} (φ : K ⟶ L) (j : ι) (x : K.X j)
    (hx : x ∈ LinearMap.ker (K.d j (c.next j)).hom) : (φ.f j).hom x ∈ LinearMap.ker (L.d j (c.next j)).hom := by
  simp only [LinearMap.mem_ker] at hx ⊢
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, φ.comm, ModuleCat.hom_comp, LinearMap.comp_apply, hx, map_zero]

def kerImMap {K L : HomologicalComplex (ModuleCat.{0} R) c} (φ : K ⟶ L) (j : ι) : HqK K j →ₗ[R] HqK L j :=
  Submodule.mapQ _ _ ((φ.f j).hom.restrict fun x (hx : x ∈ LinearMap.ker (K.d j (c.next j)).hom) => by
      simp only [LinearMap.mem_ker] at hx ⊢
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, φ.comm, ModuleCat.hom_comp, LinearMap.comp_apply, hx, map_zero])
    (by
      rintro ⟨x, hx⟩ ⟨y, rfl⟩
      refine ⟨(φ.f (c.prev j)).hom y, ?_⟩
      change (φ.f (c.prev j) ≫ L.d (c.prev j) j).hom y = (K.d (c.prev j) j ≫ φ.f j).hom y
      rw [φ.comm])

theorem kerImMap_mk {K L : HomologicalComplex (ModuleCat.{0} R) c} (φ : K ⟶ L) (j : ι) (x : K.X j)
    (hx : x ∈ LinearMap.ker (K.d j (c.next j)).hom) (hx' : (φ.f j).hom x ∈ LinearMap.ker (L.d j (c.next j)).hom) :
    kerImMap φ j (Submodule.Quotient.mk ⟨x, hx⟩) = Submodule.Quotient.mk ⟨(φ.f j).hom x, hx'⟩ := rfl

theorem kerImMap_comp {K L M : HomologicalComplex (ModuleCat.{0} R) c} (φ : K ⟶ L) (ψ : L ⟶ M) (j : ι) (x : HqK K j) :
    kerImMap (φ ≫ ψ) j x = kerImMap ψ j (kerImMap φ j x) := by
  induction x using Submodule.Quotient.induction_on with | H x => rfl

theorem kerImMap_id (K : HomologicalComplex (ModuleCat.{0} R) c) (j : ι) (x : HqK K j) : kerImMap (𝟙 K) j x = x := by
  induction x using Submodule.Quotient.induction_on with | H x => rfl

theorem kerImMap_htpy {K L : HomologicalComplex (ModuleCat.{0} R) c} {φ ψ : K ⟶ L} (h : Homotopy φ ψ) (j : ι) (x : HqK K j) :
    kerImMap φ j x = kerImMap ψ j x := by
  induction x using Submodule.Quotient.induction_on with | H x =>
  obtain ⟨x, hx⟩ := x
  rw [kerImMap_mk φ j x hx (map_ker φ j x hx), kerImMap_mk ψ j x hx (map_ker ψ j x hx), Submodule.Quotient.eq]
  refine ⟨(h.hom j (c.prev j)).hom x, ?_⟩
  have := congrArg (fun f => f.hom x) (h.comm j)
  simp only [ModuleCat.hom_add, LinearMap.add_apply, dNext, prevD, AddMonoidHom.mk'_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.mem_ker.1 hx, map_zero, zero_add] at this
  simp only [Submodule.subtype_apply, Submodule.coe_sub]
  rw [this, add_sub_cancel_right]

def kerImEquivOfHomotopyEquiv {K L : HomologicalComplex (ModuleCat.{0} R) c} (e : HomotopyEquiv K L) (j : ι) : HqK K j ≃ₗ[R] HqK L j :=
  LinearEquiv.ofLinearMap (kerImMap e.hom j) (kerImMap e.inv j)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, ← kerImMap_comp, kerImMap_htpy e.homotopyInvHomId, kerImMap_id]; rfl)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, ← kerImMap_comp, kerImMap_htpy e.homotopyHomInvId, kerImMap_id]; rfl)

theorem kerImEquivOfHomotopyEquiv_apply {K L : HomologicalComplex (ModuleCat.{0} R) c} (e : HomotopyEquiv K L) (j : ι) (x : HqK K j) :
    kerImEquivOfHomotopyEquiv e j x = kerImMap e.hom j x := rfl
end hq
section add
variable {R R' A B D A' B' D' : Type} [Ring R] [Ring R'] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup D] [Module R D] [AddCommGroup A'] [Module R' A'] [AddCommGroup B'] [Module R' B'] [AddCommGroup D']
  [Module R' D'] {f : A →ₗ[R] B} {g : B →ₗ[R] D} {f' : A' →ₗ[R'] B'} {g' : B' →ₗ[R'] D'}

def kerImAddHom (a : A →+ A') (b : B →+ B') (hf : ∀ x, f' (a x) = b (f x)) (hg : ∀ x, g x = 0 → g' (b x) = 0) :
    KernelModRange f g →+ KernelModRange f' g' where
  toFun q := Quotient.liftOn' q (fun x => (Submodule.Quotient.mk ⟨b x.1, hg x.1 x.2⟩ : KernelModRange f' g')) (fun x y hxy => by
    rw [Submodule.quotientRel_def] at hxy
    obtain ⟨z, hz⟩ := hxy
    refine (Submodule.Quotient.eq _).2 ⟨a z, ?_⟩
    simp only [Submodule.subtype_apply, Submodule.coe_sub] at hz ⊢
    rw [hf, hz, map_sub])
  map_zero' := by
    change Submodule.Quotient.mk _ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨0, by simp⟩
  map_add' q q' := by
    induction q using Submodule.Quotient.induction_on with | H x =>
    induction q' using Submodule.Quotient.induction_on with | H y =>
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_add]
    congr 1
    exact Subtype.ext (map_add b x.1 y.1)

theorem kerImAddHom_mk (a : A →+ A') (b : B →+ B') (hf : ∀ x, f' (a x) = b (f x)) (hg : ∀ x, g x = 0 → g' (b x) = 0)
    (x : B) (hx : x ∈ LinearMap.ker g) :
    kerImAddHom a b hf hg (Submodule.Quotient.mk ⟨x, hx⟩) = Submodule.Quotient.mk ⟨b x, hg x hx⟩ := rfl

def kerImAddEquiv (a : A ≃+ A') (b : B ≃+ B') (d : D ≃+ D') (hf : ∀ x, f' (a x) = b (f x)) (hg : ∀ x, g' (b x) = d (g x)) :
    KernelModRange f g ≃+ KernelModRange f' g' :=
  have hg1 : ∀ x, g x = 0 → g' (b.toAddMonoidHom x) = 0 := fun x hx => by
    simp only [AddEquiv.coe_toAddMonoidHom]; rw [hg, hx, map_zero]
  have hf2 : ∀ x, f (a.symm.toAddMonoidHom x) = b.symm.toAddMonoidHom (f' x) := fun x => by
    simp only [AddEquiv.coe_toAddMonoidHom]; rw [b.eq_symm_apply, ← hf, a.apply_symm_apply]
  have hg2 : ∀ x, g' x = 0 → g (b.symm.toAddMonoidHom x) = 0 := fun x hx => by
    simp only [AddEquiv.coe_toAddMonoidHom]
    have := hg (b.symm x); rw [b.apply_symm_apply, hx, eq_comm, AddEquivClass.map_eq_zero_iff] at this; exact this
  { toFun := kerImAddHom a.toAddMonoidHom b.toAddMonoidHom hf hg1
    invFun := kerImAddHom a.symm.toAddMonoidHom b.symm.toAddMonoidHom hf2 hg2
    left_inv q := by
      induction q using Submodule.Quotient.induction_on with | H x =>
      exact congrArg Submodule.Quotient.mk (Subtype.ext (b.symm_apply_apply x.1))
    right_inv q := by
      induction q using Submodule.Quotient.induction_on with | H x =>
      exact congrArg Submodule.Quotient.mk (Subtype.ext (b.apply_symm_apply x.1))
    map_add' := map_add _ }

theorem kerImAddEquiv_mk (a : A ≃+ A') (b : B ≃+ B') (d : D ≃+ D') (hf : ∀ x, f' (a x) = b (f x))
    (hg : ∀ x, g' (b x) = d (g x)) (x : B) (hx : x ∈ LinearMap.ker g) (hx' : b x ∈ LinearMap.ker g') :
    kerImAddEquiv a b d hf hg (Submodule.Quotient.mk ⟨x, hx⟩) = Submodule.Quotient.mk ⟨b x, hx'⟩ := rfl
end add

theorem scIso_π {R : Type} [Ring R] (S : ShortComplex (ModuleCat.{0} R)) (c : S.cycles) :
    scIso S (S.homologyπ c) = Submodule.Quotient.mk ⟨S.iCycles c, by
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, S.iCycles_g]; rfl⟩ := by
  have h := ShortComplex.π_moduleCatCyclesIso_hom_apply S c
  have h2 := ShortComplex.moduleCatCyclesIso_hom_i_apply S c
  calc scIso S (S.homologyπ c) = Submodule.quotEquivOfEq _ _ (sc_range_eq S)
        (Submodule.Quotient.mk (S.moduleCatCyclesIso.hom c)) :=
        congrArg (Submodule.quotEquivOfEq _ _ (sc_range_eq S)) h
    _ = _ := (Submodule.quotEquivOfEq_mk _ _ _ _).trans (congrArg Submodule.Quotient.mk (Subtype.ext (by exact h2)))
end IntegralDuality.KerImHomotopyInvariance
end
end
section
open CategoryTheory MonoidalCategory
open scoped Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.FreeResolutionFromExactness
variable {Γ S : Type} [Group Γ] [MulAction Γ S] (R : FiniteFreeGroupRingResolution Γ S)

def dF (k : ℕ) : Rep.free ℤ Γ (Fin (R.m (k + 1))) ⟶ Rep.free ℤ Γ (Fin (R.m k)) :=
  Rep.freeLift ℤ Γ (Rep.free ℤ Γ (Fin (R.m k))) (fun i => ∑ l, Finsupp.single l (R.d k i l))

theorem resolution_differential_single (k : ℕ) (i : Fin (R.m (k + 1))) (r : MonoidAlgebra ℤ Γ) :
    ⇑((dF R k).hom (Finsupp.single i r)) = fun l => r * R.d k i l := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => funext l; simp
  | add a b ha hb => funext l; rw [Finsupp.single_add, map_add, Finsupp.coe_add, ha, hb]; simp [add_mul]
  | single g c =>
    funext l
    simp [dF, Finsupp.single_apply]
    induction R.d k i l using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [mul_add, ha, hb]
    | single h r => simp [MonoidAlgebra.intCast_def, MonoidAlgebra.single_mul_single]

theorem resolution_differential_eq_vecMul (k : ℕ) (x : Fin (R.m (k + 1)) →₀ MonoidAlgebra ℤ Γ) :
    ⇑((dF R k).hom x) = ⇑x ᵥ* R.d k := by
  induction x using Finsupp.induction_linear with
  | zero => funext l; simp [Matrix.vecMul]
  | add a b ha hb => rw [map_add, Finsupp.coe_add, ha, hb, Finsupp.coe_add, Matrix.add_vecMul]
  | single i r =>
    rw [resolution_differential_single]; funext l
    simp [Matrix.vecMul, dotProduct, Finsupp.single_apply]

theorem resolution_differential_comp_eq_zero (k : ℕ) : dF R (k + 1) ≫ dF R k = 0 := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_))
  apply DFunLike.coe_injective
  change ⇑((dF R k).hom ((dF R (k + 1)).hom x)) = ⇑(0 : Fin (R.m k) →₀ MonoidAlgebra ℤ Γ)
  rw [resolution_differential_eq_vecMul, resolution_differential_eq_vecMul, Finsupp.coe_zero]
  exact (R.ex k _).2 ⟨_, rfl⟩

def freeResolutionComplex : ChainComplex (Rep.{0} ℤ Γ) ℕ := ChainComplex.of (fun k => Rep.free ℤ Γ (Fin (R.m k))) (dF R) (resolution_differential_comp_eq_zero R)

variable (Γ S) in
def vRho : Representation ℤ Γ (S →₀ ℤ) where
  toFun g := Finsupp.lmapDomain ℤ ℤ (g • ·)
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_smul]

variable (Γ S) in
abbrev vRep : Rep.{0} ℤ Γ := Rep.of (vRho Γ S)

def resolutionAugmentation : Rep.free ℤ Γ (Fin (R.m 0)) ⟶ vRep Γ S := Rep.freeLift ℤ Γ (vRep Γ S) R.e

theorem permutationGroupRingAction_add₂ (a b : MonoidAlgebra ℤ Γ) (y : S →₀ ℤ) : permutationGroupRingAction (a + b) y = permutationGroupRingAction a y + permutationGroupRingAction b y := by
  unfold permutationGroupRingAction
  rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_smul])]

theorem permutationGroupRingAction_single (g : Γ) (c : ℤ) (y : S →₀ ℤ) : permutationGroupRingAction (MonoidAlgebra.single g c) y = c • Finsupp.mapDomain (g • ·) y := by
  unfold permutationGroupRingAction
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

theorem resolutionAugmentation_apply (x : Fin (R.m 0) →₀ MonoidAlgebra ℤ Γ) : (resolutionAugmentation R).hom x = ∑ i, permutationGroupRingAction (x i) (R.e i) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [permutationGroupRingAction]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.add_apply, permutationGroupRingAction_add₂]
  | single i r =>
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp [permutationGroupRingAction]
    | add a b ha hb =>
      rw [Finsupp.single_add, map_add, ha, hb, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.add_apply, permutationGroupRingAction_add₂]
    | single g c =>
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj, permutationGroupRingAction]) (by simp)]
      rw [Finsupp.single_eq_same, permutationGroupRingAction_single]
      exact Representation.freeLift_single_single (σ := vRho Γ S) i g c R.e

theorem freeResolutionComplex_d (k : ℕ) : (freeResolutionComplex R).d (k + 1) k = dF R k := by simp [freeResolutionComplex]

theorem rho_hi (V : Rep.{0} ℤ Γ) (v : V.V) : (ρ_ V).hom.hom ((ρ_ V).inv.hom v) = v := by
  exact congrArg (fun f => f.hom v) (ρ_ V).inv_hom_id
theorem rho_ih (V : Rep.{0} ℤ Γ) (v : (V ⊗ 𝟙_ (Rep.{0} ℤ Γ)).V) : (ρ_ V).inv.hom ((ρ_ V).hom.hom v) = v := by
  exact congrArg (fun f => f.hom v) (ρ_ V).hom_inv_id

def epsF : (freeResolutionComplex R).X 0 ⟶ vRep Γ S ⊗ Rep.trivial ℤ Γ ℤ := resolutionAugmentation R ≫ (ρ_ (vRep Γ S)).inv

theorem resolutionAugmentation_differential (x : Fin (R.m 1) →₀ MonoidAlgebra ℤ Γ) : (resolutionAugmentation R).hom ((dF R 0).hom x) = 0 := by
  rw [resolutionAugmentation_apply]
  exact (R.ex0 _).2 ⟨⇑x, resolution_differential_eq_vecMul R 0 x⟩

theorem exists_preimage_of_resolutionAugmentation_eq_zero (x : Fin (R.m 0) →₀ MonoidAlgebra ℤ Γ) (hx : (resolutionAugmentation R).hom x = 0) :
    ∃ y : Fin (R.m 1) →₀ MonoidAlgebra ℤ Γ, (dF R 0).hom y = x := by
  rw [resolutionAugmentation_apply] at hx
  obtain ⟨z, hz⟩ := (R.ex0 _).1 hx
  exact ⟨Finsupp.equivFunOnFinite.symm z, DFunLike.coe_injective (by rw [resolution_differential_eq_vecMul, hz]; rfl)⟩

theorem exF (n : ℕ) (x : Fin (R.m (n + 1)) →₀ MonoidAlgebra ℤ Γ) (hx : (dF R n).hom x = 0) :
    ∃ y : Fin (R.m (n + 2)) →₀ MonoidAlgebra ℤ Γ, (dF R (n + 1)).hom y = x := by
  have h1 : ⇑x ᵥ* R.d n = 0 := by rw [← resolution_differential_eq_vecMul, hx, Finsupp.coe_zero]
  obtain ⟨z, hz⟩ := (R.ex n _).1 h1
  exact ⟨Finsupp.equivFunOnFinite.symm z, DFunLike.coe_injective (by rw [resolution_differential_eq_vecMul, hz]; rfl)⟩

theorem resolutionAugmentation_surjective (y : S →₀ ℤ) : ∃ x : Fin (R.m 0) →₀ MonoidAlgebra ℤ Γ, (resolutionAugmentation R).hom x = y := by
  obtain ⟨x, hx⟩ := R.surj y
  exact ⟨Finsupp.equivFunOnFinite.symm x, by rw [resolutionAugmentation_apply]; exact hx⟩

def permutationProjectiveResolution : ProjectiveResolution (vRep Γ S ⊗ Rep.trivial ℤ Γ ℤ) where
  complex := freeResolutionComplex R
  projective k := by dsimp [freeResolutionComplex]; infer_instance
  π := ((freeResolutionComplex R).toSingle₀Equiv _).symm ⟨epsF R, by
    rw [freeResolutionComplex_d]; refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_))
    exact (congrArg (ρ_ (vRep Γ S)).inv.hom (resolutionAugmentation_differential R x)).trans (map_zero _)⟩
  quasiIso := KerImHomotopyInvariance.qIso_of _ _
    (fun x hx => by
      rw [freeResolutionComplex_d]
      refine exists_preimage_of_resolutionAugmentation_eq_zero R x ?_
      have := congrArg (ρ_ (vRep Γ S)).hom.hom hx
      rw [map_zero] at this
      exact (rho_hi _ _).symm.trans this)
    (fun y => by
      obtain ⟨x, hx⟩ := resolutionAugmentation_surjective R ((ρ_ (vRep Γ S)).hom.hom y)
      refine ⟨x, ?_⟩
      change (ρ_ (vRep Γ S)).inv.hom ((resolutionAugmentation R).hom x) = y
      rw [hx, rho_ih])
    (fun n x hx => by
      rw [freeResolutionComplex_d] at hx ⊢
      exact exF R n x hx)
end IntegralDuality.FreeResolutionFromExactness
end
end
section
open CategoryTheory MonoidalCategory
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.TensorResolutionHomotopyEquiv
open FreeResolutionFromExactness KerImHomotopyInvariance
variable {Γ S : Type} [Group Γ] [MulAction Γ S] (R : FiniteFreeGroupRingResolution Γ S)

local instance (priority := high) repModZ (M : Rep.{0} ℤ Γ) : Module ℤ M.V := M.hV2

local instance (priority := high) repLinZ : Linear ℤ (Rep.{0} ℤ Γ) := Rep.instLinear

variable (M : Rep.{0} ℤ Γ)

def he2 : HomotopyEquiv (groupCohomology.inhomogeneousCochains ((ihom (vRep Γ S)).obj M))
    ((Rep.barComplex ℤ Γ).linearYonedaObj ℤ ((ihom (vRep Γ S)).obj M)) :=
  HomotopyEquiv.ofIso (groupCohomology.inhomogeneousCochainsIso _)

def he3 : HomotopyEquiv ((Rep.barComplex ℤ Γ).linearYonedaObj ℤ ((ihom (vRep Γ S)).obj M))
    ((Rep.standardComplex ℤ Γ).linearYonedaObj ℤ ((ihom (vRep Γ S)).obj M)) :=
  linearYonedaHomotopyEquiv (HomotopyEquiv.ofIso (Rep.barComplex.isoStandardComplex ℤ Γ).symm) _

def isoAdj : (Rep.standardComplex ℤ Γ).linearYonedaObj ℤ ((ihom (vRep Γ S)).obj M) ≅
    (tStd (vRep Γ S)).linearYonedaObj ℤ M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (Rep.MonoidalClosed.linearHomEquiv (vRep Γ S) ((Rep.standardComplex ℤ Γ).X i) M).symm.toModuleIso) (by
      rintro i j (h : i + 1 = j)
      subst h
      refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
      change (tStd (vRep Γ S)).d (i + 1) i ≫ ((ihom.adjunction (vRep Γ S)).homEquiv _ _).symm f =
        ((ihom.adjunction (vRep Γ S)).homEquiv _ _).symm ((Rep.standardComplex ℤ Γ).d (i + 1) i ≫ f)
      exact ((ihom.adjunction (vRep Γ S)).homEquiv_naturality_left_symm ((Rep.standardComplex ℤ Γ).d (i + 1) i)
        (f : (Rep.standardComplex ℤ Γ).X i ⟶ _)).symm)

def he4 : HomotopyEquiv ((Rep.standardComplex ℤ Γ).linearYonedaObj ℤ ((ihom (vRep Γ S)).obj M))
    ((tStd (vRep Γ S)).linearYonedaObj ℤ M) := HomotopyEquiv.ofIso (isoAdj M)

def he5 : HomotopyEquiv ((tStd (vRep Γ S)).linearYonedaObj ℤ M) ((freeResolutionComplex R).linearYonedaObj ℤ M) :=
  linearYonedaHomotopyEquiv (ProjectiveResolution.homotopyEquiv (permutationProjectiveResolution R) (tRes (vRep Γ S))) M

def heT : HomotopyEquiv (groupCohomology.inhomogeneousCochains ((ihom (vRep Γ S)).obj M)) ((freeResolutionComplex R).linearYonedaObj ℤ M) :=
  ((he2 M).trans (he3 M)).trans ((he4 M).trans (he5 R M))

theorem freeLift_one {k G α : Type} [CommRing k] [Group G] (A : Rep.{0} k G) (f : α → A.V) (i : α) :
    (Rep.freeLift k G A f).hom (Finsupp.single i (MonoidAlgebra.single 1 1)) = f i := by
  simp [Rep.freeLift]

theorem cochain_homotopyEquiv_hom_f (j : ℕ) (z : (Fin j → Γ) → ((ihom (vRep Γ S)).obj M).V) :
    ((heT R M).hom.f j).hom z = (ProjectiveResolution.homotopyEquiv (permutationProjectiveResolution R) (tRes (vRep Γ S))).hom.f j ≫
      ((ihom.adjunction (vRep Γ S)).homEquiv _ _).symm
        ((Rep.barComplex.isoStandardComplex ℤ Γ).inv.f j ≫ Rep.freeLift ℤ Γ _ z) := rfl

theorem cochain_homotopyEquiv_naturality {M' : Rep.{0} ℤ Γ} (u : M ⟶ M') (j : ℕ) (z : (Fin j → Γ) → ((ihom (vRep Γ S)).obj M).V) :
    ((heT R M').hom.f j).hom (fun g => ((ihom (vRep Γ S)).map u).hom (z g)) = ((heT R M).hom.f j).hom z ≫ u := by
  have h1 : (Rep.freeLift ℤ Γ _ fun g => ((ihom (vRep Γ S)).map u).hom (z g)) =
      Rep.freeLift ℤ Γ _ z ≫ (ihom (vRep Γ S)).map u :=
    Rep.free_ext _ _ _ _ _ fun i => by
      rw [freeLift_one, Rep.hom_comp, Representation.IntertwiningMap.comp_apply, freeLift_one]
  rw [cochain_homotopyEquiv_hom_f, cochain_homotopyEquiv_hom_f, h1, ← Category.assoc ((Rep.barComplex.isoStandardComplex ℤ Γ).inv.f j)]
  exact (congrArg (((permutationProjectiveResolution R).homotopyEquiv (tRes (vRep Γ S))).hom.f j ≫ ·)
    ((ihom.adjunction (vRep Γ S)).homEquiv_naturality_right_symm _ _)).trans (Category.assoc _ _ _).symm
end IntegralDuality.TensorResolutionHomotopyEquiv
end
end
section
open CategoryTheory MonoidalCategory
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.IntegralCochainIdentification
open KerImHomotopyInvariance FreeResolutionFromExactness TensorResolutionHomotopyEquiv GroupRingExtSplitting
variable {Γ S : Type} [Group Γ] [MulAction Γ S] (R : FiniteFreeGroupRingResolution Γ S)
variable {Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] (ρ : Representation Λ Γ N)

def intRepresentation : Representation ℤ Γ N where
  toFun g := (ρ g).toAddMonoidHom.toIntLinearMap
  map_one' := by ext; simp
  map_mul' a b := by ext; simp

abbrev intRep₂ : Rep.{0} ℤ Γ := Rep.of (intRepresentation ρ)

theorem groupRingAction_smul (r : MonoidAlgebra ℤ Γ) (t : Λ) (v : N) : groupRingAction₂ ρ r (t • v) = t • groupRingAction₂ ρ r v := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp [groupRingAction_zero_left]
  | add a b ha hb => rw [groupRingAction_add_left, groupRingAction_add_left, ha, hb, smul_add]
  | single g c => rw [groupRingAction_single, groupRingAction_single, map_smul, smul_comm]

def cochainDifferentialLinear {a b : ℕ} (A : Matrix (Fin a) (Fin b) (MonoidAlgebra ℤ Γ)) : (Fin b → N) →ₗ[Λ] (Fin a → N) where
  toFun := dH ρ A
  map_add' φ ψ := funext fun i => by simp only [dH, Pi.add_apply, groupRingAction_add_right, Finset.sum_add_distrib]
  map_smul' t φ := funext fun i => by simp [dH, groupRingAction_smul, Finset.smul_sum]

def incomingDifferential : ∀ j : ℕ, (Fin (R.m (j - 1)) → N) →ₗ[Λ] (Fin (R.m j) → N)
  | 0 => 0
  | k + 1 => cochainDifferentialLinear ρ (R.d k)

abbrev finiteComplexCohomology (j : ℕ) : Type := HqL (incomingDifferential R ρ j) (cochainDifferentialLinear ρ (R.d j))

def eF (k : ℕ) : ((freeResolutionComplex R).X k ⟶ intRep₂ ρ) ≃+ (Fin (R.m k) → N) := (Rep.freeLiftLEquiv ℤ Γ (Fin (R.m k)) (intRep₂ ρ)).toAddEquiv

theorem hom_single (k : ℕ) (φ : Rep.free ℤ Γ (Fin (R.m k)) ⟶ intRep₂ ρ) (l : Fin (R.m k)) (r : MonoidAlgebra ℤ Γ) :
    φ.hom (Finsupp.single l r) = groupRingAction₂ ρ r (φ.hom (Finsupp.single l (MonoidAlgebra.single 1 1))) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => rw [groupRingAction_zero_left, Finsupp.single_zero, map_zero]
  | add a b ha hb => rw [Finsupp.single_add, map_add, ha, hb, groupRingAction_add_left]
  | single g c =>
    rw [groupRingAction_single]
    have e : (Finsupp.single l (MonoidAlgebra.single g c) : Fin (R.m k) →₀ MonoidAlgebra ℤ Γ) =
        c • (Rep.free ℤ Γ (Fin (R.m k))).ρ g (Finsupp.single l (MonoidAlgebra.single 1 1)) := by
      simp [Finsupp.smul_single]
    rw [e, map_zsmul, Rep.hom_comm_apply]; rfl

theorem freeLiftLEquiv_dF_comp (k : ℕ) (φ : Rep.free ℤ Γ (Fin (R.m k)) ⟶ intRep₂ ρ) :
    Rep.freeLiftLEquiv ℤ Γ (Fin (R.m (k + 1))) (intRep₂ ρ) (dF R k ≫ φ) =
      dH ρ (R.d k) (Rep.freeLiftLEquiv ℤ Γ (Fin (R.m k)) (intRep₂ ρ) φ) := by
  funext i
  change φ.hom ((dF R k).hom (Finsupp.single i (MonoidAlgebra.single 1 1))) =
    ∑ l, groupRingAction₂ ρ (R.d k i l) (φ.hom (Finsupp.single l (MonoidAlgebra.single 1 1)))
  rw [dF, freeLift_one, map_sum]
  exact Finset.sum_congr rfl fun l _ => hom_single R ρ k φ l _

def eC (i : ℕ) : ((Fin i → Γ) → S → N) ≃+ ((Fin i → Γ) → ((ihom (vRep Γ S)).obj (intRep₂ ρ)).V) :=
  AddEquiv.piCongrRight fun _ => Finsupp.lift N ℤ S

def asL (y : ((ihom (vRep Γ S)).obj (intRep₂ ρ)).V) : (S →₀ ℤ) →ₗ[ℤ] N := y

theorem asL_eC_single (i : ℕ) (x : (Fin i → Γ) → S → N) (g : Fin i → Γ) (s : S) :
    asL ρ (eC ρ i x g) (Finsupp.single s 1) = x g s := by
  show Finsupp.lift N ℤ S (x g) (Finsupp.single s 1) = x g s
  simp

theorem neg_pow_smul (n : ℕ) (v : N) : ((-1 : ℤ) ^ n) • v = ((-1 : Λ) ^ n) • v := by
  rw [← Int.cast_smul_eq_zsmul Λ]; simp

theorem ihom_asLinearMap_add (y z : ((ihom (vRep Γ S)).obj (intRep₂ ρ)).V) : asL ρ (y + z) = asL ρ y + asL ρ z := rfl
theorem ihom_asLinearMap_zsmul (n : ℤ) (y : ((ihom (vRep Γ S)).obj (intRep₂ ρ)).V) : asL ρ (n • y) = n • asL ρ y := rfl
theorem ihom_asLinearMap_sum {ι : Type} (t : Finset ι) (y : ι → ((ihom (vRep Γ S)).obj (intRep₂ ρ)).V) :
    asL ρ (∑ i ∈ t, y i) = ∑ i ∈ t, asL ρ (y i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ihom_asLinearMap_add, ih]
theorem ihom_asLinearMap_rho_single (h : Γ) (y : ((ihom (vRep Γ S)).obj (intRep₂ ρ)).V) (s : S) :
    asL ρ (((ihom (vRep Γ S)).obj (intRep₂ ρ)).ρ h y) (Finsupp.single s 1) = ρ h (asL ρ y (Finsupp.single (h⁻¹ • s) 1)) := by
  show (intRepresentation ρ h) (asL ρ y ((vRho Γ S h⁻¹) (Finsupp.single s 1))) = _
  simp [vRho, intRepresentation]

theorem inhomogeneousCochains_d_eC (i : ℕ) (x : (Fin i → Γ) → S → N) :
    (inhomogeneousCochains.d ((ihom (vRep Γ S)).obj (intRep₂ ρ)) i).hom (eC ρ i x) =
      eC ρ (i + 1) ((inhomogeneousCochains.d (ArithmeticGroupCohomology.funRep S (Rep.of ρ)) i).hom x) := by
  funext g
  apply Finsupp.lhom_ext'
  intro s
  apply LinearMap.ext_ring
  change asL ρ ((inhomogeneousCochains.d ((ihom (vRep Γ S)).obj (intRep₂ ρ)) i).hom (eC ρ i x) g) (Finsupp.single s 1) =
    asL ρ (eC ρ (i + 1) ((inhomogeneousCochains.d (ArithmeticGroupCohomology.funRep S (Rep.of ρ)) i).hom x) g) (Finsupp.single s 1)
  rw [asL_eC_single, inhomogeneousCochains.d_hom_apply, inhomogeneousCochains.d_hom_apply, ihom_asLinearMap_add, ihom_asLinearMap_sum,
    LinearMap.add_apply, ihom_asLinearMap_rho_single, asL_eC_single, LinearMap.sum_apply]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  change ((-1 : ℤ) ^ ((d : ℕ) + 1)) • asL ρ (eC ρ i x (d.contractNth (· * ·) g)) (Finsupp.single s 1) = _
  rw [asL_eC_single, neg_pow_smul (Λ := Λ)]
end IntegralDuality.IntegralCochainIdentification
namespace IntegralDuality
def CohFin : Prop := ∀ (Γ S Λ N : Type) [Group Γ] [MulAction Γ S] [CommRing Λ] [AddCommGroup N] [Module Λ N]
  (R : FiniteFreeGroupRingResolution Γ S) (ρ : Representation Λ Γ N) (j : ℕ),
  Nonempty (groupCohomology (ArithmeticGroupCohomology.funRep S (Rep.of ρ)) j ≃ₗ[Λ] IntegralCochainIdentification.finiteComplexCohomology R ρ j)
end IntegralDuality
end
end
section
open CategoryTheory MonoidalCategory
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CohomologyResolutionIso
open KerImHomotopyInvariance FreeResolutionFromExactness TensorResolutionHomotopyEquiv IntegralCochainIdentification GroupRingExtSplitting
variable {Γ S : Type} [Group Γ] [MulAction Γ S] (R : FiniteFreeGroupRingResolution Γ S)
variable {Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] (ρ : Representation Λ Γ N)

local instance (priority := high) repModZ' (M : Rep.{0} ℤ Γ) : Module ℤ M.V := M.hV2
local instance (priority := high) repLinZ' : Linear ℤ (Rep.{0} ℤ Γ) := Rep.instLinear

variable (S) in
abbrev cxL : CochainComplex (ModuleCat Λ) ℕ := groupCohomology.inhomogeneousCochains (ArithmeticGroupCohomology.funRep S (Rep.of ρ))
abbrev internalHomCochains : CochainComplex (ModuleCat ℤ) ℕ := groupCohomology.inhomogeneousCochains ((ihom (vRep Γ S)).obj (intRep₂ ρ))
abbrev cxH : CochainComplex (ModuleCat ℤ) ℕ := (freeResolutionComplex R).linearYonedaObj ℤ (intRep₂ ρ)

theorem internalHomCochains_d_comm (i i' : ℕ) (x : (cxL S ρ).X i) :
    ((internalHomCochains (S := S) ρ).d i i').hom (eC ρ i x) = eC ρ i' (((cxL S ρ).d i i').hom x) := by
  by_cases h : i + 1 = i'
  · subst h
    rw [groupCohomology.inhomogeneousCochains.d_def, groupCohomology.inhomogeneousCochains.d_def]
    exact inhomogeneousCochains_d_eC ρ i x
  · rw [(internalHomCochains (S := S) ρ).shape _ _ h, (cxL S ρ).shape _ _ h]
    simp

theorem incomingDifferential_eF (j : ℕ) (x : (cxH R ρ).X (j - 1)) :
    incomingDifferential R ρ j (eF R ρ (j - 1) x) = eF R ρ j (((cxH R ρ).d (j - 1) j).hom x) := by
  cases j with
  | zero => rw [(cxH R ρ).shape _ _ (by simp)]; exact (map_zero (eF R ρ 0)).symm
  | succ k =>
    change dH ρ (R.d k) (eF R ρ k x) =
      eF R ρ (k + 1) ((ModuleCat.ofHom (Linear.leftComp ℤ (intRep₂ ρ) ((freeResolutionComplex R).d (k + 1) k))).hom x)
    rw [freeResolutionComplex_d]
    exact (freeLiftLEquiv_dF_comp R ρ k x).symm

theorem cochainDifferentialLinear_eF (j : ℕ) (x : (cxH R ρ).X j) :
    cochainDifferentialLinear ρ (R.d j) (eF R ρ j x) = eF R ρ (j + 1) (((cxH R ρ).d j (j + 1)).hom x) :=
  incomingDifferential_eF R ρ (j + 1) x

def kerImReindexOfEq {R' : Type} [Ring R'] (K : CochainComplex (ModuleCat.{0} R') ℕ) (j i i' : ℕ)
    (hi : (ComplexShape.up ℕ).prev j = i) (hi' : (ComplexShape.up ℕ).next j = i') :
    HqK K j ≃ₗ[R'] KernelModRange (K.d i j).hom (K.d j i').hom := by
  subst hi hi'; exact LinearEquiv.refl _ _

theorem kerImReindexOfEq_mk {R' : Type} [Ring R'] (K : CochainComplex (ModuleCat.{0} R') ℕ) (j i i' : ℕ)
    (hi : (ComplexShape.up ℕ).prev j = i) (hi' : (ComplexShape.up ℕ).next j = i') (x : K.X j)
    (hx : x ∈ LinearMap.ker (K.d j ((ComplexShape.up ℕ).next j)).hom) (hx' : x ∈ LinearMap.ker (K.d j i').hom) :
    kerImReindexOfEq K j i i' hi hi' (Submodule.Quotient.mk ⟨x, hx⟩) = Submodule.Quotient.mk ⟨x, hx'⟩ := by
  subst hi hi'; rfl

theorem prev_eq (j : ℕ) : (ComplexShape.up ℕ).prev j = j - 1 := by cases j <;> simp
theorem next_eq (j : ℕ) : (ComplexShape.up ℕ).next j = j + 1 := by simp

def kerImReindexPredSucc {R' : Type} [Ring R'] (K : CochainComplex (ModuleCat.{0} R') ℕ) (j : ℕ) :
    HqK K j ≃+ KernelModRange (K.d (j - 1) j).hom (K.d j (j + 1)).hom :=
  kerImAddEquiv (K.XIsoOfEq (prev_eq j)).toLinearEquiv.toAddEquiv (AddEquiv.refl _) (K.XIsoOfEq (next_eq j)).toLinearEquiv.toAddEquiv
    (fun x => by
      have := congrArg (fun f => f.hom x) (K.XIsoOfEq_hom_comp_d (prev_eq j) j)
      exact this)
    (fun x => by
      have := congrArg (fun f => f.hom x) (K.d_comp_XIsoOfEq_hom (next_eq j) j)
      exact this.symm)

def eAdd (j : ℕ) : HqK (cxL S ρ) j ≃+ finiteComplexCohomology R ρ j :=
  ((kerImAddEquiv (eC ρ _) (eC ρ _) (eC ρ _) (internalHomCochains_d_comm ρ _ _) (internalHomCochains_d_comm ρ _ _)).trans
    (kerImEquivOfHomotopyEquiv (heT R (intRep₂ ρ)) j).toAddEquiv).trans
  ((kerImReindexPredSucc (cxH R ρ) j).trans (kerImAddEquiv (eF R ρ _) (eF R ρ _) (eF R ρ _) (incomingDifferential_eF R ρ j) (cochainDifferentialLinear_eF R ρ j)))

def tMap (j : ℕ) (z : (Fin j → Γ) → S → N) : Fin (R.m j) → N :=
  eF R ρ j (((heT R (intRep₂ ρ)).hom.f j).hom (eC ρ j z))

theorem eAdd_mk (j : ℕ) (z : (cxL S ρ).X j) (hz : z ∈ LinearMap.ker ((cxL S ρ).d j ((ComplexShape.up ℕ).next j)).hom)
    (hz' : tMap R ρ j z ∈ LinearMap.ker (cochainDifferentialLinear ρ (R.d j))) :
    eAdd R ρ j (Submodule.Quotient.mk ⟨z, hz⟩) = Submodule.Quotient.mk ⟨tMap R ρ j z, hz'⟩ := by
  rfl

section nat
variable {Λ' N' : Type} [CommRing Λ'] [AddCommGroup N'] [Module Λ' N'] {ρ' : Representation Λ' Γ N'}

def intRepHomOfEquivariant (u : N →+ N') (hu : ∀ g v, u (ρ g v) = ρ' g (u v)) : intRep₂ ρ ⟶ intRep₂ ρ' :=
  Rep.ofHom ⟨u.toIntLinearMap, fun g => LinearMap.ext fun v => hu g v⟩

theorem eC_naturality (u : N →+ N') (hu : ∀ g v, u (ρ g v) = ρ' g (u v)) (j : ℕ) (z : (Fin j → Γ) → S → N) :
    eC ρ' j (fun g s => u (z g s)) = fun g => ((ihom (vRep Γ S)).map (intRepHomOfEquivariant ρ u hu)).hom (eC ρ j z g) := by
  funext g
  apply Finsupp.lhom_ext'
  intro s
  apply LinearMap.ext_ring
  change asL ρ' (eC ρ' j (fun g s => u (z g s)) g) (Finsupp.single s 1) = u (asL ρ (eC ρ j z g) (Finsupp.single s 1))
  rw [asL_eC_single, asL_eC_single]

theorem tMap_nat (u : N →+ N') (hu : ∀ g v, u (ρ g v) = ρ' g (u v)) (j : ℕ) (z : (Fin j → Γ) → S → N) :
    tMap R ρ' j (fun g s => u (z g s)) = fun i => u (tMap R ρ j z i) := by
  unfold tMap
  rw [eC_naturality ρ u hu, cochain_homotopyEquiv_naturality]
  rfl
end nat

theorem tMap_ker (j : ℕ) (z : (cxL S ρ).X j) (hz : z ∈ LinearMap.ker ((cxL S ρ).d j ((ComplexShape.up ℕ).next j)).hom) :
    tMap R ρ j z ∈ LinearMap.ker (cochainDifferentialLinear ρ (R.d j)) := by
  rw [next_eq] at hz
  rw [LinearMap.mem_ker, tMap, cochainDifferentialLinear_eF]
  have h := congrArg (fun f => f.hom (eC ρ j z)) ((heT R (intRep₂ ρ)).hom.comm j (j + 1))
  change eF R ρ (j + 1) (((heT R (intRep₂ ρ)).hom.f j ≫ (cxH R ρ).d j (j + 1)).hom (eC ρ j z)) = 0
  rw [h]
  change eF R ρ (j + 1) (((heT R (intRep₂ ρ)).hom.f (j + 1)).hom (((internalHomCochains (S := S) ρ).d j (j + 1)).hom (eC ρ j z))) = 0
  rw [internalHomCochains_d_comm, LinearMap.mem_ker.1 hz, map_zero, map_zero]
  exact map_zero (eF R ρ (j + 1))

theorem tMap_smul (j : ℕ) (t : Λ) (z : (Fin j → Γ) → S → N) : tMap R ρ j (t • z) = t • tMap R ρ j z :=
  tMap_nat R ρ (DistribSMul.toAddMonoidHom N t) (fun g v => (map_smul (ρ g) t v).symm) j z

def eLin (j : ℕ) : HqK (cxL S ρ) j ≃ₗ[Λ] finiteComplexCohomology R ρ j :=
  { eAdd R ρ j with
    map_smul' := fun t q => by
      induction q using Submodule.Quotient.induction_on with | H x =>
      obtain ⟨z, hz⟩ := x
      have e1 : t • (Submodule.Quotient.mk ⟨z, hz⟩ : HqK (cxL S ρ) j) =
          Submodule.Quotient.mk ⟨t • z, Submodule.smul_mem _ t hz⟩ := rfl
      simp only [AddEquiv.toFun_eq_coe, RingHom.id_apply]
      rw [e1, eAdd_mk R ρ j _ _ (tMap_ker R ρ j (t • z) (Submodule.smul_mem _ t hz)), eAdd_mk R ρ j _ _ (tMap_ker R ρ j z hz),
        ← Submodule.Quotient.mk_smul]
      congr 1
      exact Subtype.ext (tMap_smul R ρ j t z) }

def cohIso (j : ℕ) : groupCohomology (ArithmeticGroupCohomology.funRep S (Rep.of ρ)) j ≃ₗ[Λ] finiteComplexCohomology R ρ j :=
  (scIso ((cxL S ρ).sc j)).trans (eLin R ρ j)
end IntegralDuality.CohomologyResolutionIso
namespace IntegralDuality
theorem cohFin : CohFin := fun _ _ _ _ _ _ _ _ _ R ρ j => ⟨CohomologyResolutionIso.cohIso R ρ j⟩
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level)
open ArithmeticGroupCohomology.Top (Cos)
open AutomorphicCohomology (coefficientCohomology coefficientModule)
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.KerImHomotopyInvariance
variable {Λ T : Type} [CommRing Λ] [CommRing T] [Algebra Λ T]

def kerImRestrictScalarsEquiv (K : CochainComplex (ModuleCat.{0} T) ℕ) (L : CochainComplex (ModuleCat.{0} Λ) ℕ) (e : ∀ i, K.X i ≃+ L.X i)
    (hd : ∀ i i' x, (L.d i i').hom (e i x) = e i' ((K.d i i').hom x))
    (hs : ∀ i (c : Λ) x, e i (algebraMap Λ T c • x) = c • e i x) (j : ℕ) :
    RestrictScalars Λ T (K.homology j) ≃ₗ[Λ] L.homology j :=
  let e1 : RestrictScalars Λ T (K.homology j) ≃+ L.homology j :=
    (RestrictScalars.addEquiv Λ T (K.homology j)).trans ((scIso (K.sc j)).toAddEquiv.trans
      ((kerImAddEquiv (e _) (e _) (e _) (fun x => (hd _ _ x)) (fun x => hd _ _ x)).trans (scIso (L.sc j)).symm.toAddEquiv))
  { e1 with
    map_smul' := fun c x => by
      have hq : ∀ q : HqK K j, kerImAddEquiv (e _) (e _) (e _) (fun x => (hd _ _ x)) (fun x => hd _ _ x) (algebraMap Λ T c • q) =
          c • kerImAddEquiv (e _) (e _) (e _) (fun x => (hd _ _ x)) (fun x => hd _ _ x) q := fun q => by
        induction q using Submodule.Quotient.induction_on with | H z =>
        obtain ⟨z, hz⟩ := z
        rw [← Submodule.Quotient.mk_smul]
        change Submodule.Quotient.mk _ = c • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]
        congr 1
        exact Subtype.ext (hs j c z)
      exact (congrArg (fun q => (scIso (L.sc j)).symm (kerImAddEquiv (e _) (e _) (e _) (fun x => (hd _ _ x)) (fun x => hd _ _ x) q))
        ((congrArg (scIso (K.sc j)) (RestrictScalars.addEquiv_map_smul Λ T _ c x)).trans (map_smul _ _ _))).trans
        ((congrArg (scIso (L.sc j)).symm (hq _)).trans (map_smul _ _ _)) }
end IntegralDuality.KerImHomotopyInvariance
namespace IntegralDuality.CosetFunctionCohomology
open KerImHomotopyInvariance
variable {Λ T Γ 𝒢 N : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N] [Module Λ N]
  {L : Level Λ 𝒢} (a : L.Act T) (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢)

def fnEquiv (hχ : ∀ k, L.χ k = 1) : ArithmeticGroupCohomology.Fn a N ≃+ (Cos ι L.K → N) where
  toFun f x := Quotient.liftOn' (s₁ := QuotientGroup.leftRel L.K) (x : 𝒢 ⧸ L.K) f.val (fun g g' h => by
    rw [QuotientGroup.leftRel_apply] at h
    have := f.2 ⟨g⁻¹ * g', h⟩ g
    rw [hχ, Units.val_one, one_smul, mul_inv_cancel_left] at this
    exact this.symm)
  invFun F := ⟨fun g => F (cosMk ι L.K g), fun k g => by
    rw [hχ, Units.val_one, one_smul]
    exact congrArg F (QuotientGroup.eq.2 (by simp))⟩
  left_inv f := ArithmeticGroupCohomology.Fn.ext fun g => rfl
  right_inv F := funext fun x => by
    induction x using Quotient.inductionOn' with | h g => rfl
  map_add' f f' := funext fun x => by
    induction x using Quotient.inductionOn' with | h g => rfl

theorem fnEquiv_mk (hχ : ∀ k, L.χ k = 1) (f : ArithmeticGroupCohomology.Fn a N) (g : 𝒢) : fnEquiv a ι hχ f (cosMk ι L.K g) = f.val g := rfl

theorem fnEquiv_rho (hχ : ∀ k, L.χ k = 1) (γ : Γ) (f : ArithmeticGroupCohomology.Fn a N) :
    fnEquiv a ι hχ (AutomorphicCohomology.coefficientRepresentation a ρ ι γ f) = (ArithmeticGroupCohomology.funRep (Cos ι L.K) (Rep.of ρ)).ρ γ (fnEquiv a ι hχ f) := by
  funext x
  induction x using Quotient.inductionOn' with | h g =>
  show ρ γ (f.val ((ι γ)⁻¹ * g)) = ρ γ (fnEquiv a ι hχ f (γ⁻¹ • cosMk ι L.K g))
  congr 1
  show _ = fnEquiv a ι hχ f (cosMk ι L.K (ι γ⁻¹ * g))
  rw [fnEquiv_mk, map_inv]

theorem fnEquiv_smul (hχ : ∀ k, L.χ k = 1) (c : Λ) (f : ArithmeticGroupCohomology.Fn a N) :
    fnEquiv a ι hχ (algebraMap Λ T c • f) = c • fnEquiv a ι hχ f := by
  rw [algebraMap_smul]
  funext x
  induction x using Quotient.inductionOn' with | h g => rfl

theorem fnEquiv_negpow (hχ : ∀ k, L.χ k = 1) (n : ℕ) (f : ArithmeticGroupCohomology.Fn a N) :
    fnEquiv a ι hχ (((-1 : T) ^ n) • f) = ((-1 : Λ) ^ n) • fnEquiv a ι hχ f := by
  rw [← fnEquiv_smul]; simp

def inhomogeneousCosetFunEquiv (hχ : ∀ k, L.χ k = 1) (i : ℕ) : (groupCohomology.inhomogeneousCochains (coefficientModule a ρ ι)).X i ≃+
    (groupCohomology.inhomogeneousCochains (ArithmeticGroupCohomology.funRep (Cos ι L.K) (Rep.of ρ))).X i :=
  AddEquiv.piCongrRight fun _ => fnEquiv a ι hχ

theorem inhomogeneousCosetFunEquiv_d (hχ : ∀ k, L.χ k = 1) (i i' : ℕ) (x) :
    ((groupCohomology.inhomogeneousCochains (ArithmeticGroupCohomology.funRep (Cos ι L.K) (Rep.of ρ))).d i i').hom (inhomogeneousCosetFunEquiv a ρ ι hχ i x) =
      inhomogeneousCosetFunEquiv a ρ ι hχ i' (((groupCohomology.inhomogeneousCochains (coefficientModule a ρ ι)).d i i').hom x) := by
  by_cases h : i + 1 = i'
  · subst h
    rw [groupCohomology.inhomogeneousCochains.d_def, groupCohomology.inhomogeneousCochains.d_def]
    funext g
    simp only [inhomogeneousCochains.d_hom_apply, inhomogeneousCosetFunEquiv, AddEquiv.piCongrRight_apply, map_add, map_sum, fnEquiv_rho,
      fnEquiv_negpow]
  · rw [(groupCohomology.inhomogeneousCochains _).shape _ _ h, (groupCohomology.inhomogeneousCochains _).shape _ _ h]
    simp

def cohTrans (hχ : ∀ k, L.χ k = 1) (j : ℕ) :
    RestrictScalars Λ T (coefficientCohomology a ρ ι j) ≃ₗ[Λ] groupCohomology (ArithmeticGroupCohomology.funRep (Cos ι L.K) (Rep.of ρ)) j :=
  kerImRestrictScalarsEquiv _ _ (inhomogeneousCosetFunEquiv a ρ ι hχ) (inhomogeneousCosetFunEquiv_d a ρ ι hχ) (fun _ c x => funext fun g => fnEquiv_smul a ι hχ c (x g)) j

section coch
variable {Y : Type} [MulAction Γ Y] (𝒜 ℬ : InvariantDownwardFamily Γ Y)

def eCoch (hχ : ∀ k, L.χ k = 1) (n : ℕ) : coch 𝒜 ℬ (coefficientModule a ρ ι) n ≃+ coch 𝒜 ℬ (ArithmeticGroupCohomology.funRep (Cos ι L.K) (Rep.of ρ)) n where
  toFun f := ⟨fun y => fnEquiv a ι hχ (f.1 y), fun γ y => by beta_reduce; rw [f.2.1, fnEquiv_rho],
    fun y h => by beta_reduce; rw [f.2.2 y h, map_zero]⟩
  invFun F := ⟨fun y => (fnEquiv a ι hχ).symm (F.1 y), fun γ y => by
      beta_reduce; rw [F.2.1, AddEquiv.symm_apply_eq, fnEquiv_rho, AddEquiv.apply_symm_apply],
    fun y h => by beta_reduce; rw [F.2.2 y h, map_zero]⟩
  left_inv f := Subtype.ext (funext fun y => (fnEquiv a ι hχ).symm_apply_apply _)
  right_inv F := Subtype.ext (funext fun y => (fnEquiv a ι hχ).apply_symm_apply _)
  map_add' f f' := Subtype.ext (funext fun y => map_add (fnEquiv a ι hχ) _ _)

theorem eCoch_d (hχ : ∀ k, L.χ k = 1) (i i' : ℕ) (x) :
    ((EquivariantCochainComplex 𝒜 ℬ (ArithmeticGroupCohomology.funRep (Cos ι L.K) (Rep.of ρ))).d i i').hom (eCoch a ρ ι 𝒜 ℬ hχ i x) =
      eCoch a ρ ι 𝒜 ℬ hχ i' (((EquivariantCochainComplex 𝒜 ℬ (coefficientModule a ρ ι)).d i i').hom x) := by
  by_cases h : i + 1 = i'
  · subst h
    simp only [EquivariantCochainComplex, CochainComplex.of_d, ModuleCat.hom_ofHom]
    refine Subtype.ext (funext fun y => ?_)
    change (dCo 𝒜 ℬ (ArithmeticGroupCohomology.funRep (Cos ι L.K) (Rep.of ρ)) i (eCoch a ρ ι 𝒜 ℬ hχ i x)).1 y =
      fnEquiv a ι hχ ((dCo 𝒜 ℬ (coefficientModule a ρ ι) i x).1 y)
    rw [dCo_val, dCo_val]
    split_ifs
    · simp only [alternatingFaceSum, map_sum, map_zsmul]; rfl
    · exact (map_zero _).symm
  · rw [(EquivariantCochainComplex 𝒜 ℬ _).shape _ _ h, (EquivariantCochainComplex 𝒜 ℬ _).shape _ _ h]
    exact (map_zero (eCoch a ρ ι 𝒜 ℬ hχ i')).symm

def equivariantCohomologyCosetFunEquiv (hχ : ∀ k, L.χ k = 1) (j : ℕ) :
    RestrictScalars Λ T (Hy 𝒜 ℬ (coefficientModule a ρ ι) j) ≃ₗ[Λ] Hy 𝒜 ℬ (ArithmeticGroupCohomology.funRep (Cos ι L.K) (Rep.of ρ)) j :=
  kerImRestrictScalarsEquiv (EquivariantCochainComplex 𝒜 ℬ (coefficientModule a ρ ι)) (EquivariantCochainComplex 𝒜 ℬ (ArithmeticGroupCohomology.funRep (Cos ι L.K) (Rep.of ρ))) (eCoch a ρ ι 𝒜 ℬ hχ) (eCoch_d a ρ ι 𝒜 ℬ hχ)
    (fun _ c x => Subtype.ext (funext fun y => fnEquiv_smul a ι hχ c (Subtype.val x y))) j
end coch
end IntegralDuality.CosetFunctionCohomology
end
end
