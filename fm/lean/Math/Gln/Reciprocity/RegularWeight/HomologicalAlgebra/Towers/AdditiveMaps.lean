import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Functoriality
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.MultiplicationCone
section

open ChangeOfWeight

noncomputable section
namespace Classicality
namespace AdditiveComplexMapCohomology
variable {S S' : Type} [CommRing S] [CommRing S'] {C : NonnegCochainComplex S'} {C' : NonnegCochainComplex S}

theorem map_mem_boundaries₃ (f : ∀ j, C.X j →+ C'.X j) (hf : ∀ j v, f (j + 1) (C.d j v) = C'.d j (f j v)) :
    ∀ j (w : C.X j), w ∈ C.B j → f j w ∈ C'.B j
  | 0, w, hw => by
    have hw' : w = 0 := hw
    show f 0 w = 0
    rw [hw', map_zero]
  | k + 1, w, hw => by
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hw
    exact LinearMap.mem_range.mpr ⟨f k y, by rw [← hf, hy]⟩

theorem zmem (f : ∀ j, C.X j →+ C'.X j) (hf : ∀ j v, f (j + 1) (C.d j v) = C'.d j (f j v)) (j : ℕ)
    (v : LinearMap.ker (C.d j)) : f j v.1 ∈ LinearMap.ker (C'.d j) := by
  rw [LinearMap.mem_ker, ← hf, LinearMap.mem_ker.mp v.2, map_zero]

def hA (f : ∀ j, C.X j →+ C'.X j) (hf : ∀ j v, f (j + 1) (C.d j v) = C'.d j (f j v)) (j : ℕ) :
    ComplexCohomology C j →+ ComplexCohomology C' j where
  toFun := (Quotient.map' (fun v => (⟨f j v.1, zmem f hf j v⟩ : LinearMap.ker (C'.d j))) (fun a b hab => by
      rw [Submodule.quotientRel_def] at hab ⊢
      have h1 : a.1 - b.1 ∈ C.B j := hab
      show f j a.1 - f j b.1 ∈ C'.B j
      rw [← map_sub]
      exact map_mem_boundaries₃ f hf j _ h1) : C.H j → C'.H j)
  map_zero' := congrArg Submodule.Quotient.mk (Subtype.ext (map_zero (f j)))
  map_add' x y := by
    induction x using Submodule.Quotient.induction_on with
    | H a =>
      induction y using Submodule.Quotient.induction_on with
      | H b => exact congrArg Submodule.Quotient.mk (Subtype.ext (map_add (f j) a.1 b.1))

theorem cohomologyAddHom_mk (f : ∀ j, C.X j →+ C'.X j) (hf : ∀ j v, f (j + 1) (C.d j v) = C'.d j (f j v)) (j : ℕ)
    (v : LinearMap.ker (C.d j)) :
    hA f hf j (Submodule.Quotient.mk v : C.H j) = (Submodule.Quotient.mk ⟨f j v.1, zmem f hf j v⟩ : C'.H j) := rfl

def hE (e : ∀ j, C.X j ≃+ C'.X j) (he : ∀ j v, e (j + 1) (C.d j v) = C'.d j (e j v)) (j : ℕ) : ComplexCohomology C j ≃+ ComplexCohomology C' j :=
  have he' : ∀ j v, (e (j + 1)).symm (C'.d j v) = C.d j ((e j).symm v) := fun j v => by
    apply (e (j + 1)).injective
    rw [AddEquiv.apply_symm_apply, he, AddEquiv.apply_symm_apply]
  { hA (fun j => (e j).toAddMonoidHom) he j with
    invFun := hA (fun j => (e j).symm.toAddMonoidHom) he' j
    left_inv := fun x => by
      induction x using Submodule.Quotient.induction_on with
      | H a => exact congrArg Submodule.Quotient.mk (Subtype.ext ((e j).symm_apply_apply a.1))
    right_inv := fun x => by
      induction x using Submodule.Quotient.induction_on with
      | H a => exact congrArg Submodule.Quotient.mk (Subtype.ext ((e j).apply_symm_apply a.1)) }

theorem hE_quotient_mk (e : ∀ j, C.X j ≃+ C'.X j) (he : ∀ j v, e (j + 1) (C.d j v) = C'.d j (e j v)) (j : ℕ)
    (v : LinearMap.ker (C.d j)) :
    hE e he j (Submodule.Quotient.mk v : C.H j) =
      (Submodule.Quotient.mk ⟨e j v.1, zmem (fun j => (e j).toAddMonoidHom) he j v⟩ : C'.H j) := rfl

theorem hE_map_smul (ρ : S' →+* S) (e : ∀ j, C.X j ≃+ C'.X j) (he : ∀ j v, e (j + 1) (C.d j v) = C'.d j (e j v))
    (hs : ∀ j (c : S') v, e j (c • v) = ρ c • e j v) (j : ℕ) (c : S') (x : ComplexCohomology C j) :
    hE e he j (c • x) = ρ c • hE e he j x := by
  induction x using Submodule.Quotient.induction_on with
  | H a => exact congrArg Submodule.Quotient.mk (Subtype.ext (hs j c a.1))

end AdditiveComplexMapCohomology
end Classicality

end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace AdditiveTowerMapLimit
open AdditiveComplexMapCohomology
variable {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] (U : Ultrafilter ℕ) (ρ : ∀ n, R' n →+* R n)

section
variable {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module (R' n) (X n)] [∀ n, AddCommGroup (Y n)]
  [∀ n, Module (R n) (Y n)]
def upA (f : ∀ n, X n →+ Y n) : UPr U R' X →+ UPr U R Y where
  toFun := Quotient.map' (fun x n => f n (x n)) (fun a b hab => by
    rw [Submodule.quotientRel_def] at hab ⊢
    show ∀ᶠ n in (U : Filter ℕ), f n (a n) - f n (b n) = 0
    filter_upwards [show ∀ᶠ n in (U : Filter ℕ), (a - b) n = 0 from hab] with n hn
    have hn' : a n - b n = 0 := hn
    rw [← map_sub, hn', map_zero])
  map_zero' := congrArg Submodule.Quotient.mk (funext fun n => map_zero (f n))
  map_add' x y := by
    induction x using Submodule.Quotient.induction_on with
    | H a =>
      induction y using Submodule.Quotient.induction_on with
      | H b => exact congrArg Submodule.Quotient.mk (funext fun n => map_add (f n) (a n) (b n))

theorem ultraproductAddHom_mk₂ (f : ∀ n, X n →+ Y n) (x : ∀ n, X n) :
    (upA U f (Submodule.Quotient.mk x : UPr U R' X) : UPr U R Y) = Submodule.Quotient.mk (fun n => f n (x n)) := rfl

def upE (e : ∀ n, X n ≃+ Y n) : UPr U R' X ≃+ UPr U R Y :=
  { upA U fun n => (e n).toAddMonoidHom with
    invFun := upA U fun n => (e n).symm.toAddMonoidHom
    left_inv := fun x => by
      induction x using Submodule.Quotient.induction_on with
      | H a => exact congrArg Submodule.Quotient.mk (funext fun n => (e n).symm_apply_apply (a n))
    right_inv := fun x => by
      induction x using Submodule.Quotient.induction_on with
      | H a => exact congrArg Submodule.Quotient.mk (funext fun n => (e n).apply_symm_apply (a n)) }

theorem ultraproductAddEquiv_mk (e : ∀ n, X n ≃+ Y n) (x : ∀ n, X n) :
    (upE U e (Submodule.Quotient.mk x : UPr U R' X) : UPr U R Y) = Submodule.Quotient.mk (fun n => e n (x n)) := rfl

theorem ultraproductAddEquiv_smul (e : ∀ n, X n ≃+ Y n) (hs : ∀ n (c : R' n) v, e n (c • v) = ρ n c • e n v) (b : ∀ n, R' n)
    (x : UPr U R' X) : (upE U e (b • x) : UPr U R Y) = (fun n => ρ n (b n) : ∀ n, R n) • (upE U e x : UPr U R Y) := by
  induction x using Submodule.Quotient.induction_on with
  | H a => exact congrArg Submodule.Quotient.mk (funext fun n => hs n (b n) (a n))
end

structure SemilinearTowerEquiv (T : ComplexTower₂ R') (T' : ComplexTower₂ R) : Type where
  e : ∀ n i j, (T.X n i).X j ≃+ (T'.X n i).X j
  hd : ∀ n i j v, e n i (j + 1) ((T.X n i).d j v) = (T'.X n i).d j (e n i j v)
  ht : ∀ n {i i' : ℕ} (h : i ≤ i') j v, e n i j ((T.tr n h).f j v) = (T'.tr n h).f j (e n i' j v)
  hs : ∀ n i j (c : R' n) v, e n i j (c • v) = ρ n c • e n i j v

variable {ρ} {T : ComplexTower₂ R'} {T' : ComplexTower₂ R} (E : SemilinearTowerEquiv ρ T T')
def hc (n i j : ℕ) : ComplexCohomology (T.X n i) j ≃+ ComplexCohomology (T'.X n i) j := hE (E.e n i) (E.hd n i) j

theorem hc_smul (n i j : ℕ) (c : R' n) (x : ComplexCohomology (T.X n i) j) : hc E n i j (c • x) = ρ n c • hc E n i j x :=
  hE_map_smul (ρ n) (E.e n i) (E.hd n i) (E.hs n i) j c x

theorem hc_tr (n : ℕ) {i i' : ℕ} (h : i ≤ i') (j : ℕ) (x : ComplexCohomology (T.X n i') j) :
    hc E n i j (hm (T.tr n h) j x) = hm (T'.tr n h) j (hc E n i' j x) := by
  induction x using Submodule.Quotient.induction_on with
  | H a => exact congrArg Submodule.Quotient.mk (Subtype.ext (E.ht n h j a.1))

def huE (i j : ℕ) : T.UltraproductCohomology₂ U j i ≃+ T'.UltraproductCohomology₂ U j i := upE U fun n => hc E n i j

theorem cohomologyUltraproductEquiv_transition {i i' : ℕ} (h : i ≤ i') (j : ℕ) (y : T.UltraproductCohomology₂ U j i') :
    huE U E i j (upH U (fun n => T.tr n h) j y) = upH U (fun n => T'.tr n h) j (huE U E i' j y) := by
  induction y using Submodule.Quotient.induction_on with
  | H a => exact congrArg Submodule.Quotient.mk (funext fun n => hc_tr E n h j (a n))

theorem cohomologyUltraproductEquiv_symm_transition {i i' : ℕ} (h : i ≤ i') (j : ℕ) (y : T'.UltraproductCohomology₂ U j i') :
    (huE U E i j).symm (upH U (fun n => T'.tr n h) j y) = upH U (fun n => T.tr n h) j ((huE U E i' j).symm y) := by
  apply (huE U E i j).injective
  rw [AddEquiv.apply_symm_apply, cohomologyUltraproductEquiv_transition, AddEquiv.apply_symm_apply]

def lE (j : ℕ) : T.L U j ≃+ T'.L U j where
  toFun x := ⟨fun i => huE U E i j (x.1 i), fun i i' h => by
    show upH U (fun n => T'.tr n h) j (huE U E i' j (x.1 i')) = huE U E i j (x.1 i)
    rw [← cohomologyUltraproductEquiv_transition, x.2 i i' h]⟩
  invFun x := ⟨fun i => (huE U E i j).symm (x.1 i), fun i i' h => by
    show upH U (fun n => T.tr n h) j ((huE U E i' j).symm (x.1 i')) = (huE U E i j).symm (x.1 i)
    rw [← cohomologyUltraproductEquiv_symm_transition, x.2 i i' h]⟩
  left_inv x := Subtype.ext (funext fun i => (huE U E i j).symm_apply_apply _)
  right_inv x := Subtype.ext (funext fun i => (huE U E i j).apply_symm_apply _)
  map_add' x y := Subtype.ext (funext fun i => map_add (huE U E i j) _ _)

theorem lE_smul (j : ℕ) (b : ∀ n, R' n) (x : T.L U j) :
    lE U E j (b • x) = (fun n => ρ n (b n) : ∀ n, R n) • lE U E j x :=
  Subtype.ext (funext fun i => ultraproductAddEquiv_smul U ρ _ (fun n => hc_smul E n i j) b (x.1 i))

end AdditiveTowerMapLimit
end Classicality

end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace TowerRestrictScalarsCone
open AdditiveTowerMapLimit
variable {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)]

def resE (ρ : ∀ n, R' n →+* R n) (T : ComplexTower₂ R) : SemilinearTowerEquiv ρ (T.res ρ) T where
  e _ _ _ := AddEquiv.refl _
  hd _ _ _ _ := rfl
  ht _ _ _ _ _ _ := rfl
  hs _ _ _ _ _ := rfl

def coneRestrictTermEquiv {S S' : Type} [CommRing S] [CommRing S'] (ρ : S' →+* S) (C : NonnegCochainComplex S) (θ : S') :
    ∀ j, ((complexRestrictScalars ρ C).cone (mulC _ θ)).X j ≃+ (C.cone (mulC C (ρ θ))).X j
  | 0 => AddEquiv.refl _
  | _ + 1 => AddEquiv.refl _

def coneRestrictTowerEquiv (ρ : ∀ n, R' n →+* R n) (T : ComplexTower₂ R) (θ : ∀ n, R' n) :
    SemilinearTowerEquiv ρ ((T.res ρ).cone θ) (T.cone fun n => ρ n (θ n)) where
  e n i j := coneRestrictTermEquiv (ρ n) (T.X n i) (θ n) j
  hd n i j v := by cases j <;> rfl
  ht n _ _ h j v := by cases j <;> rfl
  hs n i j c v := by cases j <;> rfl

theorem smul_eq_zero_iff_of_semilinear_equiv {S S' : Type} [CommRing S] [CommRing S'] (ρ : S' →+* S) {M : Type} {N : Type} [AddCommGroup M]
    [Module S' M] [AddCommGroup N] [Module S N] (e : M ≃+ N) (hs : ∀ (c : S') x, e (c • x) = ρ c • e x) (b : S') :
    (∀ x : M, b • x = 0) ↔ ∀ y : N, ρ b • y = 0 := by
  constructor
  · intro h y
    rw [← e.apply_symm_apply y, ← hs, h, map_zero]
  · intro h x
    apply e.injective
    rw [hs, h, map_zero]

theorem rest : TowerLawClauses.Rest := by
  intro R _ U R' _ ρ T
  refine ⟨?_, ?_, ?_, fun j => ⟨lE U (resE ρ T) j, lE_smul U _ j⟩, fun θ j => ⟨lE U (coneRestrictTowerEquiv ρ T θ) j, lE_smul U _ j⟩⟩
  · constructor
    · intro h i j
      obtain ⟨c, hc'⟩ := h i j
      refine ⟨c, ?_⟩
      filter_upwards [hc'] with n hn
      have := hn.1
      exact ⟨Finite.of_equiv _ (hc (resE ρ T) n i j).symm.toEquiv,
        by rw [Nat.card_congr (hc (resE ρ T) n i j).toEquiv]; exact hn.2⟩
    · intro h i j
      obtain ⟨c, hc'⟩ := h i j
      refine ⟨c, ?_⟩
      filter_upwards [hc'] with n hn
      have := hn.1
      exact ⟨Finite.of_equiv _ (hc (resE ρ T) n i j).toEquiv,
        by rw [← Nat.card_congr (hc (resE ρ T) n i j).toEquiv]; exact hn.2⟩
  · intro D
    constructor
    · intro h i j hj
      filter_upwards [h i j hj] with n hn
      exact (hc (resE ρ T) n i j).toEquiv.subsingleton_congr.mpr hn
    · intro h i j hj
      filter_upwards [h i j hj] with n hn
      exact (hc (resE ρ T) n i j).toEquiv.subsingleton_congr.mp hn
  · intro j b
    constructor
    · intro h i
      filter_upwards [h i] with n hn
      exact (smul_eq_zero_iff_of_semilinear_equiv (ρ n) (hc (resE ρ T) n i j) (hc_smul (resE ρ T) n i j) (b n)).mp hn
    · intro h i
      filter_upwards [h i] with n hn
      exact (smul_eq_zero_iff_of_semilinear_equiv (ρ n) (hc (resE ρ T) n i j) (hc_smul (resE ρ T) n i j) (b n)).mpr hn

end TowerRestrictScalarsCone
end Classicality

end
end
section

noncomputable section
namespace Classicality
namespace InverseLimitExactness
open ChangeOfWeight.Pk

theorem limEx {Rg : Type} [CommRing Rg] {A B C : ℕ → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module Rg (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module Rg (B i)] [∀ i, AddCommGroup (C i)] [∀ i, Module Rg (C i)]
    (tA : ∀ {i i' : ℕ}, i ≤ i' → A i' →ₗ[Rg] A i) (tB : ∀ {i i' : ℕ}, i ≤ i' → B i' →ₗ[Rg] B i)
    (tC : ∀ {i i' : ℕ}, i ≤ i' → C i' →ₗ[Rg] C i)
    (iA : ∀ i v, tA (le_refl i) v = v) (iB : ∀ i v, tB (le_refl i) v = v) (iC : ∀ i v, tC (le_refl i) v = v)
    (cA : ∀ {i i' i'' : ℕ} (h : i ≤ i') (h' : i' ≤ i'') v, tA h (tA h' v) = tA (h.trans h') v)
    (cB : ∀ {i i' i'' : ℕ} (h : i ≤ i') (h' : i' ≤ i'') v, tB h (tB h' v) = tB (h.trans h') v)
    (cC : ∀ {i i' i'' : ℕ} (h : i ≤ i') (h' : i' ≤ i'') v, tC h (tC h' v) = tC (h.trans h') v)
    (α : ∀ i, A i →ₗ[Rg] B i) (β : ∀ i, B i →ₗ[Rg] C i)
    (nα : ∀ {i i' : ℕ} (h : i ≤ i') v, α i (tA h v) = tB h (α i' v))
    (nβ : ∀ {i i' : ℕ} (h : i ≤ i') v, β i (tB h v) = tC h (β i' v))
    (fin : ∀ i, Finite (A i)) (ex : ∀ i, LinearMap.range (α i) = LinearMap.ker (β i))
    (y : ∀ i, B i) (hy : ∀ i i' (h : i ≤ i'), tB h (y i') = y i) (hz : ∀ i, β i (y i) = 0) :
    ∃ x : ∀ i, A i, (∀ i i' (h : i ≤ i'), tA h (x i') = x i) ∧ ∀ i, α i (x i) = y i := by
  let SA : ModuleInverseSystem Rg ℕᵒᵈ :=
    { X := fun i => A (OrderDual.ofDual i)
      m := fun i j h => tA (OrderDual.ofDual_le_ofDual.mpr h)
      m_id := fun i v => iA _ v
      m_comp := fun i j k h1 h2 v => cA _ _ v }
  let SB : ModuleInverseSystem Rg ℕᵒᵈ :=
    { X := fun i => B (OrderDual.ofDual i)
      m := fun i j h => tB (OrderDual.ofDual_le_ofDual.mpr h)
      m_id := fun i v => iB _ v
      m_comp := fun i j k h1 h2 v => cB _ _ v }
  let SC : ModuleInverseSystem Rg ℕᵒᵈ :=
    { X := fun i => C (OrderDual.ofDual i)
      m := fun i j h => tC (OrderDual.ofDual_le_ofDual.mpr h)
      m_id := fun i v => iC _ v
      m_comp := fun i j k h1 h2 v => cC _ _ v }
  let hα : SA.Hom SB := { f := fun i => α _, comm := fun i j h v => nα _ v }
  let hβ : SB.Hom SC := { f := fun i => β _, comm := fun i j h v => nβ _ v }
  have key := ChangeOfWeight.limit_exact_holds Rg ℕᵒᵈ ⟨OrderDual.toDual 0⟩
    (fun a b => ⟨OrderDual.toDual (max (OrderDual.ofDual a) (OrderDual.ofDual b)),
      OrderDual.toDual_le.mpr (le_max_left _ _), OrderDual.toDual_le.mpr (le_max_right _ _)⟩)
    SA SB SC hα hβ (fun i => fin _) (fun i => ex _)
  let yl : SB.lim := ⟨fun i => y (OrderDual.ofDual i), fun i j h => hy _ _ _⟩
  have hyl : yl ∈ LinearMap.ker hβ.lmap := Subtype.ext (funext fun i => hz _)
  rw [← key] at hyl
  obtain ⟨x, hx⟩ := hyl
  refine ⟨fun i => x.1 (OrderDual.toDual i), fun i i' h => x.2 (OrderDual.toDual i') (OrderDual.toDual i) h,
    fun i => congrArg (fun z : SB.lim => z.1 (OrderDual.toDual i)) hx⟩

end InverseLimitExactness
end Classicality

end
end
section

open ChangeOfWeight ChangeOfWeight.CochainCone Filter

noncomputable section
namespace Classicality
namespace TowerWangSequence
open MulConeExactSequences
variable {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ) (T : ComplexTower₂ R) (θ : ∀ n, R n)

theorem smul_limit_eq_zero_of_annihilates (j : ℕ) (b : ∀ n, R n) (h : T.KillsCohomology₂ U j b) (x : T.L U j) : b • x = 0 :=
  Subtype.ext (funext fun i => ChangeOfWeight.Pk.up_kill b (h i) (x.1 i))

theorem finite_cohomologyUltraproduct_of_bounded (hB : T.Bdd U) (i q : ℕ) : Finite (T.UltraproductCohomology₂ U q i) := by
  obtain ⟨c, hc⟩ := hB i q
  exact ChangeOfWeight.Pk.up_fin c hc

def dL (q : ℕ) : T.L U q →ₗ[∀ n, R n] (T.cone θ).L U (q + 1) where
  toFun x := ⟨fun i => gU U T θ i q (x.1 i), fun i i' h => by
    show tU U (T.cone θ) (q + 1) h (gU U T θ i' q (x.1 i')) = gU U T θ i q (x.1 i)
    rw [← gU_tU_naturality]
    exact congrArg _ (x.2 i i' h)⟩
  map_add' x y := Subtype.ext (funext fun i => map_add _ _ _)
  map_smul' c x := Subtype.ext (funext fun i => map_smul (gU U T θ i q) c (x.1 i))

theorem wang (hB : T.Bdd U) : Wang (fun q => T.L U q) (fun q => (T.cone θ).L U q) θ := by
  have hBc := MulConeCohomologyBounds.bdd T θ hB
  refine ⟨⟨fun q => (projHom T θ).lm U q, fun q => dL U T θ q, ?_,
    fun q => ⟨fun v => ⟨?_, fun hv => ?_⟩, fun v => ⟨fun hv => ?_, ?_⟩, ?_⟩⟩⟩
  · intro x y hxy
    exact Subtype.ext (funext fun i => ChangeOfWeight.Pk.up_inj _
      (Eventually.of_forall fun n => inj0 (T.X n i) (mulC _ (θ n))) (congrArg (fun z => z.1 i) hxy))
  · rintro ⟨w, rfl⟩
    rw [← map_smul, smul_limit_eq_zero_of_annihilates U (T.cone θ) q θ (MulConeCohomologyBounds.cone_annihilated_by_theta T θ q) w, map_zero]
  · obtain ⟨x, hx1, hx2⟩ := InverseLimitExactness.limEx (fun {i i'} h => tU U (T.cone θ) q h) (fun {i i'} h => tU U T q h)
      (fun {i i'} h => tU U T q h) (tU_refl U _ q) (tU_refl U T q) (tU_refl U T q) (tU_trans U _ q) (tU_trans U T q)
      (tU_trans U T q) (fun i => ultraproductProjection U T θ i q) (fun i => mU U T θ i q) (pU_tU_naturality U T θ q) (mU_nat U T θ q)
      (fun i => finite_cohomologyUltraproduct_of_bounded U _ hBc i q) (fun i => range_proj_eq_ker_mul_ultraproduct U T θ i q) v.1 (fun i i' h => v.2 i i' h)
      (fun i => by rw [mU_eq]; exact congrArg (fun z => z.1 i) hv)
    exact ⟨⟨x, hx1⟩, Subtype.ext (funext hx2)⟩
  · obtain ⟨x, hx1, hx2⟩ := InverseLimitExactness.limEx (fun {i i'} h => tU U T q h) (fun {i i'} h => tU U T q h)
      (fun {i i'} h => tU U (T.cone θ) (q + 1) h) (tU_refl U T q) (tU_refl U T q) (tU_refl U _ (q + 1)) (tU_trans U T q)
      (tU_trans U T q) (tU_trans U _ (q + 1)) (fun i => mU U T θ i q) (fun i => gU U T θ i q) (mU_nat U T θ q)
      (gU_tU_naturality U T θ q) (fun i => finite_cohomologyUltraproduct_of_bounded U T hB i q) (fun i => range_mul_eq_ker_connecting_ultraproduct U T θ i q) v.1 (fun i i' h => v.2 i i' h)
      (fun i => congrArg (fun z => z.1 i) hv)
    refine ⟨⟨x, hx1⟩, Subtype.ext (funext fun i => ?_)⟩
    rw [← hx2 i, mU_eq]
    rfl
  · rintro ⟨w, rfl⟩
    rw [map_smul, smul_limit_eq_zero_of_annihilates U (T.cone θ) (q + 1) θ (MulConeCohomologyBounds.cone_annihilated_by_theta T θ (q + 1)) _]
  · ext v
    constructor
    · rintro ⟨w, rfl⟩
      refine LinearMap.mem_ker.mpr (Subtype.ext (funext fun i => ?_))
      have hm := LinearMap.mem_range_self (gU U T θ i q) (w.1 i)
      rw [range_connecting_eq_ker_proj_ultraproduct] at hm
      exact hm
    · intro hv
      obtain ⟨x, hx1, hx2⟩ := InverseLimitExactness.limEx (fun {i i'} h => tU U T q h) (fun {i i'} h => tU U (T.cone θ) (q + 1) h)
        (fun {i i'} h => tU U T (q + 1) h) (tU_refl U T q) (tU_refl U _ (q + 1)) (tU_refl U T (q + 1)) (tU_trans U T q)
        (tU_trans U _ (q + 1)) (tU_trans U T (q + 1)) (fun i => gU U T θ i q) (fun i => ultraproductProjection U T θ i (q + 1))
        (gU_tU_naturality U T θ q) (pU_tU_naturality U T θ (q + 1)) (fun i => finite_cohomologyUltraproduct_of_bounded U T hB i q) (fun i => range_connecting_eq_ker_proj_ultraproduct U T θ i q) v.1
        (fun i i' h => v.2 i i' h) (fun i => congrArg (fun z => z.1 i) (LinearMap.mem_ker.mp hv))
      exact ⟨⟨x, hx1⟩, Subtype.ext (funext hx2)⟩

end TowerWangSequence
end Classicality

end
end
section

noncomputable section
namespace Classicality
namespace TowerConeProperties

theorem cone : TowerLawClauses.Cone := by
  intro R _ U T θ
  exact ⟨MulConeCohomologyBounds.bdd T θ, MulConeCohomologyBounds.onto T θ, MulConeCohomologyBounds.top T θ, MulConeCohomologyBounds.nil T θ, MulConeCohomologyBounds.cone_annihilated_by_theta T θ, MulConeCohomologyBounds.cone_annihilated_zero T θ,
    MulConeCohomologyBounds.cone_annihilated_succ T θ, TowerWangSequence.wang U T θ⟩

end TowerConeProperties

theorem twLaw_holds : Classicality.T.TwLaw :=
  TowerLawClauses.assemble TowerLimitFunctoriality.func TowerLimitFunctoriality.scal UltraproductQuasiIso.towerQuasiIsoInvariance_holds TowerLimitFunctoriality.kill TowerConeProperties.cone ConeShortExactSequence.towerLaw_shortExactSequence TowerRestrictScalarsCone.rest

end Classicality

end

end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace CoefficientMapSemilinear
theorem upEq {U : Ultrafilter ℕ} {H : ℕ → Type} [∀ n, CommRing (H n)] {X : ℕ → Type} [∀ n, AddCommGroup (X n)]
    [∀ n, Module (H n) (X n)] (x y : ∀ n, X n) :
    (Submodule.Quotient.mk x : UPr U H X) = Submodule.Quotient.mk y ↔ ∀ᶠ n in (U : Filter ℕ), x n = y n := by
  rw [Submodule.Quotient.eq]
  show (∀ᶠ n in (U : Filter ℕ), x n - y n = 0) ↔ _
  simp only [sub_eq_zero]

theorem ultraproduct_mk_eq_zero_iff₃ {U : Ultrafilter ℕ} {H : ℕ → Type} [∀ n, CommRing (H n)] {X : ℕ → Type} [∀ n, AddCommGroup (X n)]
    [∀ n, Module (H n) (X n)] (x : ∀ n, X n) :
    (Submodule.Quotient.mk x : UPr U H X) = 0 ↔ ∀ᶠ n in (U : Filter ℕ), x n = 0 :=
  Submodule.Quotient.mk_eq_zero _

variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ} {R₀ : ∀ n, Subring (R n)} {T T' : ComplexTower₂ R}

def cA (g : ComplexTower₂.AdditiveTowerHom R₀ T T') (n i j : ℕ) : ComplexCohomology (T.X n (g.h.σ i)) j →+ ComplexCohomology (T'.X n i) j :=
  AdditiveComplexMapCohomology.hA (C := T.X n (g.h.σ i)) (C' := T'.X n i) (fun j => ((g.h.f n i).f j).toAddMonoidHom)
    (fun j v => (g.h.f n i).comm j v) j

theorem cA_quotient_mk (g : ComplexTower₂.AdditiveTowerHom R₀ T T') (n i j : ℕ) (w : LinearMap.ker ((T.X n (g.h.σ i)).d j)) :
    ∃ h, cA g n i j (Submodule.Quotient.mk w : (T.X n (g.h.σ i)).H j) =
      (Submodule.Quotient.mk ⟨((g.h.f n i).f j) w.1, h⟩ : (T'.X n i).H j) := ⟨_, rfl⟩

variable (U) in
def uA (g : ComplexTower₂.AdditiveTowerHom R₀ T T') (i j : ℕ) : T.UltraproductCohomology₂ U j (g.h.σ i) →+ T'.UltraproductCohomology₂ U j i := AdditiveTowerMapLimit.upA U fun n => cA g n i j

theorem hm_tr_cA (g : ComplexTower₂.AdditiveTowerHom R₀ T T') (n : ℕ) {i i' : ℕ} (h : i ≤ i') (j : ℕ) (v : ComplexCohomology (T.X n (g.h.σ i')) j) :
    hm (T'.tr n h) j (cA g n i' j v) = cA g n i j (hm (T.tr n (g.h.mono h)) j v) := by
  induction v using Submodule.Quotient.induction_on with
  | H w => exact congrArg Submodule.Quotient.mk (Subtype.ext (g.h.comm n h j w.1).symm)

variable (U) in
def lA (g : ComplexTower₂.AdditiveTowerHom R₀ T T') (j : ℕ) (x : T.L U j) : T'.L U j :=
  ⟨fun i => uA U g i j (x.1 (g.h.σ i)), fun i i' h => by
    show upH U (fun n => T'.tr n h) j (uA U g i' j (x.1 (g.h.σ i'))) = uA U g i j (x.1 (g.h.σ i))
    rw [← x.2 (g.h.σ i) (g.h.σ i') (g.h.mono h)]
    induction x.1 (g.h.σ i') using Submodule.Quotient.induction_on with
    | H v =>
      exact (upEq (U := U) (H := R) (fun n => hm (T'.tr n h) j (cA g n i' j (v n)))
        (fun n => cA g n i j (hm (T.tr n (g.h.mono h)) j (v n)))).2 (Eventually.of_forall fun n => hm_tr_cA g n h j (v n))⟩

theorem lA_coe_apply (g : ComplexTower₂.AdditiveTowerHom R₀ T T') (j : ℕ) (x : T.L U j) (i : ℕ) : (lA U g j x).1 i = uA U g i j (x.1 (g.h.σ i)) := rfl

theorem cohomologyAddHom_smul_of_mem_subring (g : ComplexTower₂.AdditiveTowerHom R₀ T T') (n i j : ℕ) (c : R n) (hc : c ∈ R₀ n) (v : ComplexCohomology (T.X n (g.h.σ i)) j) :
    cA g n i j (c • v) = c • cA g n i j v := by
  induction v using Submodule.Quotient.induction_on with
  | H w => exact congrArg Submodule.Quotient.mk (Subtype.ext (((g.h.f n i).f j).map_smul ⟨c, hc⟩ w.1))

theorem lA_map_smul (g : ComplexTower₂.AdditiveTowerHom R₀ T T') (j : ℕ) (c : ∀ n, R n) (hc : ∀ n, c n ∈ R₀ n) (x : T.L U j) :
    lA U g j (c • x) = c • lA U g j x := by
  refine Subtype.ext (funext fun i => ?_)
  show uA U g i j (c • x.1 (g.h.σ i)) = c • uA U g i j (x.1 (g.h.σ i))
  induction x.1 (g.h.σ i) using Submodule.Quotient.induction_on with
  | H v =>
    exact (upEq (U := U) (H := R) (fun n => cA g n i j ((c • v) n)) (c • fun n => cA g n i j (v n))).2
      (Eventually.of_forall fun n => cohomologyAddHom_smul_of_mem_subring g n i j (c n) (hc n) (v n))
end CoefficientMapSemilinear
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace CoefficientShiftSurjective
open CoefficientMapSemilinear
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ} {R₀ : ∀ n, Subring (R n)} {T T₀ : ComplexTower₂ R}
  {Y : ∀ n, R n}

theorem shift (P : ComplexTower₂.Pow U R₀ T T₀ Y) (l j : ℕ) (x : T.L U j) : lA U (P.e (l + 1)) j (Y • x) = lA U (P.e l) j x := by
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨i', h₁, h₂, hev⟩ := P.sh l i
  show uA U (P.e (l + 1)) i j (Y • x.1 ((P.e (l + 1)).h.σ i)) = uA U (P.e l) i j (x.1 ((P.e l).h.σ i))
  rw [← x.2 _ _ h₁, ← x.2 _ _ h₂]
  induction x.1 i' using Submodule.Quotient.induction_on with
  | H v =>
    refine (upEq (U := U) (H := R) (fun n => cA (P.e (l + 1)) n i j (Y n • hm (T.tr n h₁) j (v n)))
      (fun n => cA (P.e l) n i j (hm (T.tr n h₂) j (v n)))).2 ?_
    filter_upwards [hev] with n hn
    induction v n using Submodule.Quotient.induction_on with
    | H w =>
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      show ((P.e (l + 1)).h.f n i).f j (Y n • (T.tr n h₁).f j w.1) = ((P.e l).h.f n i).f j ((T.tr n h₂).f j w.1)
      rw [← ((T.tr n h₁).f j).map_smul]
      exact hn j w.1

theorem heqLem {T' : ComplexTower₂ R} (g : ComplexTower₂.AdditiveTowerHom R₀ T T') (i : ℕ) {k : ℕ} (hk : k = g.h.σ i) (F : ∀ n, NonnegCochainMap (T.X n k) (T'.X n i))
    (hFG : ∀ n j v v', HEq v v' → (F n).f j v = ((g.h.f n i).f j) v') (j : ℕ) (a : T.UltraproductCohomology₂ U j k) (a' : T.UltraproductCohomology₂ U j (g.h.σ i))
    (ha : HEq a a') : upH U F j a = uA U g i j a' := by
  subst hk
  rw [eq_of_heq ha]
  induction a' using Submodule.Quotient.induction_on with
  | H v =>
    refine (upEq (U := U) (H := R) (fun n => hm (F n) j (v n)) (fun n => cA g n i j (v n))).2
      (Eventually.of_forall fun n => ?_)
    induction v n using Submodule.Quotient.induction_on with
    | H w => exact congrArg Submodule.Quotient.mk (Subtype.ext (hFG n j w.1 w.1 HEq.rfl))

theorem first (P : ComplexTower₂.Pow U R₀ T T₀ Y) (j : ℕ) (x : T.L U j) : lA U (P.e 0) j x = P.e0.lm U j x := by
  refine Subtype.ext (funext fun i => ?_)
  show uA U (P.e 0) i j (x.1 ((P.e 0).h.σ i)) = upH U (fun n => P.e0.f n i) j (x.1 (P.e0.σ i))
  exact (heqLem (P.e 0) i (congrFun P.he0.1 i) (fun n => P.e0.f n i) (fun n j v v' h => P.he0.2 n i j v v' h) j _ _
    (congr_arg_heq x.1 (congrFun P.he0.1 i))).symm

theorem onto (P : ComplexTower₂.Pow U R₀ T T₀ Y) (j : ℕ) (y : T₀.L U j) : P.e0.lm U j (lA U P.ι j y) = y := by
  rw [← first]
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨i', h₁, h₂, hev⟩ := P.con 0 i
  show uA U (P.e 0) i j (uA U P.ι ((P.e 0).h.σ i) j (y.1 (P.ι.h.σ ((P.e 0).h.σ i)))) = y.1 i
  rw [← y.2 _ _ h₁, ← y.2 _ _ h₂]
  induction y.1 i' using Submodule.Quotient.induction_on with
  | H v =>
    refine (upEq (U := U) (H := R)
      (fun n => cA (P.e 0) n i j (cA P.ι n ((P.e 0).h.σ i) j (hm (T₀.tr n h₁) j (v n))))
      (fun n => hm (T₀.tr n h₂) j (v n))).2 ?_
    filter_upwards [hev] with n hn
    induction v n using Submodule.Quotient.induction_on with
    | H w => exact congrArg Submodule.Quotient.mk (Subtype.ext ((hn j w.1).trans (if_pos rfl)))
end CoefficientShiftSurjective
end Classicality
end
end
