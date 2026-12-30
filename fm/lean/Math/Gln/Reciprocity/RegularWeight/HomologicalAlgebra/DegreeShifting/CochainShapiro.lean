import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.TwistLemmas
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.AlternatingMaps
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CoboundaryAntisymmetrisation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.HeckeActionStatements
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.MultilinearCocycle
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeightedShifting.CohomologyBijectivityCriteria
open ArithmeticGroupCohomology.HochschildSerrePairMaps WeightedShifting.CoboundaryGluing
variable {T G G' : Type} [CommRing T] [Group G] [Group G']

def ac {A : Type} [AddCommGroup A] [Module T A] (ρ : Representation T G A) (g : G) : A →+ A := (ρ g).toAddMonoidHom

theorem d_eq (A : Rep T G) (n : ℕ) (f : (Fin n → G) → A.V) :
    (inhomogeneousCochains.d A n).hom f = dA (ac A.ρ) n f := dG_eq_dA A.ρ n f

theorem d_iCocycles_eq_zero (A : Rep T G) (n : ℕ) (z : cocycles A n) : dA (ac A.ρ) n (iCocycles A n z) = 0 := by
  rw [← d_eq]
  have := congr($(HomologicalComplex.iCycles_d (inhomogeneousCochains A) n (n + 1)).hom z)
  rw [inhomogeneousCochains.d_def] at this
  exact this

theorem iCocycles_cocyclesMap_apply (f : G' →* G) {A : Rep T G} {B : Rep T G'} (φ : Rep.res f A ⟶ B) (n : ℕ) (z : cocycles A n)
    (γ : Fin n → G') :
    (iCocycles B n (cocyclesMap f φ n z) : (Fin n → G') → B.V) γ =
      φ.hom ((iCocycles A n z : (Fin n → G) → A.V) fun i => f (γ i)) := by
  have := congr($(HomologicalComplex.cyclesMap_i (cochainsMap f φ) n).hom z)
  exact congrFun this γ

theorem pi_zero (A : Rep T G) (n : ℕ) (z : cocycles A (n + 1)) (h : IsAdditiveCoboundary (ac A.ρ) (n + 1) (iCocycles A (n + 1) z)) :
    π A (n + 1) z = 0 := by
  obtain ⟨v, hv⟩ := h
  exact ArithmeticGroupCohomology.LerayHirschCup.pi_eq_zero A n z v ((d_eq A n v).trans hv)

theorem cob_pi (A : Rep T G) (n : ℕ) (z : cocycles A (n + 1)) (h : π A (n + 1) z = 0) :
    IsAdditiveCoboundary (ac A.ρ) (n + 1) (iCocycles A (n + 1) z) := by
  obtain ⟨v, hv⟩ := ArithmeticGroupCohomology.LerayHirschCup.cob_of_pi A n z h
  exact ⟨v, (d_eq A n v).symm.trans hv⟩

section crit
variable {A B : Rep T G}

theorem coh_injective (φ : EquivariantRepMap (MonoidHom.id G) A B) (h0 : Function.Injective φ.l)
    (hc : ∀ (n : ℕ) (z : (Fin (n + 1) → G) → A.V), dA (ac A.ρ) (n + 1) z = 0 →
      IsAdditiveCoboundary (ac B.ρ) (n + 1) (fun ν => φ.l (z ν)) → IsAdditiveCoboundary (ac A.ρ) (n + 1) z) (n : ℕ) :
    Function.Injective (φ.coh n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  cases n with
  | zero =>
    apply cohomologyZeroIncl_injective A
    apply h0
    rw [← cohomologyZeroIncl_coh, hx, map_zero, map_zero, map_zero]
  | succ n =>
    induction x using groupCohomology_induction_on with
    | h z =>
      obtain ⟨z', h1, h2⟩ := CokernelPullbackInjective.induces φ (n + 1) z
      rw [h2] at hx
      have hb := cob_pi B n z' hx
      have e : (iCocycles B (n + 1) z' : (Fin (n + 1) → G) → B.V) =
          fun ν => φ.l ((iCocycles A (n + 1) z : (Fin (n + 1) → G) → A.V) ν) := funext h1
      rw [e] at hb
      exact pi_zero A n z (hc n _ (d_iCocycles_eq_zero A (n + 1) z) hb)

theorem coh_surjective (φ : EquivariantRepMap (MonoidHom.id G) A B)
    (hc : ∀ (n : ℕ) (Z : (Fin n → G) → B.V), dA (ac B.ρ) n Z = 0 →
      ∃ z : (Fin n → G) → A.V, dA (ac A.ρ) n z = 0 ∧ IsAdditiveCoboundary (ac B.ρ) n (Z - fun ν => φ.l (z ν))) (n : ℕ) :
    Function.Surjective (φ.coh n) := by
  intro x
  induction x using groupCohomology_induction_on with
  | h Z =>
    obtain ⟨z, hz, hZ⟩ := hc n _ (d_iCocycles_eq_zero B n Z)
    let zc : cocycles A n := cocyclesMk z ((d_eq A n z).trans hz)
    obtain ⟨z', h1, h2⟩ := CokernelPullbackInjective.induces φ n zc
    refine ⟨π A n zc, h2.trans ?_⟩
    have e : (iCocycles B n z' : (Fin n → G) → B.V) = fun ν => φ.l (z ν) := by
      funext ν
      rw [h1, iCocycles_mk]
    cases n with
    | zero =>
      have hZ' : (iCocycles B 0 Z : (Fin 0 → G) → B.V) - (fun ν => φ.l (z ν)) = 0 := hZ
      congr 1
      apply (ModuleCat.mono_iff_injective (iCocycles B 0)).1 inferInstance
      rw [e]
      exact (sub_eq_zero.1 hZ').symm
    | succ n =>
      rw [eq_comm, ← sub_eq_zero, ← map_sub]
      refine pi_zero B n _ ?_
      rw [map_sub, e]
      exact hZ

end crit

end WeightedShifting.CohomologyBijectivityCriteria
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeightedShifting.CochainShapiro
open WeightedShifting.CoboundaryGluing WeightedShifting.CohomologyBijectivityCriteria
variable {G : Type} [Group G]

def functionTranslation (X M : Type) [MulAction G X] [AddCommGroup M] (γ : G) : (X → M) →+ (X → M) where
  toFun F y := F (γ⁻¹ • y)
  map_zero' := rfl
  map_add' _ _ := rfl

def triv (M : Type) [AddCommGroup M] (_γ : G) : M →+ M := AddMonoidHom.id M

theorem ac_fun (X M : Type) [MulAction G X] [AddCommGroup M] :
    ac (ArithmeticGroupCohomology.funRep X (Rep.trivial ℤ G M)).ρ = functionTranslation X M := by
  funext γ
  ext F y
  rfl

theorem ac_triv (H : Type) [Group H] (f : H →* G) (M : Type) [AddCommGroup M] :
    ac (Rep.res f (Rep.trivial ℤ G M)).ρ = triv M := by
  funext γ
  ext v
  rfl

theorem shapiro_coboundary_of_eval (X : Type) [MulAction G X] (x : X) (P : Subgroup G) (hP : ∀ γ, γ ∈ P ↔ γ • x = x)
    (htr : ∀ y, ∃ γ : G, γ • x = y) (M : Type) [AddCommGroup M] (n : ℕ) (W : (Fin n → G) → (X → M))
    (hW : dA (functionTranslation X M) n W = 0)
    (hev : IsAdditiveCoboundary (triv M) n (fun ν : Fin n → P => W (fun i => (ν i : G)) x)) : IsAdditiveCoboundary (functionTranslation X M) n W := by
  cases n with
  | zero =>
    obtain ⟨w, rfl⟩ : ∃ w, W = fun _ => w := ⟨W Fin.elim0, funext fun f => congrArg W (Subsingleton.elim _ _)⟩
    have hx : w x = 0 := congrFun (show (fun _ : Fin 0 → P => w x) = 0 from hev) Fin.elim0
    have key : ∀ (g : G) y, w (g⁻¹ • y) = w y := by
      intro g y
      have := congrFun (congrFun hW (fun _ => g)) y
      simp [dA, functionTranslation] at this
      exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this)
    show (fun _ => w) = 0
    funext ν y
    obtain ⟨g, rfl⟩ := htr y
    have := key g (g • x)
    rw [inv_smul_smul] at this
    rw [← this, hx]
    rfl
  | succ n =>
    let Mr := Rep.trivial ℤ G M
    have hW' : dA (ac (ArithmeticGroupCohomology.funRep X Mr).ρ) (n + 1) W = 0 := by
      rw [ac_fun]
      exact hW
    let Wc := cocyclesMk (A := ArithmeticGroupCohomology.funRep X Mr) W (by exact (d_eq (ArithmeticGroupCohomology.funRep X Mr) (n + 1) W).trans hW')
    have hz : π _ (n + 1) (cocyclesMap P.subtype (ArithmeticGroupCohomology.ShapiroFreeRep.evHom X x P hP Mr) (n + 1) Wc) = 0 := by
      refine pi_zero _ n _ ?_
      have e : (iCocycles _ (n + 1) (cocyclesMap P.subtype (ArithmeticGroupCohomology.ShapiroFreeRep.evHom X x P hP Mr) (n + 1) Wc) :
          (Fin (n + 1) → P) → M) = fun ν => W (fun i => (ν i : G)) x := by
        funext ν
        rw [iCocycles_cocyclesMap_apply]
        show (iCocycles _ (n + 1) Wc : (Fin (n + 1) → G) → X → M) _ x = _
        rw [iCocycles_mk]
        rfl
      rw [e, ac_triv]
      exact hev
    have h0 : π _ (n + 1) Wc = 0 := by
      apply (ArithmeticGroupCohomology.ShapiroFreeRep.bij_all X x P hP htr (n + 1) Mr).1
      rw [map_zero, π_map_apply]
      exact hz
    have := cob_pi _ n Wc h0
    rw [iCocycles_mk, ac_fun] at this
    exact this

end WeightedShifting.CochainShapiro
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
noncomputable section
namespace WeightedShifting.FibreOrbitBijection
open WeightedShifting.CoboundaryGluing WeightedShifting.CochainShapiro
variable {G X Q M : Type} [Group G] [MulAction G X] [AddCommGroup M] (q : X → Q) (hq : ∀ (γ : G) x, q (γ • x) = q x)

abbrev Fib (c : Q) : Type := {x : X // q x = c}

def fibAct (c : Q) : MulAction G (Fib q c) where
  smul γ x := ⟨γ • x.1, (hq γ x.1).trans x.2⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul a b x := Subtype.ext (mul_smul a b x.1)

def restrictToFibre (c : Q) : (X → M) →+ (Fib q c → M) where
  toFun F y := F y.1
  map_zero' := rfl
  map_add' _ _ := rfl

def uQ : (Q → M) →+ (X → M) where
  toFun F x := F (q x)
  map_zero' := rfl
  map_add' _ _ := rfl

def evA {Y : Type} (y : Y) : (Y → M) →+ M where
  toFun F := F y
  map_zero' := rfl
  map_add' _ _ := rfl

theorem restrictToFibre_functionTranslation (c : Q) (γ : G) (F : X → M) :
    restrictToFibre q c (functionTranslation X M γ F) = @functionTranslation G _ (Fib q c) M (fibAct q hq c) _ γ (restrictToFibre q c F) := rfl

include hq in
theorem uQ_equivariant (γ : G) (F : Q → M) : uQ q (triv (Q → M) γ F) = functionTranslation X M γ (uQ q F) := by
  funext x
  show F (q x) = F (q (γ⁻¹ • x))
  rw [hq]

theorem ev_equiv (P : Subgroup G) (x : X) (hP : ∀ γ, γ ∈ P ↔ γ • x = x) (p : P) (F : X → M) :
    evA x (functionTranslation X M (P.subtype p) F) = triv M p (evA x F) := by
  show F ((p : G)⁻¹ • x) = F x
  rw [(hP _).1 (inv_mem p.2)]

section main
variable (s : Q → X) (hs : ∀ c, q (s c) = c) (htr : ∀ x x', q x = q x' → ∃ γ : G, γ • x = x')
  (P : Q → Subgroup G) (hP : ∀ c γ, γ ∈ P c ↔ γ • s c = s c)

include hs hP in
theorem orb_inj
    (hres : ∀ c (n : ℕ) (z : (Fin n → G) → M), dA (triv M) n z = 0 →
      IsAdditiveCoboundary (triv M) n (fun ν : Fin n → P c => z fun i => (ν i : G)) → IsAdditiveCoboundary (triv M) n z)
    (n : ℕ) (z : (Fin n → G) → (Q → M)) (hz : dA (triv (Q → M)) n z = 0)
    (hc : IsAdditiveCoboundary (functionTranslation X M) n (fun ν => uQ q (z ν))) : IsAdditiveCoboundary (triv (Q → M)) n z := by
  refine cob_glue (triv (Q → M)) (fun _ => triv M) (fun c => evA c) (fun _ _ _ => rfl)
    (fun F F' h => funext fun c => h c) (fun b => ⟨b, fun _ => rfl⟩) n z fun c => ?_
  refine hres c n _ (dA_comp_eq_zero (MonoidHom.id G) _ _ (evA c) (fun _ _ => rfl) n z hz) ?_
  have := cob_comp (P c).subtype (functionTranslation X M) (triv M) (evA (s c)) (ev_equiv (P c) (s c) (hP c)) n _ hc
  simp only [evA, uQ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hs] at this
  exact this

include hq hs hP htr in
theorem orb_surj
    (hres : ∀ c (n : ℕ) (Z : (Fin n → P c) → M), dA (triv M) n Z = 0 →
      ∃ z : (Fin n → G) → M, dA (triv M) n z = 0 ∧ IsAdditiveCoboundary (triv M) n (Z - fun ν => z fun i => (ν i : G)))
    (n : ℕ) (Z : (Fin n → G) → (X → M)) (hZ : dA (functionTranslation X M) n Z = 0) :
    ∃ z : (Fin n → G) → (Q → M), dA (triv (Q → M)) n z = 0 ∧ IsAdditiveCoboundary (functionTranslation X M) n (Z - fun ν => uQ q (z ν)) := by
  have hZc : ∀ c, dA (triv M) n (fun ν : Fin n → P c => evA (s c) (Z fun i => (P c).subtype (ν i))) = 0 :=
    fun c => dA_comp_eq_zero (P c).subtype (functionTranslation X M) (triv M) (evA (s c)) (ev_equiv (P c) (s c) (hP c)) n Z hZ
  choose zc hzc hcob using fun c => hres c n _ (hZc c)
  let z : (Fin n → G) → (Q → M) := fun γ c => zc c γ
  have hz : dA (triv (Q → M)) n z = 0 := by
    funext γ c
    have := dA_naturality (MonoidHom.id G) (triv (Q → M)) (triv M) (evA c) (fun _ _ => rfl) n z γ
    exact this.symm.trans (congrFun (hzc c) γ)
  refine ⟨z, hz, ?_⟩
  have hW : dA (functionTranslation X M) n (Z - fun ν => uQ q (z ν)) = 0 := by
    rw [dA_map_sub, hZ]
    funext γ
    have := dA_naturality (MonoidHom.id G) (triv (Q → M)) (functionTranslation X M) (uQ q) (uQ_equivariant q hq) n z γ
    simp only [MonoidHom.id_apply] at this
    rw [Pi.sub_apply, this, hz]
    simp
  let _ := fun c => fibAct q hq c
  refine cob_glue (functionTranslation X M) (fun c => functionTranslation (Fib q c) M) (fun c => restrictToFibre q c) (fun c => restrictToFibre_functionTranslation q hq c)
    (fun F F' h => funext fun x => congrFun (h (q x)) ⟨x, rfl⟩)
    (fun b => ⟨fun x => b (q x) ⟨x, rfl⟩, fun c => funext fun y => by obtain ⟨y, rfl⟩ := y; rfl⟩) n _ fun c => ?_
  refine shapiro_coboundary_of_eval (Fib q c) ⟨s c, hs c⟩ (P c) (fun γ => (hP c γ).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
    (fun y => ?_) M n _ (dA_comp_eq_zero (MonoidHom.id G) _ _ (restrictToFibre q c) (fun γ F => restrictToFibre_functionTranslation q hq c γ F) n _ hW) ?_
  · obtain ⟨γ, hγ⟩ := htr (s c) y.1 ((hs c).trans y.2.symm)
    exact ⟨γ, Subtype.ext hγ⟩
  · convert hcob c using 1
    funext ν
    simp [restrictToFibre, evA, uQ, z, hs]

end main

end WeightedShifting.FibreOrbitBijection
end
end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting.CoboundaryRestrictionBijection
open WeightedShifting.CoboundaryGluing WeightedShifting.CochainShapiro
variable {Γ Λ M : Type} [Group Γ] [CommRing Λ] [AddCommGroup M] [Module Λ M] {R b : ℕ}

theorem ac_trivial_eq_triv (H : Type) [Group H] : CohomologyBijectivityCriteria.ac (Rep.trivial Λ H M).ρ = triv M := by
  funext γ
  ext v
  rfl

theorem isCob_iff (H : Type) [Group H] (n : ℕ) (f : (Fin n → H) → M) :
    ArithmeticGroupCohomology.IsCob (Rep.trivial Λ H M) n f ↔ IsAdditiveCoboundary (triv M) n f := by
  cases n with
  | zero => exact Iff.rfl
  | succ n =>
    show (∃ g, _ = f) ↔ ∃ v, _ = f
    refine exists_congr fun g => ?_
    rw [CohomologyBijectivityCriteria.d_eq, ac_trivial_eq_triv]

theorem isCoc_iff (H : Type) [Group H] (n : ℕ) (f : (Fin n → H) → M) :
    ArithmeticGroupCohomology.IsCoc (Rep.trivial Λ H M) n f ↔ dA (triv M) n f = 0 := by
  show _ = 0 ↔ _
  rw [CohomologyBijectivityCriteria.d_eq, ac_trivial_eq_triv]

def cfc (H : Subgroup Γ) (y : Γ → Fin R → Λ) (f : (Fin b → Fin R) → M) (γ : Fin b → H) : M :=
  ∑ e ∈ Finset.univ.filter (fun e : Fin b → Fin R => StrictMono e), mono y e (fun i => (γ i).1) • f e

def muF (f : (Fin b → Fin R) → M) : MultilinearMap Λ (fun _ : Fin b => Fin R → Λ) M :=
  ∑ E ∈ Finset.univ.filter (fun e : Fin b → Fin R => StrictMono e),
    (LinearMap.toSpanSingleton Λ M (f E)).compMultilinearMap
      ((MultilinearMap.mkPiAlgebra Λ (Fin b) Λ).compLinearMap fun j => LinearMap.proj (E j))

theorem isCoc_cfc (H : Subgroup Γ) (y : Γ → Fin R → Λ) (hy : ∀ a ∈ H, ∀ c ∈ H, y (a * c) = y a + y c)
    (f : (Fin b → Fin R) → M) : ArithmeticGroupCohomology.IsCoc (Rep.trivial Λ H M) b (cfc H y f) := by
  have hx : ∀ g h : H, y (g * h).1 = y g.1 + Representation.trivial Λ H (Fin R → Λ) g (y h.1) := by
    intro g h
    rw [Subgroup.coe_mul, hy _ g.2 _ h.2]; rfl
  have := ArithmeticGroupCohomology.InitialProductCocycle.isCocycle_multilinear_translates (Rep.trivial Λ H M) (Representation.trivial Λ H (Fin R → Λ)) (fun g => y g.1) hx
    (muF f) (fun g v => by simp)
  convert this using 1
  funext γ
  simp [cfc, muF, mono]

section res
variable {N H : Subgroup Γ} (h : H ≤ N) (y : Γ → Fin R → Λ)

theorem symm_coe (μ : H) : (((Subgroup.subgroupOfEquivOfLe h).symm μ : H.subgroupOf N) : N) =
    Subgroup.inclusion h μ := Subtype.ext (by simp)

theorem cfc_zero (f : (Fin b → Fin R) → M) (h0 : ∀ e, StrictMono e → f e = 0) : cfc N y f = 0 := by
  funext γ
  exact Finset.sum_eq_zero fun e he => by rw [h0 e (Finset.mem_filter.1 he).2, smul_zero]

include h in
theorem res_inj (hN : HasMonomialCohomologyBasis Λ N y) (hH : HasMonomialCohomologyBasis Λ H y) (n : ℕ) (z : (Fin n → N) → M) (hz : dA (triv M) n z = 0)
    (hc : IsAdditiveCoboundary (triv M) n (fun ν : Fin n → H.subgroupOf N => z fun i => (ν i : N))) : IsAdditiveCoboundary (triv M) n z := by
  obtain ⟨f, hf⟩ := (hN M n).2 z ((isCoc_iff _ n z).2 hz)
  rw [isCob_iff] at hf
  have hc1 : IsAdditiveCoboundary (triv M) n (fun μ : Fin n → H => z fun i => Subgroup.inclusion h (μ i)) := by
    have := cob_comp (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom (triv M) (triv M) (AddMonoidHom.id M)
      (fun _ _ => rfl) n _ hc
    convert this using 3 with μ
    exact congrArg z (funext fun i => (symm_coe h (μ i)).symm)
  have hr := cob_comp (Subgroup.inclusion h) (triv M) (triv M) (AddMonoidHom.id M) (fun _ _ => rfl) n _ hf
  have hcf : IsAdditiveCoboundary (triv M) n (cfc H y f) := by
    have := cob_sub _ n _ _ hc1 hr
    convert this using 1
    funext μ
    simp only [Pi.sub_apply, AddMonoidHom.id_apply, sub_sub_cancel]
    rfl
  have hz0 := cfc_zero (N := N) y f ((hH M n).1 f ((isCob_iff _ n _).2 hcf))
  have e : (z - fun γ => ∑ e ∈ Finset.univ.filter (fun e : Fin n → Fin R => StrictMono e),
      mono y e (fun i => (γ i).1) • f e) = z := by
    have : (fun γ : Fin n → N => ∑ e ∈ Finset.univ.filter (fun e : Fin n → Fin R => StrictMono e),
      mono y e (fun i => (γ i).1) • f e) = cfc N y f := rfl
    rw [this, hz0, sub_zero]
  rw [e] at hf
  exact hf

include h in
theorem res_surj (hy : ∀ a ∈ N, ∀ c ∈ N, y (a * c) = y a + y c) (hH : HasMonomialCohomologyBasis Λ H y) (n : ℕ)
    (Z : (Fin n → H.subgroupOf N) → M) (hZ : dA (triv M) n Z = 0) :
    ∃ z : (Fin n → N) → M, dA (triv M) n z = 0 ∧ IsAdditiveCoboundary (triv M) n (Z - fun ν => z fun i => (ν i : N)) := by
  let E := Subgroup.subgroupOfEquivOfLe h
  have hZ' := dA_comp_eq_zero E.symm.toMonoidHom (triv M) (triv M) (AddMonoidHom.id M) (fun _ _ => rfl) n Z hZ
  obtain ⟨f, hf⟩ := (hH M n).2 _ ((isCoc_iff _ n _).2 hZ')
  rw [isCob_iff] at hf
  refine ⟨cfc N y f, (isCoc_iff _ n _).1 (isCoc_cfc N y hy f), ?_⟩
  have := cob_comp E.toMonoidHom (triv M) (triv M) (AddMonoidHom.id M) (fun _ _ => rfl) n _ hf
  convert this using 1
  funext ν
  simp [cfc, E]

end res

end WeightedShifting.CoboundaryRestrictionBijection
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
noncomputable section
namespace WeightedShifting.InvariantFunctionsOnCosets
open WeightedShifting.CoboundaryGluing WeightedShifting.CochainShapiro

section cos
variable {S T 𝒢 N : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [AddCommGroup N] [Module S N]
  (K : Subgroup 𝒢) (a : (ArithmeticGroupCohomology.Level.triv S K).Act T)

theorem inv_val (F : ArithmeticGroupCohomology.Fn a N) (g : 𝒢) (k : 𝒢) (hk : k ∈ K) : F.val (g * k) = F.val g := by
  have := F.2 ⟨k, hk⟩ g
  rw [show ((ArithmeticGroupCohomology.Level.triv S K).χ ⟨k, hk⟩ : Sˣ) = 1 from rfl, Units.val_one, one_smul] at this
  exact this

def toQ : ArithmeticGroupCohomology.Fn a N →+ (𝒢 ⧸ K → N) where
  toFun F x := Quotient.liftOn' x F.val fun g g' h => by
    have h' : g⁻¹ * g' ∈ K := QuotientGroup.leftRel_apply.1 h
    have := inv_val K a F g _ h'
    rw [mul_inv_cancel_left] at this
    exact this.symm
  map_zero' := by
    funext x
    induction x using QuotientGroup.induction_on
    rfl
  map_add' F F' := by
    funext x
    induction x using QuotientGroup.induction_on
    rfl

theorem toQ_mk (F : ArithmeticGroupCohomology.Fn a N) (g : 𝒢) : toQ K a F (g : 𝒢 ⧸ K) = F.val g := rfl

def ofQ : (𝒢 ⧸ K → N) →+ ArithmeticGroupCohomology.Fn a N where
  toFun h := ⟨fun g => h (g : 𝒢 ⧸ K), fun k g => by
    show h ((g * k : 𝒢) : 𝒢 ⧸ K) = _ • h (g : 𝒢 ⧸ K)
    rw [QuotientGroup.mk_mul_of_mem (s := K) g (show (k : 𝒢) ∈ K from k.2)]
    rw [show ((ArithmeticGroupCohomology.Level.triv S K).χ k : Sˣ) = 1 from rfl, Units.val_one, one_smul]⟩
  map_zero' := ArithmeticGroupCohomology.Fn.ext fun _ => rfl
  map_add' _ _ := ArithmeticGroupCohomology.Fn.ext fun _ => rfl

theorem toQ_ofQ (h : 𝒢 ⧸ K → N) : toQ K a (ofQ K a h) = h := by
  funext x
  induction x using QuotientGroup.induction_on
  rfl

theorem ofQ_toQ (F : ArithmeticGroupCohomology.Fn a N) : ofQ K a (toQ K a F) = F := ArithmeticGroupCohomology.Fn.ext fun g => rfl

end cos

def viaMod {S Λ N : Type} [CommRing S] [CommRing Λ] [AddCommGroup N] [Module S N] (φ : Λ → S) (hv : Via φ N) :
    Module Λ N where
  smul c x := φ c • x
  one_smul := hv.1
  mul_smul a b x := (hv.2 a b x).2
  smul_zero c := smul_zero _
  smul_add c x y := smul_add _ _ _
  add_smul a b x := (hv.2 a b x).1
  zero_smul x := by
    have h := (hv.2 0 0 x).1
    rw [add_zero] at h
    exact left_eq_add.1 h

end WeightedShifting.InvariantFunctionsOnCosets
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting.LocalComparisonProof
open WeightedShifting.CoboundaryGluing WeightedShifting.CohomologyBijectivityCriteria WeightedShifting.CochainShapiro WeightedShifting.FibreOrbitBijection WeightedShifting.InvariantFunctionsOnCosets

theorem loc_holds (hA : AltCoh) : LocalComparisonStatement.Loc := by
  intro S T Λ ΓP ΓM 𝔊 𝔐 N _ _ _ _ _ _ _ _ _ _ ιP ιM π pr K p k R y φ aP aM ρ hp hk hv hD hop b
  have hker : ∀ γ : π.ker, π γ = 1 := fun γ => γ.2
  letI : MulAction π.ker (𝔊 ⧸ K) := MulAction.compHom _ (ιP.comp π.ker.subtype)
  have hsmul : ∀ (γ : π.ker) (g : 𝔊), γ • (g : 𝔊 ⧸ K) = ((ιP γ * g : 𝔊) : 𝔊 ⧸ K) := fun _ _ => rfl
  let q : 𝔊 ⧸ K → 𝔐 ⧸ K.map pr := Quotient.map' pr fun a c h => by
    have h' : a⁻¹ * c ∈ K := QuotientGroup.leftRel_apply.1 h
    refine QuotientGroup.leftRel_apply.2 ?_
    rw [← map_inv, ← map_mul]
    exact Subgroup.mem_map_of_mem pr h'
  have hqmk : ∀ g : 𝔊, q (g : 𝔊 ⧸ K) = (pr g : 𝔐 ⧸ K.map pr) := fun _ => rfl
  have hq : ∀ (γ : π.ker) x, q (γ • x) = q x := by
    intro γ x
    induction x using QuotientGroup.induction_on with
    | H g => rw [hsmul, hqmk, hqmk, map_mul, hD.cmp, hker, map_one, one_mul]
  let gc : 𝔐 ⧸ K.map pr → 𝔊 := fun c => Function.surjInv hD.surj.2 (Quotient.out c)
  let s : 𝔐 ⧸ K.map pr → 𝔊 ⧸ K := fun c => (gc c : 𝔊 ⧸ K)
  have hs : ∀ c, q (s c) = c := fun c => by
    show ((pr (gc c) : 𝔐) : 𝔐 ⧸ K.map pr) = c
    rw [Function.surjInv_eq hD.surj.2]
    exact Quotient.out_eq c
  have htr : ∀ x x' : 𝔊 ⧸ K, q x = q x' → ∃ γ : π.ker, γ • x = x' := by
    intro x x'
    induction x using QuotientGroup.induction_on with
    | H g =>
      induction x' using QuotientGroup.induction_on with
      | H g' =>
        intro h
        rw [hqmk, hqmk, QuotientGroup.eq] at h
        obtain ⟨k0, hk0, hk0e⟩ := Subgroup.mem_map.1 h
        have hx0 : g' * k0⁻¹ * g⁻¹ ∈ pr.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_inv, hk0e]
          group
        obtain ⟨γ, hγ, hK⟩ := hD.dense g _ hx0
        refine ⟨⟨γ, hγ⟩, ?_⟩
        rw [hsmul, QuotientGroup.eq]
        have e : (ιP γ * g)⁻¹ * g' = g⁻¹ * ((ιP γ)⁻¹ * (g' * k0⁻¹ * g⁻¹)) * g * k0 := by group
        rw [e]
        exact K.mul_mem hK hk0
  let P : 𝔐 ⧸ K.map pr → Subgroup π.ker := fun c => (π.ker ⊓ ArithmeticGroupCohomology.stabAt ιP K (gc c)).subgroupOf π.ker
  have hP : ∀ c (γ : π.ker), γ ∈ P c ↔ γ • s c = s c := by
    intro c γ
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf, hsmul, QuotientGroup.eq]
    simp only [ArithmeticGroupCohomology.stabAt, Subgroup.mem_comap, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, inv_inv]
    constructor
    · rintro ⟨_, h⟩
      have := K.inv_mem h
      convert this using 1
      group
    · intro h
      refine ⟨γ.2, ?_⟩
      have := K.inv_mem h
      convert this using 1
      group
  letI : Module Λ N := viaMod φ hv
  have hNilpotentMonomialSpan : HasMonomialCohomologyBasis Λ π.ker y := hA ΓP Λ p k R π.ker y hp hk hD.hasLatticeOfIndexPrimeTo₂
  have hMonH : ∀ c, HasMonomialCohomologyBasis Λ (π.ker ⊓ ArithmeticGroupCohomology.stabAt ιP K (gc c)) y := fun c => hA ΓP Λ p k R _ y hp hk (hD.lat (gc c))
  have hy : ∀ a ∈ π.ker, ∀ c ∈ π.ker, y (a * c) = y a + y c := fun a ha c hc => (hD.hasLatticeOfIndexPrimeTo₂.1 a ha c hc).2
  let Ap := Rep.res π.ker.subtype (Rep.res π (AutomorphicCohomology.coefficientModule aM ρ ιM))
  let Bp := Rep.res π.ker.subtype (AutomorphicCohomology.coefficientModule aP (ρ.comp π) ιP)
  let α := toQ (N := N) (K.map pr) aM
  let αi := ofQ (N := N) (K.map pr) aM
  let β := toQ (N := N) K aP
  let βi := ofQ (N := N) K aP
  have hα : ∀ (γ : π.ker) f, α (ac Ap.ρ (MonoidHom.id _ γ) f) = triv _ γ (α f) := by
    intro γ f
    funext x
    induction x using QuotientGroup.induction_on with
    | H m =>
      show ρ (π γ) (ArithmeticGroupCohomology.Fn.val (a := aM) f ((ιM (π γ))⁻¹ * m)) = ArithmeticGroupCohomology.Fn.val (a := aM) f m
      simp [hker γ]
  have hαi : ∀ (γ : π.ker) h, αi (triv _ (MonoidHom.id _ γ) h) = ac Ap.ρ γ (αi h) := by
    intro γ h
    refine ArithmeticGroupCohomology.Fn.ext (a := aM) fun m => ?_
    show h (m : 𝔐 ⧸ K.map pr) = ρ (π γ) (h (((ιM (π γ))⁻¹ * m : 𝔐) : 𝔐 ⧸ K.map pr))
    simp [hker γ]
  have hβ : ∀ (γ : π.ker) F, β (ac Bp.ρ (MonoidHom.id _ γ) F) = functionTranslation _ N γ (β F) := by
    intro γ F
    funext x
    induction x using QuotientGroup.induction_on with
    | H g =>
      show ρ (π γ) (ArithmeticGroupCohomology.Fn.val (a := aP) F ((ιP γ)⁻¹ * g)) = ArithmeticGroupCohomology.Fn.val (a := aP) F (ιP ((γ⁻¹ : π.ker) : ΓP) * g)
      simp [hker γ]
  have hβi : ∀ (γ : π.ker) h, βi (functionTranslation _ N (MonoidHom.id _ γ) h) = ac Bp.ρ γ (βi h) := by
    intro γ h
    refine ArithmeticGroupCohomology.Fn.ext (a := aP) fun g => ?_
    show h ((ιP ((γ⁻¹ : π.ker) : ΓP) * g : 𝔊) : 𝔊 ⧸ K) = ρ (π γ) (h (((ιP γ)⁻¹ * g : 𝔊) : 𝔊 ⧸ K))
    simp [hker γ]
  have sq1 : ∀ f, β (CokernelPullbackInjective.functionPullbackLinear hop f) = uQ q (α f) := by
    intro f
    funext x
    induction x using QuotientGroup.induction_on with
    | H g => rfl
  have sq2 : ∀ h, CokernelPullbackInjective.functionPullbackLinear hop (αi h) = βi (uQ q h) := fun h => ArithmeticGroupCohomology.Fn.ext (a := aP) fun g => rfl
  have hresI : ∀ c (n : ℕ) (z : (Fin n → π.ker) → N), dA (triv N) n z = 0 →
      IsAdditiveCoboundary (triv N) n (fun ν : Fin n → P c => z fun i => (ν i : π.ker)) → IsAdditiveCoboundary (triv N) n z :=
    fun c n z hz hc => CoboundaryRestrictionBijection.res_inj inf_le_left y hNilpotentMonomialSpan (hMonH c) n z hz hc
  have hresS : ∀ c (n : ℕ) (Z : (Fin n → P c) → N), dA (triv N) n Z = 0 →
      ∃ z : (Fin n → π.ker) → N, dA (triv N) n z = 0 ∧ IsAdditiveCoboundary (triv N) n (Z - fun ν => z fun i => (ν i : π.ker)) :=
    fun c n Z hZ => CoboundaryRestrictionBijection.res_surj inf_le_left y hy (hMonH c) n Z hZ
  refine ⟨coh_injective _ (CokernelPullbackInjective.pull_inj hD.surj.2 hop) (fun n z hz hc => ?_) b,
    coh_surjective _ (fun n Z hZ => ?_) b⟩
  · have h1 := dA_comp_eq_zero (MonoidHom.id π.ker) (ac Ap.ρ) (triv _) α hα (n + 1) z hz
    have h2 := cob_comp (MonoidHom.id π.ker) (ac Bp.ρ) (functionTranslation _ N) β hβ (n + 1) _ hc
    have h2' : IsAdditiveCoboundary (functionTranslation (𝔊 ⧸ K) N) (n + 1) (fun ν => uQ q (α (z ν))) := by
      convert h2 using 2 with ν
      exact (sq1 _).symm
    have h3 := orb_inj q s hs P hP hresI (n + 1) (fun ν => α (z ν)) h1 h2'
    have h4 := cob_comp (MonoidHom.id π.ker) (triv _) (ac Ap.ρ) αi hαi (n + 1) _ h3
    convert h4 using 2 with ν
    exact (ofQ_toQ _ _ _).symm
  · have hZ' := dA_comp_eq_zero (MonoidHom.id π.ker) (ac Bp.ρ) (functionTranslation _ N) β hβ n Z hZ
    obtain ⟨z', hz', hcob⟩ := orb_surj q hq s hs htr P hP hresS n _ hZ'
    refine ⟨fun ν => αi (z' ν), dA_comp_eq_zero (MonoidHom.id π.ker) (triv _) (ac Ap.ρ) αi hαi n z' hz', ?_⟩
    have := cob_comp (MonoidHom.id π.ker) (functionTranslation _ N) (ac Bp.ρ) βi hβi n _ hcob
    convert this using 1
    funext ν
    show Z ν - CokernelPullbackInjective.functionPullbackLinear hop (αi (z' ν)) = βi (β (Z ν) - uQ q (z' ν))
    rw [map_sub, ofQ_toQ, sq2]

end WeightedShifting.LocalComparisonProof
end
end
section
open CategoryTheory
noncomputable section
namespace WeightedShifting
theorem ComparisonOfLocal.cmp_of_loc (hL : LocalComparisonStatement.Loc) : Cmp := by
  intro S T Λ ΓP ΓM 𝔊 𝔐 N _ _ _ _ _ _ _ _ _ _ ιP ιM π pr K p k R y φ aP aM ρ hp hk hv hD hop
  refine ⟨(CokernelPullbackInjective.pullR ρ hD.cmp hop).hom, fun f g => rfl, fun n => ?_⟩
  have hb := CokernelPullbackInjective.bij_of_N π.ker (CokernelPullbackInjective.functionPullbackIntertwining ρ hD.cmp hop) (CokernelPullbackInjective.pull_inj hD.surj.2 hop)
    (hL S T Λ ΓP ΓM 𝔊 𝔐 N ιP ιM π pr K p k R y φ aP aM ρ hp hk hv hD hop) n
  refine ⟨LinearEquiv.ofBijective _ hb, fun z => ?_⟩
  obtain ⟨z', h1, h2⟩ := CokernelPullbackInjective.induces (CokernelPullbackInjective.functionPullbackIntertwining ρ hD.cmp hop) n z
  exact ⟨z', h1, h2⟩
theorem cmp_holds (hA : AltCoh) : Cmp := ComparisonOfLocal.cmp_of_loc (LocalComparisonProof.loc_holds hA)
end WeightedShifting
end
end
