import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace CocycleClassesInCohomology
section gen
variable {T : Type} [CommRing T] (K : CochainComplex (ModuleCat.{0} T) ℕ)
theorem cyc_iff (n : ℕ) (f : K.X n) :
    (K.d n (n + 1)).hom f = 0 ↔ ∃ z : K.cycles n, (K.iCycles n).hom z = f := by
  constructor
  · intro h
    exact ⟨K.cyclesMk f (n + 1) (by simp) h, K.i_cyclesMk f (n + 1) (by simp) h⟩
  · rintro ⟨z, rfl⟩
    exact congr(($(K.iCycles_d n (n + 1))).hom z)
theorem pi_onto (n : ℕ) : Function.Surjective (K.homologyπ n).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance
theorem pi_zero_succ (n : ℕ) (z : K.cycles (n + 1)) :
    (K.homologyπ (n + 1)).hom z = 0 ↔ ∃ y : K.X n, (K.d n (n + 1)).hom y = (K.iCycles (n + 1)).hom z :=
  ArithmeticGroupCohomology.CupProductInjectivity₂.complex_pi_zero K n (n + 1) (CochainComplex.prev_nat_succ n) z
theorem pi_zero_zero (z : K.cycles 0) : (K.homologyπ 0).hom z = 0 ↔ (K.iCycles 0).hom z = 0 := by
  refine (ArithmeticGroupCohomology.CupProductInjectivity₂.complex_pi_zero K 0 0 CochainComplex.prev_nat_zero z).trans ?_
  have e : K.d 0 0 = 0 := K.shape _ _ (by simp)
  rw [e]
  constructor
  · rintro ⟨y, hy⟩; exact hy.symm
  · intro h; exact ⟨0, h.symm⟩
theorem map_cls {L : CochainComplex (ModuleCat.{0} T) ℕ} (φ : K ⟶ L) (n : ℕ) (z : K.cycles n) :
    (L.iCycles n).hom ((HomologicalComplex.cyclesMap φ n).hom z) = (φ.f n).hom ((K.iCycles n).hom z) ∧
    (L.homologyπ n).hom ((HomologicalComplex.cyclesMap φ n).hom z) =
      (HomologicalComplex.homologyMap φ n).hom ((K.homologyπ n).hom z) :=
  ⟨congr(($(HomologicalComplex.cyclesMap_i φ n)).hom z), congr(($(HomologicalComplex.homologyπ_naturality φ n)).hom z).symm⟩
end gen
section cy
variable {Γ Γ' Y Y' T : Type} [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [CommRing T]
  {𝒜 ℬ : InvariantDownwardFamily Γ Y} {M : Rep.{0} T Γ} {n : ℕ}
theorem equivariantCochainComplex_d_apply (n : ℕ) (f : coch 𝒜 ℬ M n) : ((EquivariantCochainComplex 𝒜 ℬ M).d n (n + 1)).hom f = dCo 𝒜 ℬ M n f := by
  simp only [EquivariantCochainComplex, CochainComplex.of_d]; rfl
theorem cyc_cls (f : coch 𝒜 ℬ M n) : dCo 𝒜 ℬ M n f = 0 ↔ ∃ x, IsCls f x := by
  have e := cyc_iff (EquivariantCochainComplex 𝒜 ℬ M) n f
  rw [equivariantCochainComplex_d_apply] at e
  refine Iff.trans e ?_
  constructor
  · rintro ⟨z, hz⟩; exact ⟨_, z, hz, rfl⟩
  · rintro ⟨x, z, hz, -⟩; exact ⟨z, hz⟩
theorem exists_cls (x : Hy 𝒜 ℬ M n) : ∃ f, IsCls f x := by
  obtain ⟨z, rfl⟩ := pi_onto _ n x
  exact ⟨_, z, rfl, rfl⟩
theorem cls_add {f f' : coch 𝒜 ℬ M n} {x x'} (h : IsCls f x) (h' : IsCls f' x') : IsCls (f + f') (x + x') := by
  obtain ⟨z, rfl, rfl⟩ := h; obtain ⟨z', rfl, rfl⟩ := h'
  exact ⟨z + z', map_add _ _ _, map_add _ _ _⟩
theorem cls_sub {f f' : coch 𝒜 ℬ M n} {x x'} (h : IsCls f x) (h' : IsCls f' x') : IsCls (f - f') (x - x') := by
  obtain ⟨z, rfl, rfl⟩ := h; obtain ⟨z', rfl, rfl⟩ := h'
  exact ⟨z - z', map_sub _ _ _, map_sub _ _ _⟩
theorem cls_smul (t : T) {f : coch 𝒜 ℬ M n} {x} (h : IsCls f x) : IsCls (t • f) (t • x) := by
  obtain ⟨z, rfl, rfl⟩ := h
  exact ⟨t • z, map_smul _ _ _, map_smul _ _ _⟩
theorem cls_zero : IsCls (0 : coch 𝒜 ℬ M n) 0 := ⟨0, map_zero _, map_zero _⟩
theorem pi_zero_iff (z : (EquivariantCochainComplex 𝒜 ℬ M).cycles n) :
    ((EquivariantCochainComplex 𝒜 ℬ M).homologyπ n).hom z = 0 ↔ ((EquivariantCochainComplex 𝒜 ℬ M).iCycles n).hom z ∈ boundary₂ 𝒜 ℬ M n := by
  cases n with
  | zero =>
    rw [pi_zero_zero]
    exact (Submodule.mem_bot T).symm
  | succ n =>
    rw [pi_zero_succ]
    show _ ↔ _ ∈ LinearMap.range (dCo 𝒜 ℬ M n)
    exact ⟨fun ⟨y, hy⟩ => ⟨y, (equivariantCochainComplex_d_apply n y).symm.trans hy⟩, fun ⟨y, hy⟩ => ⟨y, (equivariantCochainComplex_d_apply n y).trans hy⟩⟩
theorem cls_eq_iff {f f' : coch 𝒜 ℬ M n} {x x'} (h : IsCls f x) (h' : IsCls f' x') :
    x = x' ↔ f - f' ∈ boundary₂ 𝒜 ℬ M n := by
  obtain ⟨z, rfl, rfl⟩ := h; obtain ⟨z', rfl, rfl⟩ := h'
  rw [← sub_eq_zero, ← map_sub, pi_zero_iff, map_sub]
  exact Iff.rfl
theorem cls_unique {f : coch 𝒜 ℬ M n} {x x'} (h : IsCls f x) (h' : IsCls f x') : x = x' :=
  (cls_eq_iff h h').2 (by rw [sub_self]; exact zero_mem _)
theorem cls_congr {f f' : coch 𝒜 ℬ M n} {x} (h : IsCls f x) (e : f = f') : IsCls f' x := e ▸ h
theorem pull_cls {𝒜' ℬ' : InvariantDownwardFamily Γ' Y'} {M' : Rep.{0} T Γ'} (m : Mor 𝒜' ℬ' 𝒜 ℬ) (u : Rep.res m.φ M ⟶ M')
    {f : coch 𝒜 ℬ M n} {x} (h : IsCls f x) : IsCls (m.pull u n f) (m.map u n x) := by
  obtain ⟨z, rfl, rfl⟩ := h
  obtain ⟨h1, h2⟩ := map_cls _ (m.cx u) n z
  exact ⟨_, h1, h2⟩
theorem toBd_cls (𝒜 : InvariantDownwardFamily Γ Y) (M : Rep.{0} T Γ) (n : ℕ) (z : groupCohomology.cocycles M n) :
    IsCls (homog 𝒜 M n (groupCohomology.iCocycles M n z)) (toBd 𝒜 M n (groupCohomology.π M n z)) := by
  obtain ⟨h1, h2⟩ := map_cls _ (groupCochainsToComplex 𝒜 M) n z
  exact ⟨_, h1, h2⟩
end cy
end CocycleClassesInCohomology
theorem elem : Elem :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ => ⟨fun f => CocycleClassesInCohomology.cyc_cls f, CocycleClassesInCohomology.exists_cls,
    fun _ _ _ _ h h' => ⟨CocycleClassesInCohomology.cls_eq_iff h h', CocycleClassesInCohomology.cls_add h h', fun t => CocycleClassesInCohomology.cls_smul t h⟩,
    fun z => CocycleClassesInCohomology.toBd_cls _ _ _ z⟩,
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m u _ _ _ h => CocycleClassesInCohomology.pull_cls m u h⟩
end IntegralDuality
end
end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace CochainPullbackInverse
open CocycleClassesInCohomology
section pull
variable {Γ Γ' Y Y' T T' : Type} [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [CommRing T] [CommRing T']
  {𝒜 ℬ : InvariantDownwardFamily Γ Y} {𝒜' ℬ' : InvariantDownwardFamily Γ' Y'} {M : Rep.{0} T Γ} {M' : Rep.{0} T' Γ'}
  (m : Mor 𝒜' ℬ' 𝒜 ℬ) (b : M.V →+ M'.V) (hb : ∀ γ v, b (M.ρ (m.φ γ) v) = M'.ρ γ (b v))
def cochainPullbackWithValues (n : ℕ) : coch 𝒜 ℬ M n →+ coch 𝒜' ℬ' M' n where
  toFun f := ⟨fun y => if 𝒜'.mem (Set.range y) then b (f.1 fun i => m.ψ (y i)) else 0, fun γ y => by
      simp only [𝒜'.smul_iff]
      split_ifs
      · have : (fun i => m.ψ ((γ • y) i)) = m.φ γ • fun i => m.ψ (y i) := funext fun i => m.eqv γ (y i)
        rw [this, f.2.1]
        exact hb γ _
      · simp,
    fun y h => by
      by_cases hy : 𝒜'.mem (Set.range y)
      · have := m.hB _ hy (h.resolve_left (not_not.2 hy))
        rw [← Set.range_comp] at this
        refine (if_pos hy).trans ?_
        rw [f.2.2 (fun i => m.ψ (y i)) (Or.inr this), map_zero]
      · exact if_neg hy⟩
  map_zero' := Subtype.ext (funext fun y => by by_cases hy : 𝒜'.mem (Set.range y) <;> simp [hy])
  map_add' f g := Subtype.ext (funext fun y => by by_cases hy : 𝒜'.mem (Set.range y) <;> simp [hy])
theorem cochainPullbackWithValues_val (n : ℕ) (f : coch 𝒜 ℬ M n) (y) :
    (cochainPullbackWithValues m b hb n f).1 y = if 𝒜'.mem (Set.range y) then b (f.1 fun i => m.ψ (y i)) else 0 := rfl
theorem dCo_cochainPullbackWithValues (n : ℕ) (f : coch 𝒜 ℬ M n) :
    dCo 𝒜' ℬ' M' n (cochainPullbackWithValues m b hb n f) = cochainPullbackWithValues m b hb (n + 1) (dCo 𝒜 ℬ M n f) := Subtype.ext (funext fun y => by
  rw [dCo_val, cochainPullbackWithValues_val]
  split_ifs with hy
  · have := m.hA _ hy
    rw [← Set.range_comp] at this
    rw [dCo_val, if_pos (show 𝒜.mem (Set.range fun i => m.ψ (y i)) from this)]
    simp only [alternatingFaceSum, map_sum, map_zsmul]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (if_pos (𝒜'.face y _ hy))
  · rfl)
theorem pullB_mem_bdy {n : ℕ} {g : coch 𝒜 ℬ M n} (h : g ∈ boundary₂ 𝒜 ℬ M n) : cochainPullbackWithValues m b hb n g ∈ boundary₂ 𝒜' ℬ' M' n := by
  cases n with
  | zero =>
    have e : g = 0 := (Submodule.mem_bot T).1 h
    rw [e, map_zero]
    exact zero_mem _
  | succ n =>
    obtain ⟨k, rfl⟩ := h
    exact ⟨cochainPullbackWithValues m b hb n k, dCo_cochainPullbackWithValues m b hb n k⟩
theorem pull_cyc {n : ℕ} {f : coch 𝒜 ℬ M n} {x} (h : IsCls f x) : ∃ x', IsCls (cochainPullbackWithValues m b hb n f) x' :=
  (cyc_cls _).1 (by rw [dCo_cochainPullbackWithValues, (cyc_cls f).2 ⟨x, h⟩, map_zero])
def cohomologyClassPullback (n : ℕ) (x : Hy 𝒜 ℬ M n) : Hy 𝒜' ℬ' M' n := (pull_cyc m b hb (exists_cls x).choose_spec).choose
theorem beta_key {n : ℕ} {f : coch 𝒜 ℬ M n} {x} (h : IsCls f x) : IsCls (cochainPullbackWithValues m b hb n f) (cohomologyClassPullback m b hb n x) := by
  have h0 := (exists_cls x).choose_spec
  have h1 := (pull_cyc m b hb h0).choose_spec
  have d := pullB_mem_bdy m b hb ((cls_eq_iff h0 h).1 rfl)
  rw [map_sub] at d
  obtain ⟨x', hx'⟩ := pull_cyc m b hb h
  have e := (cls_eq_iff h1 hx').2 d
  exact (congrArg (IsCls _) e).mpr hx'
def beta (n : ℕ) : Hy 𝒜 ℬ M n →+ Hy 𝒜' ℬ' M' n where
  toFun := cohomologyClassPullback m b hb n
  map_zero' := cls_unique (beta_key m b hb cls_zero) (cls_congr cls_zero (map_zero _).symm)
  map_add' x x' := by
    obtain ⟨f, hf⟩ := exists_cls x
    obtain ⟨f', hf'⟩ := exists_cls x'
    exact cls_unique (beta_key m b hb (cls_add hf hf'))
      (cls_congr (cls_add (beta_key m b hb hf) (beta_key m b hb hf')) (map_add _ _ _).symm)
theorem beta_cls {n : ℕ} (f : coch 𝒜 ℬ M n) (x) (f' : coch 𝒜' ℬ' M' n) (h : IsCls f x)
    (hf : ∀ y, 𝒜'.mem (Set.range y) → f'.1 y = b (f.1 fun i => m.ψ (y i))) : IsCls f' (beta m b hb n x) := by
  refine cls_congr (beta_key m b hb h) (Subtype.ext (funext fun y => ?_))
  rw [cochainPullbackWithValues_val]
  by_cases hy : 𝒜'.mem (Set.range y)
  · rw [if_pos hy, hf y hy]
  · rw [if_neg hy, f'.2.2 y (Or.inl hy)]
theorem beta_smul {n : ℕ} (t : T) (t' : T') (ht : ∀ v, b (t • v) = t' • b v) (x : Hy 𝒜 ℬ M n) :
    beta m b hb n (t • x) = t' • beta m b hb n x := by
  obtain ⟨f, hf⟩ := exists_cls x
  refine cls_unique (beta_key m b hb (cls_smul t hf)) (cls_congr (cls_smul t' (beta_key m b hb hf)) ?_)
  refine Subtype.ext (funext fun y => ?_)
  show t' • (cochainPullbackWithValues m b hb n f).1 y = (cochainPullbackWithValues m b hb n (t • f)).1 y
  rw [cochainPullbackWithValues_val, cochainPullbackWithValues_val]
  by_cases hy : 𝒜'.mem (Set.range y)
  · rw [if_pos hy, if_pos hy]
    exact (ht _).symm
  · rw [if_neg hy, if_neg hy, smul_zero]
end pull
section inv
variable {Γ Γ' Y Y' T T' : Type} [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [CommRing T] [CommRing T']
  {𝒜 ℬ : InvariantDownwardFamily Γ Y} {𝒜' ℬ' : InvariantDownwardFamily Γ' Y'} {M : Rep.{0} T Γ} {M' : Rep.{0} T' Γ'}
theorem pullback_pullback_eq_self_of_inverse (m : Mor 𝒜' ℬ' 𝒜 ℬ) (b : M.V →+ M'.V) (hb : ∀ γ v, b (M.ρ (m.φ γ) v) = M'.ρ γ (b v))
    (m' : Mor 𝒜 ℬ 𝒜' ℬ') (b' : M'.V →+ M.V) (hb' : ∀ γ v, b' (M'.ρ (m'.φ γ) v) = M.ρ γ (b' v))
    (hψ : ∀ y, m.ψ (m'.ψ y) = y) (hv : ∀ v, b' (b v) = v) {n : ℕ} (f : coch 𝒜 ℬ M n) :
    cochainPullbackWithValues m' b' hb' n (cochainPullbackWithValues m b hb n f) = f := Subtype.ext (funext fun y => by
  rw [cochainPullbackWithValues_val]
  by_cases hy : 𝒜.mem (Set.range y)
  · have h' := m'.hA _ hy
    rw [← Set.range_comp] at h'
    rw [if_pos hy, cochainPullbackWithValues_val, if_pos (show 𝒜'.mem (Set.range fun i => m'.ψ (y i)) from h')]
    simp [hψ, hv]
  · rw [if_neg hy, f.2.2 y (Or.inl hy)])
theorem beta_beta (m : Mor 𝒜' ℬ' 𝒜 ℬ) (b : M.V →+ M'.V) (hb : ∀ γ v, b (M.ρ (m.φ γ) v) = M'.ρ γ (b v))
    (m' : Mor 𝒜 ℬ 𝒜' ℬ') (b' : M'.V →+ M.V) (hb' : ∀ γ v, b' (M'.ρ (m'.φ γ) v) = M.ρ γ (b' v))
    (hψ : ∀ y, m.ψ (m'.ψ y) = y) (hv : ∀ v, b' (b v) = v) (n : ℕ) (x : Hy 𝒜 ℬ M n) :
    beta m' b' hb' n (beta m b hb n x) = x := by
  obtain ⟨f, hf⟩ := exists_cls x
  have h2 := beta_key m' b' hb' (beta_key m b hb hf)
  rw [pullback_pullback_eq_self_of_inverse m b hb m' b' hb' hψ hv] at h2
  exact cls_unique h2 hf
end inv
end CochainPullbackInverse
end IntegralDuality
end
end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace CohomologyFunctorialityLaws
open CocycleClassesInCohomology
variable {Γ Γ' Γ'' Y Y' Y'' T : Type} [Group Γ] [Group Γ'] [Group Γ''] [MulAction Γ Y] [MulAction Γ' Y']
  [MulAction Γ'' Y''] [CommRing T]
theorem map_id_law {𝒜 ℬ : InvariantDownwardFamily Γ Y} {M : Rep.{0} T Γ} (m : Mor 𝒜 ℬ 𝒜 ℬ) (u : Rep.res m.φ M ⟶ M) (n : ℕ)
    (x : Hy 𝒜 ℬ M n) (hψ : ∀ y, m.ψ y = y) (hu : ∀ v : M.V, u.hom v = v) : m.map u n x = x := by
  obtain ⟨f, hf⟩ := exists_cls x
  have e : m.pull u n f = f := Subtype.ext (funext fun y => by
    rw [Mor.pull_val]
    split_ifs with hy
    · simp [hψ, hu]
    · exact (f.2.2 y (Or.inl hy)).symm)
  exact cls_unique (cls_congr (pull_cls m u hf) e) hf
theorem map_comp_law {𝒜 ℬ : InvariantDownwardFamily Γ Y} {𝒜' ℬ' : InvariantDownwardFamily Γ' Y'} {𝒜'' ℬ'' : InvariantDownwardFamily Γ'' Y''} {M : Rep.{0} T Γ}
    {M' : Rep.{0} T Γ'} {M'' : Rep.{0} T Γ''} (m : Mor 𝒜' ℬ' 𝒜 ℬ) (u : Rep.res m.φ M ⟶ M')
    (m' : Mor 𝒜'' ℬ'' 𝒜' ℬ') (u' : Rep.res m'.φ M' ⟶ M'') (m'' : Mor 𝒜'' ℬ'' 𝒜 ℬ) (u'' : Rep.res m''.φ M ⟶ M'')
    (hψ : ∀ y, m''.ψ y = m.ψ (m'.ψ y)) (hu : ∀ v : M.V, u''.hom v = u'.hom (u.hom v)) (n : ℕ) (x : Hy 𝒜 ℬ M n) :
    m''.map u'' n x = m'.map u' n (m.map u n x) := by
  obtain ⟨f, hf⟩ := exists_cls x
  have e : m''.pull u'' n f = m'.pull u' n (m.pull u n f) := Subtype.ext (funext fun y => by
    rw [Mor.pull_val, Mor.pull_val]
    by_cases hy : 𝒜''.mem (Set.range y)
    · have h' := m'.hA _ hy
      rw [← Set.range_comp] at h'
      rw [if_pos hy, if_pos hy, Mor.pull_val, if_pos (show 𝒜'.mem (Set.range fun i => m'.ψ (y i)) from h')]
      simp [hψ, hu]
    · rw [if_neg hy, if_neg hy])
  exact cls_unique (pull_cls m'' u'' hf) (cls_congr (pull_cls m' u' (pull_cls m u hf)) e.symm)
theorem quot_map {n : ℕ} (φ : Γ' →* Γ) (w : Fin (n + 1) → Γ') : (fun i => φ (quot w i)) = quot fun i => φ (w i) :=
  funext fun i => by simp [quot]
theorem pull_homog {𝒜 : InvariantDownwardFamily Γ Y} {𝒜' : InvariantDownwardFamily Γ' Y'} {M : Rep.{0} T Γ} {M' : Rep.{0} T Γ'}
    (m : Mor 𝒜' InvariantDownwardFamily.emp 𝒜 InvariantDownwardFamily.emp) (u : Rep.res m.φ M ⟶ M') (n : ℕ) (g : (Fin n → Γ) → M.V) :
    m.fr.pull u n (homog 𝒜 M n g) = homog 𝒜' M' n (((groupCohomology.cochainsMap m.φ u).f n).hom g) :=
  Subtype.ext (funext fun y => by
    show (if 𝒜'.fr.mem (Set.range y) then u.hom (if 𝒜.fr.mem (Set.range fun i => m.fr.ψ (y i)) then
      M.ρ (m.fr.ψ (y 0)).1 (g (quot fun i => (m.fr.ψ (y i)).1)) else 0) else 0) =
      (if 𝒜'.fr.mem (Set.range y) then M'.ρ (y 0).1 (u.hom (g fun i => m.φ (quot (fun i => (y i).1) i))) else 0)
    by_cases hy : 𝒜'.fr.mem (Set.range y)
    · have h' := m.fr.hA _ hy
      rw [← Set.range_comp] at h'
      rw [if_pos hy, if_pos hy, if_pos (show 𝒜.fr.mem (Set.range fun i => m.fr.ψ (y i)) from h'), quot_map]
      exact Rep.hom_comm_apply u (y 0).1 _
    · rw [if_neg hy, if_neg hy])
theorem toBd_law {𝒜 : InvariantDownwardFamily Γ Y} {𝒜' : InvariantDownwardFamily Γ' Y'} {M : Rep.{0} T Γ} {M' : Rep.{0} T Γ'}
    (m : Mor 𝒜' InvariantDownwardFamily.emp 𝒜 InvariantDownwardFamily.emp) (u : Rep.res m.φ M ⟶ M') (n : ℕ) (x : groupCohomology M n) :
    m.fr.map u n (toBd 𝒜 M n x) = toBd 𝒜' M' n (groupCohomology.map m.φ u n x) := by
  obtain ⟨z, rfl⟩ := pi_onto _ n x
  obtain ⟨h1, h2⟩ := map_cls _ (groupCohomology.cochainsMap m.φ u) n z
  have a := pull_cls m.fr u (toBd_cls 𝒜 M n z)
  have b := toBd_cls 𝒜' M' n ((HomologicalComplex.cyclesMap (groupCohomology.cochainsMap m.φ u) n).hom z)
  refine (cls_unique a (cls_congr b ?_)).trans (congrArg (toBd 𝒜' M' n) h2)
  rw [pull_homog]
  exact congrArg _ h1
end CohomologyFunctorialityLaws
namespace InverseMorphismSemilinear
open CocycleClassesInCohomology CochainPullbackInverse
variable {Γ Γ' Y Y' T T' : Type} [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [CommRing T] [CommRing T']
  {𝒜 ℬ : InvariantDownwardFamily Γ Y} {𝒜' ℬ' : InvariantDownwardFamily Γ' Y'} {M : Rep.{0} T Γ} {M' : Rep.{0} T' Γ'}
def invMor (m : Mor 𝒜' ℬ' 𝒜 ℬ) (hφ : Function.Bijective m.φ) (hψ : Function.Bijective m.ψ)
    (hA : ∀ A, 𝒜.mem (m.ψ '' A) → 𝒜'.mem A) (hB : ∀ A, ℬ.mem (m.ψ '' A) → ℬ'.mem A) : Mor 𝒜 ℬ 𝒜' ℬ' where
  φ := (MulEquiv.ofBijective m.φ hφ).symm.toMonoidHom
  ψ := (Equiv.ofBijective m.ψ hψ).symm
  eqv γ y := hψ.1 (by
    rw [m.eqv]
    have e1 := (Equiv.ofBijective m.ψ hψ).apply_symm_apply
    have e2 := (MulEquiv.ofBijective m.φ hφ).apply_symm_apply
    simp only [Equiv.ofBijective_apply, MulEquiv.ofBijective_apply] at e1 e2
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, e1, e2])
  hA A h := hA _ (by
    have e1 := (Equiv.ofBijective m.ψ hψ).apply_symm_apply
    simp only [Equiv.ofBijective_apply] at e1
    rwa [Set.image_image, funext e1, Set.image_id'])
  hB A _ h := hB _ (by
    have e1 := (Equiv.ofBijective m.ψ hψ).apply_symm_apply
    simp only [Equiv.ofBijective_apply] at e1
    rwa [Set.image_image, funext e1, Set.image_id'])
theorem semi_core (m : Mor 𝒜' ℬ' 𝒜 ℬ) (b : M.V →+ M'.V) (n : ℕ) (hb : ∀ γ v, b (M.ρ (m.φ γ) v) = M'.ρ γ (b v)) :
    ∃ β : Hy 𝒜 ℬ M n →+ Hy 𝒜' ℬ' M' n,
    (∀ f x (f' : coch 𝒜' ℬ' M' n), IsCls f x → (∀ y, 𝒜'.mem (Set.range y) → f'.1 y = b (f.1 fun i => m.ψ (y i))) →
      IsCls f' (β x)) ∧
    (∀ (t : T) (t' : T'), (∀ v, b (t • v) = t' • b v) → ∀ x, β (t • x) = t' • β x) ∧
    (Function.Bijective b → Function.Bijective m.φ → Function.Bijective m.ψ → (∀ A, 𝒜.mem (m.ψ '' A) → 𝒜'.mem A) →
      (∀ A, ℬ.mem (m.ψ '' A) → ℬ'.mem A) → Function.Bijective β) := by
  refine ⟨beta m b hb n, fun f x f' h hf => beta_cls m b hb f x f' h hf,
    fun t t' ht x => beta_smul m b hb t t' ht x, fun hbb hφ hψ hA hB => ?_⟩
  let m' := invMor m hφ hψ hA hB
  let e := AddEquiv.ofBijective b hbb
  have e3 : ∀ v, b (e.symm v) = v := e.apply_symm_apply
  have e4 : ∀ v, e.symm (b v) = v := e.symm_apply_apply
  have e1 : ∀ y, m.ψ (m'.ψ y) = y := (Equiv.ofBijective m.ψ hψ).apply_symm_apply
  have e5 : ∀ y, m'.ψ (m.ψ y) = y := (Equiv.ofBijective m.ψ hψ).symm_apply_apply
  have e2 : ∀ γ, m.φ (m'.φ γ) = γ := (MulEquiv.ofBijective m.φ hφ).apply_symm_apply
  have hb' : ∀ γ v, e.symm.toAddMonoidHom (M'.ρ (m'.φ γ) v) = M.ρ γ (e.symm.toAddMonoidHom v) := fun γ v => by
    apply hbb.1
    have h1 := hb (m'.φ γ) (e.symm v)
    rw [e2] at h1
    show b (e.symm _) = b (M.ρ γ (e.symm v))
    rw [h1, e3, e3]
  exact Function.bijective_iff_has_inverse.2 ⟨beta m' e.symm.toAddMonoidHom hb' n,
    fun x => beta_beta m b hb m' _ hb' e1 e4 n x, fun x => beta_beta m' _ hb' m b hb e5 e3 n x⟩
end InverseMorphismSemilinear
end IntegralDuality
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
theorem mapLaw : MapLaw :=
  ⟨fun _ _ _ _ _ _ _ _ _ m u n x hψ hu => CohomologyFunctorialityLaws.map_id_law m u n x hψ hu,
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m u _ _ _ _ _ _ _ m' u' m'' u'' hψ hu n x => CohomologyFunctorialityLaws.map_comp_law m u m' u' m'' u'' hψ hu n x,
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ m u n x => CohomologyFunctorialityLaws.toBd_law m u n x⟩
theorem semi : Semi := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m b n hb
  exact InverseMorphismSemilinear.semi_core m b n hb
end IntegralDuality
end
end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.ConnectingMapExactness
section gen
variable {Γ Γ' Y Y' T : Type} [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [CommRing T]
  {𝒜 ℬ : InvariantDownwardFamily Γ Y} {M : Rep.{0} T Γ} {𝒜' ℬ' : InvariantDownwardFamily Γ' Y'} {M' : Rep.{0} T Γ'}
theorem cls_cyc (hE : Elem) {n : ℕ} {f : coch 𝒜 ℬ M n} {x} (h : IsCls f x) : dCo 𝒜 ℬ M n f = 0 :=
  ((hE.1 Γ Y T 𝒜 ℬ M n).1 f).2 ⟨x, h⟩
theorem cyc_cls (hE : Elem) {n : ℕ} {f : coch 𝒜 ℬ M n} (h : dCo 𝒜 ℬ M n f = 0) : ∃ x, IsCls f x :=
  ((hE.1 Γ Y T 𝒜 ℬ M n).1 f).1 h
theorem cls_rep (hE : Elem) {n : ℕ} (x : Hy 𝒜 ℬ M n) : ∃ f, IsCls f x := (hE.1 Γ Y T 𝒜 ℬ M n).2.1 x
theorem cls_eq (hE : Elem) {n : ℕ} {f f' : coch 𝒜 ℬ M n} {x x'} (h : IsCls f x) (h' : IsCls f' x') :
    x = x' ↔ f - f' ∈ boundary₂ 𝒜 ℬ M n := ((hE.1 Γ Y T 𝒜 ℬ M n).2.2.1 f f' x x' h h').1
theorem cls_add (hE : Elem) {n : ℕ} {f f' : coch 𝒜 ℬ M n} {x x'} (h : IsCls f x) (h' : IsCls f' x') :
    IsCls (f + f') (x + x') := ((hE.1 Γ Y T 𝒜 ℬ M n).2.2.1 f f' x x' h h').2.1
theorem cls_smul (hE : Elem) {n : ℕ} {f : coch 𝒜 ℬ M n} {x} (h : IsCls f x) (t : T) : IsCls (t • f) (t • x) :=
  ((hE.1 Γ Y T 𝒜 ℬ M n).2.2.1 f f x x h h).2.2 t
theorem cls_zero (hE : Elem) (n : ℕ) : IsCls (0 : coch 𝒜 ℬ M n) 0 := by
  obtain ⟨f, hf⟩ := cls_rep hE (0 : Hy 𝒜 ℬ M n)
  simpa using cls_smul hE hf 0
theorem cls_uniq (hE : Elem) {n : ℕ} {f : coch 𝒜 ℬ M n} {x x'} (h : IsCls f x) (h' : IsCls f x') : x = x' :=
  (cls_eq hE h h').2 (by rw [sub_self]; exact Submodule.zero_mem _)
theorem cls_zero_iff (hE : Elem) {n : ℕ} {f : coch 𝒜 ℬ M n} {x} (h : IsCls f x) : x = 0 ↔ f ∈ boundary₂ 𝒜 ℬ M n := by
  simpa using cls_eq hE h (cls_zero hE n)
theorem mem_bdy_succ_iff {n : ℕ} (f : coch 𝒜 ℬ M (n + 1)) : f ∈ boundary₂ 𝒜 ℬ M (n + 1) ↔ ∃ e, dCo 𝒜 ℬ M n e = f := Iff.rfl
theorem mem_coboundaries_zero_iff (f : coch 𝒜 ℬ M 0) : f ∈ boundary₂ 𝒜 ℬ M 0 ↔ f = 0 := Submodule.mem_bot T
theorem dCo_eq_zero_of_mem_bdy {n : ℕ} {f : coch 𝒜 ℬ M n} (h : f ∈ boundary₂ 𝒜 ℬ M n) : dCo 𝒜 ℬ M n f = 0 := by
  cases n with
  | zero => rw [(mem_coboundaries_zero_iff f).1 h, map_zero]
  | succ n => obtain ⟨e, rfl⟩ := (mem_bdy_succ_iff f).1 h; exact dCo_dCo 𝒜 ℬ M n e
theorem cls_pull (hE : Elem) (m : Mor 𝒜' ℬ' 𝒜 ℬ) (u : Rep.res m.φ M ⟶ M') {n : ℕ} {f : coch 𝒜 ℬ M n} {x}
    (h : IsCls f x) : IsCls (m.pull u n f) (m.map u n x) := hE.2 Γ Γ' Y Y' T 𝒜 ℬ 𝒜' ℬ' M M' m u n f x h
end gen
section snake
variable {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T] {𝒜₁ ℬ₁ 𝒜₂ ℬ₂ 𝒜₃ ℬ₃ : InvariantDownwardFamily Γ Y}
  {M₁ M₂ M₃ : Rep.{0} T Γ}
def IsCochainShortExact (m₁ : Mor 𝒜₂ ℬ₂ 𝒜₁ ℬ₁) (u₁ : Rep.res m₁.φ M₁ ⟶ M₂) (m₂ : Mor 𝒜₃ ℬ₃ 𝒜₂ ℬ₂) (u₂ : Rep.res m₂.φ M₂ ⟶ M₃) : Prop :=
  ∀ n, (∀ f, m₁.pull u₁ n f = 0 → f = 0) ∧ (∀ f, m₂.pull u₂ n (m₁.pull u₁ n f) = 0) ∧
    (∀ g, m₂.pull u₂ n g = 0 → ∃ f, m₁.pull u₁ n f = g) ∧ ∀ f, ∃ g, m₂.pull u₂ n g = f
variable {m₁ : Mor 𝒜₂ ℬ₂ 𝒜₁ ℬ₁} {u₁ : Rep.res m₁.φ M₁ ⟶ M₂} {m₂ : Mor 𝒜₃ ℬ₃ 𝒜₂ ℬ₂} {u₂ : Rep.res m₂.φ M₂ ⟶ M₃}
theorem exists_sub_pull_mem_bdy (hS : IsCochainShortExact m₁ u₁ m₂ u₂) {n : ℕ} {g : coch 𝒜₂ ℬ₂ M₂ n} (h : m₂.pull u₂ n g ∈ boundary₂ _ _ _ n) :
    ∃ f, g - m₁.pull u₁ n f ∈ boundary₂ 𝒜₂ ℬ₂ M₂ n := by
  cases n with
  | zero =>
    obtain ⟨f, hf⟩ := (hS 0).2.2.1 g ((mem_coboundaries_zero_iff _).1 h)
    exact ⟨f, by rw [hf, sub_self]; exact Submodule.zero_mem _⟩
  | succ n =>
    obtain ⟨e, he⟩ := (mem_bdy_succ_iff _).1 h
    obtain ⟨c, rfl⟩ := (hS n).2.2.2 e
    obtain ⟨f, hf⟩ := (hS (n + 1)).2.2.1 (g - dCo _ _ _ n c) (by rw [map_sub, ← Mor.pull_d, he, sub_self])
    exact ⟨f, (mem_bdy_succ_iff _).2 ⟨c, by rw [hf, sub_sub_cancel]⟩⟩
theorem lift_ex (hS : IsCochainShortExact m₁ u₁ m₂ u₂) {n : ℕ} {f : coch 𝒜₃ ℬ₃ M₃ n} (hf : dCo _ _ _ n f = 0) :
    ∃ g k, m₂.pull u₂ n g = f ∧ m₁.pull u₁ (n + 1) k = dCo _ _ _ n g := by
  obtain ⟨g, rfl⟩ := (hS n).2.2.2 f
  obtain ⟨k, hk⟩ := (hS (n + 1)).2.2.1 (dCo _ _ _ n g) (by rw [← Mor.pull_d, hf])
  exact ⟨g, k, rfl, hk⟩
theorem exists_connecting_class (hE : Elem) (hS : IsCochainShortExact m₁ u₁ m₂ u₂) (n : ℕ) (y : Hy 𝒜₃ ℬ₃ M₃ n) :
    ∃ z : Hy 𝒜₁ ℬ₁ M₁ (n + 1), ∀ f g k, IsCls f y → m₂.pull u₂ n g = f →
      m₁.pull u₁ (n + 1) k = dCo _ _ _ n g → IsCls k z := by
  obtain ⟨f, hf⟩ := cls_rep hE y
  obtain ⟨g, k, rfl, hk⟩ := lift_ex hS (cls_cyc hE hf)
  obtain ⟨z, hz⟩ := cyc_cls hE (f := k) ((hS (n + 2)).1 _ (by rw [← Mor.pull_d, hk, dCo_dCo]))
  refine ⟨z, fun f' g' k' hf' hg' hk' => ?_⟩
  subst hg'
  obtain ⟨z', hz'⟩ := cyc_cls hE (f := k') ((hS (n + 2)).1 _ (by rw [← Mor.pull_d, hk', dCo_dCo]))
  have h1 := (cls_eq hE hf hf').1 rfl
  rw [← map_sub] at h1
  obtain ⟨h, hh⟩ := exists_sub_pull_mem_bdy hS h1
  have h2 := dCo_eq_zero_of_mem_bdy hh
  rw [map_sub, map_sub] at h2
  have h4 : k - k' = dCo _ _ _ n h := (hS (n + 1)).1 _ (by
    rw [map_sub, map_sub, hk, hk', ← Mor.pull_d, ← sub_eq_zero.1 h2, sub_self])
    |> sub_eq_zero.1
  have : z = z' := (cls_eq hE hz hz').2 ((mem_bdy_succ_iff _).2 ⟨h, h4.symm⟩)
  rwa [this]
end snake
section snake2
variable {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T] {𝒜₁ ℬ₁ 𝒜₂ ℬ₂ 𝒜₃ ℬ₃ : InvariantDownwardFamily Γ Y}
  {M₁ M₂ M₃ : Rep.{0} T Γ}
  {m₁ : Mor 𝒜₂ ℬ₂ 𝒜₁ ℬ₁} {u₁ : Rep.res m₁.φ M₁ ⟶ M₂} {m₂ : Mor 𝒜₃ ℬ₃ 𝒜₂ ℬ₂} {u₂ : Rep.res m₂.φ M₂ ⟶ M₃}
def connectingFun (hE : Elem) (hS : IsCochainShortExact m₁ u₁ m₂ u₂) (n : ℕ) (y : Hy 𝒜₃ ℬ₃ M₃ n) : Hy 𝒜₁ ℬ₁ M₁ (n + 1) :=
  Classical.choose (exists_connecting_class hE hS n y)
theorem connectingFun_spec (hE : Elem) (hS : IsCochainShortExact m₁ u₁ m₂ u₂) {n : ℕ} {y : Hy 𝒜₃ ℬ₃ M₃ n} {f g k} (hf : IsCls f y)
    (hg : m₂.pull u₂ n g = f) (hk : m₁.pull u₁ (n + 1) k = dCo _ _ _ n g) : IsCls k (connectingFun hE hS n y) :=
  Classical.choose_spec (exists_connecting_class hE hS n y) f g k hf hg hk
def dlt (hE : Elem) (hS : IsCochainShortExact m₁ u₁ m₂ u₂) (n : ℕ) : Hy 𝒜₃ ℬ₃ M₃ n →ₗ[T] Hy 𝒜₁ ℬ₁ M₁ (n + 1) where
  toFun := connectingFun hE hS n
  map_add' y y' := by
    obtain ⟨f, hf⟩ := cls_rep hE y
    obtain ⟨f', hf'⟩ := cls_rep hE y'
    obtain ⟨g, k, hg, hk⟩ := lift_ex hS (cls_cyc hE hf)
    obtain ⟨g', k', hg', hk'⟩ := lift_ex hS (cls_cyc hE hf')
    refine cls_uniq hE (connectingFun_spec hE hS (cls_add hE hf hf') (g := g + g') (k := k + k')
      (by rw [map_add, hg, hg']) (by rw [map_add, map_add, hk, hk'])) ?_
    exact cls_add hE (connectingFun_spec hE hS hf hg hk) (connectingFun_spec hE hS hf' hg' hk')
  map_smul' t y := by
    obtain ⟨f, hf⟩ := cls_rep hE y
    obtain ⟨g, k, hg, hk⟩ := lift_ex hS (cls_cyc hE hf)
    refine cls_uniq hE (connectingFun_spec hE hS (cls_smul hE hf t) (g := t • g) (k := t • k)
      (by rw [map_smul, hg]) (by rw [map_smul, map_smul, hk])) ?_
    exact cls_smul hE (connectingFun_spec hE hS hf hg hk) t
theorem isClass_connecting (hE : Elem) (hS : IsCochainShortExact m₁ u₁ m₂ u₂) {n : ℕ} {y : Hy 𝒜₃ ℬ₃ M₃ n} {f g k} (hf : IsCls f y)
    (hg : m₂.pull u₂ n g = f) (hk : m₁.pull u₁ (n + 1) k = dCo _ _ _ n g) : IsCls k (dlt hE hS n y) :=
  connectingFun_spec hE hS hf hg hk
theorem inj0 (hE : Elem) (hS : IsCochainShortExact m₁ u₁ m₂ u₂) : Function.Injective (m₁.map u₁ 0) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨f, hf⟩ := cls_rep hE x
  have h1 := (mem_coboundaries_zero_iff _).1 ((cls_zero_iff hE (cls_pull hE m₁ u₁ hf)).1 hx)
  rw [(hS 0).1 f h1] at hf
  exact cls_uniq hE hf (cls_zero hE 0)
theorem exact_map_map (hE : Elem) (hS : IsCochainShortExact m₁ u₁ m₂ u₂) (n : ℕ) : Function.Exact (m₁.map u₁ n) (m₂.map u₂ n) := by
  intro y
  obtain ⟨g, hg⟩ := cls_rep hE y
  constructor
  · intro hy
    obtain ⟨f, hf⟩ := exists_sub_pull_mem_bdy hS ((cls_zero_iff hE (cls_pull hE m₂ u₂ hg)).1 hy)
    have hd : dCo _ _ _ n f = 0 := (hS (n + 1)).1 _ (by
      rw [← Mor.pull_d]
      have := dCo_eq_zero_of_mem_bdy hf
      rwa [map_sub, cls_cyc hE hg, zero_sub, neg_eq_zero] at this)
    obtain ⟨x, hx⟩ := cyc_cls hE hd
    exact ⟨x, (cls_eq hE (cls_pull hE m₁ u₁ hx) hg).2 (by simpa using Submodule.neg_mem _ hf)⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨f, hf⟩ := cls_rep hE x
    have h := cls_pull hE m₂ u₂ (cls_pull hE m₁ u₁ hf)
    rw [(hS n).2.1 f] at h
    exact cls_uniq hE h (cls_zero hE n)
theorem exact_map_connecting (hE : Elem) (hS : IsCochainShortExact m₁ u₁ m₂ u₂) (n : ℕ) : Function.Exact (m₂.map u₂ n) (dlt hE hS n) := by
  intro y
  obtain ⟨f, hf⟩ := cls_rep hE y
  obtain ⟨g, k, hg, hk⟩ := lift_ex hS (cls_cyc hE hf)
  have hks := isClass_connecting hE hS hf hg hk
  constructor
  · intro hy
    rw [hy] at hks
    obtain ⟨h, hh⟩ := (mem_bdy_succ_iff _).1 ((cls_zero_iff hE hks).1 rfl)
    have hd : dCo _ _ _ n (g - m₁.pull u₁ n h) = 0 := by rw [map_sub, Mor.pull_d, hh, hk, sub_self]
    obtain ⟨x, hx⟩ := cyc_cls hE hd
    refine ⟨x, cls_uniq hE (cls_pull hE m₂ u₂ hx) ?_⟩
    rw [map_sub, (hS n).2.1 h, sub_zero, hg]; exact hf
  · rintro ⟨x, rfl⟩
    obtain ⟨g', hg'⟩ := cls_rep hE x
    have := isClass_connecting hE hS (cls_pull hE m₂ u₂ hg') rfl (k := 0) (by rw [map_zero, cls_cyc hE hg'])
    exact cls_uniq hE this (cls_zero hE _)
theorem exact_connecting_map (hE : Elem) (hS : IsCochainShortExact m₁ u₁ m₂ u₂) (n : ℕ) : Function.Exact (dlt hE hS n) (m₁.map u₁ (n + 1)) := by
  intro x
  obtain ⟨k, hk⟩ := cls_rep hE x
  constructor
  · intro hx
    obtain ⟨g, hg⟩ := (mem_bdy_succ_iff _).1 ((cls_zero_iff hE (cls_pull hE m₁ u₁ hk)).1 hx)
    have hd : dCo _ _ _ n (m₂.pull u₂ n g) = 0 := by rw [Mor.pull_d, hg, (hS (n + 1)).2.1]
    obtain ⟨y, hy⟩ := cyc_cls hE hd
    exact ⟨y, cls_uniq hE (isClass_connecting hE hS hy rfl hg.symm) hk⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨f, hf⟩ := cls_rep hE y
    obtain ⟨g, k', hg, hk'⟩ := lift_ex hS (cls_cyc hE hf)
    have := cls_pull hE m₁ u₁ (isClass_connecting hE hS hf hg hk')
    rw [hk'] at this
    exact (cls_zero_iff hE this).2 ((mem_bdy_succ_iff _).2 ⟨g, rfl⟩)
end snake2
end IntegralDuality.ConnectingMapExactness
end
end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.RelativeLongExactSequenceProof
open IntegralDuality.ConnectingMapExactness
variable {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T] {M : Rep.{0} T Γ}
theorem pull_ofLe {𝒜 ℬ 𝒜' ℬ' : InvariantDownwardFamily Γ Y} (hA : ∀ A, 𝒜'.mem A → 𝒜.mem A) (hB : ∀ A, 𝒜'.mem A → ℬ'.mem A → ℬ.mem A)
    (n : ℕ) (f : coch 𝒜 ℬ M n) (y) :
    ((Mor.ofLe hA hB).pull (𝟙 M) n f).1 y = if 𝒜'.mem (Set.range y) then f.1 y else 0 := rfl
theorem shortExact_of_triple (𝒜 ℬ 𝒞 : InvariantDownwardFamily Γ Y) (h : ℬ.FamilyLe 𝒜) (h' : 𝒞.FamilyLe ℬ) :
    IsCochainShortExact (M₁ := M) (Mor.ofLe (𝒜 := 𝒜) (ℬ := ℬ) (𝒜' := 𝒜) (ℬ' := 𝒞) (fun _ a => a) fun A _ a => h' A a) (𝟙 M)
      (Mor.ofLe (𝒜 := 𝒜) (ℬ := 𝒞) (𝒜' := ℬ) (ℬ' := 𝒞) h fun _ _ a => a) (𝟙 M) := by
  intro n
  refine ⟨fun f hf => ?_, fun f => ?_, fun g hg => ?_, fun f => ?_⟩
  · refine Subtype.ext (funext fun y => ?_)
    have : (if 𝒜.mem (Set.range y) then f.1 y else 0) = 0 := congrArg (fun f => f.1 y) hf
    by_cases hy : 𝒜.mem (Set.range y)
    · rw [if_pos hy] at this; exact this
    · exact f.2.2 y (Or.inl hy)
  · refine Subtype.ext (funext fun y => ?_)
    show (if ℬ.mem (Set.range y) then (if 𝒜.mem (Set.range y) then f.1 y else 0) else 0) = (0 : M.V)
    split_ifs with h1 h2
    · exact f.2.2 y (Or.inr h1)
    · rfl
    · rfl
  · refine ⟨⟨g.1, g.2.1, fun y hy => ?_⟩, Subtype.ext (funext fun y => ?_)⟩
    · by_cases h1 : 𝒜.mem (Set.range y)
      · have : (if ℬ.mem (Set.range y) then g.1 y else 0) = 0 := congrArg (fun f => f.1 y) hg
        rw [if_pos (hy.resolve_left (not_not.2 h1))] at this
        exact this
      · exact g.2.2 y (Or.inl h1)
    · show (if 𝒜.mem (Set.range y) then g.1 y else 0) = g.1 y
      split_ifs with h1
      · rfl
      · exact (g.2.2 y (Or.inl h1)).symm
  · refine ⟨⟨f.1, f.2.1, fun y hy => hy.elim (fun hn => f.2.2 y (Or.inl fun hb => hn (h _ hb)))
      fun hc => f.2.2 y (Or.inr hc)⟩, Subtype.ext (funext fun y => ?_)⟩
    show (if ℬ.mem (Set.range y) then f.1 y else 0) = f.1 y
    split_ifs with h1
    · rfl
    · exact (f.2.2 y (Or.inl h1)).symm
theorem tripleLongExactSequence_of_elem₂ (hE : Elem) : TripleLongExactSequence := by
  intro Γ Y T _ _ _ 𝒜 ℬ M 𝒞 h h'
  have hS := shortExact_of_triple (M := M) 𝒜 ℬ 𝒞 h h'
  refine ⟨dlt hE hS, inj0 hE hS, fun n => ⟨exact_map_map hE hS n, exact_map_connecting hE hS n, exact_connecting_map hE hS n, ?_⟩⟩
  intro f x g k hf hg hk
  refine isClass_connecting hE hS hf (g := g) ?_ ?_
  · refine Subtype.ext (funext fun y => ?_)
    show (if ℬ.mem (Set.range y) then g.1 y else 0) = f.1 y
    split_ifs with h1
    · exact hg y h1
    · exact (f.2.2 y (Or.inl h1)).symm
  · refine Subtype.ext (funext fun y => ?_)
    show (if 𝒜.mem (Set.range y) then k.1 y else 0) = _
    rw [← hk]
    split_ifs with h1
    · rfl
    · exact (k.2.2 y (Or.inl h1)).symm
section ex
variable {T A B C G : Type} [CommRing T] [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B]
  [AddCommGroup C] [Module T C] [AddCommGroup G] [Module T G]
theorem exL (a : A →ₗ[T] B) (b : B →ₗ[T] C) (e : G ≃ₗ[T] B) (H : Function.Exact a b) :
    Function.Exact (e.symm.toLinearMap ∘ₗ a) (b ∘ₗ e.toLinearMap) := by
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (H (e y)).1 hy
    exact ⟨x, by simp [hx]⟩
  · rintro ⟨x, rfl⟩
    simpa using (H (a x)).2 ⟨x, rfl⟩
theorem exM (b : B →ₗ[T] C) (d : C →ₗ[T] A) (e : G ≃ₗ[T] B) (H : Function.Exact b d) :
    Function.Exact (b ∘ₗ e.toLinearMap) d := by
  intro y
  rw [H y]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨e.symm x, by simp⟩
  · rintro ⟨x, rfl⟩; exact ⟨e x, rfl⟩
theorem exR (d : C →ₗ[T] A) (a : A →ₗ[T] B) (e : G ≃ₗ[T] B) (H : Function.Exact d a) :
    Function.Exact d (e.symm.toLinearMap ∘ₗ a) := by
  intro y
  rw [← H y]
  simp
end ex
theorem relativeLongExactSequence_of_mapLaw (hE : Elem) (hC : Cmp) (hM : MapLaw) : RelativeLongExactSequence := by
  intro Γ Y T _ _ _ 𝒜 ℬ M
  refine ⟨fun 𝒞 h h' => ?_, fun hY => ?_⟩
  · obtain ⟨δ, -, H⟩ := tripleLongExactSequence_of_elem₂ hE Γ (Γ × Y) T 𝒜.fr ℬ.fr M 𝒞.fr (fun A hA => h _ hA) fun A hA => h' _ hA
    exact ⟨δ, fun n => ⟨(H n).1, (H n).2.1, (H n).2.2.1⟩⟩
  · obtain ⟨δ, -, H⟩ := tripleLongExactSequence_of_elem₂ hE Γ (Γ × Y) T (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒜.fr M InvariantDownwardFamily.emp.fr
      (fun _ _ => trivial) fun _ hA => False.elim hA
    let e : ∀ n, groupCohomology M n ≃ₗ[T] Hrel InvariantDownwardFamily.all InvariantDownwardFamily.emp M n := fun n =>
      LinearEquiv.ofBijective (toBd InvariantDownwardFamily.all M n) (hC Γ Y T 𝒜 𝒜 M hY n)
    have hb : ∀ n, ⇑(toBd 𝒜 M n) = ⇑(relMap (𝒜 := InvariantDownwardFamily.all) (ℬ := InvariantDownwardFamily.emp) (𝒜' := 𝒜) (ℬ' := InvariantDownwardFamily.emp)
        (fun _ _ => trivial) (fun _ _ a => a) M n ∘ₗ (e n).toLinearMap) := fun n => funext fun x => by
      have := hM.2.2 Γ Γ Y Y T InvariantDownwardFamily.all 𝒜 M M (Mor.ofLe (𝒜 := InvariantDownwardFamily.all) (ℬ := InvariantDownwardFamily.emp) (𝒜' := 𝒜) (ℬ' := InvariantDownwardFamily.emp)
        (fun _ _ => trivial) (fun _ _ a => a)) (𝟙 M) n x
      have h2 : groupCohomology.map (MonoidHom.id Γ) (𝟙 M) n x = x := by
        rw [groupCohomology.map_id]; rfl
      exact (this.trans (congrArg _ h2)).symm
    refine ⟨fun n => (e n).symm.toLinearMap ∘ₗ relMap (𝒜 := InvariantDownwardFamily.all) (ℬ := 𝒜) (𝒜' := InvariantDownwardFamily.all) (ℬ' := InvariantDownwardFamily.emp)
      (fun _ a => a) (fun _ _ a => False.elim a) M n, δ, fun n => ⟨?_, ?_, ?_, fun x => ?_⟩⟩
    · rw [hb]; exact exL _ _ _ (H n).1
    · rw [hb]; exact exM _ _ _ (H n).2.1
    · exact exR _ _ _ (H n).2.2.1
    · exact (e n).apply_symm_apply _
end IntegralDuality.RelativeLongExactSequenceProof
end
end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CoefficientLongExactSequenceProof
open IntegralDuality.ConnectingMapExactness
variable {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T]
set_option backward.isDefEq.respectTransparency false in
theorem rep_ex {X : ShortComplex (Rep.{0} T Γ)} (hX : X.ShortExact) :
    Function.Injective X.f.hom ∧ Function.Surjective X.g.hom ∧ ∀ v, X.g.hom v = 0 ↔ ∃ w, X.f.hom w = v := by
  refine ⟨(Rep.mono_iff_injective X.f).1 hX.mono_f, (Rep.epi_iff_surjective X.g).1 hX.epi_g, fun v => ?_⟩
  have e : LinearMap.range X.f.hom.toLinearMap = LinearMap.ker X.g.hom.toLinearMap :=
    (hX.exact.map (forget₂ (Rep T Γ) (ModuleCat T))).moduleCat_range_eq_ker
  constructor
  · intro hv
    have : v ∈ LinearMap.range X.f.hom.toLinearMap := e ▸ LinearMap.mem_ker.2 hv
    obtain ⟨w, hw⟩ := LinearMap.mem_range.1 this
    exact ⟨w, hw⟩
  · rintro ⟨w, rfl⟩
    have : X.f.hom.toLinearMap w ∈ LinearMap.ker X.g.hom.toLinearMap := e ▸ LinearMap.mem_range_self _ w
    exact this
section co
variable (𝒜 ℬ : InvariantDownwardFamily Γ Y)
abbrev mco : Mor 𝒜.fr ℬ.fr 𝒜.fr ℬ.fr :=
  (Mor.ofLe (𝒜 := 𝒜) (ℬ := ℬ) (𝒜' := 𝒜) (ℬ' := ℬ) (fun _ h => h) fun _ _ h => h).fr
variable {𝒜 ℬ}
theorem pull_co {M M' : Rep.{0} T Γ} (u : M ⟶ M') (n : ℕ) (f : coch 𝒜.fr ℬ.fr M n) (y) :
    ((mco 𝒜 ℬ).pull u n f).1 y = if 𝒜.fr.mem (Set.range y) then u.hom (f.1 y) else 0 := rfl
end co
section ses
variable {𝒜 ℬ : InvariantDownwardFamily Γ Y} {X : ShortComplex (Rep.{0} T Γ)}
def lft (hX : X.ShortExact) (v : X.X₃.V) : X.X₂.V :=
  if v = 0 then 0 else Classical.choose ((rep_ex hX).2.1 v)
theorem g_lft_apply (hX : X.ShortExact) (v : X.X₃.V) : X.g.hom (lft hX v) = v := by
  unfold lft
  split_ifs with h
  · rw [h, map_zero]
  · exact Classical.choose_spec ((rep_ex hX).2.1 v)
theorem lft_apply_zero (hX : X.ShortExact) : lft hX (0 : X.X₃.V) = 0 := if_pos rfl
def gLift (hX : X.ShortExact) {n : ℕ} (f : coch 𝒜.fr ℬ.fr X.X₃ n) : coch 𝒜.fr ℬ.fr X.X₂ n :=
  ⟨fun y => X.X₂.ρ (y 0).1 (lft hX (f.1 ((y 0).1⁻¹ • y))), fun γ y => by
    have e1 : ((γ • y) 0).1 = γ * (y 0).1 := rfl
    have e2 : ((γ • y) 0).1⁻¹ • (γ • y) = (y 0).1⁻¹ • y := by rw [e1, smul_smul, mul_inv_rev, inv_mul_cancel_right]
    show X.X₂.ρ _ (lft hX (f.1 (((γ • y) 0).1⁻¹ • (γ • y)))) = _
    rw [e2, e1, map_mul, Module.End.mul_apply],
  fun y hy => by
    have : f.1 ((y 0).1⁻¹ • y) = 0 := f.2.2 _ (by simpa only [InvariantDownwardFamily.smul_iff] using hy)
    show X.X₂.ρ _ (lft hX (f.1 ((y 0).1⁻¹ • y))) = 0
    rw [this, lft_apply_zero, map_zero]⟩
theorem gLift_spec (hX : X.ShortExact) {n : ℕ} (f : coch 𝒜.fr ℬ.fr X.X₃ n) (y) : X.g.hom ((gLift hX f).1 y) = f.1 y := by
  show X.g.hom (X.X₂.ρ (y 0).1 (lft hX (f.1 ((y 0).1⁻¹ • y)))) = f.1 y
  rw [Rep.hom_comm_apply, g_lft_apply, ← f.2.1, smul_smul, mul_inv_cancel, one_smul]
end ses
section les
variable {𝒜 ℬ : InvariantDownwardFamily Γ Y} {X : ShortComplex (Rep.{0} T Γ)}
theorem cochainShortExact_of_shortExact (hX : X.ShortExact) : IsCochainShortExact (M₁ := X.X₁) (mco 𝒜 ℬ) X.f (mco 𝒜 ℬ) X.g := by
  obtain ⟨hi, -, hm⟩ := rep_ex hX
  intro n
  refine ⟨fun f hf => ?_, fun f => ?_, fun g hg => ?_, fun f => ⟨gLift hX f, ?_⟩⟩
  · refine Subtype.ext (funext fun y => ?_)
    have : (if 𝒜.fr.mem (Set.range y) then X.f.hom (f.1 y) else 0) = 0 := congrArg (fun f => f.1 y) hf
    by_cases hy : 𝒜.fr.mem (Set.range y)
    · rw [if_pos hy] at this; exact hi (this.trans (map_zero _).symm)
    · exact f.2.2 y (Or.inl hy)
  · refine Subtype.ext (funext fun y => ?_)
    show (if 𝒜.fr.mem (Set.range y) then X.g.hom (if 𝒜.fr.mem (Set.range y) then X.f.hom (f.1 y) else 0) else 0) =
      (0 : X.X₃.V)
    split_ifs with h1
    · exact (hm _).2 ⟨_, rfl⟩
    · rfl
  · have hz : ∀ y, X.g.hom (g.1 y) = 0 := fun y => by
      have : (if 𝒜.fr.mem (Set.range y) then X.g.hom (g.1 y) else 0) = 0 := congrArg (fun f => f.1 y) hg
      by_cases hy : 𝒜.fr.mem (Set.range y)
      · rwa [if_pos hy] at this
      · rw [g.2.2 y (Or.inl hy), map_zero]
    choose F hF using fun y => (hm (g.1 y)).1 (hz y)
    refine ⟨⟨F, fun γ y => hi ?_, fun y hy => hi ?_⟩, Subtype.ext (funext fun y => ?_)⟩
    · rw [hF, Rep.hom_comm_apply, hF, g.2.1]
    · rw [hF, g.2.2 y hy, map_zero]
    · show (if 𝒜.fr.mem (Set.range y) then X.f.hom (F y) else 0) = g.1 y
      split_ifs with h1
      · exact hF y
      · exact (g.2.2 y (Or.inl h1)).symm
  · refine Subtype.ext (funext fun y => ?_)
    show (if 𝒜.fr.mem (Set.range y) then X.g.hom ((gLift hX f).1 y) else 0) = f.1 y
    split_ifs with h1
    · exact gLift_spec hX f y
    · exact (f.2.2 y (Or.inl h1)).symm
theorem coefficientLongExactSequence_of_elem₂ (hE : Elem) : CoefficientLongExactSequence := by
  intro Γ Y T _ _ _ 𝒜 ℬ X hX
  have hS := cochainShortExact_of_shortExact (𝒜 := 𝒜) (ℬ := ℬ) hX
  refine ⟨dlt hE hS, inj0 hE hS, fun n => ⟨exact_map_map hE hS n, exact_map_connecting hE hS n, exact_connecting_map hE hS n, ?_⟩⟩
  intro f x g k hf hg hk
  refine isClass_connecting hE hS hf (g := g) ?_ ?_
  · refine Subtype.ext (funext fun y => ?_)
    show (if 𝒜.fr.mem (Set.range y) then X.g.hom (g.1 y) else 0) = f.1 y
    split_ifs with h1
    · exact hg y
    · exact (f.2.2 y (Or.inl h1)).symm
  · refine Subtype.ext (funext fun y => ?_)
    show (if 𝒜.fr.mem (Set.range y) then X.f.hom (k.1 y) else 0) = _
    rw [hk y, dCo_val]
    split_ifs <;> rfl
end les
end IntegralDuality.CoefficientLongExactSequenceProof
end
end
section
namespace IntegralDuality
theorem tripleLongExactSequence_of_elem (hE : Elem) : TripleLongExactSequence := RelativeLongExactSequenceProof.tripleLongExactSequence_of_elem₂ hE
theorem coefficientLongExactSequence_of_elem (hE : Elem) : CoefficientLongExactSequence := CoefficientLongExactSequenceProof.coefficientLongExactSequence_of_elem₂ hE
theorem relativeLongExactSequence_of_elem_cmp_mapLaw (hE : Elem) (hC : Cmp) (hM : MapLaw) : RelativeLongExactSequence := RelativeLongExactSequenceProof.relativeLongExactSequence_of_mapLaw hE hC hM
end IntegralDuality
end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace InhomogeneousDimensionShift
section gen
variable {Γ V W : Type} [Group Γ] [AddCommGroup V] [AddCommGroup W]
def inhomogeneousDifferential (r : Γ → V →+ V) (n : ℕ) (f : (Fin n → Γ) → V) : (Fin (n + 1) → Γ) → V :=
  fun g => r (g 0) (f fun i => g i.succ) +
    ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • f (Fin.contractNth j (· * ·) g)
def KillsCochainCohomology (r : Γ → V →+ V) (E : V → V) : ℕ → Prop
  | 0 => ∀ z : (Fin 0 → Γ) → V, inhomogeneousDifferential r 0 z = 0 → ∀ g, E (z g) = 0
  | n + 1 => ∀ z : (Fin (n + 1) → Γ) → V, inhomogeneousDifferential r (n + 1) z = 0 → ∃ w, inhomogeneousDifferential r n w = fun g => E (z g)
theorem map_inhomogeneousDifferential (r : Γ → V →+ V) (r' : Γ → W →+ W) (φ : V →+ W) (h : ∀ γ v, φ (r γ v) = r' γ (φ v)) (n : ℕ)
    (f : (Fin n → Γ) → V) : (fun g => φ (inhomogeneousDifferential r n f g)) = inhomogeneousDifferential r' n (fun g => φ (f g)) := by
  funext g; simp [inhomogeneousDifferential, map_add, map_sum, map_zsmul, h]
theorem inhomogeneousDifferential_add₂ (r : Γ → V →+ V) (n : ℕ) (f f' : (Fin n → Γ) → V) :
    inhomogeneousDifferential r n (fun g => f g + f' g) = fun g => inhomogeneousDifferential r n f g + inhomogeneousDifferential r n f' g := by
  funext g; simp only [inhomogeneousDifferential, map_add, smul_add, Finset.sum_add_distrib]; abel
theorem inhomogeneousDifferential_sub₂ (r : Γ → V →+ V) (n : ℕ) (f f' : (Fin n → Γ) → V) :
    inhomogeneousDifferential r n (fun g => f g - f' g) = fun g => inhomogeneousDifferential r n f g - inhomogeneousDifferential r n f' g := by
  funext g; simp only [inhomogeneousDifferential, map_sub, smul_sub, Finset.sum_sub_distrib]; abel
theorem killsCochainCohomology_of_bijective (r : Γ → V →+ V) (r' : Γ → W →+ W) (E : V → V) (E' : W → W) (φ : V →+ W)
    (hφ : Function.Bijective φ) (h : ∀ γ v, φ (r γ v) = r' γ (φ v)) (hE : ∀ v, φ (E v) = E' (φ v)) :
    ∀ n, KillsCochainCohomology r' E' n → KillsCochainCohomology r E n := by
  intro n
  cases n with
  | zero =>
    intro H z hz g
    have h0 : inhomogeneousDifferential r' 0 (fun g => φ (z g)) = 0 := by
      rw [← map_inhomogeneousDifferential r r' φ h, hz]; funext g; simp
    have := H _ h0 g
    rw [← hE] at this
    exact (injective_iff_map_eq_zero φ).1 hφ.1 _ this
  | succ n =>
    intro H z hz
    have h0 : inhomogeneousDifferential r' (n + 1) (fun g => φ (z g)) = 0 := by
      rw [← map_inhomogeneousDifferential r r' φ h, hz]; funext g; simp
    obtain ⟨w, hw⟩ := H _ h0
    refine ⟨fun g => Function.surjInv hφ.2 (w g), funext fun g => hφ.1 ?_⟩
    have e1 := congrFun (map_inhomogeneousDifferential r r' φ h n fun g => Function.surjInv hφ.2 (w g)) g
    simp only [Function.surjInv_eq hφ.2] at e1
    rw [e1, hw, hE]
theorem killsCochainCohomology_pi {J : Type} (Vj : J → Type) [∀ j, AddCommGroup (Vj j)] (r : ∀ j, Γ → Vj j →+ Vj j)
    (E : ∀ j, Vj j → Vj j) (rP : Γ → (∀ j, Vj j) →+ (∀ j, Vj j)) (EP : (∀ j, Vj j) → ∀ j, Vj j)
    (hr : ∀ γ w j, rP γ w j = r j γ (w j)) (hE : ∀ w j, EP w j = E j (w j)) :
    ∀ n, (∀ j, KillsCochainCohomology (r j) (E j) n) → KillsCochainCohomology rP EP n := by
  have key : ∀ n (z : (Fin n → Γ) → ∀ j, Vj j) g j, inhomogeneousDifferential rP n z g j = inhomogeneousDifferential (r j) n (fun g => z g j) g := by
    intro n z g j; simp [inhomogeneousDifferential, Finset.sum_apply, hr]
  intro n H
  cases n with
  | zero =>
    intro z hz g; funext j
    rw [hE]
    exact H j (fun g => z g j) (funext fun g => by rw [← key, hz]; rfl) g
  | succ n =>
    intro z hz
    have := fun j => H j (fun g => z g j) (funext fun g => by rw [← key, hz]; rfl)
    choose w hw using this
    exact ⟨fun g j => w j g, funext fun g => funext fun j => by rw [key, hw, hE]⟩
end gen
section cosRep
variable {R Γ V : Type} [CommRing R] [Group Γ] [AddCommGroup V] [Module R V]
abbrev repAdditiveMaps (ρ : Representation R Γ V) : Γ → V →+ V := fun γ => (ρ γ).toAddMonoidHom
theorem inhomogeneousCochains_d_eq_inhomogeneousDifferential₂ (M : Rep.{0} R Γ) (n : ℕ) (f : (Fin n → Γ) → M.V) :
    (inhomogeneousCochains.d M n).hom f = inhomogeneousDifferential (repAdditiveMaps M.ρ) n f := by
  funext g
  rw [inhomogeneousCochains.d_hom_apply]
  simp only [inhomogeneousDifferential]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Int.cast_smul_eq_zsmul R]
  push_cast
  rfl
theorem inhomogeneousDifferential_comp_self_eq_zero (ρ : Representation R Γ V) (n : ℕ) (f : (Fin n → Γ) → V) :
    inhomogeneousDifferential (repAdditiveMaps ρ) (n + 1) (inhomogeneousDifferential (repAdditiveMaps ρ) n f) = 0 := by
  have h := congr(($(groupCohomology.inhomogeneousCochains.d_comp_d n (Rep.of ρ))).hom f)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, inhomogeneousCochains_d_eq_inhomogeneousDifferential₂, inhomogeneousCochains_d_eq_inhomogeneousDifferential₂] at h
  exact h
theorem inhomogeneousDifferential_smul₂ (ρ : Representation R Γ V) (n : ℕ) (t : R) (f : (Fin n → Γ) → V) :
    inhomogeneousDifferential (repAdditiveMaps ρ) n (fun g => t • f g) = fun g => t • inhomogeneousDifferential (repAdditiveMaps ρ) n f g := by
  funext g; simp [inhomogeneousDifferential, Finset.smul_sum, smul_comm t]
end cosRep
end InhomogeneousDimensionShift
end IntegralDuality
namespace IntegralDuality
namespace InhomogeneousDimensionShift
variable {R Γ V W U : Type} [CommRing R] [Group Γ] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup U] [Module R U]
theorem kills_iff (M : Rep.{0} R Γ) (n : ℕ) (s : R) :
    (∀ x : groupCohomology M n, s • x = 0) ↔ KillsCochainCohomology (repAdditiveMaps M.ρ) (fun v => s • v) n := by
  let K := groupCohomology.inhomogeneousCochains M
  have hd : ∀ m (f : (Fin m → Γ) → M.V), (K.d m (m + 1)).hom f = inhomogeneousDifferential (repAdditiveMaps M.ρ) m f := fun m f => by
    rw [groupCohomology.inhomogeneousCochains.d_def]; exact inhomogeneousCochains_d_eq_inhomogeneousDifferential₂ M m f
  change (∀ x : K.homology n, s • x = 0) ↔ _
  cases n with
  | zero =>
    constructor
    · intro H z hz g
      obtain ⟨c, hc⟩ := (CocycleClassesInCohomology.cyc_iff K 0 z).1 (by rw [hd]; exact hz)
      have h1 := H ((K.homologyπ 0).hom c)
      rw [← map_smul, CocycleClassesInCohomology.pi_zero_zero, map_smul, hc] at h1
      exact congrFun h1 g
    · intro H x
      obtain ⟨c, rfl⟩ := CocycleClassesInCohomology.pi_onto K 0 x
      rw [← map_smul, CocycleClassesInCohomology.pi_zero_zero, map_smul]
      have hz := (CocycleClassesInCohomology.cyc_iff K 0 _).2 ⟨c, rfl⟩
      rw [hd] at hz
      exact funext (H _ hz)
  | succ n =>
    constructor
    · intro H z hz
      obtain ⟨c, hc⟩ := (CocycleClassesInCohomology.cyc_iff K (n + 1) z).1 (by rw [hd]; exact hz)
      have h1 := H ((K.homologyπ (n + 1)).hom c)
      rw [← map_smul, CocycleClassesInCohomology.pi_zero_succ, map_smul, hc] at h1
      obtain ⟨y, hy⟩ := h1
      exact ⟨y, by rw [← hd]; exact hy⟩
    · intro H x
      obtain ⟨c, rfl⟩ := CocycleClassesInCohomology.pi_onto K (n + 1) x
      rw [← map_smul, CocycleClassesInCohomology.pi_zero_succ, map_smul]
      have hz := (CocycleClassesInCohomology.cyc_iff K (n + 1) _).2 ⟨c, rfl⟩
      rw [hd] at hz
      obtain ⟨w, hw⟩ := H _ hz
      exact ⟨w, by rw [hd]; exact hw⟩
def cochainCohomologyAnnihilator (ρ : Representation R Γ V) (n : ℕ) : Ideal R where
  carrier := {s | KillsCochainCohomology (repAdditiveMaps ρ) (fun v => s • v) n}
  zero_mem' := by
    cases n with
    | zero => intro z _ g; simp
    | succ n => intro z _; exact ⟨fun _ => 0, by funext g; simp [inhomogeneousDifferential]⟩
  add_mem' := by
    intro a b ha hb
    cases n with
    | zero => intro z hz g; simp only [add_smul, ha z hz g, hb z hz g, add_zero]
    | succ n =>
      intro z hz
      obtain ⟨w, hw⟩ := ha z hz
      obtain ⟨w', hw'⟩ := hb z hz
      exact ⟨fun g => w g + w' g, by rw [inhomogeneousDifferential_add₂, hw, hw']; funext g; simp [add_smul]⟩
  smul_mem' := by
    intro c a ha
    cases n with
    | zero => intro z hz g; simp only [smul_eq_mul, mul_smul, ha z hz g, smul_zero]
    | succ n =>
      intro z hz
      obtain ⟨w, hw⟩ := ha z hz
      exact ⟨fun g => c • w g, by rw [inhomogeneousDifferential_smul₂, hw]; funext g; simp [mul_smul]⟩
theorem mem_cochainCohomologyAnnihilator {ρ : Representation R Γ V} {n : ℕ} {s : R} : s ∈ cochainCohomologyAnnihilator ρ n ↔ KillsCochainCohomology (repAdditiveMaps ρ) (fun v => s • v) n := Iff.rfl
theorem linearMap_inhomogeneousDifferential (ρV : Representation R Γ V) (ρW : Representation R Γ W) (φ : V →ₗ[R] W)
    (h : ∀ γ v, φ (ρV γ v) = ρW γ (φ v)) (n : ℕ) (f : (Fin n → Γ) → V) :
    (fun g => φ (inhomogeneousDifferential (repAdditiveMaps ρV) n f g)) = inhomogeneousDifferential (repAdditiveMaps ρW) n (fun g => φ (f g)) := by
  funext g; simp [inhomogeneousDifferential, map_add, map_sum, map_zsmul, h]
theorem shift (ρV : Representation R Γ V) (ρW : Representation R Γ W) (ρU : Representation R Γ U)
    (i : V →ₗ[R] W) (p : W →ₗ[R] U) (hi : Function.Injective i) (hp : Function.Surjective p)
    (hpi : ∀ v, p (i v) = 0) (hex : ∀ w, p w = 0 → ∃ v, i v = w) (hiρ : ∀ γ v, i (ρV γ v) = ρW γ (i v))
    (hpρ : ∀ γ w, p (ρW γ w) = ρU γ (p w)) (s t : R) (n : ℕ) (hW : s ∈ cochainCohomologyAnnihilator ρW (n + 1)) (hU : t ∈ cochainCohomologyAnnihilator ρU n) :
    t * s ∈ cochainCohomologyAnnihilator ρV (n + 1) := by
  intro z hz
  have hz' : inhomogeneousDifferential (repAdditiveMaps ρW) (n + 1) (fun g => i (z g)) = 0 := by
    rw [← linearMap_inhomogeneousDifferential ρV ρW i hiρ, hz]; funext g; simp
  obtain ⟨w, hw⟩ := hW _ hz'
  have hpw : inhomogeneousDifferential (repAdditiveMaps ρU) n (fun g => p (w g)) = 0 := by
    rw [← linearMap_inhomogeneousDifferential ρW ρU p hpρ, hw]; funext g; simp [hpi]
  cases n with
  | zero =>
    have : ∀ g, ∃ v, i v = t • w g := fun g => hex _ (by rw [map_smul]; exact hU _ hpw g)
    choose v hv using this
    refine ⟨v, funext fun g => hi ?_⟩
    have e1 := congrFun (linearMap_inhomogeneousDifferential ρV ρW i hiρ 0 v) g
    have hv' : (fun g => i (v g)) = fun g => t • w g := funext hv
    rw [e1, hv', inhomogeneousDifferential_smul₂, hw]
    simp [mul_smul]
  | succ m =>
    obtain ⟨u, hu⟩ := hU _ hpw
    have hu' : ∀ g, p (Function.surjInv hp (u g)) = u g := fun g => Function.surjInv_eq hp _
    have : ∀ g, ∃ v, i v = t • w g - inhomogeneousDifferential (repAdditiveMaps ρW) m (fun g => Function.surjInv hp (u g)) g := by
      intro g
      refine hex _ ?_
      have e2 := congrFun (linearMap_inhomogeneousDifferential ρW ρU p hpρ m fun g => Function.surjInv hp (u g)) g
      simp only [hu'] at e2
      rw [map_sub, map_smul, e2, hu]
      simp
    choose v hv using this
    refine ⟨v, funext fun g => hi ?_⟩
    have e1 := congrFun (linearMap_inhomogeneousDifferential ρV ρW i hiρ (m + 1) v) g
    have hv' : (fun g => i (v g)) = fun g => t • w g - inhomogeneousDifferential (repAdditiveMaps ρW) m (fun g => Function.surjInv hp (u g)) g :=
      funext hv
    rw [e1, hv', inhomogeneousDifferential_sub₂, inhomogeneousDifferential_smul₂, hw, inhomogeneousDifferential_comp_self_eq_zero]
    simp [mul_smul]
end InhomogeneousDimensionShift
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Fn cosetCoef transl)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace CosetRepresentativeChangeOfRing
section tr
variable {S 𝒢 N : Type} [CommRing S] [Group 𝒢] [AddCommGroup N] [Module S N]
theorem transl_sum (u : MonoidAlgebra S 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    transl N u f g = u.coeff.sum fun h c => c • f (g * h) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht =>
    rw [map_add, LinearMap.add_apply, Pi.add_apply, hs, ht, MonoidAlgebra.coeff_add]
    exact (Finsupp.sum_add_index' (h := fun (x : 𝒢) (c : S) => c • f (g * x)) (fun _ => zero_smul S _)
      (fun _ _ _ => add_smul _ _ _)).symm
  | single h c => simp [ArithmeticGroupCohomology.transl_single, MonoidAlgebra.coeff_single, Finsupp.sum_single_index]
def cosRep (K : Subgroup 𝒢) (h : 𝒢) : 𝒢 := (QuotientGroup.mk h : 𝒢 ⧸ K).out
theorem rep_eq_iff (K : Subgroup 𝒢) (h h0 : 𝒢) : cosRep K h = cosRep K h0 ↔ (cosRep K h0)⁻¹ * h ∈ K := by
  rw [cosRep, cosRep, Quotient.out_inj, ← QuotientGroup.eq]
  show (QuotientGroup.mk h : 𝒢 ⧸ K) = QuotientGroup.mk h0 ↔ (QuotientGroup.mk (cosRep K h0) : 𝒢 ⧸ K) = QuotientGroup.mk h
  rw [cosRep, QuotientGroup.out_eq']
  exact eq_comm
theorem inv_rep_mem (K : Subgroup 𝒢) (h : 𝒢) : h⁻¹ * cosRep K h ∈ K := by
  rw [← QuotientGroup.eq, cosRep, QuotientGroup.out_eq']
theorem transl_coset (K : Subgroup 𝒢) (u : MonoidAlgebra S 𝒢) (f : 𝒢 → N) (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (D : Finset 𝒢) (hD : u.coeff.support ⊆ D) (g : 𝒢) :
    transl N u f g = ∑ r ∈ D.image (cosRep K), cosetCoef K u r • f (g * r) := by
  rw [transl_sum, Finsupp.sum, Finset.sum_subset hD (fun h _ hh => by rw [Finsupp.notMem_support_iff.1 hh, zero_smul])]
  have e1 : ∀ h, f (g * h) = f (g * cosRep K h) := fun h => by
    rw [← hf (g * h) _ (inv_rep_mem K h), mul_assoc, mul_inv_cancel_left]
  rw [Finset.sum_congr rfl fun h _ => by rw [e1 h]]
  rw [← Finset.sum_fiberwise_of_maps_to (g := cosRep K) (t := D.image (cosRep K)) (fun h hh => Finset.mem_image_of_mem _ hh)]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨h0, -, rfl⟩ := Finset.mem_image.1 hr
  have e2 : ∀ h ∈ D.filter (fun h => cosRep K h = cosRep K h0), u.coeff h • f (g * cosRep K h) = u.coeff h • f (g * cosRep K h0) :=
    fun h hh => by rw [(Finset.mem_filter.1 hh).2]
  rw [Finset.sum_congr rfl e2, ← Finset.sum_smul]
  congr 1
  rw [cosetCoef, Finset.sum_filter, Finset.sum_filter]
  symm
  refine (Finset.sum_subset hD fun h _ hh => by rw [Finsupp.notMem_support_iff.1 hh, ite_self]).trans ?_
  exact Finset.sum_congr rfl fun h _ => by rw [rep_eq_iff]
end tr
section same
variable {Λ Z T T' 𝒢 Γ N : Type} [CommRing Λ] [CommRing Z] [CommRing T] [CommRing T'] [Algebra Λ T] [Algebra Z T']
  [Group 𝒢] [Group Γ] [AddCommGroup N] [Module Λ N] [Module Z N] {K : Subgroup 𝒢}
theorem same_transl (a : (Level.triv Λ K).Act T) (a' : (Level.triv Z K).Act T') (t : T) (t' : T') (c : 𝒢 → ℤ)
    (hc : ∀ g, cosetCoef K (a.op t) g = (c g : Λ) ∧ cosetCoef K (a'.op t') g = (c g : Z))
    (f : 𝒢 → N) (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) (g : 𝒢) :
    transl N (a.op t) f g = transl N (a'.op t') f g := by
  rw [transl_coset K _ f hf _ (Finset.subset_union_left (s₂ := (a'.op t').coeff.support)),
    transl_coset K _ f hf _ (Finset.subset_union_right (s₁ := (a.op t).coeff.support))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [(hc r).1, (hc r).2, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
theorem fn_inv {S T₀ : Type} [CommRing S] [CommRing T₀] [Algebra S T₀] [Module S N] {a₀ : (Level.triv S K).Act T₀}
    (f : Fn a₀ N) (g : 𝒢) (k : 𝒢) (hk : k ∈ K) : f.val (g * k) = f.val g := by
  have := f.2 ⟨k, hk⟩ g
  rw [show ((Level.triv S K).χ ⟨k, hk⟩).val = 1 from rfl, one_smul] at this
  exact this
variable (a : (Level.triv Λ K).Act T) (a' : (Level.triv Z K).Act T')
def trFn (f : Fn a N) : Fn a' N := ⟨f.val, fun k g => by
  show f.val (g * k) = ((Level.triv Z K).χ k).val • f.val g
  rw [show ((Level.triv Z K).χ k).val = 1 from rfl, one_smul]
  exact fn_inv f g k k.2⟩
theorem trFn_val (f : Fn a N) : (trFn a a' f).val = f.val := rfl
def trAdd : Fn a N →+ Fn a' N where
  toFun := trFn a a'
  map_zero' := rfl
  map_add' _ _ := rfl
theorem trAdd_bijective : Function.Bijective (trAdd a a' (N := N)) :=
  ⟨fun f f' h => ArithmeticGroupCohomology.Fn.ext fun g => congrFun (congrArg ArithmeticGroupCohomology.Fn.val h) g,
    fun f => ⟨trFn a' a f, rfl⟩⟩
theorem trAdd_equivariant (ι : Γ →* 𝒢) (ρ : Representation Λ Γ N) (ρ' : Representation Z Γ N) (h : ∀ γ v, ρ γ v = ρ' γ v)
    (γ : Γ) (f : Fn a N) : trAdd a a' (AutomorphicCohomology.coefficientRepresentation a ρ ι γ f) = AutomorphicCohomology.coefficientRepresentation a' ρ' ι γ (trAdd a a' f) :=
  ArithmeticGroupCohomology.Fn.ext fun g => h γ _
theorem trAdd_smul (t : T) (t' : T') (c : 𝒢 → ℤ)
    (hc : ∀ g, cosetCoef K (a.op t) g = (c g : Λ) ∧ cosetCoef K (a'.op t') g = (c g : Z)) (f : Fn a N) :
    trAdd a a' (t • f) = t' • trAdd a a' f :=
  ArithmeticGroupCohomology.Fn.ext fun g => by
    show transl N (a.op t) f.val g = transl N (a'.op t') f.val g
    exact same_transl a a' t t' c hc _ (fn_inv f) g
end same
section repz
variable {Λ Γ N : Type} [CommRing Λ] [Group Γ] [AddCommGroup N] [Module Λ N]
def zmodRepresentation (n : ℕ) [Module (ZMod n) N] (ρ : Representation Λ Γ N) : Representation (ZMod n) Γ N where
  toFun γ := (ρ γ).toAddMonoidHom.toZModLinearMap n
  map_one' := LinearMap.ext fun v => by simp
  map_mul' x y := LinearMap.ext fun v => by simp
theorem zmodRepresentation_apply (n : ℕ) [Module (ZMod n) N] (ρ : Representation Λ Γ N) (γ : Γ) (v : N) : zmodRepresentation n ρ γ v = ρ γ v := rfl
end repz
end CosetRepresentativeChangeOfRing
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Fn transl)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace FunctionMapEquivariance
open CosetRepresentativeChangeOfRing
section fnm
variable {S T 𝒢 Γ X Y : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ]
  [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y] {K : Subgroup 𝒢}
theorem transl_map2 (u : X →ₗ[S] Y) (t : MonoidAlgebra S 𝒢) (f : 𝒢 → X) (g : 𝒢) :
    transl Y t (fun y => u (f y)) g = u (transl X t f g) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]
variable (a : (Level.triv S K).Act T)
def fnMap (u : X →ₗ[S] Y) : Fn a X →ₗ[T] Fn a Y where
  toFun f := ⟨fun g => u (f.val g), fun k g => by
    show u (f.val (g * k)) = ((Level.triv S K).χ k).val • u (f.val g)
    rw [show ((Level.triv S K).χ k).val = 1 from rfl, one_smul, fn_inv f g k k.2]⟩
  map_add' f f' := ArithmeticGroupCohomology.Fn.ext fun g => map_add u _ _
  map_smul' t f := ArithmeticGroupCohomology.Fn.ext fun g => by
    show u (transl X (a.op t) f.val g) = transl Y (a.op t) (fun y => u (f.val y)) g
    rw [transl_map2]
theorem fnMap_val (u : X →ₗ[S] Y) (f : Fn a X) (g : 𝒢) : (fnMap a u f).val g = u (f.val g) := rfl
theorem fnMap_rho (ι : Γ →* 𝒢) (ρX : Representation S Γ X) (ρY : Representation S Γ Y) (u : X →ₗ[S] Y)
    (h : ∀ γ v, u (ρX γ v) = ρY γ (u v)) (γ : Γ) (f : Fn a X) :
    fnMap a u (AutomorphicCohomology.coefficientRepresentation a ρX ι γ f) = AutomorphicCohomology.coefficientRepresentation a ρY ι γ (fnMap a u f) := ArithmeticGroupCohomology.Fn.ext fun g => h γ _
theorem fnMap_inj (u : X →ₗ[S] Y) (hu : Function.Injective u) : Function.Injective (fnMap a u) :=
  fun f f' e => ArithmeticGroupCohomology.Fn.ext fun g => hu (congrArg (fun F : Fn a Y => F.val g) e)
def fnLift (u : Y → X) (f : Fn a Y) : Fn a X := ⟨fun g => u (f.val g), fun k g => by
    show u (f.val (g * k)) = ((Level.triv S K).χ k).val • u (f.val g)
    rw [show ((Level.triv S K).χ k).val = 1 from rfl, one_smul, fn_inv f g k k.2]⟩
theorem fnMap_surj (u : X →ₗ[S] Y) (hu : Function.Surjective u) : Function.Surjective (fnMap a u) :=
  fun f => ⟨fnLift a (Function.surjInv hu) f, ArithmeticGroupCohomology.Fn.ext fun g => Function.surjInv_eq hu _⟩
theorem fnMap_comp_zero {Z : Type} [AddCommGroup Z] [Module S Z] (u : X →ₗ[S] Y) (u' : Y →ₗ[S] Z)
    (h : ∀ x, u' (u x) = 0) (f : Fn a X) : fnMap a u' (fnMap a u f) = 0 := ArithmeticGroupCohomology.Fn.ext fun g => h _
theorem fnMap_exact {Z : Type} [AddCommGroup Z] [Module S Z] (u : X →ₗ[S] Y) (u' : Y →ₗ[S] Z)
    (h : ∀ y, u' y = 0 → ∃ x, u x = y) (f : Fn a Y) (hf : fnMap a u' f = 0) : ∃ e, fnMap a u e = f := by
  refine ⟨fnLift a (Function.invFun u) f, ArithmeticGroupCohomology.Fn.ext fun g => ?_⟩
  show u (Function.invFun u (f.val g)) = f.val g
  exact Function.invFun_eq (h _ (congrArg (fun F : Fn a Z => F.val g) hf))
end fnm
section coi
variable {S Γ : Type} [CommRing S] [Group Γ] (Γ'' : Subgroup Γ) [Γ''.Normal] (J : Type)
def cosetFunctionRepresentation : Representation S Γ (J → (Γ ⧸ Γ'') → S) where
  toFun γ :=
    { toFun := fun φ j x => φ j (x * (γ : Γ ⧸ Γ''))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun φ => by funext j x; simp
  map_mul' γ δ := LinearMap.ext fun φ => by funext j x; simp [mul_assoc]
theorem cosetFunctionRepresentation_apply (γ : Γ) (φ : J → (Γ ⧸ Γ'') → S) (j : J) (x : Γ ⧸ Γ'') :
    cosetFunctionRepresentation (S := S) Γ'' J γ φ j x = φ j (x * (γ : Γ ⧸ Γ'')) := rfl
theorem cosetFunctionRepresentation_apply_of_mem (γ : Γ) (hγ : γ ∈ Γ'') (φ : J → (Γ ⧸ Γ'') → S) : cosetFunctionRepresentation (S := S) Γ'' J γ φ = φ := by
  funext j x
  rw [cosetFunctionRepresentation_apply, (QuotientGroup.eq_one_iff γ).2 hγ, mul_one]
end coi
end FunctionMapEquivariance
end IntegralDuality
namespace IntegralDuality
namespace FunctionMapEquivariance
open InhomogeneousDimensionShift CosetRepresentativeChangeOfRing FunctionMapEquivariance
variable {S T 𝒢 Γ : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}
  (a : (Level.triv S K).Act T) (ι : Γ →* 𝒢) (Γ'' : Subgroup Γ) [Γ''.Normal] (J : Type)
abbrev coefA0 : Rep T Γ'' := ArithmeticGroupCohomology.coef a S (ι.comp Γ''.subtype)
abbrev coinducedFunctionModule : Submodule T (Γ → Fn a S) := Representation.coindV Γ''.subtype (coefA0 a ι Γ'').ρ
variable {a ι Γ'' J}
def shapiroComponent (f : Fn a (J → (Γ ⧸ Γ'') → S)) (j : J) (γ : Γ) : Fn a S :=
  ⟨fun g => f.val ((ι γ)⁻¹ * g) j (γ : Γ ⧸ Γ''), fun k g => by
    show f.val ((ι γ)⁻¹ * (g * k)) j _ = ((Level.triv S K).χ k).val • f.val ((ι γ)⁻¹ * g) j _
    rw [show ((Level.triv S K).χ k).val = 1 from rfl, one_smul, ← mul_assoc, fn_inv f _ k k.2]⟩
theorem shapiroComponent_mem (f : Fn a (J → (Γ ⧸ Γ'') → S)) (j : J) : shapiroComponent (ι := ι) f j ∈ coinducedFunctionModule a ι Γ'' := by
  intro h x
  refine ArithmeticGroupCohomology.Fn.ext fun g => ?_
  show f.val ((ι (h.1 * x))⁻¹ * g) j ((h.1 * x : Γ) : Γ ⧸ Γ'') = f.val ((ι x)⁻¹ * ((ι h.1)⁻¹ * g)) j (x : Γ ⧸ Γ'')
  rw [map_mul, mul_inv_rev, mul_assoc, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff h.1).2 h.2, one_mul]
variable (a ι Γ'' J)
def shapiroAddHom : Fn a (J → (Γ ⧸ Γ'') → S) →+ (J → coinducedFunctionModule a ι Γ'') where
  toFun f j := ⟨shapiroComponent f j, shapiroComponent_mem f j⟩
  map_zero' := rfl
  map_add' _ _ := rfl
def shapiroInverse (F : J → coinducedFunctionModule a ι Γ'') : Fn a (J → (Γ ⧸ Γ'') → S) :=
  ⟨fun g (j : J) (x : Γ ⧸ Γ'') => ((F j).val x.out).val (ι x.out * g), fun k g => by
    show (fun (j : J) (x : Γ ⧸ Γ'') => ((F j).val x.out).val (ι x.out * (g * k))) =
      ((Level.triv S K).χ k).val • fun (j : J) (x : Γ ⧸ Γ'') => ((F j).val x.out).val (ι x.out * g)
    rw [show ((Level.triv S K).χ k).val = 1 from rfl, one_smul]
    funext j x
    rw [← mul_assoc]
    exact fn_inv (a₀ := a) ((F j).val x.out : Fn a S) _ k k.2⟩
theorem psi_phi (f : Fn a (J → (Γ ⧸ Γ'') → S)) : shapiroInverse a ι Γ'' J (shapiroAddHom a ι Γ'' J f) = f := by
  refine ArithmeticGroupCohomology.Fn.ext fun g => funext fun j => funext fun x => ?_
  show f.val ((ι x.out)⁻¹ * (ι x.out * g)) j (x.out : Γ ⧸ Γ'') = f.val g j x
  rw [inv_mul_cancel_left, QuotientGroup.out_eq']
theorem phi_psi (F : J → coinducedFunctionModule a ι Γ'') : shapiroAddHom a ι Γ'' J (shapiroInverse a ι Γ'' J F) = F := by
  funext j
  refine Subtype.ext (funext fun γ => ArithmeticGroupCohomology.Fn.ext fun g => ?_)
  show ((F j).val (γ : Γ ⧸ Γ'').out).val (ι (γ : Γ ⧸ Γ'').out * ((ι γ)⁻¹ * g)) = ((F j).val γ).val g
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul Γ'' γ
  rw [hh]
  have hm : γ * h * γ⁻¹ ∈ Γ'' := Subgroup.Normal.conj_mem inferInstance _ h.2 γ
  have e := (F j).2 ⟨_, hm⟩ γ
  have e2 : Γ''.subtype ⟨γ * h * γ⁻¹, hm⟩ * γ = γ * h := by simp
  rw [e2] at e
  rw [e]
  show ((F j).val γ).val ((ι (γ * h * γ⁻¹))⁻¹ * (ι (γ * h) * ((ι γ)⁻¹ * g))) = _
  congr 1
  simp [mul_assoc]
theorem phi_bij : Function.Bijective (shapiroAddHom a ι Γ'' J) :=
  ⟨Function.LeftInverse.injective (g := shapiroInverse a ι Γ'' J) (psi_phi a ι Γ'' J),
    Function.RightInverse.surjective (g := shapiroInverse a ι Γ'' J) (phi_psi a ι Γ'' J)⟩
theorem phi_rho (γ' : Γ) (f : Fn a (J → (Γ ⧸ Γ'') → S)) (j : J) :
    shapiroAddHom a ι Γ'' J (AutomorphicCohomology.coefficientRepresentation a (cosetFunctionRepresentation Γ'' J) ι γ' f) j =
      Representation.coind Γ''.subtype (coefA0 a ι Γ'').ρ γ' (shapiroAddHom a ι Γ'' J f j) := by
  refine Subtype.ext (funext fun γ => ArithmeticGroupCohomology.Fn.ext fun g => ?_)
  show f.val ((ι γ')⁻¹ * ((ι γ)⁻¹ * g)) j ((γ : Γ ⧸ Γ'') * (γ' : Γ ⧸ Γ'')) =
    f.val ((ι (γ * γ'))⁻¹ * g) j ((γ * γ' : Γ) : Γ ⧸ Γ'')
  rw [map_mul, mul_inv_rev, mul_assoc, QuotientGroup.mk_mul]
theorem phi_smul (t : T) (f : Fn a (J → (Γ ⧸ Γ'') → S)) : shapiroAddHom a ι Γ'' J (t • f) = t • shapiroAddHom a ι Γ'' J f := by
  funext j
  refine Subtype.ext (funext fun γ => ArithmeticGroupCohomology.Fn.ext fun g => ?_)
  let u : (J → (Γ ⧸ Γ'') → S) →ₗ[S] S :=
    (LinearMap.proj (R := S) (φ := fun _ : Γ ⧸ Γ'' => S) (γ : Γ ⧸ Γ'')).comp
      (LinearMap.proj (R := S) (φ := fun _ : J => (Γ ⧸ Γ'') → S) j)
  have := transl_map2 u (a.op t) (fun g' => f.val ((ι γ)⁻¹ * g')) g
  rw [ArithmeticGroupCohomology.transl_left] at this
  exact this.symm
end FunctionMapEquivariance
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Fn transl)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace DualEmbeddingDimensionShift
open InhomogeneousDimensionShift CosetRepresentativeChangeOfRing FunctionMapEquivariance
section sepZ
variable (n : ℕ) [NeZero n]
def zmodToRatAddCircle₂ : ZMod n →+ AddCircle (1 : ℚ) :=
  ZMod.lift n ⟨zmultiplesHom _ (((1 : ℚ) / n : ℚ) : AddCircle (1 : ℚ)), by
    rw [zmultiplesHom_apply, ← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast,
      mul_one_div_cancel (Nat.cast_ne_zero.2 (NeZero.ne n)), AddCircle.coe_period]⟩
theorem eps_int (z : ℤ) : zmodToRatAddCircle₂ n z = (((z : ℚ) / n : ℚ) : AddCircle (1 : ℚ)) := by
  rw [zmodToRatAddCircle₂, ZMod.lift_coe]
  show z • (((1 : ℚ) / n : ℚ) : AddCircle (1 : ℚ)) = _
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_one_div]
theorem eps_inj : Function.Injective (zmodToRatAddCircle₂ n) := by
  rw [injective_iff_map_eq_zero]
  intro m hm
  have hv := ZMod.val_lt m
  rw [← ZMod.natCast_zmod_val m, ← Int.cast_natCast, eps_int, AddCircle.coe_eq_zero_iff] at hm
  obtain ⟨z, hz⟩ := hm
  rw [zsmul_eq_mul, mul_one, eq_div_iff (by exact_mod_cast NeZero.ne n)] at hz
  have hz' : z * (n : ℤ) = (m.val : ℤ) := by exact_mod_cast hz
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hv' : (m.val : ℤ) < n := by exact_mod_cast hv
  have h0 : z = 0 := by
    rcases lt_trichotomy z 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  rw [h0, zero_mul] at hz'
  rw [← ZMod.val_eq_zero]
  exact_mod_cast hz'.symm
theorem eps_range (y : AddCircle (1 : ℚ)) (hy : n • y = 0) : ∃ m, zmodToRatAddCircle₂ n m = y := by
  induction y using QuotientAddGroup.induction_on with
  | H x =>
    have hy' : ((n • x : ℚ) : AddCircle (1 : ℚ)) = 0 := by rw [AddCircle.coe_nsmul]; exact hy
    rw [AddCircle.coe_eq_zero_iff] at hy'
    obtain ⟨z, hz⟩ := hy'
    refine ⟨z, ?_⟩
    rw [eps_int]
    congr 1
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hz
    rw [hz]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne n)
theorem exists_dual_zmod_apply_ne_zero {X : Type} [AddCommGroup X] [Module (ZMod n) X] (v : X) (hv : v ≠ 0) :
    ∃ χ : Module.Dual (ZMod n) X, χ v ≠ 0 := by
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hv
  have hn : ∀ x, n • c x = 0 := fun x => by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul, map_zero]
  have hf : ∀ x, zmodToRatAddCircle₂ n (Function.invFun (zmodToRatAddCircle₂ n) (c x)) = c x := fun x => Function.invFun_eq (eps_range n _ (hn x))
  let χ : X →+ ZMod n :=
    { toFun := fun x => Function.invFun (zmodToRatAddCircle₂ n) (c x)
      map_zero' := eps_inj n (by rw [hf, map_zero, map_zero])
      map_add' := fun x y => eps_inj n (by rw [hf, map_add (zmodToRatAddCircle₂ n), hf, hf, map_add c]) }
  refine ⟨χ.toZModLinearMap n, fun h => hc ?_⟩
  have h' : Function.invFun (zmodToRatAddCircle₂ n) (c v) = 0 := h
  rw [← hf, h', map_zero]
end sepZ
section embQ
variable {S Γ X : Type} [CommRing S] [Group Γ] (Γ'' : Subgroup Γ) [Γ''.Normal] [AddCommGroup X] [Module S X]
  (ρX : Representation S Γ X)
theorem rho_mk (htr : ∀ γ ∈ Γ'', ∀ v, ρX γ v = v) {x y : Γ} (h : (x : Γ ⧸ Γ'') = y) (v : X) :
    ρX x v = ρX y v := by
  rw [QuotientGroup.eq] at h
  rw [show y = x * (x⁻¹ * y) by group, map_mul, Module.End.mul_apply, htr _ h]
def dualCosetEmbedding : X →ₗ[S] (Module.Dual S X → (Γ ⧸ Γ'') → S) where
  toFun v χ x := χ (ρX x.out v)
  map_add' v w := by funext χ x; simp
  map_smul' s v := by funext χ x; simp
theorem emb_rho (htr : ∀ γ ∈ Γ'', ∀ v, ρX γ v = v) (γ : Γ) (v : X) :
    dualCosetEmbedding Γ'' ρX (ρX γ v) = cosetFunctionRepresentation Γ'' _ γ (dualCosetEmbedding Γ'' ρX v) := by
  funext χ x
  show χ (ρX x.out (ρX γ v)) = χ (ρX (x * (γ : Γ ⧸ Γ'')).out v)
  rw [← Module.End.mul_apply, ← map_mul]
  congr 1
  exact rho_mk Γ'' ρX htr (by rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']) v
theorem emb_inj (hsep : ∀ v : X, v ≠ 0 → ∃ χ : Module.Dual S X, χ v ≠ 0) : Function.Injective (dualCosetEmbedding Γ'' ρX) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  by_contra hne
  have hne' : ρX (1 : Γ ⧸ Γ'').out v ≠ 0 := fun h => hne (by
    have := congrArg (ρX ((1 : Γ ⧸ Γ'').out)⁻¹) h
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, map_zero] at this)
  obtain ⟨χ, hχ⟩ := hsep _ hne'
  exact hχ (congrFun (congrFun hv χ) 1)
theorem emb_inv (htr : ∀ γ ∈ Γ'', ∀ v, ρX γ v = v) (γ : Γ) :
    LinearMap.range (dualCosetEmbedding Γ'' ρX) ≤ (LinearMap.range (dualCosetEmbedding Γ'' ρX)).comap (cosetFunctionRepresentation Γ'' _ γ) := by
  rintro _ ⟨v, rfl⟩
  exact ⟨ρX γ v, emb_rho Γ'' ρX htr γ v⟩
abbrev dualCosetQuotientRep (htr : ∀ γ ∈ Γ'', ∀ v, ρX γ v = v) :=
  (cosetFunctionRepresentation (S := S) Γ'' (Module.Dual S X)).quotient (LinearMap.range (dualCosetEmbedding Γ'' ρX)) (emb_inv Γ'' ρX htr)
theorem dualCosetQuotientRep_mkQ (htr : ∀ γ ∈ Γ'', ∀ v, ρX γ v = v) (γ : Γ) (y : Module.Dual S X → (Γ ⧸ Γ'') → S) :
    dualCosetQuotientRep Γ'' ρX htr γ ((LinearMap.range (dualCosetEmbedding Γ'' ρX)).mkQ y) = (LinearMap.range (dualCosetEmbedding Γ'' ρX)).mkQ (cosetFunctionRepresentation Γ'' _ γ y) :=
  rfl
theorem dualCosetQuotientRep_apply_of_mem (htr : ∀ γ ∈ Γ'', ∀ v, ρX γ v = v) (γ : Γ) (hγ : γ ∈ Γ'') (v) : dualCosetQuotientRep Γ'' ρX htr γ v = v := by
  induction v using Submodule.Quotient.induction_on with
  | H y =>
    have := dualCosetQuotientRep_mkQ Γ'' ρX htr γ y
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, cosetFunctionRepresentation_apply_of_mem Γ'' _ γ hγ] at this
    exact this
end embQ
section shap
variable {S T 𝒢 Γ V W : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}
  (a : (Level.triv S K).Act T) (ι : Γ →* 𝒢) (Γ'' : Subgroup Γ) [Γ''.Normal] (J : Type)
theorem mem_cochainCohomologyAnnihilator_coinduced (b : ℕ) (s : T) (hs : ∀ x : groupCohomology (coefA0 a ι Γ'') b, s • x = 0) :
    s ∈ cochainCohomologyAnnihilator (AutomorphicCohomology.coefficientRepresentation a (cosetFunctionRepresentation (S := S) Γ'' J) ι) b := by
  have h1 : ∀ x : groupCohomology (Rep.coind Γ''.subtype (coefA0 a ι Γ'')) b, s • x = 0 := fun x => by
    let L := (groupCohomology.coindIso (coefA0 a ι Γ'') b).toLinearEquiv
    rw [← L.symm_apply_apply x, ← map_smul, hs, map_zero]
  have h2 := (kills_iff _ b s).1 h1
  let rP : Γ → (J → coinducedFunctionModule a ι Γ'') →+ (J → coinducedFunctionModule a ι Γ'') := fun γ =>
    AddMonoidHom.pi fun j => ((Representation.coind Γ''.subtype (coefA0 a ι Γ'').ρ) γ).toAddMonoidHom.comp
      (Pi.evalAddMonoidHom _ j)
  have h3 := killsCochainCohomology_pi (fun _ : J => coinducedFunctionModule a ι Γ'') (fun _ => repAdditiveMaps (Representation.coind Γ''.subtype (coefA0 a ι Γ'').ρ))
    (fun _ v => s • v) rP (fun w => s • w) (fun _ _ _ => rfl) (fun _ _ => rfl) b (fun _ => h2)
  exact killsCochainCohomology_of_bijective _ rP _ _ (shapiroAddHom a ι Γ'' J) (phi_bij a ι Γ'' J) (fun γ f => funext fun j => phi_rho a ι Γ'' J γ f j)
    (phi_smul a ι Γ'' J s) b h3
end shap
section sh0
variable {R Γ V W : Type} [CommRing R] [Group Γ] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
theorem shift0 (ρV : Representation R Γ V) (ρW : Representation R Γ W) (i : V →ₗ[R] W) (hi : Function.Injective i)
    (hiρ : ∀ γ v, i (ρV γ v) = ρW γ (i v)) (s : R) (hW : s ∈ cochainCohomologyAnnihilator ρW 0) : s ∈ cochainCohomologyAnnihilator ρV 0 := by
  intro z hz g
  have hz' : inhomogeneousDifferential (repAdditiveMaps ρW) 0 (fun g => i (z g)) = 0 := by
    rw [← linearMap_inhomogeneousDifferential ρV ρW i hiρ, hz]; funext g; simp
  have : s • i (z g) = 0 := hW _ hz' g
  show s • z g = 0
  rw [← map_smul] at this
  exact (injective_iff_map_eq_zero i).1 hi _ this
end sh0
end DualEmbeddingDimensionShift
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Fn transl cosetCoef)
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace InductiveVanishingProduct
open InhomogeneousDimensionShift CosetRepresentativeChangeOfRing FunctionMapEquivariance DualEmbeddingDimensionShift
variable {T' 𝒢 Γ : Type} [CommRing T'] [Group 𝒢] [Group Γ] {K : Subgroup 𝒢} (n : ℕ) [NeZero n]
  [Algebra (ZMod n) T'] (a' : (Level.triv (ZMod n) K).Act T') (ι : Γ →* 𝒢) (Γ'' : Subgroup Γ) [Γ''.Normal]
  (I' : Ideal T')
theorem van_ind (q : ℕ) (hyp : ∀ b ≤ q, ∀ s ∈ I', ∀ x : groupCohomology (coefA0 a' ι Γ'') b, s • x = 0) :
    ∀ b ≤ q, ∀ (X : Type) [AddCommGroup X] [Module (ZMod n) X] (ρX : Representation (ZMod n) Γ X),
      (∀ γ ∈ Γ'', ∀ v, ρX γ v = v) → I' ^ (b + 1) ≤ cochainCohomologyAnnihilator (AutomorphicCohomology.coefficientRepresentation a' ρX ι) b := by
  intro b
  induction b with
  | zero =>
    intro _ X _ _ ρX htr s hs
    rw [zero_add, pow_one] at hs
    exact shift0 _ _ (fnMap a' (dualCosetEmbedding Γ'' ρX)) (fnMap_inj a' _ (emb_inj Γ'' ρX fun v hv => exists_dual_zmod_apply_ne_zero n v hv))
      (fnMap_rho a' ι ρX _ _ (emb_rho Γ'' ρX htr)) s (mem_cochainCohomologyAnnihilator_coinduced a' ι Γ'' _ 0 s (hyp 0 (Nat.zero_le _) s hs))
  | succ b ih =>
    intro hb X _ _ ρX htr
    rw [pow_succ]
    refine Ideal.mul_le.2 fun t ht s hs => ?_
    have hU := ih (by omega) _ (dualCosetQuotientRep Γ'' ρX htr) (dualCosetQuotientRep_apply_of_mem Γ'' ρX htr) ht
    exact shift _ (AutomorphicCohomology.coefficientRepresentation a' (cosetFunctionRepresentation Γ'' (Module.Dual (ZMod n) X)) ι) _ (fnMap a' (dualCosetEmbedding Γ'' ρX))
      (fnMap a' (LinearMap.range (dualCosetEmbedding Γ'' ρX)).mkQ)
      (fnMap_inj a' _ (emb_inj Γ'' ρX fun v hv => exists_dual_zmod_apply_ne_zero n v hv))
      (fnMap_surj a' _ (LinearMap.range (dualCosetEmbedding Γ'' ρX)).mkQ_surjective)
      (fnMap_comp_zero a' _ _ fun v => (Submodule.Quotient.mk_eq_zero _).2 ⟨v, rfl⟩)
      (fnMap_exact a' _ _ fun y hy => (Submodule.Quotient.mk_eq_zero _).1 hy)
      (fnMap_rho a' ι ρX _ _ (emb_rho Γ'' ρX htr))
      (fnMap_rho a' ι _ _ _ fun γ y => (dualCosetQuotientRep_mkQ Γ'' ρX htr γ y).symm) s t b
      (mem_cochainCohomologyAnnihilator_coinduced a' ι Γ'' _ (b + 1) s (hyp (b + 1) hb s hs)) hU
end InductiveVanishingProduct
end IntegralDuality
namespace IntegralDuality
namespace InductiveVanishingProduct
open InhomogeneousDimensionShift CosetRepresentativeChangeOfRing FunctionMapEquivariance DualEmbeddingDimensionShift
theorem prod_act {Λ Z T T' 𝒢 N : Type} [CommRing Λ] [CommRing Z] [CommRing T] [CommRing T'] [Algebra Λ T]
    [Algebra Z T'] [Group 𝒢] [AddCommGroup N] [Module Λ N] [Module Z N] {K : Subgroup 𝒢}
    (a : (Level.triv Λ K).Act T) (a' : (Level.triv Z K).Act T') (G : Set T) (I' : Ideal T')
    (h : SameOp a a' G I' false) :
    ∀ m, ∀ x ∈ G ^ m, ∃ x' ∈ I' ^ m, ∀ f : Fn a N, trAdd (N := N) a a' (x • f) = x' • trAdd (N := N) a a' f := by
  intro m
  induction m with
  | zero =>
    intro x hx
    rw [pow_zero, Set.mem_one] at hx
    subst hx
    exact ⟨1, by simp, fun f => by rw [one_smul, one_smul]⟩
  | succ m ih =>
    intro x hx
    rw [pow_succ, Set.mem_mul] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨y', hy', hya⟩ := ih y hy
    obtain ⟨z', hz', c, hc⟩ := h z hz
    refine ⟨y' * z', by rw [pow_succ]; exact Ideal.mul_mem_mul hy' hz', fun f => ?_⟩
    rw [mul_smul, mul_smul, hya, trAdd_smul a a' z z' c (fun g => ⟨(hc g).1, by simpa using (hc g).2⟩)]
theorem main (n : ℕ) [NeZero n] {Λ T T' Γ 𝒢 N : Type} [CommRing Λ] [CommRing T] [CommRing T'] [Algebra Λ T]
    [Algebra (ZMod n) T'] [Group Γ] [Group 𝒢] [AddCommGroup N] [Module Λ N] [Module (ZMod n) N] {K : Subgroup 𝒢}
    (a : (Level.triv Λ K).Act T) (a' : (Level.triv (ZMod n) K).Act T') (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢)
    (Γ'' : Subgroup Γ) [Γ''.Normal] (G : Set T) (I' : Ideal T') (q : ℕ) (htr : ∀ γ ∈ Γ'', ∀ v, ρ γ v = v)
    (hsame : SameOp a a' G I' false)
    (hkill : ∀ b ≤ q, ∀ s ∈ I', ∀ x : groupCohomology (coefA0 a' ι Γ'') b, s • x = 0) (b : ℕ) (hb : b ≤ q) :
    Ideal.span G ^ (b + 1) ≤ cochainCohomologyAnnihilator (AutomorphicCohomology.coefficientRepresentation a ρ ι) b := by
  have hZ := van_ind n a' ι Γ'' I' q hkill b hb N (zmodRepresentation n ρ) (fun γ hγ v => htr γ hγ v)
  rw [Ideal.span, Submodule.span_pow, Submodule.span_le]
  intro x hx
  obtain ⟨x', hx', hact⟩ := prod_act (N := N) a a' G I' hsame (b + 1) x hx
  exact killsCochainCohomology_of_bijective _ _ _ _ (trAdd a a') (trAdd_bijective a a')
    (fun γ f => trAdd_equivariant a a' ι ρ (zmodRepresentation n ρ) (fun _ _ => rfl) γ f) hact b (hZ hx')
end InductiveVanishingProduct
open InhomogeneousDimensionShift InductiveVanishingProduct in
theorem vanH : TorsionCoefficientVanishing₂ := by
  intro Λ T Γ 𝒢 N _ _ _ _ _ _ _ K a ρ ι p k q Γ'' T' _ _ a' G I' hN hfin htr hp htor hsame hkill b hb
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne'⟩
  let _ : Module (ZMod (p ^ k)) N := AddCommGroup.zmodModule htor
  exact fun s hs => (kills_iff (AutomorphicCohomology.coefficientModule a ρ ι) b s).2
    (main (p ^ k) a a' ρ ι Γ'' G I' q htr hsame (fun b hb s hs x => hkill b hb s hs x) b hb hs)
end IntegralDuality
end
end
