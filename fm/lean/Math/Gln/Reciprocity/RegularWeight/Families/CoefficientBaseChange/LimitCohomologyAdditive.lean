import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.TorsionAndRegularity

open ChangeOfWeight Classicality Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace LimitCohomologyAdditive
section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ} {T T' T'' : ComplexTower₂ R}
theorem ultraproductCohomologyMap_comp {i i' i'' : ℕ} (f : ∀ n, NonnegCochainMap (T.X n i) (T'.X n i')) (g : ∀ n, NonnegCochainMap (T'.X n i') (T''.X n i''))
    (h : ∀ n, NonnegCochainMap (T.X n i) (T''.X n i'')) (j : ℕ) (e : ∀ n v, (h n).f j v = (g n).f j ((f n).f j v)) (x : T.UltraproductCohomology₂ U j i) :
    upH U h j x = upH U g j (upH U f j x) := by
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    refine congrArg Submodule.Quotient.mk (funext fun n => ?_)
    show hm (h n) j (v n) = hm (g n) j (hm (f n) j (v n))
    rw [cohomologyMap_comp₅]
    exact cohomologyMap_congr₃ _ _ j (e n) _
theorem ultraproductCohomologyMap_add {i i' : ℕ} (f g h : ∀ n, NonnegCochainMap (T.X n i) (T'.X n i')) (j : ℕ)
    (e : ∀ n v, (h n).f j v = (f n).f j v + (g n).f j v) (x : T.UltraproductCohomology₂ U j i) : upH U h j x = upH U f j x + upH U g j x := by
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    refine (congrArg Submodule.Quotient.mk (funext fun n => ?_)).trans (Submodule.Quotient.mk_add _)
    show hm (h n) j (v n) = hm (f n) j (v n) + hm (g n) j (v n)
    induction v n using Submodule.Quotient.induction_on with
    | H w => exact (congrArg Submodule.Quotient.mk (Subtype.ext (e n w))).trans (Submodule.Quotient.mk_add _)
end
section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
  (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
def cmp (n : ℕ) {a b : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom a b) : NonnegCochainMap (cyC 𝒜 ℬ (indRep P (𝒳.F n) a)) (cyC 𝒜 ℬ (indRep P (𝒳.F n) b)) :=
  coefficientChangeMap 𝒜 ℬ (indMap P (𝒳.F n) φ)
def cochainValue {n : ℕ} {a : FiniteCoefficientModule A P.Δ} {j : ℕ} (v : (cyC 𝒜 ℬ (indRep P (𝒳.F n) a)).X j) (y : Fin (j + 1) → Γ × Y) (g : 𝒢) :
    FX P (𝒳.F n) a := (show IndS P (𝒳.F n) a from v.1 y).1 g
theorem val_ext {n : ℕ} {a : FiniteCoefficientModule A P.Δ} {j : ℕ} (v w : (cyC 𝒜 ℬ (indRep P (𝒳.F n) a)).X j)
    (h : ∀ y g, cochainValue 𝒳 P 𝒜 ℬ v y g = cochainValue 𝒳 P 𝒜 ℬ w y g) : v = w :=
  Subtype.ext (funext fun y => Subtype.ext (funext fun g => h y g))
theorem cmp_val (n : ℕ) {a b : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom a b) (j : ℕ) (v) (y) (g) :
    cochainValue 𝒳 P 𝒜 ℬ ((cmp 𝒳 P 𝒜 ℬ n φ).f j v) y g = fm (𝒳.F n) φ.1 (cochainValue 𝒳 P 𝒜 ℬ v y g) := by
  unfold cochainValue
  by_cases hy : 𝒜.fr.mem (Set.range y)
  · exact congrArg (fun t : IndS P (𝒳.F n) b => t.1 g) (if_pos hy)
  · refine (congrArg (fun t : IndS P (𝒳.F n) b => t.1 g) (if_neg hy)).trans ?_
    rw [v.2.2 y (Or.inl hy)]
    exact (map_zero _).symm
theorem cmp_comp (n : ℕ) {a b c : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom a b) (ψ : FiniteCoefficientModule.Hom b c) (χ : FiniteCoefficientModule.Hom a c) (e : ∀ v, χ.1 v = ψ.1 (φ.1 v))
    (j : ℕ) (v) : (cmp 𝒳 P 𝒜 ℬ n χ).f j v = (cmp 𝒳 P 𝒜 ℬ n ψ).f j ((cmp 𝒳 P 𝒜 ℬ n φ).f j v) :=
  val_ext 𝒳 P 𝒜 ℬ _ _ fun y g => by
    rw [cmp_val, cmp_val, cmp_val, functorMap_comp₂, show χ.1 = ψ.1 ∘ₗ φ.1 from LinearMap.ext e]
theorem functorMap_add (n : ℕ) {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (φ ψ : M →ₗ[A] N) (v) :
    fm (𝒳.F n) (φ + ψ) v = fm (𝒳.F n) φ v + fm (𝒳.F n) ψ v := by
  have := 𝒳.add n
  unfold fm
  rw [ModuleCat.ofHom_add, CategoryTheory.Functor.map_add]
  rfl
theorem cmp_add (n : ℕ) {a b : FiniteCoefficientModule A P.Δ} (φ ψ χ : FiniteCoefficientModule.Hom a b) (e : ∀ v, χ.1 v = φ.1 v + ψ.1 v)
    (j : ℕ) (v) : (cmp 𝒳 P 𝒜 ℬ n χ).f j v = (cmp 𝒳 P 𝒜 ℬ n φ).f j v + (cmp 𝒳 P 𝒜 ℬ n ψ).f j v :=
  val_ext 𝒳 P 𝒜 ℬ _ _ fun y g => by
    refine Eq.trans ?_ (show cochainValue 𝒳 P 𝒜 ℬ ((cmp 𝒳 P 𝒜 ℬ n φ).f j v) y g + cochainValue 𝒳 P 𝒜 ℬ ((cmp 𝒳 P 𝒜 ℬ n ψ).f j v) y g = _ from rfl)
    rw [cmp_val, cmp_val, cmp_val, show χ.1 = φ.1 + ψ.1 from LinearMap.ext e, functorMap_add]
variable {P}
def finiteQuotientMap {M N : ProfiniteCoefficientModule A P.Δ} (f : ProfiniteCoefficientModule.Hom M N) {k i : ℕ} (h : M.F k ≤ (N.F i).comap f.1) : FiniteCoefficientModule.Hom (M.q k) (N.q i) :=
  ⟨Submodule.mapQ _ _ f.1 h, fun δ v => by
    induction v using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (f.2.1 δ v)⟩
theorem ex_tau {M N : ProfiniteCoefficientModule A P.Δ} (f : ProfiniteCoefficientModule.Hom M N) : ∃ τ : ℕ → ℕ, Monotone τ ∧ (∀ i, i ≤ τ i) ∧ ∀ i, M.F (τ i) ≤ (N.F i).comap f.1 := by
  choose k hk using f.2.2
  refine ⟨fun i => i + (Finset.range (i + 1)).sup k, fun i i' h => ?_, fun i => Nat.le_add_right _ _, fun i v hv => ?_⟩
  · exact Nat.add_le_add h (Finset.sup_mono (Finset.range_mono (by omega)))
  · exact hk i v (M.anti ((Finset.le_sup (f := k) (Finset.self_mem_range_succ i)).trans (Nat.le_add_left _ _)) hv)
abbrev LimitCohomology (M : ProfiniteCoefficientModule A P.Δ) (j : ℕ) : Type := (𝒳.cy P 𝒜 ℬ M).L U j
theorem hom_val {M N : ProfiniteCoefficientModule A P.Δ} (f : ProfiniteCoefficientModule.Hom M N) (τ : ℕ → ℕ) (hτ h) (j : ℕ) (x : LimitCohomology 𝒳 𝒜 ℬ M j) (i k : ℕ)
    (hk : M.F k ≤ (N.F i).comap f.1) : ((𝒳.hom P 𝒜 ℬ (M := M) (N := N) f.1 f.2.1 τ hτ h).lm U j x).1 i =
      upH U (T := 𝒳.cy P 𝒜 ℬ M) (T' := 𝒳.cy P 𝒜 ℬ N) (fun n => cmp 𝒳 P 𝒜 ℬ n (finiteQuotientMap f hk)) j (x.1 k) := by
  have key : ∀ k (hk : M.F k ≤ (N.F i).comap f.1) k' (hh : k ≤ k'),
      upH U (T := 𝒳.cy P 𝒜 ℬ M) (T' := 𝒳.cy P 𝒜 ℬ N) (fun n => cmp 𝒳 P 𝒜 ℬ n (finiteQuotientMap f hk)) j (x.1 k) =
      upH U (T := 𝒳.cy P 𝒜 ℬ M) (T' := 𝒳.cy P 𝒜 ℬ N) (fun n => cmp 𝒳 P 𝒜 ℬ n (finiteQuotientMap f ((M.anti hh).trans hk))) j (x.1 k') := by
    intro k hk k' hh
    rw [← x.2 k k' hh]
    refine (ultraproductCohomologyMap_comp (T := 𝒳.cy P 𝒜 ℬ M) (T' := 𝒳.cy P 𝒜 ℬ M) (T'' := 𝒳.cy P 𝒜 ℬ N) _ _ _ j (fun n v => ?_) _).symm
    refine cmp_comp 𝒳 P 𝒜 ℬ n (quotientTransition M hh) _ _ (fun w => ?_) j v
    induction w using Submodule.Quotient.induction_on; rfl
  exact (key (τ i) (h i) _ (le_max_left _ k)).trans (key k hk _ (le_max_right _ _)).symm
def hmL {M N : ProfiniteCoefficientModule A P.Δ} (f : ProfiniteCoefficientModule.Hom M N) (j : ℕ) : LimitCohomology 𝒳 𝒜 ℬ M j →ₗ[∀ n, MvPolynomial σ (R n)] LimitCohomology 𝒳 𝒜 ℬ N j :=
  (𝒳.hom P 𝒜 ℬ (M := M) (N := N) f.1 f.2.1 _ (ex_tau f).choose_spec.1 (ex_tau f).choose_spec.2.2).lm U j
theorem limitCohomologyMap_val {M N : ProfiniteCoefficientModule A P.Δ} (f : ProfiniteCoefficientModule.Hom M N) (j : ℕ) (x : LimitCohomology 𝒳 𝒜 ℬ M j) (i k : ℕ)
    (hk : M.F k ≤ (N.F i).comap f.1) : (hmL 𝒳 𝒜 ℬ f j x).1 i =
      upH U (T := 𝒳.cy P 𝒜 ℬ M) (T' := 𝒳.cy P 𝒜 ℬ N) (fun n => cmp 𝒳 P 𝒜 ℬ n (finiteQuotientMap f hk)) j (x.1 k) :=
  hom_val 𝒳 𝒜 ℬ f _ _ _ j x i k hk
theorem limitCohomologyMap_eq {M N : ProfiniteCoefficientModule A P.Δ} (f : ProfiniteCoefficientModule.Hom M N) (τ : ℕ → ℕ) (hτ h) (j : ℕ) (x : LimitCohomology 𝒳 𝒜 ℬ M j) :
    hmL 𝒳 𝒜 ℬ f j x = (𝒳.hom P 𝒜 ℬ (M := M) (N := N) f.1 f.2.1 τ hτ h).lm U j x :=
  Subtype.ext (funext fun i => (limitCohomologyMap_val 𝒳 𝒜 ℬ f j x i _ (h i)).trans (hom_val 𝒳 𝒜 ℬ f τ hτ h j x i _ (h i)).symm)
theorem limitCohomologyMap_comp {M N L : ProfiniteCoefficientModule A P.Δ} (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N L) (h : ProfiniteCoefficientModule.Hom M L) (e : ∀ v, h.1 v = g.1 (f.1 v))
    (j : ℕ) (x : LimitCohomology 𝒳 𝒜 ℬ M j) : hmL 𝒳 𝒜 ℬ h j x = hmL 𝒳 𝒜 ℬ g j (hmL 𝒳 𝒜 ℬ f j x) := by
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨k, hk⟩ := g.2.2 i
  obtain ⟨k', hk'⟩ := f.2.2 k
  have h3 : M.F k' ≤ (L.F i).comap h.1 := fun v hv => by
    rw [Submodule.mem_comap, e]; exact hk _ (hk' v hv)
  rw [limitCohomologyMap_val 𝒳 𝒜 ℬ g j _ i k hk, limitCohomologyMap_val 𝒳 𝒜 ℬ f j _ k k' hk', limitCohomologyMap_val 𝒳 𝒜 ℬ h j _ i k' h3]
  refine ultraproductCohomologyMap_comp (T := 𝒳.cy P 𝒜 ℬ M) (T' := 𝒳.cy P 𝒜 ℬ N) (T'' := 𝒳.cy P 𝒜 ℬ L) _ _ _ j (fun n v => ?_) _
  refine cmp_comp 𝒳 P 𝒜 ℬ n _ _ _ (fun w => ?_) j v
  induction w using Submodule.Quotient.induction_on with
  | H w => exact congrArg Submodule.Quotient.mk (e w)
theorem limitCohomologyMap_add {M N : ProfiniteCoefficientModule A P.Δ} (f g h : ProfiniteCoefficientModule.Hom M N) (e : ∀ v, h.1 v = f.1 v + g.1 v)
    (j : ℕ) (x : LimitCohomology 𝒳 𝒜 ℬ M j) : hmL 𝒳 𝒜 ℬ h j x = hmL 𝒳 𝒜 ℬ f j x + hmL 𝒳 𝒜 ℬ g j x := by
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨k, hk⟩ := f.2.2 i
  obtain ⟨k', hk'⟩ := g.2.2 i
  have h1 : M.F (max k k') ≤ (N.F i).comap f.1 := fun v hv => hk v (M.anti (le_max_left _ _) hv)
  have h2 : M.F (max k k') ≤ (N.F i).comap g.1 := fun v hv => hk' v (M.anti (le_max_right _ _) hv)
  have h3 : M.F (max k k') ≤ (N.F i).comap h.1 := fun v hv => by
    rw [Submodule.mem_comap, e]; exact add_mem (h1 hv) (h2 hv)
  show _ = (hmL 𝒳 𝒜 ℬ f j x).1 i + (hmL 𝒳 𝒜 ℬ g j x).1 i
  rw [limitCohomologyMap_val 𝒳 𝒜 ℬ f j _ i _ h1, limitCohomologyMap_val 𝒳 𝒜 ℬ g j _ i _ h2, limitCohomologyMap_val 𝒳 𝒜 ℬ h j _ i _ h3]
  refine ultraproductCohomologyMap_add (T := 𝒳.cy P 𝒜 ℬ M) (T' := 𝒳.cy P 𝒜 ℬ N) _ _ _ j (fun n v => ?_) _
  refine cmp_add 𝒳 P 𝒜 ℬ n _ _ _ (fun w => ?_) j v
  induction w using Submodule.Quotient.induction_on with
  | H w => exact (congrArg Submodule.Quotient.mk (e w)).trans (Submodule.Quotient.mk_add _)
theorem limitCohomologyMap_smul (hL : T.TwLaw) {M : ProfiniteCoefficientModule A P.Δ} (f : ProfiniteCoefficientModule.Hom M M) (c : A) (e : ∀ v, f.1 v = c • v) (j : ℕ) (x : LimitCohomology 𝒳 𝒜 ℬ M j) :
    hmL 𝒳 𝒜 ℬ f j x = 𝒳.al σ c • x := by
  obtain ⟨f, hf⟩ := f
  obtain rfl : f = LinearMap.lsmul A M.X c := LinearMap.ext e
  refine (limitCohomologyMap_eq 𝒳 𝒜 ℬ ⟨_, hf⟩ id monotone_id (fun i v hv => (M.F i).smul_mem c hv) j x).trans ?_
  exact ScalarTowerMapTorsion.homScal hL A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ M c _ _ j x
theorem limitCohomologyMap_id (hL : T.TwLaw) {M : ProfiniteCoefficientModule A P.Δ} (f : ProfiniteCoefficientModule.Hom M M) (e : ∀ v, f.1 v = v) (j : ℕ) (x : LimitCohomology 𝒳 𝒜 ℬ M j) :
    hmL 𝒳 𝒜 ℬ f j x = x := by
  rw [limitCohomologyMap_smul 𝒳 𝒜 ℬ hL f 1 (fun v => by rw [e, one_smul]), map_one, one_smul]
theorem limitCohomologyMap_zero {M N : ProfiniteCoefficientModule A P.Δ} (f : ProfiniteCoefficientModule.Hom M N) (e : ∀ v, f.1 v = 0) (j : ℕ) (x : LimitCohomology 𝒳 𝒜 ℬ M j) :
    hmL 𝒳 𝒜 ℬ f j x = 0 := by
  have := limitCohomologyMap_add 𝒳 𝒜 ℬ f f f (fun v => by rw [e, add_zero]) j x
  exact left_eq_add.1 this
def addH {M N : ProfiniteCoefficientModule A P.Δ} (f g : ProfiniteCoefficientModule.Hom M N) : ProfiniteCoefficientModule.Hom M N :=
  ⟨f.1 + g.1, fun δ v => by simp only [LinearMap.add_apply, f.2.1, g.2.1, map_add], fun i => by
    obtain ⟨k, hk⟩ := f.2.2 i
    obtain ⟨k', hk'⟩ := g.2.2 i
    exact ⟨max k k', fun v hv => add_mem (hk v (M.anti (le_max_left _ _) hv)) (hk' v (M.anti (le_max_right _ _) hv))⟩⟩
def profiniteModuleZeroHom (M N : ProfiniteCoefficientModule A P.Δ) : ProfiniteCoefficientModule.Hom M N := ⟨0, fun δ v => by simp, fun i => ⟨0, fun v _ => zero_mem _⟩⟩
def profiniteModuleHomComp {M N L : ProfiniteCoefficientModule A P.Δ} (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N L) : ProfiniteCoefficientModule.Hom M L :=
  ⟨g.1 ∘ₗ f.1, fun δ v => by simp only [LinearMap.comp_apply, f.2.1, g.2.1], fun i => by
    obtain ⟨k, hk⟩ := g.2.2 i
    obtain ⟨k', hk'⟩ := f.2.2 k
    exact ⟨k', fun v hv => hk _ (hk' v hv)⟩⟩
theorem limitCohomologyMap_sum {ι : Type} (s : Finset ι) {M N : ProfiniteCoefficientModule A P.Δ} (f : ι → ProfiniteCoefficientModule.Hom M N) : ∀ (h : ProfiniteCoefficientModule.Hom M N)
    (e : ∀ v, h.1 v = ∑ k ∈ s, (f k).1 v) (j : ℕ) (x : LimitCohomology 𝒳 𝒜 ℬ M j), hmL 𝒳 𝒜 ℬ h j x = ∑ k ∈ s, hmL 𝒳 𝒜 ℬ (f k) j x := by
  induction s using Finset.induction_on with
  | empty => intro h e j x; rw [Finset.sum_empty]; exact limitCohomologyMap_zero 𝒳 𝒜 ℬ h (by simpa using e) j x
  | insert a s ha ih =>
    intro h e j x
    obtain ⟨g, hg⟩ : ∃ g : ProfiniteCoefficientModule.Hom M N, ∀ v, g.1 v = ∑ k ∈ s, (f k).1 v := by
      clear ih e ha
      induction s using Finset.induction_on with
      | empty => exact ⟨profiniteModuleZeroHom M N, fun v => rfl⟩
      | insert b s hb ih =>
        obtain ⟨g, hg⟩ := ih
        exact ⟨addH (f b) g, fun v => by rw [Finset.sum_insert hb, ← hg]; rfl⟩
    rw [Finset.sum_insert ha, ← ih g hg, limitCohomologyMap_add 𝒳 𝒜 ℬ (f a) g h (fun v => by rw [e, Finset.sum_insert ha, hg])]
end
end LimitCohomologyAdditive
end NonPolarizableAndCovers
