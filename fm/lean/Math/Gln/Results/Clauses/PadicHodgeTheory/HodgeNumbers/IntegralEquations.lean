import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.Steps
import Gln.Reciprocity.AllWeights.Schemes.Bertini.GoodModels

set_option autoImplicit false

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties MvPolynomial

namespace MainClauses.ArithmeticGeometry.Hodge

attribute [local instance] MvPolynomial.gradedAlgebra

namespace EquationsAux

variable {R : Type} [CommRing R] {T : Scheme.{0}} {n : ℕ}

theorem mem_closure_range {ι : Type} [Fintype ι] (g : T ⟶ Space R n) {A : ι → CommRingCat.{0}} (ρ : ∀ i, R →+* A i) (j : ∀ i, Spec (A i) ⟶ T)
    (u : ∀ i, Fin (n + 1) → A i) (base : ∀ i, (j i ≫ g) ≫ Space.π R n = Spec.map (CommRingCat.ofHom (ρ i))) (co : ∀ i, HasCoords (j i ≫ g) (u i))
    (cover : ∀ x, ∃ i y, j i y = x) (z : Space R n) :
    z ∈ closure (Set.range g) ↔ ∀ F : MvPolynomial (Fin (n + 1)) R, (∃ m, 0 < m ∧ F.IsHomogeneous m) → (∀ i, eval₂ (ρ i) (u i) F = 0) →
      z ∉ Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) R) F := by
  constructor
  · rintro hz F ⟨m, pos, form⟩ zero mem
    obtain ⟨_, hx, x, rfl⟩ := mem_closure_iff.mp hz _ (Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) R) F).isOpen mem
    obtain ⟨i, y, rfl⟩ := cover x
    refine ((co i).mem_basicOpen (base i) form pos y).mp ?_ (zero i ▸ y.asIdeal.zero_mem)
    rw [Scheme.Hom.comp_apply]
    exact hx
  · intro h
    by_contra hz
    obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, mem, le⟩ := (Proj.isBasis_basicOpen (homogeneousSubmodule (Fin (n + 1)) R)).exists_subset_of_mem_open
      (show z ∈ (closure (Set.range g))ᶜ from hz) isClosed_closure.isOpen_compl
    have eq := Proj.basicOpen_eq_iSup_proj (homogeneousSubmodule (Fin (n + 1)) R) f
    obtain ⟨d, hd⟩ := TopologicalSpace.Opens.mem_iSup.mp (eq.le mem)
    obtain ⟨l, hl⟩ := HomogeneousCoordinates.exists_chart z
    have form₀ : (GradedRing.proj (homogeneousSubmodule (Fin (n + 1)) R) d f).IsHomogeneous d :=
      (DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) R) f d).2
    have le₀ : Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) R) (GradedRing.proj (homogeneousSubmodule (Fin (n + 1)) R) d f) ≤
        Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) R) f :=
      (le_iSup (fun d => Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) R) (GradedRing.proj (homogeneousSubmodule (Fin (n + 1)) R) d f)) d).trans eq.ge
    generalize GradedRing.proj (homogeneousSubmodule (Fin (n + 1)) R) d f = F at hd form₀ le₀
    have form := form₀.mul (isHomogeneous_X R l)
    have nil (i : ι) : IsNilpotent (eval₂ (ρ i) (u i) (F * X l)) := by
      refine nilpotent_iff_mem_prime.mpr fun J prime => ?_
      by_contra not
      have mem' := ((co i).mem_basicOpen (base i) form d.succ_pos ⟨J, prime⟩).mpr not
      exact le (le₀ (Proj.basicOpen_mono _ _ _ (dvd_mul_right F (X l)) mem')) (subset_closure ⟨_, (Scheme.Hom.comp_apply (j i) g _).symm⟩)
    choose N hN using nil
    refine h ((F * X l) ^ (∑ i, N i + 1)) ⟨_, by positivity, form.pow _⟩ (fun i => ?_) ?_
    · rw [eval₂_pow]
      exact pow_eq_zero_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_succ _)) (hN i)
    · rw [Proj.basicOpen_pow _ _ _ (Nat.succ_pos _), Proj.basicOpen_mul]
      exact ⟨hd, hl⟩

theorem comp_base {A B : CommRingCat.{0}} {e : T ⟶ Space R n} {j : Spec A ⟶ T} {ρ : R →+* A}
    (base : (j ≫ e) ≫ Space.π R n = Spec.map (CommRingCat.ofHom ρ)) (ψ : A ⟶ B) :
    ((Spec.map ψ ≫ j) ≫ e) ≫ Space.π R n = Spec.map (CommRingCat.ofHom (ψ.hom.comp ρ)) := by
  rw [Category.assoc (Spec.map ψ), Category.assoc (Spec.map ψ), base, ← Spec.map_comp]
  rfl

theorem hom_eq {B : CommRingCat.{0}} {ρ ρ' : R →+* B}
    (h : (Spec.map (CommRingCat.ofHom ρ) : Spec B ⟶ Spec (.of R)) = Spec.map (CommRingCat.ofHom ρ')) : ρ = ρ' :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem exists_pow_mul {A B : CommRingCat.{0}} {e : T ⟶ Space R n} {j : Spec A ⟶ T} {ρ : R →+* A} {u : Fin (n + 1) → A} {i : Fin (n + 1)}
    (base : (j ≫ e) ≫ Space.π R n = Spec.map (CommRingCat.ofHom ρ))
    (univ : ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ T) (a : Fin (n + 1) → B), HasCoords (g ≫ e) a → IsUnit (a i) →
      ∃ ψ : A ⟶ B, g = Spec.map ψ ≫ j ∧ ∀ l, ψ.hom (u l) * a i = a l)
    {g : Spec B ⟶ T} {σ : R →+* B} {a : Fin (n + 1) → B} (base' : (g ≫ e) ≫ Space.π R n = Spec.map (CommRingCat.ofHom σ)) (co : HasCoords (g ≫ e) a)
    {F : MvPolynomial (Fin (n + 1)) R} {m : ℕ} (form : F.IsHomogeneous m) (zero : eval₂ ρ u F = 0) : ∃ M : ℕ, a i ^ M * eval₂ σ a F = 0 := by
  let φ : B ⟶ .of (Localization.Away (a i)) := CommRingCat.ofHom (algebraMap B _)
  have co' := co.comp φ
  rw [← Category.assoc] at co'
  obtain ⟨ψ, eq, hψ⟩ := univ _ _ _ co' (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (a i)) (a i))
  have same : φ.hom.comp σ = ψ.hom.comp ρ := by
    refine hom_eq ?_
    rw [← comp_base base' φ, eq, comp_base base ψ]
  have zero' : φ.hom (eval₂ σ a F) = 0 := by
    have h := HomogeneousCoordinates.eval₂_scale form (ψ.hom.comp ρ) (ψ.hom ∘ u) (φ.hom (a i))
    rw [← eval₂_comp_left, zero, map_zero, zero_mul] at h
    rw [eval₂_comp_left, same, ← h]
    congr 1
    exact funext fun l => (hψ l).symm
  obtain ⟨⟨_, M, rfl⟩, hM⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (a i)) (Localization.Away (a i)) _).mp zero'
  exact ⟨M, hM⟩

variable {O k : Type} [CommRing O] [Field k] [Algebra O k] [IsFractionRing O k]

variable (O) in
theorem exists_map_eq {ι : Type} (F : MvPolynomial ι k) :
    ∃ (b : O) (G : MvPolynomial ι O), algebraMap O k b ≠ 0 ∧ MvPolynomial.map (algebraMap O k) G = C (algebraMap O k b) * F := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨x, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors O) a
    refine ⟨b, C x, (IsLocalization.map_units k b).ne_zero, ?_⟩
    rw [map_C, ← C_mul, mul_comm, h]
  | add p q hp hq =>
    obtain ⟨b, G, hb, hG⟩ := hp
    obtain ⟨c, H, hc, hH⟩ := hq
    refine ⟨b * c, C c * G + C b * H, by rw [map_mul]; exact mul_ne_zero hb hc, ?_⟩
    simp only [map_add, map_mul, map_C, hG, hH]
    ring
  | mul_X p l hp =>
    obtain ⟨b, G, hb, hG⟩ := hp
    refine ⟨b, G * X l, hb, ?_⟩
    rw [map_mul, hG, map_X, mul_assoc]

theorem equations (hom : Homogeneous) (charts : St_charts) (points : St_points) (d : ℕ) (e : T ⟶ Space k n) [IsClosedImmersion e]
    [SmoothOfRelativeDimension d (e ≫ Space.π k n)] : ∃ (d' c : ℕ) (S : Set (MvPolynomial (Fin (n + 1)) O)), n = d' + c ∧
    SmoothOfRelativeDimension d' (e ≫ Space.π k n) ∧ (∀ F ∈ S, ∃ m, F.IsHomogeneous m) ∧
    (∀ (Ω : Type) [Field Ω] [Algebra k Ω] (x : Fin (n + 1) → Ω), x ≠ 0 → (∀ F ∈ MvPolynomial.map (algebraMap O k) '' S, aeval x F = 0) →
      Jacobian (MvPolynomial.map (algebraMap O k) '' S) c x) ∧
    (∀ (Ω : Type) [Field Ω] (τ : k →+* Ω), cone e τ = {x | x ≠ 0 ∧ ∀ F ∈ S, eval₂ (τ.comp (algebraMap O k)) x F = 0}) ∧
    ∃ (Y : Scheme.{0}) (e₀ : Y ⟶ Space O n), (IsClosedImmersion e₀ ∧ ∃ p : T ⟶ Y,
      IsPullback p (e ≫ Space.π k n) (e₀ ≫ Space.π O n) (Spec.map (CommRingCat.ofHom (algebraMap O k)))) ∧ ∀ (K : Type) [Field K] (φ : O →+* K),
      Nat.card (Points (e₀ ≫ Space.π O n) φ) = {x : Projectivization K (Fin (n + 1) → K) | ∀ F ∈ S, eval₂ φ x.rep F = 0}.ncard := by
  choose A ρ j u opn base co one surj univ using charts k T n e
  have cover (x : T) : ∃ i y, j i y = x := by
    obtain ⟨B, g, a, -, ⟨y, rfl⟩, ha⟩ := exists_coords_near e x
    obtain ⟨i, unit⟩ := ha.unit
    obtain ⟨ψ, eq, -⟩ := univ i B g a ha unit
    exact ⟨i, Spec.map ψ y, by rw [eq, Scheme.Hom.comp_apply]⟩
  obtain ⟨S, hS⟩ : ∃ S : Set (MvPolynomial (Fin (n + 1)) O), ∀ F, F ∈ S ↔
      (∃ m, 0 < m ∧ F.IsHomogeneous m) ∧ ∀ i, eval₂ ((ρ i).comp (algebraMap O k)) (u i) F = 0 :=
    ⟨{F | (∃ m, 0 < m ∧ F.IsHomogeneous m) ∧ ∀ i, eval₂ ((ρ i).comp (algebraMap O k)) (u i) F = 0}, fun _ => Iff.rfl⟩
  have of_mem (F) (mem : F ∈ MvPolynomial.map (algebraMap O k) '' S) : (∃ m, 0 < m ∧ F.IsHomogeneous m) ∧ ∀ i, eval₂ (ρ i) (u i) F = 0 := by
    obtain ⟨G, hG, rfl⟩ := mem
    obtain ⟨⟨m, pos, form⟩, zero⟩ := (hS G).mp hG
    exact ⟨⟨m, pos, form.map _⟩, fun i => by rw [eval₂_map, zero]⟩
  have scale (F : MvPolynomial (Fin (n + 1)) k) (form : ∃ m, 0 < m ∧ F.IsHomogeneous m) (zero : ∀ i, eval₂ (ρ i) (u i) F = 0) :
      ∃ a : k, a ≠ 0 ∧ C a * F ∈ MvPolynomial.map (algebraMap O k) '' S := by
    obtain ⟨m, pos, form⟩ := form
    obtain ⟨b, G, hb, hG⟩ := exists_map_eq O F
    refine ⟨_, hb, G, (hS G).mpr ⟨⟨m, pos, IsHomogeneous.of_map (IsFractionRing.injective O k) ?_⟩, fun i => ?_⟩, hG⟩
    · rw [hG]
      exact form.C_mul _
    · rw [← eval₂_map, hG, eval₂_mul, zero, mul_zero]
  have range (z) : z ∈ Set.range e ↔
      ∀ F ∈ MvPolynomial.map (algebraMap O k) '' S, z ∉ Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) k) F := by
    rw [← e.isClosedEmbedding.isClosed_range.closure_eq, mem_closure_range e ρ j u base co cover]
    refine ⟨fun h F mem => h F (of_mem F mem).1 (of_mem F mem).2, fun h F form zero mem => ?_⟩
    obtain ⟨a, ne, ha⟩ := scale F form zero
    refine h _ ha (Proj.basicOpen_mono _ _ _ ⟨C a⁻¹, ?_⟩ mem)
    rw [mul_right_comm, ← C_mul, mul_inv_cancel₀ ne, C_1, one_mul]
  have cones (Ω : Type) [Field Ω] (τ : k →+* Ω) := (points k T n e _ (fun F mem => (of_mem F mem).1) range Ω τ).1
  have key (Ω : Type) [Field Ω] [Algebra k Ω] (x : Fin (n + 1) → Ω) (ne : x ≠ 0) (zero : ∀ F ∈ MvPolynomial.map (algebraMap O k) '' S, aeval x F = 0) :
      ∃ c, n = d + c ∧ Jacobian (MvPolynomial.map (algebraMap O k) '' S) c x := by
    obtain ⟨⟨g, hg⟩, hx⟩ : x ∈ cone e (algebraMap k Ω) := (cones Ω _).ge ⟨ne, zero⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
    obtain ⟨ψ, eq, hψ⟩ := univ i (.of Ω) g x hx (Ne.isUnit hi)
    have same : ψ.hom.comp (ρ i) = algebraMap k Ω := by
      refine hom_eq (B := .of Ω) ?_
      rw [← comp_base (base i) ψ, ← eq, Category.assoc, hg]
    have := opn i
    have smooth : SmoothOfRelativeDimension (0 + d) (j i ≫ e ≫ Space.π k n) := smoothOfRelativeDimension_comp 0 d _ _
    rw [zero_add, ← Category.assoc, base i] at smooth
    have loc := (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)).mp smooth
    let : Algebra k (A i) := (ρ i).toAlgebra
    refine hom k (A i) Ω n d (u i) { ψ.hom with commutes' := fun r => congr($same r) } i x _ (surj i) loc (one i) hi hψ
      (fun F mem => ⟨(of_mem F mem).1.imp fun _ h => h.2, (of_mem F mem).2 i⟩) fun F m form zero => ?_
    choose M hM using fun l => exists_pow_mul (base i) (univ i) (base l) (co l) form zero
    obtain ⟨a, ne, ha⟩ := scale (X i ^ (∑ l, M l + 1) * F) ⟨_, by positivity, (isHomogeneous_X_pow i _).mul form⟩ fun l => by
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le'
        ((Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Nat.le_add_right _ 1))
      rw [eval₂_mul, eval₂_pow, eval₂_X, ht, pow_add, mul_assoc, hM, mul_zero]
    exact ⟨a, _, ne, by rwa [mul_assoc]⟩
  obtain ⟨d', c, sum, smooth, jac⟩ : ∃ d' c, n = d' + c ∧ SmoothOfRelativeDimension d' (e ≫ Space.π k n) ∧ ∀ c', n = d + c' → c' = c := by
    by_cases le : d ≤ n
    · exact ⟨d, n - d, by omega, inferInstance, fun _ _ => by omega⟩
    · refine ⟨n, 0, rfl, ⟨fun x => ?_⟩, fun _ _ => by omega⟩
      obtain ⟨i, y, -⟩ := cover x
      have := y.isPrime
      let ψ := algebraMap (A i) y.asIdeal.ResidueField
      let : Algebra k y.asIdeal.ResidueField := (ψ.comp (ρ i)).toAlgebra
      obtain ⟨c, hc, -⟩ := key y.asIdeal.ResidueField (ψ ∘ u i) (Function.ne_iff.mpr ⟨i, by simp [one]⟩) fun F mem => by
        have h := eval₂_comp_left ψ (ρ i) (u i) F
        rw [(of_mem F mem).2 i, map_zero] at h
        exact h.symm
      omega
  obtain ⟨m, sq, keep⟩ := Space.exists_isPullback (algebraMap O k) n
  have pre := IsPreimmersion.of_isLocalization (nonZeroDivisors O) (S := k)
  have flat : Flat (Spec.map (CommRingCat.ofHom (algebraMap O k))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat k (nonZeroDivisors O)))
  have : IsPreimmersion m := MorphismProperty.of_isPullback (P := @IsPreimmersion) sq.flip pre
  have : Flat m := MorphismProperty.of_isPullback (P := @Flat) sq.flip flat
  have : QuasiCompact m := MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip inferInstance
  have square := (GoodModelAlmostAllPrimes.isPullback_toImage e m).paste_vert sq
  have range₀ (z) : z ∈ Set.range (e ≫ m).imageι ↔ ∀ F ∈ S, z ∉ Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) O) F := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker,
      mem_closure_range (e ≫ m) (fun i => (ρ i).comp (algebraMap O k)) j u (fun i => ?_) (fun i => ?_) cover]
    · simp only [hS, and_imp]
    · rw [← Category.assoc (j i), Category.assoc (j i ≫ e), sq.w, ← Category.assoc, base i, ← Spec.map_comp]
      rfl
    · rw [← Category.assoc]
      exact (keep _ _ _).mp (co i)
  refine ⟨d', c, S, sum, smooth, fun F mem => ((hS F).mp mem).1.imp fun _ h => h.2, fun Ω _ _ x ne zero => ?_, fun Ω _ τ => ?_,
    _, (e ≫ m).imageι, ⟨inferInstance, _, square⟩, fun K _ φ => (points O _ n _ S (fun F mem => ((hS F).mp mem).1) range₀ K φ).2⟩
  · obtain ⟨c', hc, h⟩ := key Ω x ne zero
    exact jac c' hc ▸ h
  · rw [cones]
    simp only [Set.forall_mem_image, eval₂_map]

end EquationsAux

theorem s_equations : St_equations := fun hom charts points _ _ _ _ d e _ _ => EquationsAux.equations hom charts points d e

end MainClauses.ArithmeticGeometry.Hodge
