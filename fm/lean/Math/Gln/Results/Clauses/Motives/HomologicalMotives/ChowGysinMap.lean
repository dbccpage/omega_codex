import Gln.Results.Clauses.Motives.HomologicalMotives.Steps
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.EtalePropertiesLemmas
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.TraceDuality

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.Chow

namespace Push

theorem exists_coord {K V : Type} [Field K] [AddCommGroup V] [Module K V] {p : V} (ne : p ≠ 0) (h : ∀ x, ∃ c : K, x = c • p) :
    ∃ ω : V →ₗ[K] K, Function.Injective ω ∧ ∀ x, x = ω x • p := by
  let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton K V p) ⟨smul_left_injective K ne, fun x => (h x).imp fun _ => Eq.symm⟩
  exact ⟨e.symm, e.symm.injective, fun x => (e.apply_symm_apply x).symm⟩

theorem exists_lift {K U V W : Type} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Module.Finite K V] [Module.Finite K W] {β : W →ₗ[K] V →ₗ[K] K} {β' : V →ₗ[K] W →ₗ[K] K} (h : Function.Injective β) (h' : Function.Injective β')
    (γ : U →ₗ[K] V →ₗ[K] K) : ∃ G : U →ₗ[K] W, ∀ x, β (G x) = γ x := by
  have le := LinearMap.finrank_le_finrank_of_injective (M' := Module.Dual K V) h
  have ge := LinearMap.finrank_le_finrank_of_injective (M' := Module.Dual K W) h'
  rw [Subspace.dual_finrank_eq] at ge
  let e := LinearMap.linearEquivOfInjective (V₂ := Module.Dual K V) β h (le.antisymm (Subspace.dual_finrank_eq.trans_le ge))
  exact ⟨e.symm.toLinearMap ∘ₗ γ, fun x => e.apply_symm_apply _⟩

theorem eq_inv_smul {K V : Type} [Field K] [AddCommGroup V] [Module K V] (t : V →ₗ[K] K) (ne : ¬∀ y, t y = 0) {p q : V} (span : ∀ x, ∃ c : K, x = c • p)
    {a : K} {d : ℕ} (h : a ^ d * t q = t p) : q = a⁻¹ ^ d • p := by
  have nz : t p ≠ 0 := fun z => ne fun y => by
    obtain ⟨c, rfl⟩ := span y
    rw [map_smul, z, smul_zero]
  obtain ⟨c, rfl⟩ := span q
  rw [map_smul, smul_eq_mul, ← mul_assoc, mul_eq_right₀ nz] at h
  rw [inv_pow, eq_inv_of_mul_eq_one_right h]

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : Type} [Field κ]

theorem trace_eq (h : Hyper ℓ κ) (d : ℕ) {Z : Scheme.{0}} (z : Z ⟶ Sp κ) (x) : trace ℓ d z x = integral h d z x • prod d fun _ => h.h d := by
  obtain ⟨ω, -, hω⟩ := exists_coord (h.top d).1 (h.top d).2
  exact Classical.epsilon_spec (p := fun t : H ℓ Z (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ] => ∀ x, trace ℓ d z x = t x • prod d fun _ => h.h d)
    ⟨ω ∘ₗ trace ℓ d z, fun x => hω _⟩ x

theorem existsUnique (duality : St_duality) (h : Hyper ℓ Qb) {d : ℕ} {Y Z : Scheme.{0}} {y : Y ⟶ Sp Qb} (b : Z ⟶ Y) (hy : IsVariety d y)
    {e i i' : ℕ} (hi : i + 2 * d = i' + 2 * e) : ∃! G : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ Y i', IsPush h e d y b G := by
  obtain ⟨-, nondeg, gys, dual⟩ := duality ℓ d Y y hy
  rcases Nat.lt_or_ge (2 * d) i' with lt | le
  · have zero : LinearMap.id = 0 := (gys Y (𝟙 Y) i').unique (fun j hj => by omega) fun j hj => by omega
    exact ⟨0, fun j hj => by omega, fun G _ => LinearMap.ext fun x => LinearMap.congr_fun zero (G x)⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨ω, inj, -⟩ := exists_coord (h.top d).1 (h.top d).2
  obtain ⟨D, -⟩ := dual ω inj
  have := fun a => Module.Finite.of_basis (D.e a)
  have key : ∀ (a c : ℕ) (hc : a + c = 2 * d), Function.Injective ((adicCupProduct (X := Y) _ hc).compr₂ (integral h d y)) := fun a c hc =>
    (injective_iff_map_eq_zero _).2 fun x hx => nondeg a c hc x fun w => by
      have : integral h d y (adicCupProduct _ hc x w) = 0 := LinearMap.congr_fun hx w
      rw [trace_eq h, this, zero_smul]
  have h₂ : i + j = 2 * e := by omega
  obtain ⟨G, hG⟩ := exists_lift (key i' j hj.symm) (key j i' (by omega)) (((adicCupProduct (X := Z) _ h₂).compr₂ (integral h e (b ≫ y))).compl₂ (pull b j))
  refine ⟨G, fun j' h₁ _ x w => ?_, fun G' hG' => LinearMap.ext fun x => key i' j hj.symm ?_⟩
  · obtain rfl : j = j' := by omega
    exact LinearMap.congr_fun (hG x) w
  · rw [hG]
    exact LinearMap.ext fun w => hG' j hj.symm h₂ x w

theorem linear {n : ℕ} {ι : Space κ n ⟶ Space κ (n + 1)} (hι : IsStandard ι) : IsLinear (𝟙 _) ι := by
  refine ⟨by rw [hι.1, Category.id_comp], Matrix.of fun l j => if j.castSucc = l then 1 else 0, fun L _ ρ s a _ ha => ?_⟩
  rw [Category.comp_id] at ha
  convert hι.2 _ s a ha using 1
  funext l
  refine Fin.lastCases ?_ (fun l => ?_) l
  · simp [Matrix.mulVec, dotProduct, Fin.castSucc_ne_last]
  · simp [Matrix.mulVec, dotProduct, apply_ite ρ]

theorem pull_standard (h : Hyper ℓ κ) {n : ℕ} {ι : Space κ n ⟶ Space κ (n + 1)} (hι : IsStandard ι) : pull ι 2 (h.h (n + 1)) = h.h n :=
  (h.linear (linear hι)).trans (LinearMap.congr_fun (EtaleCohomologyTheory.W_pull_id _ 2) _)

theorem pull_injective (S : St_cup ℓ) {X Y : Scheme.{0}} (f : X ⟶ Y) (i : ℕ) (inj : ∀ n, Function.Injective (EtaleCohomologyTheory.puL (ZMod (ℓ ^ (n + 1))) f (i : ℕ))) :
    Function.Injective (pull (ℓ := ℓ) f i) := by
  have ne : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨m, x, hx⟩ := S.rat_surj v
  obtain ⟨k, hk⟩ := S.rat_eq (pullInt f i x) (pullInt f i ((0 : ℤ_[ℓ]) • x)) (by
    rw [← S.rat_pull, ← S.rat_pull, S.rat_smul, ← hx, map_smul, map_smul, map_smul, hv, smul_zero, smul_zero])
  rw [← map_smul, ← map_smul] at hk
  have := congrArg rat (S.ext ((ℓ : ℤ_[ℓ]) ^ k • x) ((ℓ : ℤ_[ℓ]) ^ k • (0 : ℤ_[ℓ]) • x) fun n => inj n (by rw [← S.level_pull, ← S.level_pull, hk]))
  rw [S.rat_smul, S.rat_smul, S.rat_smul, PadicInt.coe_zero, zero_smul, smul_zero, ← hx, smul_smul, PadicInt.coe_pow, PadicInt.coe_natCast] at this
  exact (smul_eq_zero.1 this).resolve_left (mul_ne_zero (pow_ne_zero _ ne) (pow_ne_zero _ ne))

theorem span_of_cup (S : St_cup ℓ) {X : Scheme.{0}} {a k : ℕ} {e : a + 2 = k} (ha : a = 0) {x : H ℓ X 2} {u : H ℓ X a} (hu : HEq u (one ℓ X))
    (h : ∀ y, ∃ c : ℚ_[ℓ], y = c • adicCupProduct k e u x) (y : H ℓ X 2) : ∃ c : ℚ_[ℓ], y = c • x := by
  subst ha
  obtain rfl : k = 2 := by omega
  rw [eq_of_heq hu, S.one_cup e x] at h
  exact h y

theorem span_of_top (S : St_cup ℓ) {X : Scheme.{0}} {x : H ℓ X 2} (h : ∀ y, ∃ c : ℚ_[ℓ], y = c • prod (0 + 1) fun _ => x) (y : H ℓ X 2) :
    ∃ c : ℚ_[ℓ], y = c • x := by
  rw [prod] at h
  exact span_of_cup S (a := 2 * 0) (k := 2 * (0 + 1)) rfl (heq_of_eq (prod.eq_1 _)) h y

theorem exists_pairing {d i j : ℕ} (h : i + j = 2 * d) {X : Scheme.{0}} {f : X ⟶ Sp Qb} (var : IsVariety d f) (σ : Qb ≃+* Qb) {m : X ⟶ X}
    (hm : IsPullback m f f (spectrumMap₂ σ.toRingHom)) : ∃ β : H ℓ X i →ₗ[ℚ_[ℓ]] H ℓ X j →ₗ[ℚ_[ℓ]] ℚ_[ℓ], (∀ x, (∀ y, β x y = 0) → x = 0) ∧
      ∀ x y, (((cyclotomicCharacter Qb ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) : ℚ_[ℓ]) ^ d * β (pull m i x) (pull m j y) = β x y := by
  obtain ⟨T⟩ := EtaleCohomologyTheory.TrFam.nonempty ℓ d
  obtain ⟨g, rfl⟩ : ∃ g : CharactersWithLocalConditions.G, g.toRingEquiv = σ :=
    ⟨AlgEquiv.ofRingEquiv (f := σ) fun q => by simp only [eq_ratCast, map_ratCast], RingEquiv.ext fun _ => rfl⟩
  have same : g.toRingEquiv.toRingHom = (g : Qb →+* Qb) := RingHom.ext fun _ => rfl
  rw [same] at hm
  exact ⟨EtaleCohomologyTheory.traceFamilyPairing T f i j, fun x hx => EtaleCohomologyTheory.traceFamilyPairing_nondegenerate T var.sp h x hx, fun x y => EtaleCohomologyTheory.galois_traceFamilyPairing_pull_cyclotomic T var.sp h g m hm x y⟩

theorem pull_top (S : St_cup ℓ) {d : ℕ} {X : Scheme.{0}} {f : X ⟶ Sp Qb} (var : IsVariety d f) (σ : Qb ≃+* Qb) {m : X ⟶ X}
    (hm : IsPullback m f f (spectrumMap₂ σ.toRingHom)) {p : H ℓ X (2 * d)} (ne : p ≠ 0) (span : ∀ x, ∃ c : ℚ_[ℓ], x = c • p) :
    pull m (2 * d) p = (((cyclotomicCharacter Qb ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) : ℚ_[ℓ])⁻¹ ^ d • p := by
  obtain ⟨β, nondeg, gal⟩ := exists_pairing (ℓ := ℓ) (i := 0) (j := 2 * d) (Nat.zero_add _) var σ hm
  have one_ne : one ℓ X ≠ 0 := fun z => by
    have := S.one_cup (Nat.zero_add (2 * d)) p
    rw [z, LinearMap.map_zero₂] at this
    exact ne this.symm
  have := gal (one ℓ X) p
  rw [S.pull_one m] at this
  exact eq_inv_smul (β (one ℓ X)) (fun z => one_ne (nondeg _ z)) span this

theorem isVariety_space (d : ℕ) : IsVariety d (Space.π κ d) := ⟨DeRhamComparison.smooth_proj κ d, d, 𝟙 _, inferInstance, Category.id_comp _⟩

end Push

open Push

theorem st_push (_cup : Cup) (duality : St_duality) : St_push := by
  intro ℓ _ h
  refine ⟨fun d Z z => trace_eq h d z, fun d Y Z y b hy => ?_⟩
  have key : ∀ (e i i' : ℕ), i + 2 * d = i' + 2 * e → ∀ G : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ Y i', IsPush h e d y b G ↔ G = push h e d y b i i' := fun e i i' hi G => by
    have u := existsUnique duality h b hy hi
    have spec : IsPush h e d y b (push h e d y b i i') := Classical.epsilon_spec u.exists
    exact ⟨fun hG => u.unique hG spec, fun hG => hG ▸ spec⟩
  refine ⟨fun i => ((key d i i rfl _).1 fun j h₁ _ x w => ?_).symm, key⟩
  have spec : IsGysin d y b (gysin ℓ d y b i) := Classical.epsilon_spec ((duality ℓ d Y y hy).2.2.1 Z b i).exists
  have := spec j h₁ x w
  rw [trace_eq h, trace_eq h] at this
  exact smul_left_injective _ (h.top d).1 this

theorem st_twist (cup : Cup) (maps : St_maps) (space : All SpaceLevel) (natural : St_natural) : St_twist := by
  intro ℓ _ h
  have hl : (ℓ : Qb) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
  refine ⟨fun h' => ?_, fun σ d Z Z' z z' γ _ hz hz' hγ x => ?_⟩
  · choose ι hι using (maps Qb).2.2.2
    obtain ⟨c, hc⟩ := span_of_top (cup ℓ) (h.top (0 + 1)).2 (h'.h (0 + 1))
    have up : ∀ n, h'.h (n + 1) = c • h.h (n + 1) := fun n => by
      induction n with
      | zero => exact hc
      | succ n ih =>
        refine pull_injective (cup ℓ) (ι (n + 1)) 2 (fun m => ((space (ZMod (ℓ ^ (m + 1))) ℓ (m + 1) Qb hl (n + 1)).2.2.2.1 _ (hι _) _ (by omega)).1) ?_
        rw [map_smul, pull_standard h (hι _), pull_standard h' (hι _), ih]
    refine ⟨c, fun n => ?_⟩
    rw [← pull_standard h (hι n), ← pull_standard h' (hι n), up, map_smul]
  · obtain ⟨m, hm, -⟩ := Space.exists_isPullback σ.toRingHom d
    have : IsIso (spectrumMap₂ σ.toRingHom) := inferInstanceAs (IsIso (Spec.map σ.toCommRingCatIso.hom))
    have := hm.isIso_fst_of_isIso
    have e := LinearMap.congr_fun ((natural Qb ℓ hl d σ).2 m hm.w Z Z' z z' γ hz hz' hγ) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, trace_eq h, trace_eq h, map_smul,
      pull_top (cup ℓ) (isVariety_space d) σ hm (h.top d).1 (h.top d).2, smul_smul] at e
    exact (smul_left_injective _ (h.top d).1 e).trans (mul_comm _ _)

end MainClauses.ArithmeticGeometry.Chow
