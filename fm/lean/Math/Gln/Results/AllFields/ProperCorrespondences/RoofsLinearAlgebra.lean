import Gln.Results.AllFields.ProperCorrespondences.Steps
import Gln.Results.Clauses.Motives.HomologicalMotives.ChowMain

set_option autoImplicit false

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory DirectSum ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (bc bcMap spectrumMap₂ galMap)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.ProperChow

open Chow (H adicCupProduct Hyper pull Total pullTotal)
open Proper (IsSmoothProper)

attribute [local irreducible] EtaleCohomologyTheory.W

namespace CorrespondenceRoofs

section linear

variable {K A A' B B' C C' : Type} {I J : Type*} [Field K] [CharZero K] [AddCommMonoid A] [Module K A] [AddCommMonoid A'] [Module K A'] [AddCommMonoid B] [Module K B]
  [AddCommMonoid B'] [Module K B'] [AddCommMonoid C] [Module K C] [AddCommMonoid C'] [Module K C']

omit [CharZero K] in
theorem sum_twist (p : I →₀ ℚ) (u : I → A →ₗ[K] B) {g : A →ₗ[K] A} {g' : B →ₗ[K] B} {c : K} (e : ∀ i, g' ∘ₗ u i = c • (u i ∘ₗ g)) {S : A →ₗ[K] B}
    (hS : S = p.sum fun i q => (q : K) • u i) : g' ∘ₗ S = c • (S ∘ₗ g) := by
  subst hS
  refine LinearMap.ext fun x => ?_
  simp only [Finsupp.sum, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := LinearMap.congr_fun (e i) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at this
  rw [this, smul_comm]

theorem sum_map (p : I →₀ ℚ) (σ : I → J) (u : I → A' →ₗ[K] B') (w : J → A →ₗ[K] B) {a : A →ₗ[K] A'} {b : B' →ₗ[K] B} (e : ∀ i, w (σ i) = b ∘ₗ u i ∘ₗ a) :
    b ∘ₗ (p.sum fun i q => (q : K) • u i) ∘ₗ a = (p.mapDomain σ).sum fun j q => (q : K) • w j := by
  rw [Finsupp.sum_mapDomain_index (fun _ => by rw [Rat.cast_zero, zero_smul]) fun _ _ _ => by rw [Rat.cast_add, add_smul]]
  refine LinearMap.ext fun x => ?_
  simp only [Finsupp.sum, e, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_sum, map_smul]

omit [CharZero K]

theorem descend_twist {U : A →ₗ[K] A'} {D : A' →ₗ[K] A} {U' : B →ₗ[K] B'} {D' : B' →ₗ[K] B} {c : A →ₗ[K] B} {g : A →ₗ[K] A} {g' : A' →ₗ[K] A'} {γ : B →ₗ[K] B} {γ' : B' →ₗ[K] B'}
    {χ : K} (one : D ∘ₗ U = .id) (one' : D' ∘ₗ U' = .id) (hg : U ∘ₗ g = g' ∘ₗ U) (hγ : U' ∘ₗ γ = γ' ∘ₗ U') (e : γ' ∘ₗ (U' ∘ₗ c ∘ₗ D) = χ • ((U' ∘ₗ c ∘ₗ D) ∘ₗ g')) :
    γ ∘ₗ c = χ • (c ∘ₗ g) := by
  refine LinearMap.ext fun x => ?_
  have a (y) : D (U y) = y := LinearMap.congr_fun one y
  have a' (y) : D' (U' y) = y := LinearMap.congr_fun one' y
  have b (y) : U (g y) = g' (U y) := LinearMap.congr_fun hg y
  have b' (y) : U' (γ y) = γ' (U' y) := LinearMap.congr_fun hγ y
  have e' : γ' (U' (c (D (U x)))) = χ • U' (c (D (g' (U x)))) := LinearMap.congr_fun e (U x)
  rw [← b, a, a, ← b'] at e'
  have e'' := congrArg D' e'
  rw [map_smul, a', a'] at e''
  exact e''

theorem descend_comp {U : A →ₗ[K] A'} {D : A' →ₗ[K] A} {U' : B →ₗ[K] B'} {D' : B' →ₗ[K] B} {U'' : C →ₗ[K] C'} {D'' : C' →ₗ[K] C} {c : A →ₗ[K] B} {c' : B →ₗ[K] C}
    (one : D ∘ₗ U = .id) (one' : D' ∘ₗ U' = .id) (one'' : D'' ∘ₗ U'' = .id) {S : A' →ₗ[K] C'} (e : (U'' ∘ₗ c' ∘ₗ D') ∘ₗ (U' ∘ₗ c ∘ₗ D) = S) : c' ∘ₗ c = D'' ∘ₗ S ∘ₗ U := by
  subst e
  refine LinearMap.ext fun x => ?_
  have a (y) : D (U y) = y := LinearMap.congr_fun one y
  have a' (y) : D' (U' y) = y := LinearMap.congr_fun one' y
  have a'' (y) : D'' (U'' y) = y := LinearMap.congr_fun one'' y
  simp only [LinearMap.comp_apply, a, a', a'']

theorem restrict {ι : A →ₗ[K] B} {ι' : A' →ₗ[K] B'} (inj : Function.Injective ι) (inj' : Function.Injective ι') {U : B →ₗ[K] B'} {D : B' →ₗ[K] B} {c : B →ₗ[K] B}
    {U₀ : A →ₗ[K] A'} {D₀ : A' →ₗ[K] A} {c₀ : A →ₗ[K] A} (hU : U ∘ₗ ι = ι' ∘ₗ U₀) (hD : D ∘ₗ ι' = ι ∘ₗ D₀) (hc : c ∘ₗ ι = ι ∘ₗ c₀) (one : D ∘ₗ U = .id)
    (p : I →₀ ℚ) (u : I → B' →ₗ[K] B') (u₀ : I → A' →ₗ[K] A') (hu : ∀ i, u i ∘ₗ ι' = ι' ∘ₗ u₀ i) (e : U ∘ₗ c ∘ₗ D = p.sum fun i q => (q : K) • u i) :
    D₀ ∘ₗ U₀ = .id ∧ U₀ ∘ₗ c₀ ∘ₗ D₀ = p.sum fun i q => (q : K) • u₀ i := by
  have a (y) : D (U y) = y := LinearMap.congr_fun one y
  have bU (y) : U (ι y) = ι' (U₀ y) := LinearMap.congr_fun hU y
  have bD (y) : D (ι' y) = ι (D₀ y) := LinearMap.congr_fun hD y
  have bc (y) : c (ι y) = ι (c₀ y) := LinearMap.congr_fun hc y
  have bu (i y) : u i (ι' y) = ι' (u₀ i y) := LinearMap.congr_fun (hu i) y
  refine ⟨LinearMap.ext fun x => inj ?_, LinearMap.ext fun x => inj' ?_⟩
  · rw [LinearMap.comp_apply, ← bD, ← bU, a, LinearMap.id_apply]
  · have e' := LinearMap.congr_fun e (ι' x)
    simp only [Finsupp.sum, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, bD, bc, bU, bu] at e'
    simp only [Finsupp.sum, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_sum, map_smul]
    exact e'

end linear

section traces

variable {K V V' : Type} {I : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] {U : V →ₗ[K] V'} {D : V' →ₗ[K] V}
  {c g : Module.End K V} {g' : Module.End K V'} {p : I →₀ ℚ} {u : I → Module.End K V'}

omit [CharZero K] in
theorem finite_of (fin : Module.Finite K V') (one : D ∘ₗ U = .id) : Module.Finite K V :=
  Module.Finite.of_surjective D fun x => ⟨U x, LinearMap.congr_fun one x⟩

omit [CharZero K] in
theorem commute_of (one : D ∘ₗ U = .id) (e : U ∘ₗ c ∘ₗ D = p.sum fun i q => (q : K) • u i) (hg : U ∘ₗ g = g' ∘ₗ U) (hu : ∀ i, Commute (u i) g') : Commute c g := by
  have := descend_twist (χ := (1 : K)) one one hg hg (sum_twist p u (fun i => by rw [one_smul]; exact (hu i).symm.eq) e)
  rw [one_smul] at this
  exact this.symm

theorem trace_mul (fin : Module.Finite K V') (one : D ∘ₗ U = .id) (e : U ∘ₗ c ∘ₗ D = p.sum fun i q => (q : K) • u i) (hg : U ∘ₗ g = g' ∘ₗ U) {a : I → ℚ}
    (ha : ∀ i ∈ p.support, LinearMap.trace K V' (u i * g') = a i) : LinearMap.trace K V (c * g) = ((p.sum fun i q => q * a i : ℚ) : K) := by
  have := finite_of fin one
  have s : c * g = (c ∘ₗ D ∘ₗ g') ∘ₗ U := by
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← hg, ← LinearMap.comp_assoc g, one, LinearMap.id_comp]
    rfl
  have t : U ∘ₗ c ∘ₗ D ∘ₗ g' = (p.sum fun i q => (q : K) • u i : Module.End K V') * g' := by
    rw [← e]
    rfl
  rw [s, LinearMap.trace_comp_comm', t, Finsupp.sum, Finsupp.sum, Finset.sum_mul, map_sum, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [smul_mul_assoc, map_smul, ha i hi, Rat.cast_mul, smul_eq_mul]

theorem trace_pow (fin : Module.Finite K V') (one : D ∘ₗ U = .id) (e : U ∘ₗ c ∘ₗ D = p.sum fun i q => (q : K) • u i) (hg : U ∘ₗ g = g' ∘ₗ U) (r : ℕ) {a : I → ℚ}
    (ha : ∀ i ∈ p.support, LinearMap.trace K V' (u i * g' ^ r) = a i) : LinearMap.trace K V (c * g ^ r) = ((p.sum fun i q => q * a i : ℚ) : K) := by
  refine trace_mul fin one e ?_ ha
  clear ha
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, hg, LinearMap.comp_assoc]

theorem trace_one (fin : Module.Finite K V') (one : D ∘ₗ U = .id) (e : U ∘ₗ c ∘ₗ D = p.sum fun i q => (q : K) • u i) {a : I → ℚ}
    (ha : ∀ i, LinearMap.trace K V' (u i) = a i) : LinearMap.trace K V c = ((p.sum fun i q => q * a i : ℚ) : K) := by
  have := trace_mul (g := 1) (g' := 1) (a := a) fin one e rfl fun i _ => by rw [mul_one, ha]
  rwa [mul_one] at this

end traces

section closed

variable {ℓ : ℕ} [Fact ℓ.Prime] {h : Hyper ℓ Qb} {X Y Z : Scheme.{0}} {d d' e : ℕ}

theorem smoothProper {R : Type} [CommRing R] {f : X ⟶ Spec (.of R)} (hf : IsVariety d f) : IsSmoothProper d f := ⟨hf.1, hf.isProper⟩

theorem lof_injective (X : Scheme.{0}) (i : ℕ) : Function.Injective (lof ℚ_[ℓ] ℕ (H ℓ X) i) :=
  Function.LeftInverse.injective (g := DirectSum.component ℚ_[ℓ] ℕ (H ℓ X) i) fun x => DirectSum.component.lof_self ℚ_[ℓ] i x

theorem finite_degree (fin : Module.Finite ℚ_[ℓ] (Total ℓ X)) (i : ℕ) : Module.Finite ℚ_[ℓ] (H ℓ X i) := Module.Finite.of_injective _ (lof_injective X i)

theorem pullTotal_lof (a : Z ⟶ X) (i : ℕ) : pullTotal ℓ a ∘ₗ lof ℚ_[ℓ] ℕ (H ℓ X) i = lof ℚ_[ℓ] ℕ (H ℓ Z) i ∘ₗ pull a i :=
  LinearMap.ext fun x => by rw [LinearMap.comp_apply, LinearMap.comp_apply, Chow.Category.pullTotal_lof]

theorem pushTotal_lof (y : Y ⟶ Spec (.of Qb)) (b : Z ⟶ Y) (i : ℕ) : pushTotal h d d y b ∘ₗ lof ℚ_[ℓ] ℕ (H ℓ Z) i = lof ℚ_[ℓ] ℕ (H ℓ Y) i ∘ₗ push h d d y b i i := by
  refine LinearMap.ext fun x => ?_
  have key (j : ℕ) (hj : j = i) : lof ℚ_[ℓ] ℕ (H ℓ Y) j (push h d d y b i j x) = lof ℚ_[ℓ] ℕ (H ℓ Y) i (push h d d y b i i x) := by
    subst hj
    rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pushTotal, toModule_lof, ite_eq_left (Nat.le_add_left _ _), LinearMap.comp_apply]
  exact key _ (Nat.add_sub_cancel _ _)

theorem pull_square {a : Y ⟶ X} {γ : X ⟶ X} {δ : Y ⟶ Y} (w : δ ≫ a = a ≫ γ) (i : ℕ) : pull (ℓ := ℓ) a i ∘ₗ pull γ i = pull δ i ∘ₗ pull a i :=
  LinearMap.ext fun x => by rw [LinearMap.comp_apply, LinearMap.comp_apply, ← Chow.Category.pull_comp, ← Chow.Category.pull_comp, w]

theorem pullTotal_square {a : Y ⟶ X} {γ : X ⟶ X} {δ : Y ⟶ Y} (w : δ ≫ a = a ≫ γ) : pullTotal ℓ a ∘ₗ pullTotal ℓ γ = pullTotal ℓ δ ∘ₗ pullTotal ℓ a := by
  rw [← Chow.Category.pullTotal_comp, ← Chow.Category.pullTotal_comp, w]

variable (cal : InverseDirectImageCalculus h)
include cal

theorem act_lof {y : Y ⟶ Spec (.of Qb)} (hy : IsSmoothProper d y) (a : Z ⟶ X) (b : Z ⟶ Y) (i : ℕ) :
    (pushTotal h d d y b ∘ₗ pullTotal ℓ a) ∘ₗ lof ℚ_[ℓ] ℕ (H ℓ X) i = lof ℚ_[ℓ] ℕ (H ℓ Y) i ∘ₗ gysin ℓ d y b i ∘ₗ pull a i := by
  rw [LinearMap.comp_assoc, pullTotal_lof, ← LinearMap.comp_assoc, pushTotal_lof, ((cal.isPush b hy).1 i).1, LinearMap.comp_assoc]

theorem gysin_id {y : Y ⟶ Spec (.of Qb)} (hy : IsSmoothProper d y) {b : Y ⟶ Y} (hb : b = 𝟙 Y) (i : ℕ) (u : H ℓ Y i →ₗ[ℚ_[ℓ]] H ℓ Y i) : gysin ℓ d y b i ∘ₗ u = u := by
  subst hb
  have := (((cal.isPush (𝟙 Y) hy).1 i).2 LinearMap.id).1 fun j e x w => by
    rw [CategoryTheory.Category.id_comp, Chow.Category.pull_id, LinearMap.id_apply]
  rw [← this, LinearMap.id_comp]

theorem gysin_chow {y : Y ⟶ Spec (.of Qb)} {z : Z ⟶ Spec (.of Qb)} (hy : IsVariety d y) {b : Z ⟶ Y} (w : b ≫ y = z) (hz : Chow.IsPure d z) (i : ℕ) :
    gysin ℓ d y b i = Chow.gysin ℓ d y b i := by
  subst w
  have : IsGysin (ℓ := ℓ) d y b (i := i) = Chow.IsGysin d y b := by
    funext G
    rw [IsGysin, Chow.IsGysin, (cal.chow d y (Chow.Natural.isPure hy)).1, (cal.chow d _ hz).1]
  unfold gysin Chow.gysin
  rw [this]

theorem push_pull {x : X ⟶ Spec (.of Qb)} {y : Y ⟶ Spec (.of Qb)} {π : Y ⟶ X} (w : π ≫ x = y) (hx : IsSmoothProper d x) (px : IsPure d x) (dim : d' = d) (py : IsPure d' y)
    (m : IsModification π) : pushTotal h d d x π ∘ₗ pullTotal ℓ π = .id := by
  subst w dim
  have := cal.modification (e := d') π (𝟙 X) hx (by rwa [CategoryTheory.Category.id_comp]) (by rwa [CategoryTheory.Category.id_comp]) m
  rwa [CategoryTheory.Category.comp_id, cal.push_id hx] at this

theorem act_cover {T : Scheme.{0}} {y : Y ⟶ Spec (.of Qb)} {z : Z ⟶ Spec (.of Qb)} {t : T ⟶ Spec (.of Qb)} {π : T ⟶ Z} {a : Z ⟶ X} {b : Z ⟶ Y} {a' : T ⟶ X} {b' : T ⟶ Y}
    (ha : π ≫ a = a') (hb : π ≫ b = b') (wz : b ≫ y = z) (wt : π ≫ z = t) (hy : IsSmoothProper d y) (pz : IsPure e z) (pt : IsPure e t) (m : IsModification π) :
    pushTotal h e d y b ∘ₗ pullTotal ℓ a = pushTotal h e d y b' ∘ₗ pullTotal ℓ a' := by
  subst ha hb wz wt
  rw [cal.pull_comp, ← LinearMap.comp_assoc, cal.modification π b hy pz pt m]

theorem form_transpose {x : X ⟶ Spec (.of Qb)} {y : Y ⟶ Spec (.of Qb)} {z : Z ⟶ Spec (.of Qb)} {π : Y ⟶ X} {b : Z ⟶ X} (wy : π ≫ x = y) (wz : b ≫ x = z)
    (hx : IsSmoothProper d x) (dim : d' = d) (v : Total ℓ Y) (w : Total ℓ Z) :
    form h e z ((pullTotal ℓ b ∘ₗ pushTotal h d d x π) v) w = form h d' y v ((pullTotal ℓ π ∘ₗ pushTotal h e d x b) w) := by
  subst wy wz dim
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← (cal.adjoint e b hx _ _).2, (cal.adjoint d' π hx _ _).1]

theorem act_lift {X' Y' : Scheme.{0}} {y : Y ⟶ Spec (.of Qb)} {y' : Y' ⟶ Spec (.of Qb)} {z : Z ⟶ Spec (.of Qb)} {π : X' ⟶ X} {ρ : Y' ⟶ Y} {a' : Z ⟶ X'} {b' : Z ⟶ Y'}
    {a : Z ⟶ X} {b : Z ⟶ Y} (ha : a' ≫ π = a) (hb : b' ≫ ρ = b) (wy : ρ ≫ y = y') (wz : b' ≫ y' = z) (hy : IsSmoothProper d y) (dim : d' = d) (hy' : IsVariety d' y')
    (pz : Chow.IsPure e z) : pushTotal h e d y b ∘ₗ pullTotal ℓ a = pushTotal h d d y ρ ∘ₗ Chow.totalPushPull h e d' y' a' b' ∘ₗ pullTotal ℓ π := by
  subst ha hb wy wz dim
  rw [cal.roof a' b' hy' pz, cal.pull_comp, cal.push_comp e b' ρ hy (smoothProper hy'), LinearMap.comp_assoc, LinearMap.comp_assoc]

end closed

theorem chow_fibre {k : CharactersWithLocalConditions.Fld} {Z : Scheme.{0}} {z : Z ⟶ Spec (.of k)} {e : ℕ} (hz : Chow.IsPure e z) : Chow.IsPure e (Limits.pullback.snd z (spectrumMap₂ (algebraMap k Qb))) :=
  Chow.Natural.pure_fibre Chow.st_sheets hz

end CorrespondenceRoofs

end MainClauses.ArithmeticGeometry.ProperChow
