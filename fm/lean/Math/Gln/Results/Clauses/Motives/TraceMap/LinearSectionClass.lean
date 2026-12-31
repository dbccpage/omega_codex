import Gln.Results.Clauses.Motives.TraceMap.LinearSubspaceWeights

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open EtaleCohomologyTheory (EtaleHypercohomology done puL DerivedArrowOver Coef)

namespace MainClauses.ArithmeticGeometry.Chow

namespace Section

variable {κ : Type} [Field κ] [IsAlgClosed κ] {ℓ : ℕ} [Fact ℓ.Prime] {c d : ℕ} {T T' : Scheme.{0}} {φ : T ⟶ Space κ (c + d)} [IsFinite φ]
  {j : Space κ d ⟶ Space κ (c + d)} {g : T' ⟶ T} {φ' : T' ⟶ Space κ d}

theorem coe_pow (m : ℕ) : (((ℓ : ℤ_[ℓ]) ^ m : ℤ_[ℓ]) : ℚ_[ℓ]) = (ℓ : ℚ_[ℓ]) ^ m := by rw [PadicInt.coe_pow, PadicInt.coe_natCast]

theorem pow_ne (m : ℕ) : (ℓ : ℚ_[ℓ]) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)

theorem pushes (K : St_cup ℓ) (degreeAt : St_degreeAt) (generic : All Generic) (hl : (ℓ : κ) ≠ 0) [IrreducibleSpace T] (sq : IsPullback g φ' φ j)
    (hj : Keeps d j) (V : (Space κ (c + d)).Opens) (hV : Nonempty V) (hV' : Nonempty (φ ⁻¹ᵁ V)) (he : Etale (φ ∣_ V)) (ne : Nonempty (j ⁻¹ᵁ V))
    (y : EtaleCohomologyTheory.IntegralAdicCohomology ℓ T (2 * d)) (A : EtaleCohomologyTheory.IntegralAdicCohomology ℓ (Space κ (c + d)) (2 * d)) (B : EtaleCohomologyTheory.IntegralAdicCohomology ℓ (Space κ (c + d)) (2 * c)) (h : 2 * c + 2 * d = 2 * (c + d))
    {r r' t : ℤ_[ℓ]} {x x'} (hx : Pushes φ (r • cupInt _ h (pullInt φ _ B) y) x) (hx' : Pushes φ' (r' • pullInt g _ y) x')
    (e : t • x' = t • r' • pullInt j _ A) : t • r' • x = t • r' • r • cupInt _ h B A := by
  refine K.ext _ _ fun n => ?_
  obtain ⟨P, u, -, hu⟩ := DerivedArrowOver.exists_push φ (done (ZMod (ℓ ^ (n + 1))) T) 0
  obtain ⟨τ, hτ⟩ := (generic _ ℓ (n + 1) κ hl _ T φ P u hu V hV he).1
  obtain ⟨P', u', τ', χ, hu', hb, hχ⟩ := EtaleCohomologyTheory.Van.exists_down sq hu τ
  have hτ' : HasWeight u' τ' 1 := ⟨j ⁻¹ᵁ V, ne, fun p _ hp => (EtaleCohomologyTheory.IsWt.bc hb hχ p fun _ => 1).1 (isWt degreeAt hu hτ V hV hV' he _ (by
    rintro _ ⟨q, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hp ⟨q, rfl⟩))⟩
  have e₁ := congrArg (level · n) e
  simp only [K.level_smul, K.level_pull, ← hx' n P' u' hu' τ' hτ', map_smul, ← EtaleCohomologyTheory.trL_baseChange hu hu' hb hχ] at e₁
  simp only [← map_smul (puL _ j _)] at e₁
  have e₂ := congrArg (fun z : EtaleHypercohomology _ (2 * d : ℕ) => z.comp (level B n) (𝟙 _) (2 * (c + d) : ℕ)) (hj.inj _ ℓ (n + 1) hl e₁)
  simp only [DerivedArrowOver.smul_comp] at e₂
  simp only [K.level_smul, K.level_cup, K.level_pull, ← hx n P u hu τ hτ, map_smul]
  rw [EtaleCohomologyTheory.trL_projection_formula hu (by omega)]
  have e₃ := congrArg ((PadicInt.toZModPow (n + 1) r : ZMod (ℓ ^ (n + 1))) • ·) e₂
  simp only [smul_smul] at e₃ ⊢
  convert e₃ using 2 <;> ring

end Section

open Section in
theorem st_section (cup : Cup) (maps : St_maps) (proj : St_projection) (degreeAt : St_degreeAt) (sheets : SheetsOfFiniteMap) (space : All SpaceLevel)
    (generic : All Generic) (prime : St_prime) : St_section := by
  intro κ _ _ c d n T e _ hT
  have := hT.1
  obtain ⟨M, φ, V, hM, _, hV, he, hd, -⟩ := proj κ (c + d) n T e hT.2 ⊥ (by simp)
  have hV' : Nonempty (φ ⁻¹ᵁ V) := hd.nonempty.to_subtype
  obtain ⟨j, hj, ne⟩ := exists_subspace cup maps degreeAt space d (c + d) (by omega) V hV
  have sq := IsPullback.of_hasPullback φ j
  have base : (pullback.fst φ j ≫ e) ≫ Space.π κ n = pullback.snd φ j ≫ Space.π κ d := by
    rw [Category.assoc, ← hM.1, ← Category.assoc, sq.w, Category.assoc, hj.base]
  obtain ⟨C, hC⟩ := ((sheets κ d _).1 (pullback.snd φ j) (j ⁻¹ᵁ V) (isProjective maps e sq base) inferInstance ne (Special.etale_restrict sq V he)).1
  have hι i : (C.ι i ≫ pullback.fst φ j) ≫ e ≫ Space.π κ n = C.ι i ≫ pullback.snd φ j ≫ Space.π κ d := by
    rw [Category.assoc, ← Category.assoc (pullback.fst φ j), base]
  let C₁ : Cycle d (e ≫ Space.π κ n) := { I := C.I, fin := C.fin, Z := C.Z, ι := fun i => C.ι i ≫ pullback.fst φ j, prime := fun i => hι i ▸ C.prime i }
  have h₀ : 𝟙 T ≫ φ ≫ Space.π κ (c + d) = e ≫ Space.π κ n := by rw [Category.id_comp, hM.1]
  let C₀ : Cycle (c + d) (φ ≫ Space.π κ (c + d)) := { I := Unit, Z := fun _ => T, ι := fun _ => 𝟙 T, prime := fun _ => h₀ ▸ hT }
  have hC₀ : C₀.IsSheets := ⟨fun _ => inferInstanceAs (IsClosedImmersion (𝟙 T)), V, hV, he,
    fun _ => show Etale ((𝟙 T ≫ φ) ∣_ V) ∧ Nonempty ((𝟙 T ≫ φ) ⁻¹ᵁ V) by rw [Category.id_comp]; exact ⟨he, hV'⟩,
    fun x _ => ⟨(), ⟨x, rfl⟩, fun _ _ => rfl⟩⟩
  refine ⟨C₁, fun ℓ _ hl h w s hw => ?_⟩
  have K := cup ℓ
  have t₁ (v) : C₁.trace ℓ v = C.trace ℓ (pull (pullback.fst φ j) _ v) := by
    rw [Cycle.trace, Cycle.trace, LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change primeTrace ℓ d ((C.ι i ≫ pullback.fst φ j) ≫ e ≫ Space.π κ n) (pull (C.ι i ≫ pullback.fst φ j) _ v) = _
    rw [hι, pull_comp]
    rfl
  have t₀ (v) : C₀.trace ℓ v = primeTrace ℓ (c + d) (e ≫ Space.π κ n) v := by
    rw [Cycle.trace, LinearMap.sum_apply]
    refine (Fintype.sum_unique (ι := Unit) _).trans ?_
    change primeTrace ℓ _ (𝟙 T ≫ φ ≫ Space.π κ (c + d)) (pull (𝟙 T) _ v) = _
    rw [h₀, pull_id K]
  have core (y A B) (hy : C.trace ℓ (pull (pullback.fst φ j) _ (rat y)) = pull j _ (rat A)) :
      primeTrace ℓ (c + d) (e ≫ Space.π κ n) (Chow.adicCupProduct _ (by omega) (pull φ (2 * c) (rat B)) (rat y)) = Chow.adicCupProduct _ (by omega) (rat B) (rat A) := by
    obtain ⟨r, x, hr, hx, ex⟩ := (prime κ ℓ hl _ T).2 φ C₀ hC₀ (cupInt _ (by omega) (pullInt φ _ B) y)
    obtain ⟨r', x', hr', hx', ex'⟩ := (prime κ ℓ hl _ _).2 _ C hC (pullInt (pullback.fst φ j) _ y)
    rw [← K.rat_pull, hy, K.rat_pull, ← K.rat_smul] at ex'
    obtain ⟨m, hm⟩ := K.rat_eq _ _ ex'
    have := congrArg rat (pushes K degreeAt generic hl sq hj V hV hV' he ne y A B _ hx hx' hm)
    rw [K.rat_smul, K.rat_smul, K.rat_smul, K.rat_smul, K.rat_smul, ex, coe_pow, t₀, ← K.rat_cup, ← K.rat_cup, ← K.rat_pull] at this
    exact smul_right_injective _ (PadicInt.coe_ne_zero.2 hr) (smul_right_injective _ (PadicInt.coe_ne_zero.2 hr') (smul_right_injective _ (pow_ne m) this))
  obtain ⟨a, y, hy⟩ := K.rat_surj w
  obtain ⟨a', A, hA⟩ := K.rat_surj (s • prod d fun _ => h.h (c + d))
  obtain ⟨b, B, hB⟩ := K.rat_surj (prod c fun _ => h.h (c + d))
  have lin : pull φ 2 (h.h _) = pull e 2 (h.h n) := h.linear ⟨hM.1, M, fun L _ => hM.2 L⟩
  have := core ((ℓ : ℤ_[ℓ]) ^ a' • y) ((ℓ : ℤ_[ℓ]) ^ a • A) B (by
    rw [← t₁, K.rat_smul, K.rat_smul, coe_pow, coe_pow, ← hy, ← hA]
    simp only [map_smul]
    rw [hw, K.pull_prod, hj.hyper, smul_comm])
  rw [K.rat_smul, K.rat_smul, coe_pow, coe_pow, ← hy, ← hA, ← hB] at this
  simp only [map_smul, LinearMap.smul_apply] at this
  rw [K.pull_prod, lin, cup_prod K, smul_comm s, smul_comm ((ℓ : ℚ_[ℓ]) ^ a')] at this
  exact smul_right_injective _ (pow_ne b) (smul_right_injective _ (pow_ne a') (smul_right_injective _ (pow_ne a) this))

end MainClauses.ArithmeticGeometry.Chow
