import Gln.Results.Clauses.Parts.ChowKey
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.IntegralCohomologyFunctor

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp)
open EtaleCohomologyTheory (EtaleHypercohomology done puL IntegralAdicCohomology AllFin)
open PadicInt (toZModPow)

namespace MainClauses.ArithmeticGeometry.Chow

namespace Key

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{0}} (C : St_cup ℓ) {d : ℕ}

theorem top (d : ℕ) : ((2 * d : ℕ) : ℤ) = 2 * d := by omega

theorem sign {i : ℕ} (h : i ≤ 2 * d) : (-1 : ℚ_[ℓ]) ^ ((2 * d - i) * i) = (-1) ^ i := by
  rcases Nat.even_or_odd i with e | e
  · rw [(e.mul_left _).neg_one_pow, e.neg_one_pow]
  · rw [((Nat.Even.sub_odd h (even_two_mul d) e).mul e).neg_one_pow, e.neg_one_pow]

variable {r : ℕ → ℕ} (x : ∀ i, Fin (r i) → IntegralAdicCohomology ℓ X i) (x' : ∀ i, Fin (r i) → IntegralAdicCohomology ℓ X (2 * d - i)) (a b : Y ⟶ X)

def diagInt : IntegralAdicCohomology ℓ Y (2 * d) :=
  ∑ i : Fin (2 * d + 1), ∑ p, cupInt _ (Nat.sub_add_cancel (Nat.le_of_lt_succ i.2)) (pullInt b _ (x' i p)) (pullInt a i (x i p))

def second (n i : ℕ) (p : Fin (r i)) : EtaleHypercohomology (done (ZMod (ℓ ^ (n + 1))) X) (2 * d - i) := if h : i ≤ 2 * d then levelReductionSemilinear C n _ (by omega) (x' i p) else 0

theorem lv_diagInt_eq_diagD (n : ℕ) : levelReductionSemilinear C n _ (top d) (diagInt x x' a b) = EtaleCohomologyTheory.kunnethDiagonalClass a b d (fun i => Fin (r i)) (fun i p => levelReductionSemilinear C n i rfl (x i p)) (second C x' n) := by
  rw [diagInt, EtaleCohomologyTheory.kunnethDiagonalClass, Finset.sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := Nat.le_of_lt_succ i.2
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [lv_cupInt_eq_comp C _ n (2 * d - (i : ℕ)) (i : ℕ) _ (by omega) rfl, lv_pullInt_eq, lv_pullInt_eq, second, dite_eq_left h]
  rfl

theorem rt_diagInt_eq_smul_diag {t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]} (D : Dual d t) (x : ∀ i, Fin (D.r i) → IntegralAdicCohomology ℓ X i) (x' : ∀ i, Fin (D.r i) → IntegralAdicCohomology ℓ X (2 * d - i)) (u u' : ℚ_[ℓ])
    (hx : ∀ i ≤ 2 * d, ∀ p, rt C (x i p) = u • D.e i p) (hx' : ∀ i ≤ 2 * d, ∀ p, rt C (x' i p) = u' • D.e' i p) :
    rt C (diagInt x x' a b) = (u * u') • D.diag a b := by
  rw [diagInt, Dual.diag, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := Nat.le_of_lt_succ i.2
  rw [map_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [rt_cupInt_eq_cup, rt_pullInt_eq_pull, rt_pullInt_eq_pull, hx _ h, hx' _ h, map_smul, map_smul, map_smul, map_smul, LinearMap.smul_apply, C.comm _ (Nat.add_sub_cancel' h), sign h, mul_smul]

open Classical in
theorem families (F : AllFin ℓ X) {t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]} (D : Dual d t) :
    ∃ (x : ∀ i, Fin (D.r i) → IntegralAdicCohomology ℓ X i) (x' : ∀ i, Fin (D.r i) → IntegralAdicCohomology ℓ X (2 * d - i)) (w : ℚ_[ℓ]) (s : ℤ_[ℓ]), s ≠ 0 ∧ rt C (diagInt x x' a b) = w • D.diag a b ∧ ∀ n,
      (∀ i ≤ 2 * d, ∀ y : EtaleHypercohomology (done (ZMod (ℓ ^ (n + 1))) X) (i : ℕ), (toZModPow (p := ℓ) (n + 1) s : ZMod (ℓ ^ (n + 1))) • y ∈ Submodule.span (ZMod (ℓ ^ (n + 1))) (Set.range fun p => levelReductionSemilinear C n i rfl (x i p))) ∧
      ∃ t' : EtaleHypercohomology (done (ZMod (ℓ ^ (n + 1))) X) (2 * d) →ₗ[ZMod (ℓ ^ (n + 1))] ZMod (ℓ ^ (n + 1)),
        ∀ i ≤ 2 * d, ∀ p q, t' ((second C x' n i p).comp (levelReductionSemilinear C n i rfl (x i q)) (𝟙 X) _) = if p = q then toZModPow (p := ℓ) (n + 1) s else 0 := by
  obtain ⟨u, u0, x, hx⟩ := family C (2 * d) D.r (fun i => i) fun i => D.e i
  obtain ⟨u', u0', x', hx'⟩ := family C (2 * d) D.r (fun i => 2 * d - i) D.e'
  obtain ⟨σ, σ0, hσ⟩ := descend C F t _ (top d)
  obtain ⟨g, g0, hg⟩ := common (ℓ := ℓ) (I := Fin (2 * d + 1))
    (fun i c => ∀ n (y : EtaleHypercohomology (done (ZMod (ℓ ^ (n + 1))) X) (i : ℕ)), (toZModPow (p := ℓ) (n + 1) c : ZMod (ℓ ^ (n + 1))) • y ∈ Submodule.span (ZMod (ℓ ^ (n + 1))) (Set.range fun p => levelReductionSemilinear C n (i : ℕ) rfl (x i p)))
    (fun i c c' h n y => by rw [map_mul, mul_smul]; exact Submodule.smul_mem _ _ (h n y))
    fun i => generate C F (D.e i) (x i) u (PadicInt.coe_ne_zero.2 u0) (hx i (Nat.le_of_lt_succ i.2))
  refine ⟨x, x', _, σ * (u * u') * g, mul_ne_zero (mul_ne_zero σ0 (mul_ne_zero u0 u0')) g0, rt_diagInt_eq_smul_diag C a b D x x' _ _ hx hx', fun n => ⟨fun i h y => ?_, ?_⟩⟩
  · rw [map_mul, mul_smul]
    exact Submodule.smul_mem _ _ (hg ⟨i, Nat.lt_succ_of_le h⟩ n y)
  obtain ⟨t', ht⟩ := hσ n
  refine ⟨(toZModPow (p := ℓ) (n + 1) g : ZMod (ℓ ^ (n + 1))) • t', fun i h p q => ?_⟩
  have e := ht (cupInt _ (Nat.add_sub_cancel' h) (x i q) (x' i p)) (if p = q then u * u' else 0) (by
    rw [rt_cupInt_eq_cup, hx _ h, hx' _ h, map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul, D.dual i h]
    split_ifs
    · rw [smul_eq_mul, smul_eq_mul, mul_one, PadicInt.coe_mul, mul_comm]
    · rw [smul_zero, smul_zero, PadicInt.coe_zero])
  rw [lv_cupInt_eq_comp C _ n i (2 * d - i) _ rfl (by omega)] at e
  rw [second, dite_eq_left h, LinearMap.smul_apply, e, smul_eq_mul, ← map_mul]
  split_ifs
  · rw [mul_comm]
  · rw [mul_zero, mul_zero, map_zero]

theorem clear {B E U : Scheme.{0}} {i : ℕ} (e : E ⟶ B) (s : U ⟶ B) (j : U ⟶ Y) (M : H ℓ Y i) (R : H ℓ B i) (h : pull e i R = 0) (h' : pull s i R = pull j i M) :
    ∃ (c : ℤ_[ℓ]) (M' : IntegralAdicCohomology ℓ Y i) (R' : IntegralAdicCohomology ℓ B i), c ≠ 0 ∧ rt C M' = (c : ℚ_[ℓ]) • M ∧ rt C R' = (c : ℚ_[ℓ]) • R ∧ pullInt e i R' = 0 ∧ pullInt s i R' = pullInt j i M' := by
  obtain ⟨c₁, n₁, M₁, h₁⟩ := exists_rt_eq_smul C M
  obtain ⟨c₂, n₂, R₂, h₂⟩ := exists_rt_eq_smul C ((c₁ : ℚ_[ℓ]) • R)
  obtain ⟨m, hm⟩ := C.rat_eq (pullInt e i R₂) 0 (show rt C _ = rt C _ by rw [rt_pullInt_eq_pull, h₂, map_smul, map_smul, h, map_zero, smul_zero, smul_zero])
  obtain ⟨m', hm'⟩ := C.rat_eq (pullInt s i R₂) (pullInt j i (c₂ • M₁))
    (show rt C _ = rt C _ by rw [rt_pullInt_eq_pull, rt_pullInt_eq_pull, h₂, map_padicInt_smul₂, h₁, map_smul, map_smul, map_smul, map_smul, h'])
  refine ⟨ℓ ^ m * (ℓ ^ m' * (c₂ * c₁)), (ℓ : ℤ_[ℓ]) ^ m • (ℓ : ℤ_[ℓ]) ^ m' • c₂ • M₁, (ℓ : ℤ_[ℓ]) ^ m • (ℓ : ℤ_[ℓ]) ^ m' • R₂,
    mul_ne_zero (pow_ne m) (mul_ne_zero (pow_ne m') (mul_ne_zero n₂ n₁)), ?_, ?_, ?_, ?_⟩
  · rw [map_padicInt_smul₂, map_padicInt_smul₂, map_padicInt_smul₂, h₁, PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_mul, mul_smul, mul_smul, mul_smul]
  · rw [map_padicInt_smul₂, map_padicInt_smul₂, h₂, PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_mul, mul_smul, mul_smul, mul_smul]
  · rw [map_smul, map_smul, smul_comm, hm, smul_zero, smul_zero]
  · rw [map_smul, map_smul, hm', ← map_smul, ← map_smul]

theorem solve {K V W W' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] (π : V →ₗ[K] W) (γ : V →ₗ[K] W')
    (M Δ : V) (R : W) (s c e w : K) (hs : s ≠ 0) (hc : c ≠ 0) (h : s • (π (c • M) - c • R) = e • π (w • Δ)) (h' : s • γ (c • M) = e • γ (w • Δ)) :
    ∃ a : K, π (M - a • Δ) = R ∧ γ (M - a • Δ) = 0 := by
  simp only [map_smul, ← smul_sub, smul_smul] at h h'
  refine ⟨(s * c)⁻¹ * (e * w), ?_, ?_⟩
  · rw [map_sub, map_smul, mul_smul, ← h, inv_smul_smul₀ (mul_ne_zero hs hc), sub_sub_cancel]
  · rw [map_sub, map_smul, mul_smul, ← h', inv_smul_smul₀ (mul_ne_zero hs hc), sub_self]

end Key

open Key in
theorem st_key (cup : Cup) (lift : All Lift) (graphClass : All GraphClass) : St_key := by
  intro κ _ _ ℓ _ hl d X S Y B U f hf b _ _ p₁ p₂ sq γ γ₁ γ₂ j _ hj n c _ s hs t D M R hR hM
  have C := cup ℓ
  have good (m) := EtaleCohomologyTheory.good_of_smoothProper (l := ℓ) hl.isUnit hf.sp m
  have F : AllFin ℓ X := by
    rintro (_ | m) i
    · have := EtaleCohomologyTheory.TorsionEtaleCohomology.sub_zero (l := ℓ) (X := X) i
      infer_instance
    · have := (good m).finite hl i
      exact Finite.of_equiv _ (EtaleCohomologyTheory.levelCohomologyEquiv X (m + 1) i).toEquiv.symm
  have := (good 0).pr
  have : IsProper p₂ := MorphismProperty.of_isPullback (P := @IsProper) sq this
  have : IsProper (p₁ ≫ f) := by rw [sq.w]; infer_instance
  have : IsClosedImmersion (γ ≫ p₂) := by rw [γ₂]; infer_instance
  have : IsClosedImmersion γ := IsClosedImmersion.of_comp γ p₂
  obtain ⟨x, x', w, σ, σ0, hΔ, hx⟩ := families C p₁ (p₂ ≫ b) F D
  obtain ⟨e, M', R', e0, eM, eR, hR', hM'⟩ := clear C _ s j M R hR hM
  have hπ : s ≫ c ≫ pullback.fst _ _ = j := hs.w.trans (Category.id_comp _)
  obtain ⟨z, h₁, h₂⟩ := limit C _ (top d) (σ ^ (4 * d + 3) • (pullInt (c ≫ pullback.fst _ _) _ M' - R')) (pullInt (c ≫ pullback.fst _ _) _ (diagInt x x' p₁ (p₂ ≫ b)))
    (σ ^ (4 * d + 3) • pullInt γ _ M') (pullInt γ _ (diagInt x x' p₁ (p₂ ≫ b))) fun m => by
    obtain ⟨δ, δ₁, δ₂⟩ := lift _ ℓ (m + 1) κ hl Y B S U (p₁ ≫ f) n c γ j s hj hs _ (levelReductionSemilinear C m _ (top d) R') (by rw [← lv_pullInt_eq, hR', map_zero])
    obtain ⟨gen, t', ht⟩ := hx m
    have δ₃ : puL _ j _ δ = puL _ j _ (levelReductionSemilinear C m _ (top d) M') := by
      rw [← lv_pullInt_eq, ← hM', lv_pullInt_eq, ← δ₁, ← EtaleCohomologyTheory.puL_comp', hπ]
    obtain ⟨y, hy⟩ := graphClass _ ℓ (m + 1) κ hl d X S Y U f (good m) b p₁ p₂ sq γ γ₁ γ₂ j hj t' (fun i => Fin (D.r i)) _ (second C x' m) _ gen
      (fun i h p q => by convert ht i h p q) (levelReductionSemilinear C m _ (top d) M' - δ) (by rw [map_sub, δ₃, sub_self])
    rw [← lv_diagInt_eq_diagD, ← map_pow] at hy
    refine ⟨y, ?_, ?_⟩
    · rw [map_smulₛₗ, map_sub, lv_pullInt_eq, lv_pullInt_eq, ← δ₁, ← map_sub, ← map_smul, hy, map_smul]
    · rw [map_smulₛₗ, lv_pullInt_eq, lv_pullInt_eq, ← map_smul _ y, ← hy, map_smul, map_sub, δ₂, sub_zero]
  have h₁ := congrArg (rt C) h₁
  have h₂ := congrArg (rt C) h₂
  rw [map_padicInt_smul₂, map_padicInt_smul₂, map_sub, rt_pullInt_eq_pull, rt_pullInt_eq_pull, eM, eR, hΔ] at h₁
  rw [map_padicInt_smul₂, map_padicInt_smul₂, rt_pullInt_eq_pull, rt_pullInt_eq_pull, eM, hΔ] at h₂
  exact solve _ _ M _ R _ _ _ _ (PadicInt.coe_ne_zero.2 (pow_ne_zero _ σ0)) (PadicInt.coe_ne_zero.2 e0) h₁ h₂

end MainClauses.ArithmeticGeometry.Chow
