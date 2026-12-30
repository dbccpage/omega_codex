import Gln.Results.Clauses.Motives.Correspondences.AdicCoefficientSteps
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.EtalePropertiesLemmas
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.IntegralCohomologyFunctor

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TensorProduct ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂ SP IsFiniteEtale)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.Chow.Duality

variable {ℓ : ℕ} [Fact ℓ.Prime] {d : ℕ} {X Y Z : Scheme.{0}}

abbrev tr (c : X ⟶ Y) (i : ℕ) : H ℓ X i →ₗ[ℚ_[ℓ]] H ℓ Y i := (EtaleCohomologyTheory.W ℓ).tr c i

theorem pull_comp (a : X ⟶ Y) (b : Y ⟶ Z) (i : ℕ) (x : H ℓ Z i) : pull (a ≫ b) i x = pull a i (pull b i x) :=
  LinearMap.congr_fun (EtaleCohomologyTheory.W_pull_comp a b i) x

theorem sp_comp {f : Y ⟶ Sp Qb} (hf : SP d f) {c : X ⟶ Y} (hc : IsFiniteEtale c) : SP d (c ≫ f) := by
  obtain ⟨h₁, M, e, he, h⟩ := hf
  obtain ⟨h₂, h₃⟩ := hc
  refine ⟨?_, M, c ≫ e, inferInstance, by rw [Category.assoc, h]⟩
  have : SmoothOfRelativeDimension (0 + d) (c ≫ f) := inferInstance
  rwa [zero_add] at this

theorem pow_ne (m : ℕ) : (ℓ : ℚ_[ℓ]) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)

theorem lin_ext (S : St_cup ℓ) {i : ℕ} {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V] (F G : H ℓ X i →ₗ[ℚ_[ℓ]] V)
    (h : ∀ x, F (rat x) = G (rat x)) : F = G := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨m, x, e⟩ := S.rat_surj v
  have := h x
  rw [← e, map_smul, map_smul] at this
  exact smul_right_injective V (pow_ne m) this

theorem bilin_ext (S : St_cup ℓ) {i j : ℕ} (F G : H ℓ X i →ₗ[ℚ_[ℓ]] H ℓ Y j →ₗ[ℚ_[ℓ]] ℚ_[ℓ])
    (h : ∀ x y, F (rat x) (rat y) = G (rat x) (rat y)) (x y) : F x y = G x y := by
  rw [lin_ext S F G fun x => lin_ext S _ _ (h x)]

def form (T : EtaleCohomologyTheory.TrFam ℓ d) (f : X ⟶ Sp Qb) (i j : ℕ) : H ℓ X i →ₗ[ℚ_[ℓ]] H ℓ X j →ₗ[ℚ_[ℓ]] ℚ_[ℓ] := EtaleCohomologyTheory.traceFamilyPairing T f i j

theorem form_nondeg (T : EtaleCohomologyTheory.TrFam ℓ d) {f : X ⟶ Sp Qb} (hf : SP d f) {i j : ℕ} (h : i + j = 2 * d) (x : H ℓ X i)
    (hx : ∀ y, form T f i j x y = 0) : x = 0 := EtaleCohomologyTheory.traceFamilyPairing_nondegenerate T hf h x hx

theorem form_adj (S : St_cup ℓ) (T : EtaleCohomologyTheory.TrFam ℓ d) {f : Y ⟶ Sp Qb} (hf : SP d f) {c : X ⟶ Y} (hc : IsFiniteEtale c) {i j : ℕ} (h : i + j = 2 * d)
    (x : H ℓ X i) (y : H ℓ Y j) : form T f i j (tr c i x) y = form T (c ≫ f) i j x (pull c j y) :=
  bilin_ext S (form T f i j ∘ₗ tr c i) ((form T (c ≫ f) i j).compl₂ (pull c j)) (fun x y => EtaleCohomologyTheory.traceFamilyPairing_tr_left T f c hf hc h x y) x y

theorem form_cup (S : St_cup ℓ) (T : EtaleCohomologyTheory.TrFam ℓ d) {f : X ⟶ Sp Qb} (hf : SP d f) :
    ∃ τ : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ], ∀ i j (h : i + j = 2 * d) x y, form T f i j x y = τ (adicCupProduct _ h x y) := by
  obtain ⟨t, ht, -⟩ := EtaleCohomologyTheory.exists_lim_fun (fun n => T.t f n ∘ₗ EtaleCohomologyTheory.adicLimitEval X (2 * d) n) fun n m e x => by
    change EtaleCohomologyTheory.Zn.r e (T.t f n (x.1 n)) = T.t f m (x.1 m)
    rw [T.red f hf, x.2 n m e]
  obtain ⟨τ, hτ⟩ : ∃ τ : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ], ∀ x, τ (rat x) = t x :=
    ⟨(show EtaleCohomologyTheory.RationalAdicCohomology ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ] from (Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ] ∘ₗ t).liftBaseChange ℚ_[ℓ]),
      fun x => (LinearMap.liftBaseChange_tmul ℚ_[ℓ] _ 1 x).trans (one_smul _ _)⟩
  refine ⟨τ, fun i j h => bilin_ext S _ ((adicCupProduct _ h).compr₂ τ) fun x y => ?_⟩
  obtain ⟨B, hB, hB'⟩ := EtaleCohomologyTheory.traceFamilyPairing_spec T hf h
  rw [LinearMap.compr₂_apply, S.rat_cup, hτ]
  refine (hB' x y).trans (congrArg _ (EtaleCohomologyTheory.padic_ext fun n => ?_))
  exact (hB _ x y).trans (ht (n + 1) (cupInt _ h x y)).symm

theorem cup_nondeg (S : St_cup ℓ) {f : X ⟶ Sp Qb} (hf : SP d f) {i j : ℕ} (h : i + j = 2 * d) (x : H ℓ X i)
    (hx : ∀ y, adicCupProduct _ h x y = 0) : x = 0 := by
  obtain ⟨T⟩ := EtaleCohomologyTheory.TrFam.nonempty ℓ d
  obtain ⟨τ, hτ⟩ := form_cup S T hf
  exact form_nondeg T hf h x fun y => by rw [hτ _ _ h, hx, map_zero]

theorem tr_cup (S : St_cup ℓ) {f : Y ⟶ Sp Qb} (hf : SP d f) {c : X ⟶ Y} (hc : IsFiniteEtale c) {i j : ℕ} (h : i + j = 2 * d)
    (x : H ℓ X i) (y : H ℓ Y j) : tr c (2 * d) (adicCupProduct _ h x (pull c j y)) = adicCupProduct _ h (tr c i x) y := by
  obtain ⟨T⟩ := EtaleCohomologyTheory.TrFam.nonempty ℓ d
  obtain ⟨τ, hτ⟩ := form_cup S T hf
  obtain ⟨σ, hσ⟩ := form_cup S T (sp_comp hf hc)
  refine sub_eq_zero.1 (form_nondeg T hf (Nat.add_zero _) _ fun z => ?_)
  rw [map_sub, LinearMap.sub_apply, form_adj S T hf hc (Nat.add_zero _), hσ _ _ (Nat.add_zero _), hτ _ _ (Nat.add_zero _),
    S.assoc h (Nat.add_zero j) _ h, S.assoc h (Nat.add_zero j) _ h, ← S.pull_cup, ← hσ, ← hτ, form_adj S T hf hc h, sub_self]

theorem tr_comp (S : St_cup ℓ) {f : Z ⟶ Sp Qb} (hf : SP d f) {b : Y ⟶ Z} (hb : IsFiniteEtale b) {c : X ⟶ Y} (hc : IsFiniteEtale c)
    (x : H ℓ X (2 * d)) : tr (c ≫ b) _ x = tr b _ (tr c _ x) := by
  obtain ⟨T⟩ := EtaleCohomologyTheory.TrFam.nonempty ℓ d
  have hcb : IsFiniteEtale (c ≫ b) := by
    obtain ⟨_, _⟩ := hb
    obtain ⟨_, _⟩ := hc
    exact ⟨inferInstance, inferInstance⟩
  refine sub_eq_zero.1 (form_nondeg T hf (Nat.add_zero _) _ fun z => ?_)
  rw [map_sub, LinearMap.sub_apply, form_adj S T hf hcb (Nat.add_zero _), form_adj S T hf hb (Nat.add_zero _),
    form_adj S T (sp_comp hf hb) hc (Nat.add_zero _), pull_comp, Category.assoc, sub_self]

theorem rat_zero (S : St_cup ℓ) (i : ℕ) : rat (0 : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) = 0 := by
  have := S.rat_smul 0 (0 : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i)
  rwa [smul_zero, PadicInt.coe_zero, zero_smul] at this

theorem eq_zero_of_parts (S : St_cup ℓ) {I : Type} [Fintype I] {V : I → Scheme.{0}} (a : ∀ k, V k ⟶ X)
    (ha : ∀ k, IsOpenImmersion (a k)) (cov : ∀ x, ∃! k, x ∈ Set.range (a k)) {i : ℕ} (v : H ℓ X i) (hv : ∀ k, pull (a k) i v = 0) : v = 0 := by
  obtain ⟨m, x, e⟩ := S.rat_surj v
  have h : ∀ k, ∃ n : ℕ, (ℓ : ℤ_[ℓ]) ^ n • pullInt (a k) i x = (ℓ : ℤ_[ℓ]) ^ n • 0 := fun k =>
    S.rat_eq _ _ (by rw [← S.rat_pull, ← e, map_smul, hv, smul_zero, rat_zero S])
  choose n hn using h
  have h₁ : ∀ k, pullInt (a k) i ((ℓ : ℤ_[ℓ]) ^ (∑ k, n k) • x) = 0 := fun k => by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    rw [map_smul, hr, pow_add, mul_smul, hn, smul_zero, smul_zero]
  have h₂ : ∀ y : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i, (∀ k, pullInt (a k) i y = 0) → y = 0 := fun y hy => S.ext _ _ fun r => by
    refine congrArg (EtaleCohomologyTheory.levelCohomologyEquiv X (r + 1) i) (EtaleCohomologyTheory.torsionCohomology_eq_zero_of_pb_cover I V a ha cov i (r + 1) (y.1 (r + 1)) fun k => ?_)
    rw [← EtaleCohomologyTheory.pull_zn_eq_hn_pb]
    refine (EtaleCohomologyTheory.levelCohomologyEquiv (V k) (r + 1) i).injective ?_
    rw [EtaleCohomologyTheory.levelCohomologyEquiv_pull]
    have := S.level_pull (a k) y r
    rw [hy] at this
    exact this.symm
  have h₃ := congrArg rat (h₂ _ h₁)
  rw [S.rat_smul, rat_zero S, ← e, smul_smul] at h₃
  refine (smul_eq_zero.1 h₃).resolve_left (mul_ne_zero ?_ (pow_ne m))
  rw [PadicInt.coe_pow, PadicInt.coe_natCast]
  exact pow_ne _

theorem rat_sum (S : St_cup ℓ) {i : ℕ} {I : Type} (s : Finset I) (x : I → EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) : rat (∑ k ∈ s, x k) = ∑ k ∈ s, rat (x k) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, rat_zero S]
  | cons a s h ih => rw [Finset.sum_cons, Finset.sum_cons, S.rat_add, ih]

theorem pull_tr_one (S : St_cup ℓ) {c : X ⟶ Y} (hc : IsFiniteEtale c) (p : Sp Qb ⟶ Y) [Finite {x : Sp Qb ⟶ X // x ≫ c = p}] :
    pull p 0 (tr c 0 (one ℓ X)) = (Nat.card {x : Sp Qb ⟶ X // x ≫ c = p} : ℚ_[ℓ]) • one ℓ (Sp Qb) := by
  obtain ⟨_, _⟩ := hc
  have := Fintype.ofFinite {x : Sp Qb ⟶ X // x ≫ c = p}
  have h := EtaleCohomologyTheory.adicPullback_trace (l := ℓ) (𝟙 _) c p {x : Sp Qb ⟶ X // x ≫ c = p} (fun x => x.1) (fun x => x.2) (fun q x hq hx => by
    rw [Category.comp_id] at hq
    subst hq
    exact ⟨⟨x, by simpa using hx⟩, by simp, fun y hy => Subtype.ext (by simpa using hy)⟩) 0 (oneInt ℓ X)
  have e₁ : tr c 0 (one ℓ X) = rat (EtaleCohomologyTheory.adicTrace c 0 (oneInt ℓ X)) := EtaleCohomologyTheory.W_tmul_tr c 0 1 _
  have e₂ : ∀ x : Sp Qb ⟶ X, rat (pullInt x 0 (oneInt ℓ X)) = one ℓ (Sp Qb) := fun x => (S.rat_pull x (oneInt ℓ X)).symm.trans (S.pull_one x)
  have e₃ : pullInt p 0 (EtaleCohomologyTheory.adicTrace c 0 (oneInt ℓ X)) = ∑ x : {x : Sp Qb ⟶ X // x ≫ c = p}, pullInt x.1 0 (oneInt ℓ X) := h
  rw [e₁, S.rat_pull, e₃, rat_sum S, Finset.sum_congr rfl fun x _ => e₂ x.1,
    Finset.sum_const, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul, Finset.card_univ]

end MainClauses.ArithmeticGeometry.Chow.Duality
