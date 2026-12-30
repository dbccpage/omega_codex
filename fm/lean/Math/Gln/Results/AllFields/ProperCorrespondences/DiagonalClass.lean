import Gln.Results.AllFields.ProperCorrespondences.CupProductPairing

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.ProperChow

namespace Diagonal

section level

open EtaleCohomologyTheory

variable {Λ : Type} [CommRing Λ] {T W X : Scheme.{0}}

theorem comm₀ {m : ℤ} (x : EtaleHypercohomology (done Λ X) m) (u : EtaleHypercohomology (done Λ X) 0) : x.comp u (𝟙 X) m = u.comp x (𝟙 X) m := by
  rw [cup_comm x u (add_zero m), mul_zero, Int.negOnePow_zero, one_smul]

theorem pull_zero {e e' : ℤ} (he : e + e = e') (t : EtaleHypercohomology (done Λ X) e →ₗ[Λ] Λ) {t' : EtaleHypercohomology (done Λ W) e' →ₗ[Λ] Λ} (ht' : Perfect t') {Δ : X ⟶ W} [IsClosedImmersion Δ]
    {δ : EtaleHypercohomology (done Λ W) e} (hδ : IsDiag he t t' Δ δ) (g : T ⟶ W) (hg : ∀ x, g x ∉ Set.range Δ) : puL Λ g e δ = 0 := by
  obtain ⟨S⟩ := Loc.RS.nonempty Δ.isClosedEmbedding.isClosed_range (Loc.bdd_one (Λ := Λ) W)
  obtain ⟨b, rfl⟩ := Loc.exists_lift he t ht' hδ S
  change (DerivedArrowOver.u g).act _ e = 0
  rw [DerivedArrowOver.act_act _ _ _ (Category.comp_id g) (zero_add e) (zero_add e) (add_zero 0), Loc.sub_zero_src (Loc.isZero_of_van S.van g hg) (DerivedArrowOver.comp _ _ _ _ _ _), Loc.zero_act]

theorem inverse {e m n : ℤ} (hn : n = e) (hm : m = 0) (t t₀ : EtaleHypercohomology (done Λ X) e →ₗ[Λ] Λ) {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → EtaleHypercohomology (done Λ X) n)
    (b : ι → EtaleHypercohomology (done Λ X) m) (s : Λ) (gen : ∀ y, s • y ∈ Submodule.span Λ (Set.range a))
    (dual : ∀ j j', t ((b j).comp (a j') (𝟙 X) e (Category.id_comp _) (by omega)) = if j = j' then s else 0) :
    ∃ v : EtaleHypercohomology (done Λ X) 0, ∀ y, t (v.comp y (𝟙 X) e) = s * s * t₀ y := by
  subst hn hm
  refine ⟨∑ j, (t₀ (a j) * s) • b j, fun y => ?_⟩
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun Λ).1 (gen y)
  have hb (j) : s * t ((b j).comp y (𝟙 X) n) = r j * s := by
    rw [← smul_eq_mul, ← map_smul, ← DerivedArrowOver.comp_smul, ← hr, DerivedArrowOver.comp_sum', map_sum]
    simp_rw [DerivedArrowOver.comp_smul, map_smul, dual]
    simp [Finset.sum_ite_eq]
  have hy : s * t₀ y = ∑ j, r j * t₀ (a j) := by
    rw [← smul_eq_mul, ← map_smul, ← hr, map_sum]
    simp_rw [map_smul, smul_eq_mul]
  rw [mul_assoc, hy, Finset.mul_sum, DerivedArrowOver.sum_comp', map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [DerivedArrowOver.smul_comp, map_smul, smul_eq_mul, mul_assoc, hb]
  ring

variable {d : ℕ} (ι : ℕ → Type) [∀ i, Fintype (ι i)] (a : ∀ i : ℕ, ι i → EtaleHypercohomology (done Λ X) i) (b : ∀ i : ℕ, ι i → EtaleHypercohomology (done Λ X) (2 * d - i))

theorem diag_pull (g : T ⟶ W) (p₁ p₂ : W ⟶ X) : puL Λ g _ (kunnethDiagonalClass p₁ p₂ d ι a b) = kunnethDiagonalClass (g ≫ p₁) (g ≫ p₂) d ι a b := by
  simp only [kunnethDiagonalClass, map_sum, puL_box]
  rfl

theorem diag_mul (α β : T ⟶ X) (u v : EtaleHypercohomology (done Λ X) 0) (c : Λ) (h : u.comp v (𝟙 X) 0 = c • DerivedArrowOver.id _) :
    (kunnethDiagonalClass α β d ι a fun i j => (b i j).comp u (𝟙 X) _).comp (puL Λ β 0 v) (𝟙 T) (2 * d) = c • kunnethDiagonalClass α β d ι a b := by
  rw [kunnethDiagonalClass, kunnethDiagonalClass, DerivedArrowOver.sum_comp', Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DerivedArrowOver.sum_comp', Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [box, box, DerivedArrowOver.assoc1 (b := 2 * d - i) _ _ _ (by omega) (by omega) (by omega), ← puL_mul β (add_zero _),
    DerivedArrowOver.assoc1 (b := 0) _ u v (by omega) (by omega) (by omega), h, DerivedArrowOver.comp_smul, DerivedArrowOver.comp_id, map_smul, DerivedArrowOver.comp_smul]

variable {κ : Type} [Field κ] [IsAlgClosed κ] {l k : ℕ} [hΛ : Coef Λ l k] (hl : (l : κ) ≠ 0) {f : X ⟶ Sp κ} (hf : Good Λ d f)
  {p₁ p₂ : W ⟶ X} (sq : IsPullback p₁ p₂ f f) {Δ : X ⟶ W} [IsClosedImmersion Δ] (h₁ : Δ ≫ p₁ = 𝟙 X) (h₂ : Δ ≫ p₂ = 𝟙 X) (g : T ⟶ W) (hg : ∀ x, g x ∉ Set.range Δ)
  [∀ i, DecidableEq (ι i)] (s : Λ) (gen : ∀ i ≤ 2 * d, ∀ x : EtaleHypercohomology (done Λ X) i, s • x ∈ Submodule.span Λ (Set.range (a i)))
  {t : EtaleHypercohomology (done Λ X) (2 * d) →ₗ[Λ] Λ} (dual : ∀ i ≤ 2 * d, ∀ j j', t ((b i j).comp (a i j') (𝟙 X) _) = if j = j' then s else 0)

include hΛ hl hf sq h₁ h₂ hg gen dual

theorem perfect_case (ht : Perfect t) : s ^ (2 * (2 * d + 1)) • s • kunnethDiagonalClass (g ≫ p₁) (g ≫ p₂) d ι a b = 0 := by
  have hcd : ∀ n : ℤ, 2 * d < n → ∀ x : EtaleHypercohomology (done Λ X) n, x = 0 := fun n hn x => @Subsingleton.elim _ (Good.cd hl hf (one Λ X) n hn) x 0
  have he' : (2 * d : ℤ) + 2 * d = 2 * d + 2 * d := rfl
  obtain ⟨t', ht', hprod, -⟩ := exists_perfect_prod hl hf sq (e := 2 * d) rfl he' ht
  obtain ⟨δ, hδ'⟩ := (ht' (done Λ W) 0 0 (2 * d) (2 * d) (by omega)).2 (t ∘ₗ puL Λ Δ (2 * d))
  have hδ : IsDiag he' t t' Δ δ := fun z => by
    have := LinearMap.congr_fun hδ' z
    simpa [DerivedArrowOver.actL_apply', DerivedArrowOver.act_id_map] using this
  have := hf.pr
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom f
  have hind : ∀ i ≤ 2 * d, ∀ r : ι i → Λ, ∑ j, r j • a i j = 0 → ∀ j, s * r j = 0 := by
    intro i hi r hr j'
    have := congrArg (fun x => t ((b i j').comp x (𝟙 X) (2 * d))) hr
    simp only [DerivedArrowOver.comp_sum', DerivedArrowOver.comp_smul, map_sum, map_smul, dual i hi, DerivedArrowOver.comp_zero, map_zero, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    rw [mul_comm]
    exact this
  let E := s • kunnethDiagonalClass p₁ p₂ d ι a b - (s * s) • δ
  have hgen : ∀ v ∈ Submodule.span Λ {w | ∃ (i : ℕ) (_ : i ≤ 2 * d) (j : ι i) (n : ℤ) (h : i + n = 2 * (d : ℤ))
      (y : EtaleHypercohomology (done Λ X) n), w = box p₁ p₂ (a i j) y (2 * d) h}, t' (E.comp v (𝟙 W) (2 * d + 2 * d)) = 0 := by
    intro v hv
    refine (Submodule.span_le (p := LinearMap.ker (t' ∘ₗ E.lcomp (g := 𝟙 W) (2 * d) (2 * d + 2 * d) (done Λ W) (𝟙 W) (by simp) (by omega)))).2 ?_ hv
    rintro _ ⟨i₀, hi₀, j, n, hn, y, rfl⟩
    obtain rfl : n = ((2 * d - i₀ : ℕ) : ℤ) := by omega
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, DerivedArrowOver.lcomp_apply, E]
    rw [DerivedArrowOver.sub_comp', DerivedArrowOver.smul_comp, DerivedArrowOver.smul_comp, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      pair_D p₁ p₂ t t' hprod hcd ι a b s gen dual i₀ hi₀ (a i₀ j) y, hδ, puL_box, h₁, h₂, puL_id, puL_id, sub_self]
  have hE : s ^ (2 * (2 * d + 1)) • E = 0 := Levels.eq_zero ht' he' _ fun w => by
    rw [DerivedArrowOver.smul_comp, ← DerivedArrowOver.comp_smul]
    exact hgen _ (kunneth_mem_span_box hf.pbc sq (2 * d) (fun n hn => Good.cd hl hf (one Λ X) n (by exact_mod_cast hn)) ι a s gen hind (2 * d) w)
  have k := congrArg (puL Λ g (2 * d)) hE
  rwa [map_smul, map_sub, map_smul, map_smul, pull_zero he' t ht' hδ g hg, smul_zero, sub_zero, map_zero, diag_pull] at k

theorem level : s ^ (4 * d + 5) • kunnethDiagonalClass (g ≫ p₁) (g ≫ p₂) d ι a b = 0 := by
  obtain ⟨t₀, ht⟩ := fin_perfect hl hf
  obtain ⟨u, hu'⟩ := (ht (done Λ X) 0 0 (2 * d) 0 (zero_add _)).2 t
  have hu (y) : t₀ (u.comp y (𝟙 X) (2 * d)) = t y := (congrArg t₀ (DerivedArrowOver.act_id_map u y (zero_add _)).symm).trans (LinearMap.congr_fun hu' y)
  obtain ⟨v, hv⟩ := inverse (by omega) (by omega) t t₀ (a (2 * d)) (b (2 * d)) s (gen _ le_rfl) (dual _ le_rfl)
  have uv : u.comp v (𝟙 X) 0 = (s * s) • DerivedArrowOver.id _ := ht.inj0 _ _ fun y => by
    rw [DerivedArrowOver.assoc1 (b := 2 * d) u v y (by omega) (by omega) (by omega), hu, hv, DerivedArrowOver.smul_comp, DerivedArrowOver.id_comp, map_smul, smul_eq_mul]
  have k := perfect_case ι a (fun i j => (b i j).comp u (𝟙 X) _) hl hf sq h₁ h₂ g hg s gen (t := t₀) (fun i hi j j' => by
    rw [comm₀, DerivedArrowOver.assoc1 (b := 2 * d) u _ _ (by omega) (by omega) (by omega), hu, dual i hi]) ht
  have k' := congrArg (fun z : EtaleHypercohomology (done Λ T) (2 * d) => z.comp (puL Λ (g ≫ p₂) 0 v) (𝟙 T) (2 * d)) k
  beta_reduce at k'
  rw [DerivedArrowOver.smul_comp, DerivedArrowOver.smul_comp, diag_mul ι a b _ _ u v _ uv, DerivedArrowOver.zero_comp, smul_smul, smul_smul] at k'
  rw [← k']
  congr 1
  ring

end level

open EtaleCohomologyTheory (EtaleHypercohomology done IntegralAdicCohomology AllFin)
open PadicInt (toZModPow)
open Chow (H cupInt Dual St_cup)
open Chow.Key

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{0}} (C : St_cup ℓ) {d : ℕ} (a b : Y ⟶ X)

theorem families (F : AllFin ℓ X) {t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]} (D : Dual d t) :
    ∃ (x : ∀ i, Fin (D.r i) → IntegralAdicCohomology ℓ X i) (x' : ∀ i, Fin (D.r i) → IntegralAdicCohomology ℓ X (2 * d - i)) (w : ℚ_[ℓ]) (s : ℤ_[ℓ]), w ≠ 0 ∧ s ≠ 0 ∧ rt C (diagInt x x' a b) = w • D.diag a b ∧ ∀ n,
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
  refine ⟨x, x', _, σ * (u * u') * g, mul_ne_zero (PadicInt.coe_ne_zero.2 u0) (PadicInt.coe_ne_zero.2 u0'), mul_ne_zero (mul_ne_zero σ0 (mul_ne_zero u0 u0')) g0,
    rt_diagInt_eq_smul_diag C a b D x x' _ _ hx hx', fun n => ⟨fun i h y => ?_, ?_⟩⟩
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

theorem eq_zero {i : ℕ} (e : ℤ) (h : (i : ℤ) = e) (x : IntegralAdicCohomology ℓ X i) (hx : ∀ n, levelReductionSemilinear C n e h x = 0) : x = 0 := by
  subst h
  exact C.ext _ _ fun n => (hx n).trans (map_zero (levelReductionSemilinear C n i rfl)).symm

end Diagonal

open Chow.Key in
theorem diagonal : St_Diagonal := fun ℓ _ d X f hf t D T a b w dis => by
  have C := Chow.st_cup ℓ
  have := hf.2
  obtain ⟨x, x', c, s, c0, s0, hΔ, hx⟩ := Diagonal.families C a b (Levels.allFin hf) D
  have zero : s ^ (4 * d + 5) • diagInt x x' a b = 0 := Diagonal.eq_zero C _ (top d) _ fun n => by
    obtain ⟨gen, t', ht⟩ := hx n
    have k := Diagonal.level (fun i => Fin (D.r i)) _ (second C x' n) EtaleCohomologyTheory.natCast_Qb_ne_zero (Levels.good (ℓ := ℓ) hf n) (IsPullback.of_hasPullback f f)
      (pullback.diagonal_fst f) (pullback.diagonal_snd f) (pullback.lift a b w) (fun p => Set.disjoint_left.1 dis ⟨p, rfl⟩) _ gen ht
    rw [pullback.lift_fst, pullback.lift_snd] at k
    rw [map_smulₛₗ, map_pow, lv_diagInt_eq_diagD]
    exact k
  have k := congrArg (rt C) zero
  rw [map_padicInt_smul₂, hΔ, map_zero, smul_smul] at k
  exact (smul_eq_zero.1 k).resolve_left (mul_ne_zero (PadicInt.coe_ne_zero.2 (pow_ne_zero _ s0)) c0)

end MainClauses.ArithmeticGeometry.ProperChow
