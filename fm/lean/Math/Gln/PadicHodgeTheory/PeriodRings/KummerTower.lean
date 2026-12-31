import Gln.PadicHodgeTheory.PeriodRings.ResidueWittField

open WittVector NNReal Filter Topology
noncomputable section
namespace PeriodRingTheory

variable {p : ℕ} [Fact p.Prime] {O K : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]

local notation "𝒪" => AlgClosureIntegers O K
local notation "𝐂" => CompletedAlgebraicClosure O K
local notation "𝐁" => BB p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K)

theorem exists_of_step {ι : Type} [Fintype ι] (π : ι → 𝐂) (hπ : ∀ i, ‖π i‖ ≤ 1)
    (T : Subring (Ainf p 𝒪)) (S : Set 𝐂) (hS : ∀ c ∈ S, ‖c‖ ≤ 1)
    (step : ∀ c ∈ S, ∃ y : ι → Ainf p 𝒪, (∀ i, y i ∈ T) ∧
      ∃ c' ∈ S, c = ∑ i, theta p 𝒪 𝐂 (y i) * π i + p * c') {c : 𝐂} (hc : c ∈ S) :
    ∃ w : ι → Ainf p 𝒪, (∀ i n, ∃ y ∈ T, (p : Ainf p 𝒪) ^ n ∣ w i - y) ∧
      c = ∑ i, theta p 𝒪 𝐂 (w i) * π i := by
  choose! y hy f hf e using step
  have hn : ∀ n, f^[n] c ∈ S := fun n => Set.MapsTo.iterate hf n hc
  let a : ℕ → ι → Ainf p 𝒪 := fun n i => ∑ j ∈ Finset.range n, p ^ j * y (f^[j] c) i
  have ha : ∀ n, c = ∑ i, theta p 𝒪 𝐂 (a n i) * π i + p ^ n * f^[n] c := fun n => by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      rw [e _ (hn n)] at ih
      simp only [a, Finset.sum_range_succ, map_add, map_mul, map_pow, map_natCast, add_mul,
        Finset.sum_add_distrib, Function.iterate_succ_apply', mul_assoc, ← Finset.mul_sum] at ih ⊢
      linear_combination ih
  choose w hw using fun i => exists_lim_Ainf (a · i) fun n => by simp [a, Finset.sum_range_succ]
  refine ⟨w, fun i n => ⟨_, sum_mem fun j _ =>
    mul_mem (pow_mem (natCast_mem _ p) j) (hy _ (hn j) i), hw i n⟩, ?_⟩
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : 𝐂))
    (IsC.norm_p 𝒪)) fun n => ?_
  choose b hb using fun i => hw i n
  rw [show c - ∑ i, theta p 𝒪 𝐂 (w i) * π i =
      p ^ n * (f^[n] c - ∑ i, theta p 𝒪 𝐂 (b i) * π i) by
    simp only [eq_add_of_sub_eq (hb _), map_add, map_mul, map_pow, map_natCast, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    linear_combination ha n, norm_mul, norm_pow]
  refine mul_le_of_le_one_right (by positivity) ((norm_sub_le_max _ _).trans (max_le (hS _ (hn n))
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_)))
  rw [norm_mul]
  exact mul_le_one₀ (norm_theta_le _) (norm_nonneg _) (hπ i)

theorem ainfGaloisAction_eq_of_near {g : GalK K} {T : Subring (Ainf p 𝒪)} (hT : ∀ y ∈ T, ainfGaloisAction g y = y)
    {w : Ainf p 𝒪} (h : ∀ n, ∃ y ∈ T, (p : Ainf p 𝒪) ^ n ∣ w - y) : ainfGaloisAction g w = w := by
  refine sub_eq_zero.1 (IsHausdorff.haus' (I := Ideal.span {(p : Ainf p 𝒪)}) _ fun n => ?_)
  obtain ⟨y, hy, h⟩ := h n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have h' := map_dvd (ainfGaloisAction g) h
  rw [map_pow, map_natCast, map_sub, hT y hy] at h'
  exact sub_sub_sub_cancel_right (ainfGaloisAction g w) w y ▸ h'.sub h

theorem smul_p (g : GalK K) : g • (p : 𝐂) = p :=
  map_natCast (MulSemiringAction.toRingHom _ 𝐂 g) p

theorem exists_expansion {J : Subgroup (GalK K)} (hJ : J ≤ inertia O K) {π : 𝐂} {e : ℕ}
    (hπ : ∀ g ∈ J, g • π = π) (he : ‖π‖ ^ e = ‖(p : 𝐂)‖) (π0 : π ≠ 0) (π1 : ‖π‖ < 1)
    (unif : ∀ c : 𝐂, c ≠ 0 → (∀ g ∈ J, g • c = c) → ∃ n : ℤ, ‖c‖ = ‖π‖ ^ n)
    {c : 𝐂} (hc : ∀ g ∈ J, g • c = c) (h1 : ‖c‖ ≤ 1) : ∃ w : Fin e → Ainf p 𝒪,
      (∀ i n, (w i).coeff n ∈ kap p O K) ∧ c = ∑ i, theta p 𝒪 𝐂 (w i) * π ^ (i : ℕ) := by
  let S := {c : 𝐂 | (∀ g ∈ J, g • c = c) ∧ ‖c‖ ≤ 1}
  have p0 : (p : 𝐂) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have digits : ∀ n, ∀ c ∈ S, ∃ y : Fin n → PreTilt 𝒪 p, (∀ i, y i ∈ kap p O K) ∧
      ∃ c' ∈ S, c = ∑ i, sharp p 𝒪 𝐂 (y i) * π ^ (i : ℕ) + π ^ n * c' := by
    intro n
    induction n with
    | zero => exact fun c hc => ⟨0, by simp, c, hc, by simp⟩
    | succ n ih =>
      intro c hc
      obtain ⟨y, hy, h⟩ := exists_kap_near' (p := p) c hc.2
      have fix : ∀ g ∈ J, g • (c - sharp p 𝒪 𝐂 y) = c - sharp p 𝒪 𝐂 y := fun g hg => by
        rw [smul_sub, hc.1 g hg, ← sharp_smul, mem_kap.1 hy g (hJ hg)]
      obtain ⟨z, hz, c', hc', e⟩ := ih ((c - sharp p 𝒪 𝐂 y) / π) ⟨fun g hg => by
        rw [smul_div₀', fix g hg, hπ g hg], by
          rw [norm_div, div_le_one (norm_pos_iff.2 π0)]
          by_cases h0 : c - sharp p 𝒪 𝐂 y = 0
          · simp [h0]
          obtain ⟨k, hk⟩ := unif _ h0 fix
          rw [hk] at h ⊢
          simpa using zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.2 π0) π1.le
            (show 1 ≤ k from (zpow_lt_one_iff_right_of_lt_one₀ (norm_pos_iff.2 π0) π1).1 h)⟩
      refine ⟨Fin.cons y z, Fin.cases hy hz, c', hc', ?_⟩
      rw [div_eq_iff π0] at e
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_succ, pow_succ,
        ← mul_assoc, ← Finset.sum_mul, Fin.val_zero]
      linear_combination e
  have hT : ∀ g ∈ inertia O K, ∀ y ∈ (K0 p O K).comap (ιb p 𝒪 𝐂), ainfGaloisAction g y = y :=
    fun g hg y hy => ιb_injective ((smul_ιb g y).symm.trans (smul_K0 hg hy))
  obtain ⟨w, hw, e⟩ := exists_of_step (fun i : Fin e => π ^ (i : ℕ))
    (fun i => by simpa using pow_le_one₀ (norm_nonneg _) π1.le) ((K0 p O K).comap (ιb p 𝒪 𝐂)) S
    (fun _ h => h.2) (c := c) (fun c hc => by
      obtain ⟨y, hy, c', hc', e'⟩ := digits e c hc
      refine ⟨fun i => teichmuller p (y i), fun i => ιb_mem_K0 (coeff_mem_kap.2 fun g hg => ?_),
        π ^ e / p * c', ⟨fun g hg => ?_, ?_⟩, ?_⟩
      · rw [map_teichmuller, MulSemiringAction.toRingHom_apply, mem_kap.1 (hy i) g hg]
      · rw [smul_mul', smul_div₀', smul_pow', hπ g hg, hc'.1 g hg, smul_p]
      · simpa [he, p0] using hc'.2
      · rw [← mul_assoc, mul_div_cancel₀ _ p0]
        exact e') ⟨hc, h1⟩
  exact ⟨w, fun i => coeff_mem_kap.2 fun g hg => ainfGaloisAction_eq_of_near (hT g hg) (hw i), e⟩

structure IsKummer (U : Subgroup (GalK K)) (ϖ : PreTilt 𝒪 p) (E : Polynomial (Ainf p 𝒪)) :
    Prop where
  isOpen : IsOpen (U : Set (GalK K))
  monic : E.Monic
  coeff : ∀ i n, (E.coeff i).coeff n ∈ kap p O K
  norm : ‖sharp p 𝒪 𝐂 ϖ‖ ^ E.natDegree = ‖(p : 𝐂)‖
  fixed : ∀ g ∈ U, g • sharp p 𝒪 𝐂 ϖ = sharp p 𝒪 𝐂 ϖ
  ker : kerTheta p 𝒪 = Ideal.span {E.eval (teichmuller p ϖ)}
  unif : ∀ c : 𝐂, c ≠ 0 → (∀ g ∈ U ⊓ inertia O K, g • c = c) →
    ∃ n : ℤ, ‖c‖ = ‖sharp p 𝒪 𝐂 ϖ‖ ^ n

open Polynomial in
theorem exists_isKummer (U : Subgroup (GalK K)) (hU : IsOpen (U : Set (GalK K))) :
    ∃ (ϖ : PreTilt 𝒪 p) (E : Polynomial (Ainf p 𝒪)), IsKummer U ϖ E := by
  obtain ⟨π, hπ, π0, π1, unif⟩ := exists_unif (p := p) (O := O) U hU
  obtain ⟨ϖ, hϖ⟩ := exists_sharp (p := p) (R := AlgClosureIntegers O K) _ π1.le
  have p0 : (p : 𝐂) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have fix : ∀ g ∈ U, g • toC O K π = toC O K π := fun g hg => by rw [smul_toCompletion, hπ g hg]
  have π0 := (map_ne_zero (toC O K)).2 π0
  obtain ⟨e, he⟩ := unif p p0 fun g _ => smul_p g
  lift e to ℕ using ((zpow_lt_one_iff_right_of_lt_one₀ (norm_pos_iff.2 π0) π1).1
    (he ▸ IsC.norm_p 𝒪)).le
  rw [zpow_natCast] at he
  obtain ⟨w, hw, e1⟩ := exists_expansion (p := p) inf_le_right (fun g hg => fix g hg.1) he.symm
    π0 π1 unif (c := toC O K π ^ e / p)
    (fun g hg => by rw [smul_div₀', smul_pow', fix g hg.1, smul_p]) (by simp [← he, p0])
  have hd := degree_sum_fin_lt fun i => p * w i
  have hE : (X ^ e - ∑ i : Fin e, Polynomial.C (p * w i) * X ^ (i : ℕ)).natDegree = e :=
    natDegree_eq_of_degree_eq_some
      ((degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow])).trans (degree_X_pow e))
  refine ⟨ϖ, _, hU, monic_X_pow_sub hd, fun i => coeff_mem_kap.2 fun g hg => ?_,
    by rw [hE, hϖ, he], hϖ ▸ fix, kerTheta_eq_span (C := CompletedAlgebraicClosure O K) ?_ ?_, hϖ ▸ unif⟩
  · rw [← Polynomial.coeff_map]
    simp [Polynomial.map_sum, coeff_mem_kap.1 (hw _) g hg]
  · rw [div_eq_iff p0, Finset.sum_mul] at e1
    simp only [eval_sub, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, eval_natCast, map_sub, map_pow,
      map_sum, map_mul, map_natCast, ← sharp_def, hϖ, e1, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun i _ => by ring
  · rw [← WittVector.constantCoeff_apply]
    simp [eval_finsetSum, hϖ, he, -WittVector.constantCoeff_apply,
      show WittVector.constantCoeff (teichmuller p ϖ) = ϖ from rfl]

theorem root_eq_iterate_frobeniusEquiv_symm (n : ℕ) (x : PreTilt 𝒪 p) :
    rt n x = (_root_.frobeniusEquiv _ p).symm^[n] x := by simp [rt]

theorem exists_smul_eq_mul_tilt (ϖ : PreTilt 𝒪 p) (g : GalK K) : ∃ η, g • ϖ = η * ϖ :=
  (dvd_of_norm_sharp_le (C := CompletedAlgebraicClosure O K) (by rw [sharp_smul, norm_gal])).imp fun _ h =>
    h.trans (mul_comm _ _)

def kummerCocycle₄ (ϖ : PreTilt 𝒪 p) (g : GalK K) : PreTilt 𝒪 p := (exists_smul_eq_mul_tilt ϖ g).choose

theorem smul_eq_kummerCocycle_mul (ϖ : PreTilt 𝒪 p) (g : GalK K) : g • ϖ = kummerCocycle₄ ϖ g * ϖ :=
  (exists_smul_eq_mul_tilt ϖ g).choose_spec

variable (O) in
abbrev Hin (U : Subgroup (GalK K)) : Subgroup (GalK K) := U ⊓ inertia O K

abbrev KummerTowerSubgroup (U : Subgroup (GalK K)) (ϖ : PreTilt 𝒪 p) : Subgroup (GalK K) :=
  Hin O U ⊓ MulAction.stabilizer (GalK K) ϖ

def Pol (ϖ : PreTilt 𝒪 p) (n : ℕ) : Subring 𝐁 :=
  (Polynomial.eval₂RingHom (K0 p O K).subtype (ιb p 𝒪 𝐂 (teichmuller p (rt n ϖ)))).range

theorem Pol_mono (ϖ : PreTilt 𝒪 p) : Monotone (Pol ϖ) :=
  monotone_nat_of_le_succ fun n _ ⟨f, hf⟩ => ⟨f.comp (Polynomial.X ^ p), by
    rw [← hf, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_comp, Polynomial.eval₂_X_pow, ← map_pow,
      ← map_pow, tiltRoot_succ_pow₂, Polynomial.coe_eval₂RingHom]⟩

theorem mem_Pol {ϖ : PreTilt 𝒪 p} {x : 𝐁} (h : x ∈ K0 p O K) : x ∈ ⨆ n, Pol ϖ n :=
  le_iSup (Pol ϖ) 0 ⟨Polynomial.C ⟨x, h⟩, by simp⟩

theorem teichmuller_root_mem_iSup_Pol (ϖ : PreTilt 𝒪 p) (n : ℕ) :
    ιb p 𝒪 𝐂 (teichmuller p (rt n ϖ)) ∈ ⨆ n, Pol ϖ n :=
  le_iSup (Pol ϖ) n ⟨Polynomial.X, by simp⟩

theorem sharp_tiltRoot_pow (ϖ : PreTilt 𝒪 p) (n : ℕ) :
    sharp p 𝒪 𝐂 (rt n ϖ) ^ p ^ n = sharp p 𝒪 𝐂 ϖ := by rw [← map_pow, tiltRoot_pow₃]

variable {U : Subgroup (GalK K)} {ϖ : PreTilt (AlgClosureIntegers O K) p}
  {E : Polynomial (Ainf p (AlgClosureIntegers O K))} (hK : IsKummer U ϖ E)

local notation "H" => Hin O U
local notation "H∞" => KummerTowerSubgroup U ϖ

theorem smul_Pol {g : GalK K} (hg : g ∈ H∞) {x : 𝐁} (h : x ∈ ⨆ n, Pol ϖ n) : g • x = x := by
  obtain ⟨n, f, rfl⟩ := (Subring.mem_iSup_of_directed (Pol_mono ϖ).directed_le).1 h
  refine (Polynomial.hom_eval₂ f _ (MulSemiringAction.toRingHom _ 𝐁 g) _).trans ?_
  congr 1
  · exact RingHom.ext fun x => smul_K0 hg.1.2 x.2
  · exact (smul_ιb g _).trans (by
      rw [map_teichmuller, MulSemiringAction.toRingHom_apply, smul_tiltRoot, hg.2])

include hK

theorem IsKummer.norm_lt : ‖sharp p 𝒪 𝐂 ϖ‖ < 1 := by
  by_contra! h
  exact (one_le_pow₀ h).not_gt (hK.norm ▸ IsC.norm_p 𝒪)

theorem IsKummer.sharp_ne_zero : sharp p 𝒪 𝐂 ϖ ≠ 0 := fun h => by
  have e := hK.norm
  have h0 : E.natDegree ≠ 0 := fun h0 => by simpa [h0, ← e] using IsC.norm_p (p := p) 𝒪 (C := CompletedAlgebraicClosure O K)
  simp [h, h0, eq_comm (a := (0 : ℝ)), (Fact.out : p.Prime).ne_zero] at e

theorem IsKummer.sharp_kummerCocycle_eq_one_of_mem {g : GalK K} (hg : g ∈ U) : sharp p 𝒪 𝐂 (kummerCocycle₄ ϖ g) = 1 :=
  mul_right_cancel₀ hK.sharp_ne_zero
    (by rw [← map_mul, ← smul_eq_kummerCocycle_mul, sharp_smul, hK.fixed g hg, one_mul])

theorem IsKummer.sharp_tiltRoot_ne_zero (n : ℕ) : sharp p 𝒪 𝐂 (rt n ϖ) ≠ 0 := fun h =>
  hK.sharp_ne_zero (by rw [← sharp_tiltRoot_pow ϖ n, h, zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)])

theorem IsKummer.norm_sharp_tiltRoot_lt_one (n : ℕ) : ‖sharp p 𝒪 𝐂 (rt n ϖ)‖ < 1 := by
  by_contra! h
  exact (one_le_pow₀ h).not_gt (by rw [← norm_pow, sharp_tiltRoot_pow]; exact hK.norm_lt)

theorem IsKummer.isOpen_stabilizer (n : ℕ) :
    IsOpen (MulAction.stabilizer (GalK K) (sharp p 𝒪 𝐂 (rt n ϖ)) : Set (GalK K)) := by
  obtain ⟨y, hy⟩ := exists_eq_of_fixed p U hK.isOpen hK.fixed
  obtain ⟨z, hz⟩ := (IsAlgClosed.splits (Polynomial.X ^ p ^ n - Polynomial.C y)).mem_range_of_isRoot
    (Polynomial.X_pow_sub_C_ne_zero (pow_pos (Fact.out : p.Prime).pos n) y) (i := toC O K)
    (x := sharp p 𝒪 𝐂 (rt n ϖ)) (by simp [sharp_tiltRoot_pow, hy])
  convert stabilizer_isOpen_of_isIntegral (K := K) z using 2
  ext g
  simp [← hz, smul_toCompletion, (toC O K).injective.eq_iff]

theorem IsKummer.level (n : ℕ) :
    (MulAction.stabilizer (H : Subgroup (GalK K)) (sharp p 𝒪 𝐂 (rt n ϖ))).index = p ^ n ∧
    ∀ c : 𝐂, c ≠ 0 → (∀ g ∈ H ⊓ MulAction.stabilizer _ (sharp p 𝒪 𝐂 (rt n ϖ)), g • c = c) →
      ∃ k : ℤ, ‖c‖ = ‖sharp p 𝒪 𝐂 (rt n ϖ)‖ ^ k := by
  classical
  set π := sharp p 𝒪 𝐂 (rt n ϖ)
  set S := MulAction.stabilizer (H : Subgroup (GalK K)) π
  have pn : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have sub : MulAction.orbit (H : Subgroup (GalK K)) π ⊆
      (Polynomial.nthRoots (p ^ n) (sharp p 𝒪 𝐂 ϖ)).toFinset := by
    rintro _ ⟨g, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots pn]
    rw [← smul_pow', sharp_tiltRoot_pow]
    exact hK.fixed g g.2.1
  have : Finite (_ ⧸ S) := ((Finset.finite_toSet _).subset sub).to_subtype.of_equiv _
    (MulAction.orbitEquivQuotientStabilizer _ π)
  have := Fintype.ofFinite (_ ⧸ S)
  have le : S.index ≤ p ^ n := by
    rw [MulAction.index_stabilizer]
    refine (Set.ncard_le_ncard sub).trans ?_
    rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have key : ∀ c : 𝐂, c ≠ 0 → (∀ g ∈ S, g • c = c) →
      ∃ k : ℤ, ‖c‖ ^ S.index = (‖π‖ ^ k) ^ p ^ n := fun c hc h => by
    obtain ⟨k, hk⟩ := hK.unif (∏ γ : _ ⧸ S, γ.out • c)
      (Finset.prod_ne_zero_iff.2 fun _ _ => (smul_ne_zero_iff_ne _).2 hc) fun g hg => by
        rw [Finset.smul_prod']
        simpa only [mul_smul] using! sum_coset (N := S) (fun g => Additive.ofMul (g • c))
          (fun g n hn => by rw [mul_smul, h n hn]) ⟨g, hg⟩
    refine ⟨k, ?_⟩
    simp only [norm_prod, Subgroup.smul_def, norm_gal, Finset.prod_const, Finset.card_univ] at hk
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, hk, ← sharp_tiltRoot_pow ϖ n, norm_pow,
      ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have e : S.index = p ^ n := by
    obtain ⟨k, hk⟩ := key π (hK.sharp_tiltRoot_ne_zero n) fun g hg => hg
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, zpow_right_inj₀
      (norm_pos_iff.2 (hK.sharp_tiltRoot_ne_zero n)) (hK.norm_sharp_tiltRoot_lt_one n).ne] at hk
    exact le.antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (Int.natCast_dvd_natCast.1 ⟨k, hk.trans (mul_comm _ _)⟩))
  refine ⟨e, fun c hc h => (key c hc fun g hg => h g ⟨g.2, hg⟩).imp fun k hk => ?_⟩
  rwa [e, pow_left_inj₀ (norm_nonneg _) (by positivity) pn.ne'] at hk

theorem IsKummer.exists_tau :
    ∃ τ ∈ H, IsPrimitiveRoot (sharp p 𝒪 𝐂 (rt 1 (kummerCocycle₄ ϖ τ))) p := by
  have hp : p.Prime := Fact.out
  obtain ⟨τ, hτ⟩ : ∃ τ : (H : Subgroup (GalK K)),
      τ ∉ MulAction.stabilizer (H : Subgroup (GalK K)) (sharp p 𝒪 𝐂 (rt 1 ϖ)) := by
    by_contra! h
    have := (hK.level 1).1
    rw [(Subgroup.eq_top_iff' _).2 h, Subgroup.index_top, pow_one] at this
    exact hp.one_lt.ne this
  refine ⟨τ, τ.2, isPrimitiveRoot_of_mem_nthRootsFinset hp ?_ fun h => hτ ?_⟩
  · rw [Polynomial.mem_nthRootsFinset hp.pos, ← hK.sharp_kummerCocycle_eq_one_of_mem τ.2.1, ← sharp_tiltRoot_pow (kummerCocycle₄ ϖ τ) 1,
      pow_one]
  · rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def, ← sharp_smul, smul_tiltRoot, smul_eq_kummerCocycle_mul,
      map_mul, map_mul, h, one_mul]

theorem IsKummer.exists_level {V : Set (GalK K)} (hV : IsOpen V) (h : ∀ g ∈ H∞, g ∈ V) :
    ∃ n, ∀ g ∈ H ⊓ MulAction.stabilizer _ (sharp p 𝒪 𝐂 (rt n ϖ)), g ∈ V := by
  obtain ⟨n, hn⟩ := (((U.isClosed_of_isOpen hK.isOpen).inter (isClosed_inertia (p := p))).inter
    hV.isClosed_compl).isCompact.elim_directed_family_closed
    (fun n => (MulAction.stabilizer (GalK K) (sharp p 𝒪 𝐂 (rt n ϖ)) : Set (GalK K)))
    (fun n => Subgroup.isClosed_of_isOpen _ (hK.isOpen_stabilizer n))
    (Set.disjoint_iff_inter_eq_empty.2 <|
      Set.eq_empty_of_forall_notMem fun g hg => hg.1.2 (h g ⟨hg.1.1, eq_of_sharp_tiltRoot (C := CompletedAlgebraicClosure O K)
      fun n => by rw [← smul_tiltRoot, sharp_smul]; exact Set.mem_iInter.1 hg.2 n⟩))
    (Antitone.directed_ge (antitone_nat_of_succ_le fun n g hg => by
      rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff] at hg ⊢
      rw [← tiltRoot_succ_pow₂, map_pow, smul_pow', hg]))
  exact ⟨n, fun g hg => by_contra fun hg' => Set.eq_empty_iff_forall_notMem.1 hn.inter_eq g ⟨⟨hg.1, hg'⟩, hg.2⟩⟩

theorem IsKummer.exists_lift {c : 𝐂} (hc : ∀ g ∈ H∞, g • c = c) (h1 : ‖c‖ ≤ 1) :
    ∃ a : Ainf p 𝒪, theta p 𝒪 𝐂 a = c ∧ (∀ g ∈ H∞, ainfGaloisAction g a = a) ∧
      ∀ k, ∃ y, ιb p 𝒪 𝐂 y ∈ ⨆ n, Pol ϖ n ∧ (p : Ainf p 𝒪) ^ k ∣ a - y := by
  have p0 : (p : 𝐂) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨r, hr, ax⟩ := ax p O K
  obtain ⟨w, hw, e⟩ := exists_of_step (fun _ : Unit => (1 : 𝐂)) (by simp)
    ((⨆ n, Pol ϖ n).comap (ιb p 𝒪 𝐂)) {c | (∀ g ∈ H∞, g • c = c) ∧ ‖c‖ ≤ 1} (fun _ h => h.2)
    (c := c) (fun c hc => by
      obtain ⟨y, hy, h⟩ := ax _ c (‖(p : 𝐂)‖ / r) (by positivity) fun g hg => by
        rw [hc.1 g hg, sub_self, norm_zero]
        positivity
      rw [mul_div_cancel₀ _ (by positivity)] at h
      rw [IntermediateField.mem_fixedField_iff] at hy
      obtain ⟨n, hn⟩ := hK.exists_level (stabilizer_isOpen_of_isIntegral (K := K) y) hy
      obtain ⟨w, hw, e⟩ := exists_expansion (p := p) (e := p ^ n * E.natDegree) (c := toC O K y)
        (J := H ⊓ MulAction.stabilizer _ (sharp p 𝒪 𝐂 (rt n ϖ))) (inf_le_left.trans inf_le_right) (fun g hg => hg.2)
        (by rw [pow_mul, ← norm_pow, sharp_tiltRoot_pow, hK.norm]) (hK.sharp_tiltRoot_ne_zero n)
        (hK.norm_sharp_tiltRoot_lt_one n) (hK.level n).2 (fun g hg => by rw [smul_toCompletion]; exact congrArg _ (hn g hg))
        (by simpa using (norm_sub_le_max c (c - toC O K y)).trans
              (max_le hc.2 (h.trans (IsC.norm_p 𝒪).le)))
      refine ⟨fun _ => ∑ i, w i * teichmuller p (rt n ϖ) ^ (i : ℕ), fun _ => sum_mem fun i _ =>
        mul_mem (mem_Pol (ιb_mem_K0 (hw i))) (pow_mem (Subring.mem_comap.2 (teichmuller_root_mem_iSup_Pol ϖ n)) _),
        (c - toC O K y) / p,
        ⟨fun g hg => ?_, ?_⟩, ?_⟩
      · rw [smul_div₀', smul_sub, hc.1 g hg, smul_toCompletion, hy g hg, smul_p]
      · rwa [norm_div, div_le_one (norm_pos_iff.2 p0)]
      · simp [mul_div_cancel₀ _ p0, ← sharp_def, ← e]) ⟨hc, h1⟩
  exact ⟨w (), by simpa using e.symm, fun g hg => ainfGaloisAction_eq_of_near
    (fun y hy => ιb_injective ((smul_ιb g y).symm.trans (smul_Pol hg hy))) (hw ()), hw ()⟩

theorem IsKummer.xi_mem_Pol : ιb p 𝒪 𝐂 (E.eval (teichmuller p ϖ)) ∈ ⨆ n, Pol ϖ n := by
  rw [Polynomial.eval_eq_sum_range, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_mem (mem_Pol (ιb_mem_K0 (hK.coeff i))) (pow_mem (by simpa [rt] using teichmuller_root_mem_iSup_Pol ϖ 0) i)

theorem IsKummer.exists_near_fil {x : DeRhamPeriodRingPlus₂ p 𝒪} (hx : ∀ g ∈ H∞, deRhamPlusAction p 𝒪 g x = x) (m k : ℕ) :
    ∃ (n : ℕ) (f : Polynomial (K0 p O K)) (b : Ainf p 𝒪), x - jB p 𝒪 𝐂
      (f.eval₂ (K0 p O K).subtype (ιb p 𝒪 𝐂 (teichmuller p (rt n ϖ)))) -
        p ^ k * iota p 𝒪 b ∈ fil p 𝒪 m := by
  suffices ∃ y ∈ ⨆ n, Pol ϖ n, ∃ b, x - jB p 𝒪 𝐂 y - p ^ k * iota p 𝒪 b ∈ fil p 𝒪 m by
    obtain ⟨y, hy, b, h⟩ := this
    obtain ⟨n, f, rfl⟩ := (Subring.mem_iSup_of_directed (Pol_mono ϖ).directed_le).1 hy
    exact ⟨n, f, b, h⟩
  induction m generalizing x k with
  | zero => exact ⟨0, zero_mem _, 0, by simp [fil_eq_span 𝐂 hK.ker]⟩
  | succ m ih =>
    obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : 𝐂))
      (IsC.norm_p 𝒪)).mul_const ‖thetaP p 𝒪 𝐂 x‖).eventually_le_const (u := 1) (by simp) |>.exists
    obtain ⟨a, ha, fix, near⟩ := hK.exists_lift (c := p ^ j * thetaP p 𝒪 𝐂 x)
      (fun g hg => by rw [smul_mul', smul_pow', smul_p, ← theta_deRhamPlusAction, hx g hg]) (by simpa using hj)
    have h1 : p ^ j * x - iota p 𝒪 a ∈ fil p 𝒪 1 := mem_fil_one.2 (by simp [ha] : thetaP p 𝒪 𝐂 _ = 0)
    rw [fil_eq_span 𝐂 hK.ker, pow_one, Ideal.mem_span_singleton] at h1
    obtain ⟨x', hx'⟩ := h1
    have ξfix : ∀ g ∈ H∞, deRhamPlusAction p 𝒪 g (iota p 𝒪 (E.eval (teichmuller p ϖ))) =
        iota p 𝒪 (E.eval (teichmuller p ϖ)) := fun g hg => by
      rw [← toDeRham_apply_Ainf (C := CompletedAlgebraicClosure O K), ← toDeRham_smul₂, smul_Pol hg hK.xi_mem_Pol]
    have ξ0 : iota p 𝒪 (E.eval (teichmuller p ϖ)) ≠ 0 := by
      obtain ⟨ξ, h0, h⟩ := exists_xi p 𝒪 𝐂
      rw [map_ne_zero_iff _ (iota_injective 𝐂)]
      intro e
      rw [hK.ker, e, eq_comm, Ideal.span_singleton_zero, Ideal.span_singleton_eq_bot] at h
      exact h0 h
    obtain ⟨y', hy', b', h'⟩ := ih (x := x') (fun g hg => mul_left_cancel₀ ξ0 (by
      have := congrArg (deRhamPlusAction p 𝒪 g) hx'
      rw [map_sub, map_mul, map_mul, map_pow, map_natCast, hx g hg, ξfix g hg, deRhamPlusAction_iota] at this
      rw [← this, ← hx']
      exact congrArg (_ - iota p 𝒪 ·) (fix g hg))) (k + j)
    obtain ⟨y, hy, b, hb⟩ := near (k + j)
    obtain ⟨q, hq, e⟩ := exists_inv_p_K0 (p := p) (O := O) (K := K)
    refine ⟨q ^ j * (ιb p 𝒪 𝐂 y + ιb p 𝒪 𝐂 (E.eval (teichmuller p ϖ)) * y'),
      mul_mem (pow_mem (mem_Pol hq) j) (add_mem hy (mul_mem hK.xi_mem_Pol hy')),
      b + E.eval (teichmuller p ϖ) * b', ?_⟩
    rw [fil_eq_span 𝐂 hK.ker, Ideal.mem_span_singleton] at h' ⊢
    obtain ⟨z, hz⟩ := h'
    have e1 : (p : DeRhamPeriodRingPlus₂ p 𝒪) ^ j * jB p 𝒪 𝐂 q ^ j = 1 := by
      rw [← mul_pow, ← map_natCast (jB p 𝒪 𝐂), ← map_mul, e, map_one, one_pow]
    have e2 := congrArg (iota p 𝒪) hb
    refine ⟨jB p 𝒪 𝐂 q ^ j * z, ?_⟩
    simp only [map_mul, map_pow, map_add, map_sub, map_natCast, toDeRham_apply_Ainf, pow_add] at e2 hz ⊢
    linear_combination jB p 𝒪 𝐂 q ^ j * (hx' + e2 + iota p 𝒪 (E.eval (teichmuller p ϖ)) * hz) -
      (x - p ^ k * (iota p 𝒪 b + iota p 𝒪 (E.eval (teichmuller p ϖ)) * iota p 𝒪 b')) * e1

end PeriodRingTheory
