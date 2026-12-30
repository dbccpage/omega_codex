import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Statements

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian Polynomial IsLocalRing
open scoped PowerSeries TensorProduct

namespace ExpansionPrinciple
variable {O B : Type} [CommRing O] [IsDomain O] [ValuationRing O] [CommRing B] [Algebra O B]

theorem exists_dvd_all {ι : Type} (s : Finset ι) (hs : s.Nonempty) (r : ι → O) : ∃ i ∈ s, ∀ j ∈ s, r i ∣ r j := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp, by simp⟩
  | cons a s ha _ ih =>
    obtain ⟨i, hi, H⟩ := ih
    rcases ValuationRing.dvd_total (r a) (r i) with h | h
    · refine ⟨a, by simp, fun j hj => ?_⟩
      rcases Finset.mem_cons.1 hj with rfl | hj
      exacts [dvd_rfl, h.trans (H j hj)]
    · refine ⟨i, by simp [hi], fun j hj => ?_⟩
      rcases Finset.mem_cons.1 hj with rfl | hj
      exacts [h, H j hj]

theorem exists_mul_of_mem_map (I : Ideal O) {g : B} (hg : g ∈ I.map (algebraMap O B)) : ∃ m ∈ I, algebraMap O B m ∣ g := by
  induction hg using Submodule.span_induction with
  | mem x hx => obtain ⟨m, hm, rfl⟩ := hx; exact ⟨m, hm, dvd_rfl⟩
  | zero => exact ⟨0, I.zero_mem, dvd_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨n, hn, hy⟩ := hy
    rcases ValuationRing.dvd_total m n with h | h
    · exact ⟨m, hm, dvd_add hx ((_root_.map_dvd _ h).trans hy)⟩
    · exact ⟨n, hn, dvd_add ((_root_.map_dvd _ h).trans hx) hy⟩
  | smul a x _ hx => obtain ⟨m, hm, hx⟩ := hx; exact ⟨m, hm, hx.mul_left a⟩

theorem dvd_of_integral [Algebra.Smooth O B] {d : O} (hd : d ≠ 0) {f : B} {n : ℕ} (a : ℕ → B)
    (h : f ^ n + ∑ i ∈ Finset.range n, algebraMap O B d ^ (n - i) * a i * f ^ i = 0) : algebraMap O B d ∣ f := by
  let K := FractionRing O
  let ι : B →+* B ⊗[O] K := algebraMap _ _
  have hι : Function.Injective ι := Algebra.TensorProduct.includeLeft_injective (S := O) (IsFractionRing.injective O K)
  have hd' : algebraMap O K d ≠ 0 := by simpa using hd
  let e : B ⊗[O] K := 1 ⊗ₜ (algebraMap O K d)⁻¹
  have hc (c : O) : ι (algebraMap O B c) = 1 ⊗ₜ algebraMap O K c := by
    rw [← IsScalarTower.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
  have he : ι (algebraMap O B d) * e = 1 := by
    rw [hc, Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ hd', mul_one, Algebra.TensorProduct.one_def]
  have hx : IsIntegral B (ι f * e) := by
    refine ⟨X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
    have := congrArg (fun x => ι x * e ^ n) h
    simp only [map_add, map_sum, map_mul, map_pow, map_zero, zero_mul, add_mul, Finset.sum_mul, Finset.sum_range] at this
    rw [← this]
    simp only [eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow, mul_pow]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : e ^ n = e ^ (n - i) * e ^ (i : ℕ) := by rw [← pow_add, Nat.sub_add_cancel i.2.le]
    have h2 : ι (algebraMap O B d) ^ (n - i) * e ^ (n - i) = 1 := by rw [← mul_pow, he, one_pow]
    rw [h1]
    change ι (a i) * _ = _
    linear_combination (-(ι (a i) * ι f ^ (i : ℕ) * e ^ (i : ℕ))) * h2
  have key (y : B ⊗[O] integralClosure O K) : ∃ g, ι g = (TensorProduct.toIntegralClosure O B K y).1 := by
    induction y with
    | add x y hx hy =>
      obtain ⟨g, hg⟩ := hx
      obtain ⟨g', hg'⟩ := hy
      exact ⟨g + g', by rw [map_add, map_add, hg, hg']; rfl⟩
    | tmul x y =>
      obtain ⟨c, hc'⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O) (K := K) y.2
      refine ⟨x * algebraMap O B c, ?_⟩
      rw [map_mul, hc, hc']
      change (x ⊗ₜ[O] (1 : K)) * _ = x ⊗ₜ[O] (y : K)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  obtain ⟨y, hy⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := O) (S := B) (B := K)).2 ⟨_, hx⟩
  obtain ⟨g, hg⟩ := key y
  rw [hy] at hg
  refine ⟨g, hι ?_⟩
  rw [map_mul, hg]
  linear_combination (-ι f) * he

theorem exists_content [IsDomain B] [Algebra.Smooth O B] [Algebra O[X] B] [IsScalarTower O O[X] B] [Algebra.IsIntegral O[X] B]
    [Module.IsTorsionFree O[X] B] (hr : ∀ (a : O) (n : ℕ), ∃ r, 0 < n → r ^ n = a) {f : B} (hf : f ≠ 0) :
    ∃ (d : O) (g : B), f = algebraMap O B d * g ∧ g ∉ (maximalIdeal O).map (algebraMap O B) := by
  classical
  choose r hr using hr
  have hC (c : O) : algebraMap O[X] B (C c) = algebraMap O B c := (IsScalarTower.algebraMap_apply O O[X] B c).symm
  obtain ⟨P, hP⟩ : ∃ P, P = minpoly O[X] f := ⟨_, rfl⟩
  have hm : P.Monic := hP ▸ minpoly.monic (Algebra.IsIntegral.isIntegral f)
  have h0 : f ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree, algebraMap O[X] B (P.coeff i) * f ^ i = 0 := by
    have : aeval f P = 0 := hP ▸ minpoly.aeval _ _
    rw [hm.as_sum] at this
    simpa only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C] using this
  let s := (Finset.range P.natDegree).sigma fun i => (P.coeff i).support
  have hs : s.Nonempty := by
    by_contra hs
    have : ∀ i ∈ Finset.range P.natDegree, algebraMap O[X] B (P.coeff i) * f ^ i = 0 := fun i hi => by
      have : P.coeff i = 0 := by
        by_contra h
        obtain ⟨k, hk⟩ := support_nonempty.2 h
        exact hs ⟨⟨i, k⟩, Finset.mem_sigma.2 ⟨hi, hk⟩⟩
      rw [this, map_zero, zero_mul]
    rw [Finset.sum_eq_zero this, add_zero] at h0
    exact hf (eq_zero_of_pow_eq_zero h0)
  obtain ⟨⟨i₀, k₀⟩, h₀, H⟩ := exists_dvd_all s hs fun j => r ((P.coeff j.1).coeff j.2) (P.natDegree - j.1)
  obtain ⟨hi₀, hk₀⟩ := Finset.mem_sigma.1 h₀
  have he : 0 < P.natDegree - i₀ := Nat.sub_pos_of_lt (Finset.mem_range.1 hi₀)
  have hd := hr ((P.coeff i₀).coeff k₀) _ he
  simp only at H
  generalize r ((P.coeff i₀).coeff k₀) (P.natDegree - i₀) = d at H hd
  have hde : d ^ (P.natDegree - i₀) ≠ 0 := hd ▸ mem_support_iff.1 hk₀
  have hd0 : d ≠ 0 := fun h => hde (by rw [h, zero_pow he.ne'])
  have hdiv (i : ℕ) : ∃ a, i < P.natDegree → P.coeff i = C (d ^ (P.natDegree - i)) * a := by
    by_cases hi : i < P.natDegree
    · have : C (d ^ (P.natDegree - i)) ∣ P.coeff i := by
        rw [C_dvd_iff_dvd_coeff]
        intro k
        by_cases hk : (P.coeff i).coeff k = 0
        · rw [hk]; exact dvd_zero _
        · rw [← hr ((P.coeff i).coeff k) _ (Nat.sub_pos_of_lt hi)]
          exact pow_dvd_pow_of_dvd (H ⟨i, k⟩ (Finset.mem_sigma.2 ⟨Finset.mem_range.2 hi, mem_support_iff.2 hk⟩)) _
      obtain ⟨a, ha⟩ := this
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose a ha using hdiv
  obtain ⟨g, hg⟩ : algebraMap O B d ∣ f := by
    refine dvd_of_integral hd0 (n := P.natDegree) (fun i => algebraMap O[X] B (a i)) ?_
    rw [← h0]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ha i (Finset.mem_range.1 hi), map_mul, hC, map_pow]
  refine ⟨d, g, hg, fun h => ?_⟩
  obtain ⟨m, hm', x, hx⟩ := exists_mul_of_mem_map _ h
  have hfx : f = (C (d * m) : O[X]) • x := by rw [Algebra.smul_def, hC, map_mul, mul_assoc, ← hx, hg]
  have hne : (C (d * m) : O[X]) ≠ 0 := fun h => hf (by rw [hfx, h, zero_smul])
  rw [hfx, IsIntegrallyClosed.minpoly_smul hne (Algebra.IsIntegral.isIntegral x)] at hP
  have h1 : P.coeff i₀ = (minpoly O[X] x).coeff i₀ * C ((d * m) ^ (P.natDegree - i₀)) := by
    rw [hP, coeff_scaleRoots, natDegree_scaleRoots, C_pow]
  rw [h1, coeff_mul_C, mul_pow] at hd
  have h2 : m ^ (P.natDegree - i₀) * ((minpoly O[X] x).coeff i₀).coeff k₀ = 1 :=
    mul_left_cancel₀ hde (by linear_combination -hd)
  exact hm' ((isUnit_pow_iff he.ne').1 (IsUnit.of_mul_eq_one _ h2))

theorem principle [IsDomain B] [Algebra.Smooth O B] (hr : ∀ (a : O) (n : ℕ), ∃ r, 0 < n → r ^ n = a) (t : B)
    (b : B →ₐ[O] O⟦X⟧) (hb : b t = .X) (hfin : (aeval (R := O) t).toRingHom.Finite)
    (hp : ((maximalIdeal O).map (algebraMap O B)).IsPrime) (f : B) (c : O) (h : ∀ m, c ∣ (b f).coeff m) :
    algebraMap O B c ∣ f := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact dvd_zero _
  let : Algebra O[X] B := (aeval (R := O) t).toRingHom.toAlgebra
  have : IsScalarTower O O[X] B := .of_algHom (aeval t)
  have : Module.Finite O[X] B := hfin
  have hq (q : O[X]) : b (algebraMap O[X] B q) = (q : O⟦X⟧) := by
    have : b.comp (aeval t) = coeToPowerSeries.algHom O := algHom_ext (by simp [hb])
    have := DFunLike.congr_fun this q
    simp only [coeToPowerSeries.algHom_apply, Algebra.algebraMap_self, PowerSeries.map_id] at this
    exact this
  have : Module.IsTorsionFree O[X] B := Module.isTorsionFree_iff_algebraMap_injective.2 fun q q' e =>
    Polynomial.coe_injective O (by rw [← hq, ← hq, e])
  obtain ⟨d, g, rfl, hg⟩ := exists_content hr hf
  refine (_root_.map_dvd _ (?_ : c ∣ d)).mul_right g
  let J : Ideal B := RingHom.ker ((PowerSeries.map (residue O)).comp b.toRingHom)
  have hJ (x : B) : x ∈ J ↔ ∀ m, (b x).coeff m ∈ maximalIdeal O := by
    simp [J, RingHom.mem_ker, PowerSeries.ext_iff, -mem_maximalIdeal]
  have hC (c : O) : algebraMap O[X] B (C c) = algebraMap O B c := (IsScalarTower.algebraMap_apply O O[X] B c).symm
  have hu : J.under O[X] = (maximalIdeal O).map C := by
    ext q
    rw [Ideal.mem_map_C_iff, Ideal.under, Ideal.mem_comap, hJ, hq]
    simp only [coeff_coe]
  have hle : (maximalIdeal O).map (algebraMap O B) ≤ J := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    have : C x ∈ J.under O[X] := hu ▸ Ideal.mem_map_of_mem _ hx
    rw [Ideal.mem_comap, ← hC]
    exact this
  have hgJ : g ∉ J := fun hgJ => by
    have := Ideal.under_lt_under_of_integral_mem_sdiff (R := O[X]) hle ⟨hgJ, hg⟩ (Algebra.IsIntegral.isIntegral g)
    refine this.not_ge ?_
    rw [hu, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.under, Ideal.mem_comap, hC]
    exact Ideal.mem_map_of_mem _ hx
  obtain ⟨m, hm⟩ := not_forall.1 (mt (hJ g).2 hgJ)
  have := h m
  rw [← Algebra.smul_def, map_smul, map_smul, smul_eq_mul] at this
  exact (IsUnit.dvd_mul_right (notMem_maximalIdeal.1 hm)).1 this

end ExpansionPrinciple

theorem lExpansionPrinciple_of (hV : LValuation) : LExpansionPrinciple := by
  intro p v hv B _ _ _ _ t b hb hfin hp f c _ h
  obtain ⟨_, _, -, k, _, -, ρ, -, _, hρ⟩ := hV p v hv
  have e : {a : integers v | v a < 1} = maximalIdeal (integers v) := by
    ext a
    rw [Set.mem_ofPred_eq, ← hρ, SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff ρ, isUnit_iff_ne_zero, not_not]
  rw [e, Ideal.span_eq] at hp
  refine ExpansionPrinciple.principle (fun a n => ?_) t b hb hfin hp f c h
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨0, fun h => absurd h (lt_irrefl _)⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap _ Qbar a) hn
  obtain ⟨r, rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := integers v) hn (hz ▸ isIntegral_algebraMap)
  exact ⟨r, fun _ => IsFractionRing.injective _ Qbar (by rw [map_pow, hz])⟩

end AbelianMotives.ClassicalResults₂.Cv
