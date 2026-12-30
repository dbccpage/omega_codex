import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.LocalFactors.LocalCharacters
import Gln.GaussianModel.Foundations.Hecke.Characters

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Types

open NumberField GaussianFoundations.Ideles Filter Topology
open GaussianFoundations.HeckeCharacters₂ (coprime_iff finite_pow pull pull_diag)
open GaussianFoundations.Statement (Hecke)

def sign : Char ℝ where
  toFun u := ⟨u.1 / ‖u.1‖, mem_sphere_zero_iff_norm.2 (by simp)⟩
  map_one' := Circle.ext (by simp)
  map_mul' a b := Circle.ext (by show _ = (_ * _ : ℂ); simp [mul_div_mul_comm])
  continuous_toFun := (Continuous.div₀ (by fun_prop) (by fun_prop) (by simp)).subtype_mk _

theorem coe_sign (u) : (sign u : ℂ) = u.1 / ‖u.1‖ := rfl

variable [Datum] {ψ : Hecke E} {χ : Global} {v : Place E}

abbrev depthAt (χ : Global) (v : Place E) := depth v ((Local.prime v).comp χ)

structure Lifts (ψ : Hecke E) (χ : Global) : Prop where
  prime (v u) : IsCoprime v.asIdeal ψ.𝔪 → pull χ (atFin v u) = ψ.χ v.asIdeal ^ GaussianFoundations.HeckeCharacters₂.ord u
  infinite (w u) : pull χ (atInf w u) = (GaussianFoundations.HeckeCharacters₂.archimedeanCharacter₂ w (ψ.t w) (ψ.n w) u)⁻¹

theorem exists_lifts (ψ : Hecke E) : ∃ χ, Lifts ψ χ := by
  obtain ⟨χ, triv, f, i⟩ := GaussianFoundations.HeckeCharacters₂.exists_idelic ψ
  exact ⟨⟨QuotientGroup.lift _ χ.toMonoidHom fun _ ⟨a, e⟩ => e ▸ triv a, χ.continuous.quotient_lift _⟩, f, i⟩

def lift (ψ : Hecke E) : Global := (exists_lifts ψ).choose

theorem lifts (ψ : Hecke E) : Lifts ψ (lift ψ) := (exists_lifts ψ).choose_spec

def bad (ψ : Hecke E) : Finset (Place E) := (Ideal.finite_factors ψ.ne_bot).toFinset

theorem mem_bad : v ∈ bad ψ ↔ v.asIdeal ∣ ψ.𝔪 := Set.Finite.mem_toFinset _
theorem notMem_bad : v ∉ bad ψ ↔ IsCoprime v.asIdeal ψ.𝔪 := by rw [mem_bad, coprime_iff]

theorem prod_bad : ∏ v ∈ bad ψ, v.asIdeal ^ multiplicity v.asIdeal ψ.𝔪 = ψ.𝔪 :=
  .trans (finprod_eq_prod_of_mulSupport_subset _ fun _ n =>
    mem_bad.2 (dvd_of_multiplicity_pos (Nat.pos_of_ne_zero fun z => n (by simp [z])))).symm (Ideal.finprod_heightOneSpectrum_pow_multiplicity ψ.ne_bot)

theorem depthAt_le {n} : depthAt χ v ≤ n ↔ ∀ u, ‖u.1‖ = 1 → ‖u.1 - 1‖ ≤ (pnorm v : ℝ)⁻¹ ^ n → pull χ (atFin v u) = 1 :=
  depth_le.trans (forall_congr' fun u => by rw [comp_prime]; rfl)

namespace Lifts

variable (h : Lifts ψ χ)
include h

theorem formula {a : 𝓞 E} {x : Eˣ} (e : x.1 = a) (c : IsCoprime (.span {a}) ψ.𝔪) :
    ψ.χ (.span {a}) * ∏ v ∈ bad ψ, (pull χ (atFin v (fin v (diag x))) : ℂ) = GaussianFoundations.Statement.Hecke.arch ψ.t ψ.n (a : E) := by
  classical
  have z : a ≠ 0 := RingOfIntegers.coe_ne_zero_iff.1 (e.symm.trans_ne x.ne_zero)
  have n : Ideal.span {a} ≠ ⊥ := by simpa
  have k := eq_prod (pull χ) (diag x)
  simp only [pull_diag, h.infinite, Finset.prod_inv_distrib, eq_inv_mul_iff_mul_eq, mul_one] at k
  rw [← e, ← GaussianFoundations.HeckeCharacters₂.prod_archimedeanCharacter₂, k, ← Ideal.finprod_heightOneSpectrum_pow_multiplicity n, map_finprod _ (finite_pow _ n),
    ← finprod_mem_coe_finset, finprod_mem_def, ← finprod_mul_distrib (by simpa only [map_pow] using finite_pow _ n)
      ((bad ψ).finite_toSet.subset Set.mulSupport_mulIndicator_subset)]
  refine .trans (finprod_congr fun v => ?_) (Circle.coeHom.map_finprod_of_injective Circle.coe_injective _).symm
  by_cases m : v ∈ bad ψ
  · have : multiplicity v.asIdeal (.span {a}) = 0 := Nat.eq_zero_of_not_pos fun p => notMem_bad.2 (c.of_isCoprime_of_dvd_left (dvd_of_multiplicity_pos p)) m
    simp [m, this]; rfl
  · refine .trans ?_ (h.prime v _ (notMem_bad.1 m)).symm
    rw [GaussianFoundations.HeckeCharacters₂.ord, fin_diag, valued_algebraMap, e, v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity z]
    simp [m]

theorem depth_zero (m : v ∉ bad ψ) : depthAt χ v = 0 :=
  Nat.le_zero.1 (depthAt_le.2 fun u e _ => Circle.ext (by simp [h.prime v u (notMem_bad.1 m), GaussianFoundations.HeckeCharacters₂.ord_eq_zero e]))

theorem depth_le (m : v ∈ bad ψ) : depthAt χ v ≤ multiplicity v.asIdeal ψ.𝔪 := depthAt_le.2 fun u e l => by
  choose r p k using exists_radius (pull χ)
  obtain ⟨N, n, s⟩ := exists_nat_small (bad ψ) fun w => lt_min (p w) (pow_pos (inv_pos.2 (pnorm_pos w)) (multiplicity w.asIdeal ψ.𝔪))
  have y (w) : ‖(fin w (atFin v u)).1‖ = 1 ∧ ‖(fin w (atFin v u)).1 - 1‖ ≤ (pnorm w : ℝ)⁻¹ ^ multiplicity w.asIdeal ψ.𝔪 := by
    obtain rfl | n := eq_or_ne w v
    · rw [fin_self]; exact ⟨e, l⟩
    · simp [fin_ne n]
  obtain ⟨a, c⟩ := exists_int_congr (fun w => (y w).1.le) n
  have c (w m) := lt_min_iff.1 ((c w).trans_lt (s w m))
  have o : a - 1 ∈ ψ.𝔪 := by
    rw [← prod_bad, ← Ideal.dvd_span_singleton]
    refine Finset.prod_dvd_of_coprime (fun w _ w' _ n => (w.isCoprime_of_ne w' n).pow) fun w m => Ideal.dvd_span_singleton.2 ((norm_le_pow_iff ..).1 ?_)
    simpa only [sub_sub_sub_cancel_left, map_sub, map_one] using (norm_sub_le_max _ _).trans (max_le (y w).2 (c w m).2.le)
  have p : IsCoprime (.span {a}) ψ.𝔪 := Ideal.isCoprime_iff_exists.2 ⟨a, Ideal.mem_span_singleton_self a, _, ψ.𝔪.neg_mem o, by ring⟩
  have z : a ≠ 0 := fun z => notMem_bad.2 (p.of_isCoprime_of_dvd_left (by simp [z, Ideal.dvd_iff_le])) m
  let x : Eˣ := .mk0 a (by simpa)
  have q (w) (m : w ∈ bad ψ) : (pull χ (atFin w (fin w (diag x))) : ℂ) = pull χ (atFin w (fin w (atFin v u))) := congrArg _ <| by
    rw [← div_eq_one, ← map_div, ← map_div]
    refine (k w _ ?_).1
    rw [Units.val_div_eq_div_val, div_sub_one (Units.ne_zero _), norm_div, (y w).1, div_one, norm_sub_rev]; exact (c w m).1
  have := h.formula (x := x) rfl p
  rwa [ψ.eq_arch z o, mul_eq_left₀ (GaussianFoundations.Statement.Hecke.arch_ne_zero (by simpa)), Finset.prod_congr rfl q,
    Finset.prod_eq_single_of_mem v m fun w _ n => by simp [fin_ne n], fin_self, Circle.coe_eq_one] at this

theorem modulus (p : ψ.Primitive) : ∏ v ∈ bad ψ, v.asIdeal ^ depthAt χ v = ψ.𝔪 := by
  have l := Ideal.le_of_dvd (Finset.prod_dvd_prod_of_dvd _ _ fun v m => pow_dvd_pow v.asIdeal (h.depth_le m))
  rw [prod_bad] at l
  refine le_antisymm (p _ l fun a z c o => ?_) l
  rw [← h.formula (x := .mk0 a (by simpa)) rfl c, Finset.prod_eq_one, mul_one]
  refine fun v m => Circle.coe_eq_one.2 (depthAt_le.1 le_rfl _ ((norm_int_le v a).eq_of_not_lt fun l => ?_) ?_)
  · exact notMem_bad.2 (c.of_isCoprime_of_dvd_left (Ideal.dvd_span_singleton.2 ((norm_int_lt_iff ..).1 l))) m
  · simpa only [map_sub, map_one] using! (norm_le_pow_iff ..).2 (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ m) o)

theorem value (p : ψ.Primitive) (v) : value χ v = ψ.χ v.asIdeal := by
  by_cases m : v ∈ bad ψ
  · rw [ψ.eq_zero _ (notMem_bad.2 · m)]
    obtain ⟨w, -, d⟩ := (v.prime.dvd_finsetProd_iff _).1 (h.modulus p ▸ mem_bad.1 m)
    obtain rfl := IsDedekindDomain.HeightOneSpectrum.ext ((prime_dvd_prime_iff_eq v.prime w.prime).1 (v.prime.dvd_of_dvd_pow d))
    exact ite_eq_right fun z => v.prime.not_dvd_one (by rwa [depthAt, z, pow_zero] at d)
  · refine (ite_eq_left (h.depth_zero m)).trans ((h.prime v _ (notMem_bad.1 m)).trans ?_)
    rw [GaussianFoundations.HeckeCharacters₂.ord, Units.val_mk0, valued_algebraMap, v.valuation_of_algebraMap, intValuation_uniformiser]; simp

theorem log_modulus (p : ψ.Primitive) (S) : Real.log (conductor S χ) + ∑ v ∈ S, depthAt χ v * Real.log (pnorm v) = Real.log ψ.𝔪.absNorm := by
  classical
  have l (s : Finset (Place E)) : Real.log (∏ v ∈ s, pnorm v ^ depthAt χ v : ℕ) = ∑ v ∈ s, depthAt χ v * Real.log (pnorm v) := by
    push_cast; simp only [Real.log_prod fun v _ => pow_ne_zero _ (pnorm_pos v).ne', Real.log_pow]
  have : conductor S χ = ∏ v ∈ bad ψ \ S, pnorm v ^ depthAt χ v :=
    (finprod_eq_prod_of_mulSupport_subset _ fun v n => by have := h.depth_zero (v := v); unfold depthAt at this; contrapose! n; by_cases v ∈ S <;> simp_all).trans
      (Finset.prod_congr rfl fun v m => ite_eq_right (Finset.mem_sdiff.1 m).2)
  simp only [← h.modulus p, map_prod, map_pow, this, l]
  rw [← Finset.sum_union Finset.sdiff_disjoint]
  exact (Finset.sum_subset (by simp) fun v _ n => by simp [h.depth_zero n]).symm

theorem real (w) : ∃ θ : Char ℝ, (θ = 1 ∨ θ = sign ∧ ψ.n w ≠ 0) ∧ (Local.real w).comp χ = twist θ (-ψ.t w) := by
  classical
  have r := IsTotallyReal.isReal w
  have d (a : ℝˣ) : ((Local.real w).unit a).1 = 1 + withArch (Pi.single ⟨w, r⟩ (a.1 - 1), 0) 0 := rfl
  have k (a : ℝˣ) : ((Local.real w).comp χ a : ℂ) = (sign a : ℂ) ^ (-ψ.n w) * (‖a.1‖ : ℂ) ^ ((-ψ.t w : ℝ) * Complex.I) := by
    obtain ⟨u, rfl⟩ := (Units.mapEquiv (InfinitePlace.Completion.ringEquivRealOfIsReal r).toMulEquiv).surjective a
    have : (Local.real w).unit (Units.mapEquiv (InfinitePlace.Completion.ringEquivRealOfIsReal r).toMulEquiv u) = atInf w u := by
      refine Units.ext (Adele.ext (Prod.ext (funext fun ⟨x, s⟩ => ?_) (funext fun x => absurd (IsTotallyReal.isReal x.1) (by simpa using x.2))) fun v => ?_)
      · show _ = InfinitePlace.Completion.extensionEmbeddingOfIsReal s (inf x (atInf w u)).1
        obtain rfl | n := eq_or_ne x w
        · rw [d]; simp
        · rw [d]; simp [inf_ne n, n]
      · exact add_zero _
    rw [Local.comp_apply, this]
    refine (congrArg _ (h.infinite w u)).trans ?_
    simp [GaussianFoundations.HeckeCharacters₂.waveAt_apply, GaussianFoundations.Statement.Hecke.unitaryComplexCharacter, -InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply,
      ← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply r, coe_sign, Complex.cpow_neg, mul_comm]
  have s (a) : (sign a : ℂ) ^ (-ψ.n w) = sign a ^ (-ψ.n w % 2) := by
    simp only [← Circle.coe_zpow]
    exact congrArg _ (zpow_eq_zpow_emod' (n := 2) _ (Circle.ext (by rw [Circle.coe_pow, coe_sign]; norm_cast; simp [div_pow])))
  obtain e | e := (-ψ.n w).emod_two_eq_zero_or_one
  · exact ⟨1, .inl rfl, by ext a; rw [k, s, e, coe_twist]; simp⟩
  · exact ⟨sign, .inr ⟨rfl, by omega⟩, by ext a; rw [k, s, e, coe_twist]; simp⟩

end Lifts

end SteinbergRankThree.Analysis.Standard.Types
