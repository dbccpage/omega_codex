import Gln.GaussianModel.RankTwo.Automorphic.AnalyticStatements.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Adelic.Ring
import Gln.GaussianModel.Foundations.Hecke.Characters

noncomputable section
namespace Automorphic.Rankin
open NumberField Filter Topology ComplexConjugate GaussianFoundations.Ideles
open Complex (I)
open GaussianFoundations.HeckeCharacters₂ (archimedeanCharacter₂ pull pull_diag coprime_iff)
variable {F : Type} [Field F] [NumberField F] (ψ : Hecke F) {v : Place F}

theorem circle_prod {ι : Type} (s : Finset ι) (z : ι → Circle) : (∏ i ∈ s, z i : Circle) = ∏ i ∈ s, (z i : ℂ) := map_prod Circle.coeHom ..

theorem exists_idelic : ∃ χ : Class F →ₜ* Circle, (∀ v u, ¬v.asIdeal ∣ ψ.𝔪 → χ (atFin v u) = ψ.χ v.asIdeal ^ GaussianFoundations.HeckeCharacters₂.ord u) ∧
    ∀ w u, χ (atInf w u) = (archimedeanCharacter₂ w (ψ.t w) (ψ.n w) u)⁻¹ :=
  have ⟨χ, triv, f, i⟩ := GaussianFoundations.HeckeCharacters₂.exists_idelic ψ
  ⟨⟨QuotientGroup.lift _ χ.toMonoidHom fun _ ⟨a, e⟩ => e ▸ triv a, χ.continuous.quotient_lift _⟩, fun v u h => f v u (coprime_iff.2 h), i⟩

def idelic : Class F →ₜ* Circle := (exists_idelic ψ).choose

theorem idelic_atFin (h : ¬v.asIdeal ∣ ψ.𝔪) (u) : idelic ψ (atFin v u) = ψ.χ v.asIdeal ^ GaussianFoundations.HeckeCharacters₂.ord u := (exists_idelic ψ).choose_spec.1 v u h
theorem idelic_atInf (w u) : idelic ψ (atInf w u) = (archimedeanCharacter₂ w (ψ.t w) (ψ.n w) u)⁻¹ := (exists_idelic ψ).choose_spec.2 w u

theorem idelic_unit (h : ¬v.asIdeal ∣ ψ.𝔪) {u} (e : ‖u.1‖ = 1) : idelic ψ (atFin v u) = 1 :=
  Circle.ext (by simp [idelic_atFin ψ h, GaussianFoundations.HeckeCharacters₂.ord_eq_zero e])

theorem ord_of_int {a : 𝓞 F} {u : (v.adicCompletion F)ˣ} (e : u.1 = algebraMap F _ a) : GaussianFoundations.HeckeCharacters₂.ord u = -(v.intValuation a).log := by
  rw [GaussianFoundations.HeckeCharacters₂.ord, e, valued_algebraMap, ← v.valuation_of_algebraMap (K := F)]

theorem idelic_prime (h : ¬v.asIdeal ∣ ψ.𝔪) : idelic ψ (primeClass v) = ψ.χ v.asIdeal :=
  (idelic_atFin ψ h _).trans (by rw [ord_of_int (a := uniformiser v) rfl]; simp [intValuation_uniformiser])

theorem idelic_eq (y : Idele F) : idelic ψ y = (∏ w, archimedeanCharacter₂ w (ψ.t w) (ψ.n w) (inf w y))⁻¹ * ∏ᶠ v, idelic ψ (atFin v (fin v y)) := by
  simp only [← Finset.prod_inv_distrib, ← idelic_atInf]; exact eq_prod (pull (idelic ψ)) y

theorem idelic_finprod {a : 𝓞 F} (n : a ≠ 0) {y : Idele F} (p : ∀ v : Place F, v.asIdeal ∣ ψ.𝔪 → a - 1 ∈ v.asIdeal ∧ idelic ψ (atFin v (fin v y)) = 1)
    (q : ∀ v : Place F, ¬v.asIdeal ∣ ψ.𝔪 → ‖(fin v y).1‖ = ‖algebraMap F (v.adicCompletion F) a‖) :
    (∏ᶠ v, idelic ψ (atFin v (fin v y)) : Circle) = ψ.χ (.span {a}) := by
  have s : Ideal.span {a} ≠ ⊥ := by simpa
  rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity s, map_finprod _ (GaussianFoundations.HeckeCharacters₂.finite_pow _ s)]
  refine (Circle.coeHom.map_finprod_of_injective Circle.coe_injective _).trans (finprod_congr fun v => ?_)
  by_cases d : v.asIdeal ∣ ψ.𝔪
  · rw [(p v d).2, (multiplicity_eq_zero (.of_prime_left v.prime s)).2 fun k =>
      v.isPrime.one_notMem (by simpa using sub_mem (Ideal.dvd_span_singleton.1 k) (p v d).1)]
    simp
  · refine (idelic_atFin ψ d _).trans ?_
    rw [GaussianFoundations.HeckeCharacters₂.ord, (Valued.toNormedField.norm_le_iff.1 (q v d).le).antisymm (Valued.toNormedField.norm_le_iff.1 (q v d).ge), valued_algebraMap,
      v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity n]
    simp

theorem idelic_of_congr {y : Idele F} (u : ∀ v, ‖ev v y.1‖ = 1) (h : ∀ v, ‖ev v y.1 - 1‖ ≤ absAt v ψ.𝔪) :
    idelic ψ y = (∏ w, archimedeanCharacter₂ w (ψ.t w) (ψ.n w) (inf w y))⁻¹ := by
  choose r pos hr using exists_radius (pull (idelic ψ))
  obtain ⟨N, n, small⟩ := exists_nat_small (Ideal.finite_factors ψ.ne_bot).toFinset fun v => lt_min (pos v) (absAt_pos v ψ.𝔪)
  obtain ⟨a, a0, near⟩ : ∃ a : 𝓞 F, a ≠ 0 ∧ ∀ v, ‖ev v y.1 - algebraMap F _ a‖ ≤ ‖(N : v.adicCompletion F)‖ := by
    obtain ⟨a, k⟩ := exists_int_congr (fun v => (u v).le) n
    obtain rfl | e := eq_or_ne a 0
    exacts [⟨N, mod_cast n, fun v => (norm_sub_le_max ..).trans (by simpa using k v)⟩, ⟨a, e, k⟩]
  have lt (v : Place F) (d : v.asIdeal ∣ ψ.𝔪) := lt_min_iff.1 ((norm_sub_rev ..).trans_lt ((near v).trans_lt (small v (by simpa))))
  have m : a - 1 ∈ ψ.𝔪 := (mem_iff_absAt ψ.ne_bot).2 fun v => by
    by_cases d : v.asIdeal ∣ ψ.𝔪
    · simpa using (IsUltrametricDist.norm_add_le_max ..).trans (max_le (lt v d).2.le (h v))
    · exact (norm_int_le ..).trans (absAt_eq_one d).ge
  let x : Fˣ := .mk0 a (by simpa)
  have k := idelic_eq ψ (diag x / y)
  have : ∏ᶠ v, idelic ψ (atFin v (fin v (diag x / y))) = ∏ w, archimedeanCharacter₂ w (ψ.t w) (ψ.n w) (inf w (diag x)) := by
    refine Circle.ext ((idelic_finprod ψ a0 (fun v d => ⟨Ideal.le_of_dvd d m, (hr v _ ?_).1⟩) fun v _ => ?_).trans
      ((ψ.eq_arch a0 m).trans (GaussianFoundations.HeckeCharacters₂.prod_archimedeanCharacter₂ _ _ x).symm))
    · rw [map_div, Units.val_div_eq_div_val, div_sub_one (Units.ne_zero _), norm_div, fin_eq_ev v y, u, div_one]
      exact (lt v d).1
    · rw [map_div, Units.val_div_eq_div_val, norm_div, fin_eq_ev v y, u, div_one]; rfl
  rw [this, QuotientGroup.mk_div, map_div, show idelic ψ (diag x) = 1 from pull_diag (idelic ψ) x] at k
  simp only [map_div, Finset.prod_div_distrib, inv_div, div_mul_cancel, one_div] at k
  exact inv_eq_iff_eq_inv.1 k

theorem idelic_local {u : (v.adicCompletion F)ˣ} (e : ‖u.1‖ = 1) (h : ‖u.1 - 1‖ ≤ absAt v ψ.𝔪) : idelic ψ (atFin v u) = 1 := by
  refine (idelic_of_congr ψ (fun w => ?_) fun w => ?_).trans (by simp) <;> obtain rfl | n := eq_or_ne w v 
  exacts [by rwa [ev_atFin], by rw [ev_atFin_ne n, norm_one], by rwa [ev_atFin], by rw [ev_atFin_ne n]; simp [(absAt_pos _ _).le]]

theorem idelic_real (t : ℝ) : idelic ψ (real F t) = Circle.exp (drift ψ * t) := by
  have (w : InfinitePlace F) : archimedeanCharacter₂ w (ψ.t w) (ψ.n w) (inf w (realIdele F t)) = Circle.exp (ψ.t w * (-t / Module.finrank ℚ F)) := Circle.ext (by
    rw [GaussianFoundations.HeckeCharacters₂.waveAt_apply, inf_realIdele, Complex.ofReal_exp, GaussianFoundations.HeckeCharacters₂.unitaryChar_exp, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero])
  rw [GaussianFoundations.Ideles.real, idelic_of_congr ψ (by simp) fun v => by simp [(absAt_pos v _).le]]
  rw [Finset.prod_congr rfl fun w _ => this w]
  ext
  simp only [Circle.coe_inv, circle_prod, Circle.coe_exp, ← Complex.exp_sum, ← Complex.exp_neg, drift]
  push_cast; simp only [← Finset.sum_mul]; ring_nf

theorem idelic_inv : idelic ψ⁻¹ = (idelic ψ)⁻¹ :=
  ContinuousMonoidHom.ext <| QuotientGroup.mk_surjective.forall.2 <|
    GaussianFoundations.HeckeCharacters₂.ext_uniformizer (pull_diag (idelic ψ⁻¹)) (pull_diag (idelic ψ)⁻¹) ψ.ne_bot fun v u c _ => Circle.ext <|
      (idelic_atFin ψ⁻¹ (coprime_iff.1 c) u).trans (.trans (by simp [idelic_atFin ψ (coprime_iff.1 c)]) (Circle.coe_inv_eq_conj (idelic ψ (atFin v u))).symm)

variable {ψ} in
theorem idelic_unramified_iff (p : Known.IsPrimitive ψ) : (∀ u, ‖u.1‖ = 1 → idelic ψ (atFin v u) = 1) ↔ ¬v.asIdeal ∣ ψ.𝔪 := by
  obtain ⟨φ, same, ram⟩ := GaussianFoundations.HeckeCharacters₂.exists_hecke _ (pull_diag (idelic ψ))
  simp only [coprime_iff, ← Valued.toNormedField.norm_eq_one_iff] at ram
  have e : idelic φ = idelic ψ := ContinuousMonoidHom.ext <| QuotientGroup.mk_surjective.forall.2 <|
    GaussianFoundations.HeckeCharacters₂.ext_uniformizer (pull_diag (idelic φ)) (pull_diag (idelic ψ)) φ.ne_bot fun v u c e => Circle.ext <|
      (idelic_atFin φ (coprime_iff.1 c) u).trans (by simp [same v u c e, GaussianFoundations.HeckeCharacters₂.ord, e])
  have sub (v : Place F) (n : ¬v.asIdeal ∣ ψ.𝔪) := (ram v).1 fun _ => idelic_unit ψ n
  have dvd (v : Place F) : v.asIdeal ∣ φ.𝔪 ⊔ ψ.𝔪 ↔ v.asIdeal ∣ φ.𝔪 := by have := sub v; simp only [Ideal.dvd_iff_le, sup_le_iff] at this ⊢; tauto
  have cop (𝔞) : IsCoprime 𝔞 (φ.𝔪 ⊔ ψ.𝔪) ↔ IsCoprime 𝔞 φ.𝔪 := by
    refine ⟨fun h => Ideal.isCoprime_iff_sup_eq.2 (by_contra fun n => ?_), (GaussianFoundations.Statement.Hecke.coprime_mono · le_sup_left)⟩
    obtain ⟨𝔭, m, l⟩ := Ideal.exists_le_maximal _ n
    exact m.ne_top (top_le_iff.1 (h.sup_eq.ge.trans (sup_le (le_sup_left.trans l)
      (Ideal.le_of_dvd ((dvd ⟨𝔭, m.isPrime, NeZero.ne 𝔭⟩).2 (Ideal.dvd_iff_le.2 (le_sup_right.trans l)))))))
  suffices φ.𝔪 ⊔ ψ.𝔪 = ψ.𝔪 by rw [← this, dvd]; exact ram v
  refine p ⟨φ.χ, φ.𝔪 ⊔ ψ.𝔪, by simp [φ.ne_bot], fun 𝔞 n c => φ.norm_eq 𝔞 n ((cop 𝔞).1 c), fun 𝔞 c => φ.eq_zero 𝔞 (mt (cop 𝔞).2 c), ψ.t, ψ.n,
    fun a n m => ?_⟩ (Ideal.dvd_iff_le.2 le_sup_right) fun 𝔞 => ?_
  · let x : Fˣ := .mk0 a (by simpa)
    have mem (v : Place F) (d) := Ideal.le_of_dvd ((dvd v).2 d) m
    obtain ⟨b, mb, c, mc, sum⟩ := Submodule.mem_sup.1 m
    rw [← idelic_finprod φ n (y := diag x) (fun v d => ⟨mem v d, ?_⟩) fun _ _ => rfl]
    · rw [e, ← inv_mul_eq_one.1 ((idelic_eq ψ _).symm.trans (pull_diag (idelic ψ) x)), GaussianFoundations.HeckeCharacters₂.prod_archimedeanCharacter₂, GaussianFoundations.Statement.Hecke.arch_eq]; rfl
    have u := (norm_int_le v a).eq_of_not_lt fun k => v.isPrime.one_notMem (by simpa using sub_mem ((norm_int_lt_iff v a).1 k) (mem v d))
    have := (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max (norm_le_absAt (v := v) mb) (norm_le_absAt mc))
    simp only [← map_add, sum, map_sub, map_one] at this
    refine (le_max_iff.1 this).elim (idelic_local φ (u := fin v (diag x)) u) ?_
    rw [e]; exact idelic_local ψ (u := fin v (diag x)) u
  · change _ → φ.χ 𝔞 = _
    induction 𝔞 using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp
    | h₂ _ u => simp [Ideal.isUnit_iff.1 u]
    | h₃ 𝔞 𝔭 _ p h =>
      intro c
      have n := (coprime_iff (v := ⟨𝔭, Ideal.isPrime_of_prime p, p.ne_zero⟩)).1 c.of_mul_left_left
      rw [map_mul, map_mul, h c.of_mul_left_right, ← idelic_prime ψ n, ← idelic_prime φ (sub _ n), e]

end Automorphic.Rankin
