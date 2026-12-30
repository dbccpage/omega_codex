import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.GammaFactorPoles
import Gln.GaussianModel.TensorProducts.Main
import Gln.GaussianModel.Ramanujan.Main

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Quarter

open NumberField Module Complex ComplexConjugate Filter Topology Finset
open GaussianFoundations.Ideles (Place)
open GaussianTensorProducts (place)
open GaussianTensorProducts.Zeros (algebra)
open scoped Classical

variable {E : Type} [Field E] [NumberField E] {A : Invariants} {a b : Place E → ℂ} {ρ : ℂ} {x y : Prop}

variable (ρ x a) in
structure Factor : Prop where
  bound : a =O[cofinite] fun _ => (1 : ℝ)
  eq : ∃ F P, Hol F ∧ Hol P ∧ P ρ ≠ 0 ∧ (x → F ρ = 0) ∧ ∀ s : ℂ, 1 < s.re → ∃ z, HasSum (fun v => a v / (PlaceNorm₄ v : ℂ) ^ s) z ∧ F s = P s * exp z

theorem Factor.add (h : Factor a ρ x) (k : Factor b ρ False) : Factor (a + b) ρ x := by
  obtain ⟨⟨F, P, dF, dP, ne, zero, e⟩, G, R, dG, dR, ne', -, e'⟩ := And.intro h.2 k.2
  refine ⟨h.1.add k.1, F * G, P * R, fun s l => (dF s l).mul (dG s l), fun s l => (dP s l).mul (dR s l), mul_ne_zero ne ne', fun z => by simp [zero z], fun s l => ?_⟩
  obtain ⟨⟨_, a, e⟩, _, b, e'⟩ := And.intro (e s l) (e' s l)
  exact ⟨_, (a.add b).congr_fun fun _ => add_div .., by simp only [Pi.mul_apply, e, e', exp_add]; ring⟩

theorem factor_thin (bound : a =O[cofinite] fun _ => (1 : ℝ)) (zero : ∀ᶠ v in cofinite, (PlaceNorm₄ v).Prime → a v = 0) : Factor a ρ False :=
  let ⟨_, l⟩ := ((Asymptotics.isBigO_one_iff ℝ).1 bound).bddAbove_range_of_cofinite
  let ⟨H, d, e⟩ := exists_thin (fun v => l ⟨v, rfl⟩) zero
  ⟨bound, (exp <| H ·), 1, fun s l => (d s l).cexp, fun _ _ => differentiableAt_const 1, one_ne_zero, nofun, fun s l => ⟨_, e s l, by simp⟩⟩

theorem Factor.congr (h : Factor a ρ x) (bound : b =O[cofinite] fun _ => (1 : ℝ)) (e : ∀ᶠ v in cofinite, (PlaceNorm₄ v).Prime → b v = a v) : Factor b ρ x := by
  simpa using h.add (factor_thin (a := b - a) (bound.sub h.1) (by simpa only [Pi.sub_apply, sub_eq_zero]))

theorem factor_sum {ι : Type} (l : Multiset ι) {a : ι → Place E → ℂ} (h : ∀ i, Factor (a i) ρ False) : Factor (l.map a).sum ρ False :=
  Multiset.sum_induction (Factor · ρ False) _ (fun _ _ => .add) (factor_thin (Asymptotics.isBigO_zero ..) (by simp)) (by simp [h])

theorem Factor.sum {ι : Type} {l : Multiset ι} {a : ι → Place E → ℂ} {i} (k : Factor (a i) ρ x) (m : i ∈ l) (h : ∀ i, Factor (a i) ρ False) : Factor (l.map a).sum ρ x :=
  Multiset.sum_map_erase (f := a) m ▸ k.add (factor_sum _ h)

def total (a : Place E → ℂ) (p : ℕ) : ℂ := ∑ v ∈ (finite_norm p).toFinset, a v

theorem algebra_congr {a b : Place ℚ → ℂ} (h : a ∈ algebra) (e : a =ᶠ[cofinite] b) : b ∈ algebra := by
  simpa using sub_mem (add_mem (GaussianTensorProducts.Zeros.char_mem (a := 1 + b - a) ⟨1, by simp, e.mono fun _ e => by simp [e]⟩) h) (one_mem _)

theorem not_factor (mem : (fun p : Place ℚ => total a (PlaceNorm₄ p)) ∈ algebra) (lo : 1 / 2 < ρ.re) (hi : ρ.re < 1) : ¬Factor a ρ True := fun h => by
  obtain ⟨F, P, dF, dP, ne, zero, e⟩ := (h.congr (b := fun v => if (PlaceNorm₄ v).Prime then a v else 0)
    ((Asymptotics.isBigO_of_le _ fun _ => by split_ifs <;> simp).trans h.1) (.of_forall (by simp +contextual))).2
  obtain ⟨G, T, c, dG, e'⟩ := GaussianTensorProducts.Zeros.exists_logarithm (GaussianTensorProducts.Zeros.exists_bound mem).choose_spec (GaussianTensorProducts.Main.geometry.weak.continues mem)
  have eq (s : ℂ) (l : 1 < s.re) : F s = P s * exp (G s - ∑ t ∈ T, log (s - (1 + t * I)) * c t) := by
    obtain ⟨z, sum, e⟩ := e s l
    replace sum : HasSum (fun p : ℕ => (if p.Prime then total a p else 0) / (p : ℂ) ^ s) z := (sum.tsum_fiberwise PlaceNorm₄).congr_fun fun p => by
      rw [tsum_congr_set_coe (fun v => (if (PlaceNorm₄ v).Prime then a v else 0) / (PlaceNorm₄ v : ℂ) ^ s) (show PlaceNorm₄ ⁻¹' {p} = _ from (finite_norm p).coe_toFinset.symm),
        Finset.tsum_subtype' _ fun v => (if (PlaceNorm₄ v).Prime then a v else 0) / (PlaceNorm₄ v : ℂ) ^ s,
        sum_congr rfl fun v m => by rw [show PlaceNorm₄ v = p by simpa using m]]
      simp [total, ← sum_div]
    rw [e, ((GaussianTensorProducts.val_injective.hasSum_iff fun p out => by simp [mt (fun h => ⟨_, GaussianTensorProducts.val_place h⟩) out]).2 sum).unique
      ((e' s l).congr_fun fun p => by simp [GaussianTensorProducts.prime_val p])]
  have o := GaussianFoundations.HeckeCharacters₂.isOpen_re
  have an {H} (d : Hol H) : AnalyticOnNhd ℂ H {s | 1 / 2 < s.re} := DifferentiableOn.analyticOnNhd (fun s k => (d s k).differentiableWithinAt) (o (1 / 2))
  let W (s) := deriv G s - ∑ t ∈ T, 1 / (s - (1 + t * I)) * c t
  have ode (s : ℂ) (k : 1 < s.re) : P s * deriv F s = (deriv P s + P s * W s) * F s := by
    have half := one_half_lt_one.trans k
    rw [EventuallyEq.deriv_eq (eventually_of_mem ((o 1).mem_nhds k) eq), eq s k, ((dP s half).hasDerivAt.fun_mul ((dG.hasDerivAt ((o _).mem_nhds half)).fun_sub
      (HasDerivAt.fun_sum (u := T) fun t _ => (((hasDerivAt_id' s).sub_const _).clog (GaussianTensorProducts.Zeros.mem_slit k t)).mul_const (c t))).cexp).deriv]
    ring
  have conn := (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have near : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re := (o 1).mem_nhds (by simp)
  have same := meromorphicOrderAt_eq_top_iff.1 <| MeromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected (f := P * deriv F - (deriv P + P * W) * F) (x := 2)
    (fun z k => by have := (an dF z k).meromorphicAt; have := (an dP z k).meromorphicAt; have := (dG.analyticOnNhd (o _) z k).meromorphicAt; fun_prop) conn (by norm_num) lo
    (meromorphicOrderAt_eq_top_iff.2 (nhdsWithin_le_nhds (near.mono fun z k => sub_eq_zero.2 (ode z k))))
  have w : AnalyticAt ℂ W ρ := (dG.analyticOnNhd (o _) ρ lo).deriv.sub <| T.analyticAt_fun_sum fun t _ =>
    (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (ne_of_apply_ne re (by simpa [sub_eq_zero] using hi.ne))).mul analyticAt_const
  have fin : analyticOrderAt F ρ ≠ ⊤ := fun top => ne <| (an dP).eqOn_zero_of_preconnected_of_eventuallyEq_zero conn (z₀ := 2) (by norm_num) (near.mono fun z k => by
    simpa [eq z k] using (an dF).eqOn_zero_of_preconnected_of_eventuallyEq_zero conn lo (analyticOrderAt_eq_top.1 top) (one_half_lt_one.trans k)) lo
  have order := analyticOrderAt_congr <| (((an dP ρ lo).mul (an dF ρ lo).deriv).frequently_eq_iff_eventually_eq (((an dP ρ lo).deriv.add ((an dP ρ lo).mul w)).mul (an dF ρ lo))).1
    (same.mono fun _ => sub_eq_zero.1).frequently
  rw [analyticOrderAt_mul (an dP ρ lo) (an dF ρ lo).deriv, analyticOrderAt_mul ((an dP ρ lo).deriv.add ((an dP ρ lo).mul w)) (an dF ρ lo),
    (an dP ρ lo).analyticOrderAt_eq_zero.2 ne, zero_add] at order
  have drop := (an dF ρ lo).analyticOrderAt_deriv_add_one
  simp only [zero trivial, sub_zero] at drop
  exact lt_irrefl _ ((ENat.add_one_le_iff fin).1 (le_of_le_of_eq (by rw [order]; gcongr; exact le_add_self) drop))

theorem eventually_unit (f : Cusp E) : ∀ᶠ v in cofinite, ∀ i, ‖f.form.α v i‖ = 1 :=
  f.form.S.eventually_cofinite_notMem.mono fun v out => RamanujanBound.Main.ramanujan _ E v _ _ f.form.cusp (f.form.satake v out)

theorem factor_rankin (H : A.ExponentBoundHypotheses) {f g : Cusp E} {β q t Λ} (R : A.IsRankin f g β q t Λ) (lo : 1 / 2 < ρ.re) (hi : ρ.re < 1) (zero : x → bare A f g q Λ ρ = 0) :
    Factor (f.trace * conj g.trace) ρ x := by
  have small j : ∀ᶠ v in cofinite, ‖β v j‖ ≤ 1 := by filter_upwards [R.unramified, eventually_unit f, eventually_unit g] with v e a b; simp [e, a, b]
  have bound : (∑ j, β · j) =O[cofinite] fun _ => (1 : ℝ) := .of_bound _ ((eventually_all.2 small).mono fun v l => (norm_sum_le_of_le _ fun j _ => l j).trans_eq (by rw [norm_one, mul_one]))
  have same : (∑ j, β · j) =ᶠ[cofinite] f.trace * conj g.trace := R.unramified.mono fun v e => by simp [e, Cusp.trace, Fintype.sum_prod_type, sum_mul_sum]
  choose G hol L prod eq using fun j => exists_rest (small j) (R.bound · j)
  refine Factor.congr ⟨bound, fun s => bare A f g q Λ s * ∏ j, G j s, fun s => (s - t * I) * (s - t * I - 1),
    fun s l => (bare_entire R s).mul (.fun_finsetProd fun j _ => hol j s l), fun _ _ => by fun_prop,
    mul_ne_zero (ne_of_apply_ne re (by simp; linarith)) (ne_of_apply_ne re (by simp; linarith)), fun z => by simp [zero z],
    fun s l => ⟨_, (hasSum_sum fun j _ => (summable_terms (small j) l).hasSum).congr_fun fun _ => sum_div .., ?_⟩⟩ (bound.congr' same .rfl) (same.mono fun _ e _ => e.symm)
  simp only [bare_eq R H l, (hasProd_prod fun j _ => prod j s l).tprod_eq, exp_sum, ← eq _ s l, prod_mul_distrib, mul_assoc]

theorem bare_ne [IsTotallyComplex E] (H : A.ExponentBoundHypotheses) {l : Multiset (Cusp E)} {g β q t Λ} (m : g ∈ l) (R : A.IsRankin g g β q t Λ)
    (mem : (fun p : Place ℚ => total ((l.map Cusp.trace).sum * conj (l.map Cusp.trace).sum) (PlaceNorm₄ p)) ∈ algebra) (ρ : ℂ) (lo : 1 / 2 < ρ.re) (hi : ρ.re < 1) :
    bare A g g q Λ ρ ≠ 0 := fun zero => not_factor mem lo hi <| by
  have all (f g : Cusp E) : Factor (f.trace * conj g.trace) ρ False := let ⟨_, _, _, _, R⟩ := H.rankinSelberg f g; factor_rankin H R lo hi nofun
  simpa [Multiset.sum_map_mul_left, Multiset.sum_map_mul_right, map_multiset_sum] using
    Factor.sum (a := fun f => (l.map (Cusp.trace f * conj ·.trace)).sum) (x := True)
      (.sum (a := fun f : Cusp E => g.trace * conj f.trace) (factor_rankin H R lo hi fun _ => zero) m (all g)) m fun f => factor_sum l (all f)

end FormsAsCovers.Summit.Tempered.Quarter
