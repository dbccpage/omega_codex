import Gln.GaussianModel.SteinbergForms.Automorphic.VirtualCovers
import Gln.GaussianModel.SteinbergForms.Automorphic.StrongMultiplicityOne
import Gln.GaussianModel.SteinbergRankThree.Automorphic.Covers.EulerFactors

noncomputable section
namespace SteinbergForms.Analysis
open Filter Topology Finset LanglandsGroupTheory Automorphic.Curve Classical
open GaussianFoundations (Lin World)
open GaussianFoundations.Ideles (Place pnorm)
open GaussianFoundations.HeckeCharacters₂ (Power size eventually_re)
open Complex (I exp)

variable {F : Type} [Field F] [NumberField F] {α : Place F → Multiset ℂ} {S : Finset (Place F)} {s y : ℂ}

def logTerm (S : Finset (Place F)) (g : Place F → ℕ+ → ℂ) (s : ℂ) (x : Power F) : ℂ := (if x.1 ∈ S then 0 else g x.1 x.2) / (x.2 : ℕ) / (size x : ℂ) ^ s

theorem eventually_outside {ι : Type} {P : ι → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ S : Finset ι in atTop, ∀ v ∉ S, P v :=
  (eventually_ge_atTop (eventually_cofinite.1 h).toFinset).mono fun _ l _ => not_imp_comm.1 fun n => l (by simpa)

theorem hasProd_exp (le : ∀ v ∉ S, ∀ z ∈ α v, ‖z‖ = 1) (l : 0 < s.re) (h : HasSum (logTerm S (sums α) s) y) :
    HasProd (fun v : {v // v ∉ S} => ((α v).map fun z => (1 - z * (pnorm v.1 : ℂ) ^ (-s))⁻¹).prod) (exp y) := by
  have (v : Place F) (a : Multiset ℂ) (le : ∀ z ∈ a, ‖z‖ = 1) : ∃ y, HasSum (fun k : ℕ+ => Forms.powerSum a k / (k : ℕ) / (size (v, k) : ℂ) ^ s) y ∧
      (a.map fun z => (1 - z * (pnorm v : ℂ) ^ (-s))⁻¹).prod = exp y := by
    induction a using Multiset.induction with
    | empty => exact ⟨0, by simp [Forms.powerSum]⟩
    | cons z a ih =>
      rw [Multiset.forall_mem_cons] at le
      obtain ⟨y, sum, e⟩ := ih le.2
      have big := one_lt_two.trans_le (Automorphic.two_le_pnorm v)
      have lt : ‖z * (pnorm v : ℂ) ^ (-s)‖ < 1 := by
        rw [norm_mul, le.1, one_mul, Complex.norm_natCast_cpow_of_pos (mod_cast big.le : 1 ≤ pnorm v)]
        exact Real.rpow_lt_one_of_one_lt_of_neg big (neg_neg_of_pos l)
      refine ⟨_, (((PNat.coe_injective.hasSum_iff fun n z => by simp [show n = 0 by by_contra p; exact z ⟨⟨n, by omega⟩, rfl⟩]).2
        (Complex.hasSum_taylorSeries_neg_log lt)).add sum).congr_fun fun k => ?_, ?_⟩
      · simp only [Forms.powerSum, Multiset.map_cons, Multiset.sum_cons, Function.comp, size, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul,
          Complex.cpow_neg, pnorm]
        ring
      · rw [Multiset.map_cons, Multiset.prod_cons, e, Complex.exp_add, Complex.exp_neg, Complex.exp_log (sub_ne_zero.2 fun e => by simp [← e] at lt)]
  refine (hasProd_subtype_iff_mulIndicator (f := fun v => ((α v).map fun z => (1 - z * (pnorm v : ℂ) ^ (-s))⁻¹).prod) (s := {v | v ∉ S})).2 <|
    (h.prod_fiberwise fun v => (h.summable.prod_factor v).hasSum).cexp.congr_fun fun v => ?_
  by_cases m : v ∈ S
  · simp [logTerm, m]
  obtain ⟨y, sum, e⟩ := this v _ (le v m)
  rw [Set.mulIndicator_of_mem m, e, ← sum.tsum_eq]; simp [logTerm, m, sums]

def Obeys (S : Finset (Place F)) (g : Place F → ℕ+ → ℂ) : Prop := ∃ (A G : ℂ → ℂ) (poles : Finset ℝ),
  (∀ s : ℂ, 1 < s.re → HasSum (logTerm S g s) (A s) ∧ HasDerivAt A (G s) s) ∧
  MeromorphicOn G {s | 0 < s.re} ∧ ∀ s : ℂ, 0 < s.re → s.re ≠ 1 / 2 → (∀ τ ∈ poles, s ≠ 1 + τ * I) → AnalyticAt ℂ G s

theorem obeys_of_riemann (h : LanglandsGroupTheory.Statement.Riemann α) (u : IsUnitary α) : ∀ᶠ S in atTop, Obeys S (sums α) := by
  obtain ⟨d, u⟩ := u
  filter_upwards [h, eventually_outside u] with S ⟨L, T, diff, prod, zeros⟩ u
  have le (x : Power F) : ‖if x.1 ∈ S then 0 else sums α x.1 x.2‖ ≤ d := by
    split_ifs with m; simp
    refine (norm_multiset_sum_le _).trans ?_
    rw [Multiset.map_map, Multiset.map_congr (g := fun _ => 1) rfl fun z k => by simp [(u _ m).2 z k]]; simp [(u _ m).1]
  obtain ⟨a, C, bound, e⟩ := exists_mangoldt d.cast_nonneg le
  obtain ⟨P, eq⟩ : ∃ P : ℂ → ℂ, P = fun s => (T.map fun τ : ℝ => s - (1 + τ * I)).prod := ⟨_, rfl⟩
  have p : Differentiable ℂ P := eq ▸ Multiset.induction_on T (by simp) fun _ _ _ => by simp; fun_prop
  have an := diff.analyticOnNhd (GaussianFoundations.HeckeCharacters₂.isOpen_re 0)
  have ne {s : ℂ} (h : ∀ τ ∈ T.toFinset, s ≠ 1 + τ * I) : P s ≠ 0 := by simpa [eq, sub_eq_zero] using h
  refine ⟨LSeries (GaussianFoundations.Zeros.LFun.logCoeff a), fun s => deriv L s / L s - deriv P s / P s, T.toFinset, fun s l => ⟨hasSum_powers le e l, ?_⟩,
    fun s l => ((an s l).deriv.meromorphicAt.div (an s l).meromorphicAt).sub ((p.analyticAt s).deriv.meromorphicAt.div (p.analyticAt s).meromorphicAt),
    fun s l n k => ((an s l).deriv.div (an s l) (mt (zeros s l) n)).sub ((p.analyticAt s).deriv.div (p.analyticAt s) (ne k))⟩
  replace ne {s : ℂ} (l : 1 < s.re) : P s ≠ 0 := ne (by rintro τ - rfl; simp at l)
  have val (s : ℂ) (l : 1 < s.re) : L s = exp (LSeries (GaussianFoundations.Zeros.LFun.logCoeff a) s) * P s :=
    (div_eq_iff (ne l)).1 (eq ▸ (prod s l).unique (hasProd_exp (fun v m => (u v m).2) (one_pos.trans l) (hasSum_powers le e l)))
  have D := LSeries_hasDerivAt (GaussianFoundations.Zeros.LFun.abscissa_lt bound l)
  refine D.congr_deriv ?_
  simp only [((D.cexp.fun_mul (p s).hasDerivAt).congr_of_eventuallyEq ((eventually_re l).mono val)).deriv, val s l]
  have := ne l
  field_simp; ring

theorem Virtual.logRiemann {L : Lin} [World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} (h : Virtual Θ α) : SteinbergForms.Statement.LogRiemann α := by
  have : ∀ᶠ S in atTop, Obeys S (sums α) := by
    refine Submodule.span_induction (p := fun g _ => ∀ᶠ S in atTop, Obeys S g) ?_ ?_ (fun f g _ _ h k => ?_) (fun c g _ h => ?_) h.mem_span
    · rintro g ⟨β, r, e⟩
      filter_upwards [obeys_of_riemann r.riemann (isUnitary_of_represents r), eventually_outside e] with S h e
      rwa [Obeys, show logTerm S g = logTerm S (sums β) by ext; simp +contextual [logTerm, e]]
    · exact .of_forall fun S => ⟨0, 0, ∅, fun s _ => ⟨hasSum_zero.congr_fun (by simp [logTerm]), hasDerivAt_const ..⟩, .const 0, fun _ _ _ _ => analyticAt_const⟩
    · filter_upwards [h, k] with S ⟨A, G, T, e, m, a⟩ ⟨A', G', T', e', m', a'⟩
      exact ⟨A + A', G + G', T ∪ T', fun s l => ⟨((e s l).1.add (e' s l).1).congr_fun fun x => by by_cases m : x.1 ∈ S <;> simp [logTerm, m, add_div], (e s l).2.add (e' s l).2⟩,
        m.add m', fun s l n k => (a s l n (forall_mem_union.1 k).1).add (a' s l n (forall_mem_union.1 k).2)⟩
    · filter_upwards [h] with S ⟨A, G, T, e, m, a⟩
      exact ⟨(c * A ·), (c * G ·), T, fun s l => ⟨((e s l).1.mul_left c).congr_fun fun x => by by_cases m : x.1 ∈ S <;> simp [logTerm, m, mul_div_assoc], (e s l).2.const_mul c⟩,
        .mul (.const c) m, fun s l n k => analyticAt_const.mul (a s l n k)⟩
  filter_upwards [this, eventually_outside h.unitary.choose_spec] with S ⟨A, G, T, e, a⟩ u
  exact ⟨fun s => exp (A s), G, T, fun s l => ⟨hasProd_exp (fun v m => (u v m).2) (one_pos.trans l) (e s l).1, Complex.exp_ne_zero _, (e s l).2.cexp⟩, a⟩

theorem _root_.SteinbergForms.Statement.LogRiemann.zeros (h : SteinbergForms.Statement.LogRiemann α) : ∀ᶠ S : Finset (Place F) in atTop, ∀ (L : ℂ → ℂ) (σ : ℝ), DifferentiableOn ℂ L {s | 0 < s.re} →
    letI P (s : ℂ) := HasProd (fun v : {v // v ∉ S} => ((α v).map fun z => (1 - z * (pnorm v.1 : ℂ) ^ (-s))⁻¹).prod) (L s)
    (∀ s, σ < s.re → P s) → (∀ s, 1 < s.re → P s) ∧ ∀ s : ℂ, 0 < s.re → s.re < 1 → L s = 0 → s.re = 1 / 2 := by
  filter_upwards [h] with S ⟨M, G, T, e, m, a⟩ L σ diff prod
  have an := diff.analyticOnNhd (GaussianFoundations.HeckeCharacters₂.isOpen_re 0)
  have same := agree_analytic (σ := 1) (τ := σ ⊔ 1) (fun s l => an s (one_pos.trans l))
    (DifferentiableOn.analyticOnNhd (fun s l => (e s l).2.2.differentiableAt.differentiableWithinAt) (GaussianFoundations.HeckeCharacters₂.isOpen_re 1))
    fun s l => (prod s (max_lt_iff.1 l).1).unique (e s (max_lt_iff.1 l).2).1
  refine ⟨fun s l => same s l ▸ (e s l).1, fun s p l z => by_contra fun n => ?_⟩
  replace a := a s p n (by rintro τ - rfl; simp at l)
  have ode := agree (τ := 1) (fun s l => (an s l).deriv.meromorphicAt) (fun s l => (an s l).meromorphicAt.mul (m s l))
    (near_re fun s l => ((e s l).2.2.congr_of_eventuallyEq ((eventually_re l).mono same)).deriv.trans (by rw [← same s l]; rfl)) p
  have top := an.analyticOrderAt_ne_top_of_isPreconnected (x := 2) (convex_halfSpace_re_gt 0).isPreconnected (by simp) p
    (by simp [analyticOrderAt_eq_zero.2 (.inr ((same 2 (by simp)).trans_ne (e 2 (by simp)).2.1))])
  have := (an s p).analyticOrderAt_deriv_add_one
  rw [analyticOrderAt_congr (((an s p).deriv.frequently_eq_iff_eventually_eq ((an s p).mul a)).1 ode.frequently), analyticOrderAt_mul (an s p) a] at this
  simp only [z, sub_zero] at this
  exact ((ENat.add_one_le_iff top).1 (le_trans (by gcongr; exact le_self_add) this.le)).false

end SteinbergForms.Analysis
