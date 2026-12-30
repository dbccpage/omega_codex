import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.RealExponentField.Field
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.TrivialValuation.LaurentScalars

noncomputable section
namespace SteinbergRankThree.Gauss.Trivial
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Function RankTwoForms Primes.Numbers
open Maass.Adic (Scalars)

section
variable {R I α : Type} [Field R] [Fintype α]

open Polynomial in
theorem eventually_sum_ne {n : α → ℤ} (i : Injective n) {c : α → R} (h : c ≠ 0) : ∀ᶠ z : R in cofinite, ∑ a, z ^ n a * c a ≠ 0 := by
  classical
  obtain ⟨m, l⟩ := Finite.exists_ge n; choose d e using fun a => Int.le.dest (l a); obtain ⟨b, p⟩ := ne_iff.1 h
  have j : Injective d := fun a b k => i (by rw [← e, ← e, k])
  have : ∑ a, monomial (d a) (c a) ≠ 0 := fun z => p (by simpa [coeff_monomial, j.eq_iff] using congrArg (coeff · (d b)) z)
  filter_upwards [(finite_setOfPred_isRoot this).eventually_cofinite_notMem, eventually_cofinite_ne 0] with z r o
  convert mul_ne_zero (zpow_ne_zero m o) r
  simp [eval_finsetSum, Finset.mul_sum, ← e, zpow_add₀ o, mul_assoc, mul_comm (c _)]

variable (R) in
theorem exists_characters [Infinite R] : ∃ (𝒰 : Ultrafilter ((ℕ × ℕ) × ℕ)) (_ : Unbounded (𝒰 : Filter ((ℕ × ℕ) × ℕ))) (χ : (ℕ × ℕ) × ℕ → ℝ → R),
    (∀ᶠ i in 𝒰, χ i 0 = 1) ∧ (∀ r s, ∀ᶠ i in 𝒰, χ i (r + s) = χ i r * χ i s) ∧
      ∀ {α : Type} [Fintype α] {e : α → ℝ}, Injective e → ∀ c : α → R, c ≠ 0 → ∀ᶠ i in 𝒰, ∑ a, χ i (e a) * c a ≠ 0 := by
  obtain ⟨𝒱, n, add, lt⟩ := exists_exponents
  let z := Infinite.natEmbedding R; let 𝒰 := 𝒱.bind fun a => (hyperfilter ℕ).map (a, ·)
  have iff {p : (ℕ × ℕ) × ℕ → Prop} : (∀ᶠ i in 𝒰, p i) ↔ ∀ᶠ a in 𝒱, ∀ᶠ b in hyperfilter ℕ, p (a, b) := .rfl
  have t : Tendsto z (hyperfilter ℕ) cofinite := z.injective.tendsto_cofinite.mono_left hyperfilter_le_cofinite
  refine ⟨𝒰, ⟨⟨Prod.snd, tendsto_atTop.2 fun N => iff.2 (.of_forall fun _ => Nat.hyperfilter_le_atTop (eventually_ge_atTop N))⟩⟩, fun i s => z i.2 ^ n i.1 s,
    iff.2 ((add 0 0).mono (by simp +contextual)), fun r s => iff.2 ((add r s).mono fun a h => ?_), fun {α _ e} i c p => iff.2 ?_⟩
  · exact (t.eventually (eventually_cofinite_ne 0)).mono fun _ o => by simp [h, zpow_add₀ o]
  have (a b : α) : ∀ᶠ i in 𝒱, e a < e b → n i (e a) < n i (e b) :=
    eventually_imp_distrib_left.2 fun l => by simpa using (lt _ _ l).eventually_lt_atBot 0
  exact (eventually_all.2 fun a => eventually_all.2 (this a)).mono fun k h =>
    t.eventually (eventually_sum_ne (n := fun a => n k (e a)) (fun a b o => i (by have := h a b; have := h b a; grind)) p)

theorem exists_unit_rows [DecidableEq α] (v : I → α → R) (h : ∀ c : α → R, c ≠ 0 → ∃ i, ∑ a, v i a * c a ≠ 0) :
    ∃ f : α → I, IsUnit (Matrix.of fun a b => v (f a) b) := by
  have top : Submodule.span R (.range v) = ⊤ := by
    by_contra c
    obtain ⟨φ, z, l⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top c)
    let c (a) := φ fun b => if a = b then 1 else 0
    have eq (u) : φ u = ∑ a, u a * c a := φ.pi_apply_eq_sum_univ u
    obtain ⟨i, n⟩ := h c fun o => z (LinearMap.ext fun u => by simp [eq, o])
    exact n ((eq _).symm.trans (l (Submodule.subset_span ⟨i, rfl⟩)))
  let B := Module.Basis.ofSpan top.ge; let q := (Pi.basisFun R α).indexEquiv B
  choose f hf using fun a => Module.Basis.ofSpan_subset top.ge ⟨q a, rfl⟩
  exact ⟨f, Matrix.linearIndependent_rows_iff_isUnit.1 <| show LinearIndependent R fun a => v (f a) by
    simp only [hf]; exact B.linearIndependent.comp q q.injective⟩

end

variable {k K F : Lin} [Tensor k] [Tensor K] [Tensor F]

variable (K) in
theorem exists_transcendental [Infinite (Scalars K)] : ∃ (F : Lin) (_ : Tensor F) (_ : Complete F) (j : SitedFieldEmbedding K F) (t : _), Primes.Numbers.Generic j t := by
  classical
  obtain ⟨𝒰, _, χ, one, mul, free⟩ := exists_characters (Scalars K)
  let u := Prevaluation.ultralimitScalar (F := fun _ => K) 𝒰
  have congr {a b} (h : ∀ᶠ i in 𝒰, a i = b i) : u a = u b := Scalars.val_injective <| Lin.Map.graph_injective <| by
    simp only [u, Prevaluation.val_ultralimitScalar, ← ultralimit_graph]; exact ultralimit_congr₄ (h.mono fun _ h => by rw [h])
  let t : AddChar ℝ (Scalars (FieldUltrapower 𝒰 K)) := ⟨fun s => u (χ · s), (congr one).trans u.map_one, fun r s => (congr (mul r s)).trans (u.map_mul (χ · r) (χ · s))⟩
  have lim {ι α : Type} [Finite ι] [Fintype α] (e : α → ℝ) (Y : K.Sub (α × ι)) :
      Tendsto (fun i => rk ((ev fun a => χ i (e a)).image Y)) 𝒰 (𝓝 (rk (value (udiag 𝒰 K) t e Y))) := by
    have : ultralimitMap 𝒰 (fun i => .pi fun p : α × ι => Scalars.val (χ i (e p.1))) = .pi fun p => Scalars.val (t (e p.1)) := Lin.Map.graph_injective <| by
      rw [← ultralimit_graph]; simp [Reduction.ValuationRanks.Valuations.graph_pi, t, u, Prevaluation.val_ultralimitScalar]
    convert tendsto_rk_ultralimit 𝒰 fun i => (ev fun a => χ i (e a)).image Y
    simp [value, ev, weigh, this]
  have basis {α : Type} [Fintype α] {e : α → ℝ} (i : Injective e) {p : (ℕ × ℕ) × ℕ → Prop} (k : ∀ᶠ i in 𝒰, p i) :
      ∃ f : α → Subtype p, IsUnit (Matrix.of fun a b => χ (f a) (e b)) :=
    exists_unit_rows (fun (i : Subtype p) a => χ i (e a)) fun c n => let ⟨i, x, y⟩ := (k.and (free i c n)).exists; ⟨⟨i, x⟩, y⟩
  refine ⟨_, _, inferInstance, udiag 𝒰 K, t, fun {_ α _ _ e} Y i => ?_, fun {_ _ _ _ e} Y w => ?_⟩
  · refine ge_of_tendsto (x := 𝓝[>] rk (value (udiag 𝒰 K) t e Y)) ((tendsto_id.const_mul _).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun c l => ?_)
    obtain ⟨f, u⟩ := basis i ((lim e Y).eventually_le_const l)
    exact (rk_le_sum_ev u Y).trans ((Finset.sum_le_sum fun a _ => (f a).2).trans (by simp))
  · refine le_of_tendsto (x := 𝓝[<] rk (value (udiag 𝒰 K) t e Y)) ((tendsto_id.const_mul _).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun c l => ?_)
    obtain ⟨f, u⟩ := basis w.r_inj (((lim e Y).eventually_const_le l).and (eventually_all.2 fun h => eventually_all.2 fun a => mul (w.r h) (e a)))
    exact (sum_ev_le_rk w (χ := fun g => χ (f g)) u (fun g => (f g).2.2) Y).trans' ((Finset.sum_le_sum fun a _ => (f a).2.1).trans' (by simp))

theorem generic_comp {j : SitedFieldEmbedding K F} {t} (h : Primes.Numbers.Generic j t) (i : SitedFieldEmbedding k K) : Primes.Numbers.Generic (j.comp i) t where
  rk_le Y e := (i.rk_eq Y).ge.trans (h.rk_le (i Y) e)
  le_rk Y w := (h.le_rk (i Y) w).trans_eq (by rw [← i.rk_eq (w.span Y)]; simp [Window.span])

variable (k) in
theorem exists_powers [IsRich k] : ∃ (F : Lin) (_ : Tensor F) (_ : Complete F) (j : SitedFieldEmbedding k F) (t : _), Rational j t := by
  obtain ⟨K, _, o, _⟩ := exists_infinite (k := k) rich_top; obtain ⟨F, _, _, j, t, h⟩ := exists_transcendental K
  replace h := generic_comp h o; generalize j.comp o = j at h
  let N := h.field; let i := j.codRestrict N fun _ _ X => subset_closure ⟨_, Poly.val_const j t X⟩
  have (s : ℝ) : ∃ c : Scalars N.lin, N.incl.onMap (Scalars.val c) = Scalars.val (t s) := by
    have m : N (Scalars.val (t s)).graph := subset_closure ⟨_, Poly.val_number j t s⟩
    have e : N.incl (N.toLin.onMap (Scalars.val (t s))).graph = (Scalars.val (t s)).graph := by rw [PHom.graph_onMap _ m]; exact N.incl_toLin m
    exact ⟨⟨N.toLin.onMap (Scalars.val (t s)), N.incl.on_iff.1 (by rw [e]; exact (t s).on_val)⟩, Lin.Map.graph_injective ((Hom.map_graph _).symm.trans e)⟩
  choose c hc using this
  have inj := (N.incl.onMap_injective (ι := Unit) (κ := Unit)).comp Scalars.val_injective
  let u : AddChar ℝ (Scalars N.lin) := ⟨c, inj (by simp [hc]), fun _ _ => inj (by simp [hc, t.map_add_eq_mul])⟩
  have eq {ι α : Type} [Finite ι] [Fintype α] (e) (Y : k.Sub (α × ι)) : value j t e Y = N.incl (value i u e Y) := by
    simp [value, ev, u, hc, show N.incl (i Y) = j Y from j.incl_codRestrict ..]
  exact ⟨N.lin, _, inferInstance, i, u, ⟨fun Y i => by simpa [eq] using h.rk_le Y i, fun Y w => by simpa [eq] using h.le_rk Y w⟩,
    Metric.denseRange_iff.2 fun A ε p => (Metric.mem_closure_range_iff.1 (N.incl_mem A) ε p).imp fun P d => by simpa [Poly.val, eq] using d⟩

end SteinbergRankThree.Gauss.Trivial
