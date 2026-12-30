import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.ConcaveModulusSplitting
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Polytope.Poles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FixedThickness
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.VanishingSupports

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Fine
open CategoryTheory RamanujanBound RamanujanBound.Axes Grand.GradedComplexes Transport Filter Topology Hodge Set
open Grand.Limit (Divisors IsConvex)
open Fibres.Polytope (smallRankExponent IsFaint isFaint_of dominatedPolarisationConstCost dominatedPolarisationConstCost_pos)
open Fibres.Polytope.Concave (IsSlim Tamed Holds)
open FormsAsCovers.Tests.Filtration (of_mem)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h : Deg H} {E : Y.Cx H}

theorem exists_modulus (n : h ∈ (Y.all.rich H).nef) (thick : IsThick E) :
    ∃ κ, IsSlim h κ ((2 + cost d 1) * size h E) E ∧ ∀ y ∈ Ioc (0 : ℝ) 1, size h E * (y * y) ^ κ ≤ 2 * Transport.gauge h y E := by
  have s0 := size_nonneg h E; have c₁ := cost_twist_constant_pos d 1
  let G (x : ℝ) (y : Ioc (0 : ℝ) 1) := Transport.gauge h y E / size h E + x / y
  have _ : Nonempty (Ioc (0 : ℝ) 1) := ⟨1, by simp⟩
  have g0 (y : Ioc (0 : ℝ) 1) : 0 ≤ Transport.gauge h y E / size h E := div_nonneg (Transport.gauge_nonneg y.2.1.le) s0
  have low {x} (p : 0 ≤ x) (y) : x ≤ G x y := le_add_of_nonneg_of_le (g0 y) (le_div_self p y.2.1 y.2.2)
  have le {x} (p : 0 ≤ x) (y) : min 1 (iInf (G x)) ≤ G x y := min_le_of_right_le (ciInf_le ⟨x, forall_mem_range.2 (low p)⟩ y)
  have ge {x a K : ℝ} (p : 0 ≤ K) (u : a ≤ K) (v : ∀ y, a ≤ K * G x y) : a ≤ K * min 1 (iInf (G x)) := by
    rw [mul_min_of_nonneg _ _ p, mul_one, Real.mul_iInf_of_nonneg p]; exact le_min u (le_ciInf v)
  refine ⟨⟨fun x => min 1 (iInf (G x)), min_eq_left (le_ciInf (low zero_le_one)), fun p l => le_min l (le_ciInf (low p)),
    fun p l => le_min (min_le_left ..) (le_ciInf fun y => (le p y).trans (add_le_add le_rfl (div_le_div_of_nonneg_right l y.2.1.le))),
    fun p l => ge (zero_le_one.trans l) (min_le_of_left_le l) fun y => (le (by positivity) y).trans (by simp only [G, mul_div_assoc]; nlinarith only [g0 y, l]),
    tendsto_order.2 ⟨fun _ z => eventually_nhdsWithin_of_forall fun _ p => z.trans_le (le_min zero_le_one (le_ciInf fun y => (le_of_lt p).trans (low (le_of_lt p) y))),
      fun ε z => ?_⟩⟩, fun x m => ?_, fun y m => ?_⟩
  · obtain ⟨y, lt, m⟩ := (((((thick.tendsto n).add ((tendsto_id.mono_right nhdsWithin_le_nhds).mul_const (size h E))).div_const (size h E)).eventually_lt_const
      (u := ε) (by simpa)).and (Ioc_mem_nhdsGT one_pos)).exists
    filter_upwards [nhdsWithin_le_nhds (((show Continuous (G · ⟨y, m⟩) by fun_prop).tendsto 0).eventually_lt_const (u := ε) (by simpa [G] using! lt)),
      eventually_mem_nhdsWithin] with x k p using (le (le_of_lt p) _).trans_lt k
  · have top : Transport.gauge h x E ≤ (2 + cost d 1) * size h E := by
      grw [Transport.gauge, thinAt, thin_le_size n (K := 1) (.of_abs n ((abs_of_pos m.1).trans_le m.2)), m.2]; linarith only
    refine ge (by positivity) top fun y => ?_
    obtain z | z := s0.eq_or_lt'
    · simpa only [z, mul_zero, zero_mul] using top
    obtain l | l := le_total y.1 x
    · exact top.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_of_le (g0 y) ((one_le_div y.2.1).2 l)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_pos m.1 y.2.1).le) (by positivity))
    grw [mul_assoc, mul_div_cancel₀ _ z.ne', Transport.gauge, Transport.gauge, thinAt_mono n l (by linarith only [y.2.2, m.1]), l]
    linarith only [show 0 ≤ thinAt h y E from thin_nonneg .., mul_pos y.2.1 z, mul_pos c₁ (mul_pos y.2.1 z)]
  · refine (mul_le_mul_of_nonneg_left (le (mul_self_nonneg y) ⟨y, m⟩) s0).trans ?_
    rw [mul_add, mul_div_cancel_right₀ _ m.1.ne', two_mul, mul_div_left_comm, mul_comm _ y]
    exact add_le_add (mul_le_of_le_one_right (Transport.gauge_nonneg m.1.le) (div_self_le_one _)) (le_add_of_nonneg_left (thin_nonneg ..))

theorem gauge_change {g} {K θ : ℝ} (n : h ∈ (Y.all.rich H).nef) (z : 0 < K) (dom : Dom (Y.all.rich H) (K • h) g) (pos : 0 < θ) (l : K * θ ≤ 1 / 2) :
    Transport.gauge g θ E ≤ cost d K * (1 + cost d 1 + K⁻¹) * Transport.gauge h (K * θ) E := by
  have c₁ := cost_twist_constant_pos d 1; have c₂ := cost_twist_constant_pos d K; have s := size_nonneg h E
  have t : 0 ≤ thinAt h (K * θ) E := thin_nonneg ..
  grw [Transport.gauge, thinAt, thin_le n dom, thin_le_thinAt n (g := θ • g) (dom.smul pos.le).congr l, size_le n dom, Transport.gauge, ← sub_nonneg]
  generalize thinAt h (K * θ) E = x at t
  field_simp; ring_nf; positivity

theorem exists_weights {ι : Type} {l : Filter ι} {H : ι → _} {p p' : ∀ i, Deg (H i)} {t D D'} {a₀ Δ₀ a Δ ε s : ℝ} {ω : ℝ → ℝ} (u : Deep X l t D p a₀) (v : Deep X l t D' p' Δ₀)
    (la : a₀ < a) (lΔ : Δ₀ < Δ)
    (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (z : 0 < ε) (s0 : 0 < s) : ∃ (J : Type) (_ : Fintype J) (b y : J → ℝ), Weighs b y s ∧ ∑ j, b j * ω (y j) ≤ ε ∧ ∀ᶠ i in l,
      Bounded X (t i) (D i) (p i) (fun _ E => a * size (p i) E + gauges (p i) b (y * y) E) ∧
        Bounded X (t i) (D' i) (p' i) fun _ E => Δ * size (p' i) E + gauges (p' i) b (y * y) E := by
  replace lim := lim.comp (tendsto_nhdsWithin_iff.2 ⟨(Real.continuous_sqrt.tendsto' 0 0 (by simp)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)),
    eventually_nhdsWithin_of_forall fun _ => Real.sqrt_pos.2⟩)
  obtain ⟨δ, δ0, l₁, l₂, l₃⟩ := ((eventually_le_nhds (half_pos z)).and ((eventually_le_nhds (sub_pos.2 la)).and (eventually_le_nhds (sub_pos.2 lΔ)))).exists_gt
  obtain ⟨⟨J, _, b, x, w, sum, u⟩, J', _, b', x', w', sum', v⟩ := And.intro (u.both u lim δ0 (pow_pos s0 2)) (v.both v lim δ0 (pow_pos s0 2))
  refine ⟨J ⊕ J', inferInstance, Sum.elim b b', fun j => √(Sum.elim x x' j), ⟨Sum.rec w.1 w'.1, fun j => Real.sqrt_pos.2 (j.rec w.2 w'.2),
    fun j => (Real.sqrt_le_left s0.le).2 (j.rec w.3 w'.3)⟩, (Fintype.sum_sum_type _).trans_le ((add_le_add sum sum').trans (by linarith only [l₁])),
    (u.and v).mono fun i k => ⟨k.1.1.mono fun _ E => ?_, k.2.1.mono fun _ E => ?_⟩⟩ <;>
    simp only [gauges, Fintype.sum_sum_type, Pi.mul_apply, Sum.elim_inl, Sum.elim_inr, Real.mul_self_sqrt (w.2 _).le, Real.mul_self_sqrt (w'.2 _).le]
  exacts [add_le_add (mul_le_mul_of_nonneg_right (le_sub_iff_add_le'.1 l₂) (size_nonneg ..)) (le_add_of_nonneg_right w'.gauges_nonneg),
    add_le_add (mul_le_mul_of_nonneg_right (le_sub_iff_add_le'.1 l₃) (size_nonneg ..)) (le_add_of_nonneg_left w.gauges_nonneg)]

variable (X) [NeZero d]

theorem exists_faint_le : ∃ C > 0, ∀ {ι : Type} [Fintype ι] {Y : X.Over} {H} {h p p' q Z : Deg H} {t D} {a Δ ρ : ℝ} {b y : ι → ℝ} {E : Y.Cx H}, 0 ≤ a → 0 ≤ Δ → Weighs b y 1 →
    Bounded X t D p (fun _ E => a * size p E + gauges p b (y * y) E) → Bounded X t (insert Z.1 D) p' (fun _ E => Δ * size p' E + gauges p' b (y * y) E) →
    X.IsBig H → IsAmple (Y.all.rich H) h → 0 ≤ Z.1 → Dom (Y.all.rich H) ((smallRankExponent d + 1 : ℝ)⁻¹ • h) Z → (∀ g ∈ [p, p'], IsConvex g.1 ∧ IsConvex (h - g).1) →
    IsAmple (Y.all.rich H) q → IsFine ∅ q E → Holds h D E → IsFaint h ((Y.all.cox H).form Z) ρ E → |value t E| ≤ C * (a * ρ + Δ * size h E + gauges h b y E) := by
  obtain ⟨C, C0, split⟩ := Fibres.Polytope.Concave.exists_split_le d
  obtain ⟨B, B0, split⟩ := split 1
  have c₁ := cost_twist_constant_pos d 1; have c₂ := dominatedPolarisationConstCost_pos d one_pos
  obtain ⟨K, K0, k₁, k₂⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (C * cost d 1)).and (eventually_ge_atTop (2 * B * dominatedPolarisationConstCost d 1 * (2 + cost d 1))))).exists
  refine ⟨K, K0, fun {ι _ Y H h p p' q Z t D a Δ ρ b y E} a0 Δ0 w inner edge big am Z0 dom below am' fine holds faint => ?_⟩
  have sq (j) : y j * y j ∈ Ioc 0 1 := ⟨mul_pos (w.pos j) (w.pos j), by nlinarith only [w.le j, w.pos j]⟩
  obtain ⟨κ, slim, le⟩ := exists_modulus am.nef fine.thick
  obtain ⟨ε, e⟩ : ∃ ε, ε = ∑ j, b j * (y j * y j) ^ κ := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := e ▸ Finset.sum_nonneg fun j _ => mul_nonneg (w.nonneg j) ((sq j).1.le.trans (κ.pow_le (sq j).1.le (sq j).2))
  have cheap {Y : X.Over} {p m} {F : Y.Cx H} (s : IsSlim p κ m F) : gauges p b (y * y) F ≤ ε * m := by
    rw [e, Finset.sum_mul]; exact Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (s _ (sq j)) (w.nonneg j)).trans_eq (by ring)
  have u : Tamed X t D p κ a (Δ + ε) := ⟨⟨a0, by positivity⟩, fun _ F m f s => (inner f).trans (by dsimp only; linarith only [cheap s, mul_nonneg Δ0 s.nonneg])⟩
  have v : Tamed X t (insert Z.1 D) p' κ 0 (Δ + ε) := ⟨⟨le_rfl, by positivity⟩, fun _ F m f s => (edge f).trans (by dsimp only; linarith only [cheap s, mul_le_mul_of_nonneg_left s.size Δ0])⟩
  refine (split (ρ := ρ) big am am' Z0 (by rwa [one_mul]) (u.more (below _ (by simp)).1 (below _ (by simp)).2)
    (mul_zero (cost d 1) ▸ v.more (below _ (by simp)).1 (below _ (by simp)).2) fine slim holds (by rwa [pow_one])).trans ?_
  have s0 := size_nonneg h E
  have sum : ε * size h E ≤ 2 * gauges h b y E := by
    rw [e, gauges, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => by linarith only [mul_le_mul_of_nonneg_left (le _ ⟨w.pos j, w.le j⟩) (w.nonneg j)]
  have tail : (Δ + ε) * size h E / 2 ≤ Δ * size h E + gauges h b y E := by linarith only [sum, mul_nonneg Δ0 s0]
  linarith only [mul_le_mul_of_nonneg_right k₁ (mul_nonneg a0 faint.1), mul_le_mul k₂ tail (by positivity) K0.le]

set_option maxHeartbeats 1600000 in
theorem exists_fine_le {K G : ℝ} (K0 : 0 ≤ K) (wide : smallRankExponent d + 1 ≤ G) : ∃ C > 0, ∀ {ι : Type} {l : Filter ι} {H : ι → _} {q Ω : ∀ i, Deg (H i)} {t} {D : ι → Set (P → ℝ)}
    {Z A : P → ℝ} {W : ℕ → P → ℝ} {a₀ Δ₀ a Δ K₁ : ℝ}, IsScale (fun _ => X.self) l q Z → IsConvex A → 0 ≤ A → 0 ≤ K₁ →
    (∀ᶠ i in l, X.IsBig (H i) ∧ (Ω i).1 = A ∧ Dom (X.self.all.rich (H i)) (K₁ • q i) (Ω i) ∧ (D i).Finite ∧ AreSmall X.self (D i) ((Hecke.supportFrameCostConst d)⁻¹ • q i))
    → X.ExcessTendstoZero Z atTop (fun _ => (reach d : ℝ) • A) W →
    (∀ k, IsConvex (W k) ∧ X.AtMost Z 0 (W k) ∧ ∃ K' ≥ (0 : ℝ), ∀ᶠ i in l, IsConvex (K • (q i).1 - W k) ∧ IsConvex (K' • (q i).1 - (W k ⊔ 0))) → 0 ≤ a → 0 ≤ Δ →
    a₀ < a → Δ₀ < Δ → Deep X l t D (q + Ω) a₀ → (∀ k (V : ∀ i, Deg (H i)), (∀ᶠ i in l, (V i).1 = W k ⊔ 0) → Deep X l t (fun i => insert (V i).1 (D i)) (q + Ω + G • V) Δ₀) →
      Deep X l t D q (C * (a + cost d (G * K + 1 + K₁) * Δ)) := by
  obtain ⟨C, C0, split⟩ := exists_faint_le X
  have G0 : 0 < G := lt_of_lt_of_le (by positivity) wide
  have M1 : 1 ≤ G * K + 1 := le_add_of_nonneg_left (by positivity)
  generalize hM : G * K + 1 = M at M1
  have c₁ := cost_twist_constant_pos d 1; have c₂ := cost_twist_constant_pos d (reach d + 2); have c₃ := cost_twist_constant_pos d M; have c₄ := hypersurfaceConstantCost_pos (r := d)
  refine ⟨C * (cost d (reach d + 2) * cost d M), by positivity, fun {ι l H q Ω t D Z A W a₀ Δ₀ a Δ K₁} s cA pos z₁ good late hW a0 Δ0 la lΔ inner edge ω lim ε ε0 => ?_⟩
  have c₅ := cost_twist_constant_pos d (M + K₁)
  have third : 0 < ε / 3 := by positivity
  have pick (c : ℝ) := (((lim.const_mul c).eventually_le_const (u := ε / 3) (by simpa)).and (inter_mem (Ioc_mem_nhdsGT one_pos) (Ioc_mem_nhdsGT ε0))).exists
  obtain ⟨θ, small₁, mθ, -, θε⟩ := pick (C * a * cost d (reach d + 2) * cost d (M + K₁))
  obtain ⟨U, big, grows⟩ := s.grows
  obtain ⟨k, eff⟩ := (late (big.smul mθ.1)).exists
  obtain ⟨⟨N, eff⟩, cW, poles, K', z', dom⟩ := And.intro eff.exists (hW k)
  have cW' : IsConvex (W k ⊔ 0) := Divisors.sup_mem cW (convex P).Convex.zero_mem
  obtain ⟨w, hw⟩ := skolem.1 (dom.mono fun i x => exists_deg X.self (q := K • q i) cW x.1)
  obtain ⟨w', hw'⟩ := skolem.1 (dom.mono fun i x => exists_deg X.self (q := K' • q i) cW' x.2)
  obtain ⟨V, hV⟩ : ∃ V : ∀ i, Deg (H i), ∀ i, V i = G • (w' i - w i) := ⟨_, fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = M + K₁ + G * (K' + K) := ⟨_, rfl⟩
  have rest : 0 ≤ G * (K' + K) := by positivity
  have c₆ := cost_twist_constant_pos d L; have c₇ := cost_twist_constant_pos d (L + 1)
  have L1 : 1 ≤ L := by linarith only [hL, M1, z₁, rest]
  have L0 := one_pos.trans_le L1
  obtain ⟨S, hS⟩ : ∃ S, S = hypersurfaceConstantCost d * (cost d L * (1 + cost d (L + 1))) := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  obtain ⟨η, small₂, mη, -, ηε⟩ := pick (C * (a * cost d (reach d + 2) * (2 + cost d 1) + Δ) * S)
  obtain ⟨δ, δ0, small₃⟩ := exists_pos_mul_lt third (C * (cost d L * (1 + cost d 1 + L⁻¹)))
  obtain ⟨J, _, b, y, wt, sum, both⟩ := exists_weights inner (edge k w' (hw'.mono fun _ => And.left)) la lΔ (ω := (ω <| L * ·))
    (lim.comp (by simpa using Filter.TendstoNhdsWithinIoi.const_mul L0 (tendsto_id (x := 𝓝[>] 0)))) δ0 (s := min (1 / 2) ε / L) (by positivity)
  choose half yε using fun j => le_min_iff.1 ((le_div_iff₀' L0).1 (wt.le j))
  have all : ∀ᶠ i in l, ∀ Y : X.Over, letI R := Y.all.rich (H i); Ω i ∈ R.nef ∧ w' i ∈ R.nef ∧ M • q i + V i - (q i + G • w' i) ∈ R.nef ∧ M • q i + V i - q i ∈ R.nef ∧
      Dom R ((G * (K' + K)) • q i) (V i) ∧ Dom R ((M + K₁) • q i) (M • q i + Ω i) ∧ Dom R ((smallRankExponent d + 1 : ℝ)⁻¹ • (M • q i + V i)) (w' i) ∧ IsAmple R (M • q i + V i) := by
    filter_upwards [s.ample, good, hw, hw'] with i am ⟨_, e, dΩ, _⟩ x y Y
    replace am : IsAmple (Y.all.rich (H i)) (q i) := am
    have n : w' i ∈ (Y.all.rich (H i)).nef := show IsConvex (w' i).1 from y.1 ▸ cW'
    have u : M • q i + V i - (q i + G • w' i) ∈ (Y.all.rich (H i)).nef := by convert (Y.all.rich (H i)).nef.smul_mem G0.le x.2.2 using 1; rw [← hM, hV]; module
    have v : M • q i + V i - q i ∈ (Y.all.rich (H i)).nef := by convert add_mem u ((Y.all.rich (H i)).nef.smul_mem G0.le n) using 1; module
    have am' := add_sub_cancel (q i) (M • q i + V i) ▸ am.add v
    exact ⟨show IsConvex (Ω i).1 from e ▸ cA, n, u, v, hV i ▸ ((y.2.sub x.2).smul G0.le).congr, ((Dom.refl (am.smul (one_pos.trans_le M1)).nef).add dΩ).congr,
      .of_le (x := G⁻¹) am'.nef (.of_nef n (by
        convert (Y.all.rich (H i)).nef.smul_mem (inv_pos.2 G0).le (add_mem u am.nef) using 1; match_scalars <;> field_simp <;> ring)) (inv_anti₀ (by positivity) wide), am'⟩
  refine ⟨Fin 2 ⊕ J, inferInstance, Sum.elim ![C * a * cost d (reach d + 2) * cost d (M + K₁), C * (a * cost d (reach d + 2) * (2 + cost d 1) + Δ) * S]
    (C * (cost d L * (1 + cost d 1 + L⁻¹)) * b ·), Sum.elim ![θ, η] (L * y ·), ⟨Sum.rec (Fin.forall_fin_two.2 ⟨by dsimp; positivity, by dsimp; positivity⟩)
      fun j => mul_nonneg (by positivity) (wt.nonneg j), Sum.rec (Fin.forall_fin_two.2 ⟨mθ.1, mη.1⟩) fun j => mul_pos L0 (wt.pos j),
      Sum.rec (Fin.forall_fin_two.2 ⟨θε, ηε⟩) yε⟩, ?_, ?_⟩
  · simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, mul_assoc _ (b _), ← Finset.mul_sum, Matrix.cons_val]
    grw [sum]; linarith only [small₁, small₂, small₃]
  filter_upwards [both, s.ample, good, hw, hw', all, grows (θ⁻¹ * N), s.effective (poles.smul G0.le) mη.1]
    with i both am ⟨big, eΩ, _, fin, tiny⟩ ⟨ew, _⟩ ⟨ew', _⟩ all le eff' Y E fine
  replace am : IsAmple (Y.all.rich (H i)) (q i) := am
  obtain ⟨nΩ, nw, u, more, dV, d₁, small, am'⟩ := all Y
  have change := (d₁.add dV).congr (a := L • q i) (b := M • q i + Ω i + V i) (by rw [hL]; module) rfl
  have n := am.nef
  have dM : Dom (Y.all.rich (H i)) (M • q i) (M • q i) := .refl (am.smul (by positivity)).nef
  have dθ : Dom (Y.all.rich (H i)) ((1 : ℝ) • q i) (θ • q i) := .of_abs n ((abs_of_pos mθ.1).trans_le mθ.2)
  have key := split a0 Δ0 (wt.mono ((div_le_self (by positivity) L1).trans (min_le_of_left_le (by norm_num)))) both.1 both.2 big (am'.add nΩ) (ew' ▸ le_sup_right)
    (small.add (.zero ((Y.all.rich (H i)).nef.smul_mem (show 0 ≤ (smallRankExponent d + 1 : ℝ)⁻¹ by positivity) nΩ))).congr (by
      simp only [List.forall_mem_cons, Pi.add_apply, Pi.smul_apply, add_right_comm (q i) (Ω i), add_sub_add_right_eq_sub]
      exact ⟨⟨(am.add nΩ).nef, more⟩, ⟨((am.add ((Y.all.rich (H i)).nef.smul_mem G0.le nw)).add nΩ).nef, u⟩, nofun⟩) am ⟨fine.1, fine.2, fine.3.1, nofun⟩
    ⟨fin, (tiny · · |>.1), fun g m => by
      obtain ⟨z, g', e, dom⟩ := tiny _ m
      cases Subtype.ext e
      replace dom : Dom (Y.all.rich (H i)) ((Hecke.supportFrameCostConst d)⁻¹ • q i) g := dom
      refine ⟨(dom.of_le n (inv_le_one_of_one_le₀ (Hecke.one_le_supportFrameCostConst d))).mono (by convert add_mem more nΩ using 1; module), ?_⟩
      rw [Hecke.supportFrameCostConst] at dom
      exact (Hecke.exists_supportFrameCostConst d).choose_spec.2 am z dom ⟨fine.1, fine.2, fine.3.1, fun _ e => fine.3.2 _ (e ▸ m)⟩⟩
    (isFaint_of nΩ (eΩ ▸ pos) (ew' ▸ le_sup_right) small (g := θ • q i) (by exact (am.smul mθ.1).nef) ((Dom.of_nef n more).trans dθ.congr)
    (eff.mono (sub_le_sub (by grw [Submodule.coe_smul, ← smul_le_smul_of_nonneg_left le mθ.1.le, smul_add, smul_smul, mul_inv_cancel_left₀ mθ.1.ne'])
      (posPart_mono (by rw [eΩ, ew']; exact sub_le_sub_left le_sup_left _)))) E)
  replace dV := dV.of_le (y := L) n (by linarith only [hL, M1, z₁])
  have val : (V i).1 = (G • 0 - G • W k)⁺ := by
    ext x; simp only [hV, Submodule.coe_smul, Submodule.coe_sub, ew, ew', sup_sub, posPart_def]; simp [mul_max_of_nonneg _ _ G0.le, max_comm]
  have thin {x} (p : 0 < x) : thinOf (q i) x E ≤ Transport.gauge (q i) x E := le_add_of_nonneg_right (mul_nonneg p.le (size_nonneg ..))
  have g₁ := (thin_nonneg ..).trans (thin mθ.1); have g₂ := (thin_nonneg ..).trans (thin mη.1)
  have slight : hypersurfaceConstantCost d * loss (L • q i) (V i) (Y.all.of (V i) 1) E ≤ S * Transport.gauge (q i) η E := by
    grw [loss_le n (.refl dV.nef), along_le_narrow n (val ▸ posPart_nonneg _) dV mη.1.le mη.2 (val ▸ eff'), thin mη.1, hS]; linarith only
  have sizes {g} (dom : Dom (Y.all.rich (H i)) (L • q i) g) : size (g + V i) E ≤ size g E + S * Transport.gauge (q i) η E :=
    sub_le_iff_le_add'.1 ((le_of_abs_le (abs_size_sub_le (e := .of (Y.all.cen (V i) 1) (of_mem (V i) 1)) dV dom E)).trans slight)
  have dL := d₁.of_le (y := L) n (by linarith only [hL, rest])
  have thins : Transport.thin (injective Y (H i)) (M • q i + Ω i + V i) (θ • q i) E ≤ 
      cost d (M + K₁) * Transport.gauge (q i) θ E + (1 + cost d 1) * (S * Transport.gauge (q i) η E) := by
    refine thin_le_of (by positivity) fun s u mem => (loss_add_le (y := .of (Y.all.cen (V i) 1) (of_mem (V i) 1)) dV dL
      (dθ.of_le n (by linarith only [hL, M1, z₁, rest])) s _).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left slight (by positivity)))
    grw [loss_le n d₁, loss_le_thin u mem, ← thin mθ.1]
  have := size_nonneg (q i) E
  have last : gauges (M • q i + Ω i + V i) b y E ≤ cost d L * (1 + cost d 1 + L⁻¹) * ∑ j, b j * Transport.gauge (q i) (L * y j) E := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (gauge_change n L0 change (wt.pos j) (half j)) (wt.nonneg j)).trans (mul_left_comm ..).le
  simp only [gauges, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, mul_assoc _ (b _), ← Finset.mul_sum, Matrix.cons_val]
  grw [key, add_right_comm _ (V i), last, thins, sizes dL, sizes (dM.of_le n (by linarith only [hL, z₁, rest])), size_le n dM, size_le n d₁]
  linarith only [mul_nonneg ε0.le this, mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le (cost_one_le_constant d (reach d + 2)) (cost_one_le_constant d M))
    (show 0 ≤ C * cost d (M + K₁) * Δ * size (q i) E by positivity)]

end FormsAsCovers.Summit.Robustness.Fine
