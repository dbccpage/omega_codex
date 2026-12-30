import Gln.GaussianModel.Varieties.Descent.LimitingFrequency
import Gln.GaussianModel.Cohomology.CommutingProjectors.Overlap
noncomputable section
namespace GaussianVarieties.Descent
open Set Function Filter Topology MeasureTheory GaussianCohomology Formula GaussianFoundations.Laurent Spin.Cocycle
variable {F κ ν : Type} [OpField F] [Fintype κ]

structure Fresh (a : ν → Frame) (l : ℕ × κ → Frame) : Prop where
  copies : Pairwise (a · ⫫ a ·)
  spectators : Pairwise (l · ⫫ l ·)
  apart (x i) : l x ⫫ a i

theorem hasMean_zero {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) : HasMean f 0 := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => by
  filter_upwards [eventually_forall_ge_atTop.2 (Metric.nhds_basis_closedBall.tendsto_right_iff.1 h ε pos)] with k l
  simp only [mem_closedBall_zero_iff, Real.norm_eq_abs] at l ⊢
  exact (Finset.abs_expect_le ..).trans (Finset.expect_le (by simp [dyadicBlock, pow_succ]) fun j m => l j (k.lt_two_pow_self.le.trans (Finset.mem_Ico.1 m).1))

theorem pairwise_two {a b : Frame} (h : a ⫫ b) : Pairwise (![a, b] · ⫫ ![a, b] ·) := by simp [Pairwise, h, h.symm]

theorem Fresh.two {a : ν → Frame} {l : ℕ × κ → Frame} (h : Fresh a l) {i j} (n : i ≠ j) : Fresh ![a i, a j] l :=
  ⟨pairwise_two (h.copies n), h.spectators, by simp [h.apart]⟩

variable (κ) in
theorem exists_fresh [Finite ν] {α : Type} [MulAction Sym α] [Nominal α] {a : ν → Frame} (h : Pairwise (a · ⫫ a ·)) (z : α) :
    ∃ l : ℕ × κ → Frame, Fresh a l ∧ ∀ x, l x ⫫ z := by
  obtain ⟨l, p, q⟩ := Frame.exists_family (ℕ × κ) (a, z)
  simp only [apart_prod, Frame.apart_pi] at q
  exact ⟨l, ⟨h, p, (q · |>.1)⟩, (q · |>.2)⟩

variable (F) in
structure Trials (c : κ → ℝ) (s t : ℝ) where
  V : ℕ × κ → Frame → Frame → Frame → Submodule F F
  finite (x a b l) : Module.Finite F (V x a b l)
  smul (g : Sym) (x) {a b l} (v) : a ⫫ b → l ⫫ a → l ⫫ b → (g • v ∈ V x (g • a) (g • b) (g • l) ↔ v ∈ V x a b l)
  distributive {n} {a : Fin n → Frame} {l} (p q : ℕ → Fin n) : Fresh a l → (∀ j, p j ≠ q j) → Distributive fun x => V x (a (p x.1)) (a (q x.1)) (l x)
  steady : ∃ d K, ∀ {a b l}, Fresh ![a, b] l → Steady (fun x => V x a b (l x)) c d K (s ^ 2 * t)
  cycle {n} {a : Fin (n + 2) → Frame} {l} {j : Fin (n + 2) → ℕ} : Fresh a l → Injective j →
    ∑ k : Fin (n + 2) → κ, (∏ i, c (k i)) * rdim F ↥(⨅ i, V (j i, k i) (a i) (a (i + 1)) (l (j i, k i))) = s ^ (n + 2) * t

namespace Trials
attribute [instance] finite
variable {c : κ → ℝ} {s t : ℝ} (S : Trials F c s t) {a b : Frame} {l : ℕ × κ → Frame}

variable [Saturated F]

private theorem exists_isLimitFrequency (h : Fresh ![a, b] l) : ∃ g, IsLimitFrequency (fun x => S.V x a b (l x)) c g := by
  obtain ⟨d, K, st⟩ := S.steady
  obtain ⟨Ω, _, P, A, p, -⟩ := (S.distributive 0 1 h (by simp)).exists_splits inferInstance (mul_one 1) fun _ => one_mem _
  obtain ⟨L, m, e⟩ := (st h).exists_lim p
  exact ⟨_, Ω, _, P, A, L, m, p, e, rfl⟩

private theorem exists_label (a b) : ∃ g, ∀ l, Fresh ![a, b] l → IsLimitFrequency (fun x => S.V x a b (l x)) c g := by
  by_cases e : ∃ l : ℕ × κ → Frame, Fresh ![a, b] l
  swap; · exact ⟨.const F 0, fun l h => (e ⟨l, h⟩).elim⟩
  obtain ⟨d, K, st⟩ := S.steady
  have same {l l' g g'} (h : Fresh ![a, b] l) (h' : Fresh ![a, b] l') (ap : ∀ x, l' x ⫫ l) (f : IsLimitFrequency (fun x => S.V x a b (l x)) c g)
      (f' : IsLimitFrequency (fun x => S.V x a b (l' x)) c g') : g = g' := by
    have k : Fresh ![a, b] fun x => if Even x.1 then l x else l' x := by
      refine ⟨h.copies, fun x y n => ?_, fun x i => ?_⟩ <;> beta_reduce <;> split_ifs
      exacts [h.spectators n, (ap y).symm.apply x, ((ap x).symm.apply y).symm, h'.spectators n, h.apart .., h'.apart ..]
    obtain ⟨u, e⟩ := S.exists_isLimitFrequency k
    have i : Injective fun j : ℕ => 2 * j := by simp [Injective]
    have i' : Injective fun j : ℕ => 2 * j + 1 := by simp [Injective]
    exact (((st h).comp i).unique (g' := u) ((st h).subsequence f i) (by simpa using (st k).subsequence e i)).trans
      (((st h').comp i').unique (by simpa using (st k).subsequence e i') ((st h').subsequence f' i'))
  obtain ⟨l, h⟩ := e
  refine (S.exists_isLimitFrequency h).imp fun g f l' h' => ?_
  obtain ⟨g', f'⟩ := S.exists_isLimitFrequency h'
  obtain ⟨l'', h'', ap⟩ := exists_fresh κ h.copies (l, l')
  obtain ⟨g'', f''⟩ := S.exists_isLimitFrequency h''
  rwa [same h h'' (fun x => (apart_prod.1 (ap x)).1) f f'', ← same h' h'' (fun x => (apart_prod.1 (ap x)).2) f' f'']

def g (a b : Frame) : Label F ℝ := (S.exists_label a b).choose

theorem isFreq (h : Fresh ![a, b] l) : IsLimitFrequency (fun x => S.V x a b (l x)) c (S.g a b) := (S.exists_label a b).choose_spec l h

theorem exists_lim {Ω : Type} [MeasurableSpace Ω] {P : Label F Ω} {A} {a : ν → Frame} {p q : ℕ → ν} (h : Fresh a l)
    (sp : Splits P A fun x => S.V x (a (p x.1)) (a (q x.1)) (l x)) {f : ℕ → ℕ} (inj : Injective f) {i j} (n : i ≠ j) (e : ∀ k, p (f k) = i ∧ q (f k) = j) :
    ∃ L m, Lim P.law (fun j => score c (A ⟨f j, ·⟩)) L ∧ P.map L m = S.g (a i) (a j) ∧
      Pairwise fun i j => ∫ ω, score c (A ⟨f i, ·⟩) ω * score c (A ⟨f j, ·⟩) ω ∂P.law = s ^ 2 * t := by
  obtain ⟨d, K, st⟩ := S.steady
  replace st := st (h.two n)
  have sp := sp.comp fun x : ℕ × κ => (f x.1, x.2)
  simp only [comp_def, e] at sp
  obtain ⟨L, m, lim⟩ := (st.comp inj).exists_lim sp
  exact ⟨L, m, lim, (st.comp inj).unique ⟨Ω, _, P, _, L, m, sp, lim, rfl⟩ (st.subsequence (S.isFreq (h.two n)) inj), (st.comp inj).integral sp⟩

theorem exists_cycle {n} {a : Fin (n + 2) → Frame} (p : Pairwise (a · ⫫ a ·)) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Label F Ω) (L : Fin (n + 2) → Ω → ℝ)
    (m : ∀ i, Measurable (L i)), (∀ i, P.map (L i) (m i) = S.g (a i) (a (i + 1))) ∧ (∀ i, Bdd P.law (L i) ∧ ∫ ω, L i ω * L i ω ∂P.law = s ^ 2 * t) ∧
      ∫ ω, ∏ i, L i ω ∂P.law = s ^ (n + 2) * t := by
  obtain ⟨l, h, -⟩ := exists_fresh κ p a
  obtain ⟨Ω, _, P, A, sp, -⟩ := (S.distributive (.ofNat _) (.ofNat _ · + 1) h (by simp)).exists_splits inferInstance (mul_one 1) fun _ => one_mem _
  have r (i : Fin (n + 2)) k : Fin.ofNat _ ((n + 2) * k + i) = i := Fin.ext (by simp only [Fin.val_ofNat, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2])
  choose L m lim e sq using fun i : Fin (n + 2) => S.exists_lim (p := .ofNat _) (q := (.ofNat _ · + 1)) (f := ((n + 2) * · + i)) (i := i) (j := i + 1) h sp
    (by simp [Injective]) (by simp) (by simp only [r]; simp)
  exact ⟨Ω, _, P, L, m, e, fun i => ⟨(lim i).bdd, integral_lim_mul (lim i) (lim i) fun j => (eventually_gt_atTop j).mono fun _ l => sq i l.ne⟩,
    integral_prod_lim lim fun j => (sp.integral_prod ..).trans <| by
      rw [← S.cycle (j := fun i => (n + 2) * j i + i) h fun _ _ e => by simpa only [r] using congrArg (Fin.ofNat (n + 2)) e]
      exact Finset.sum_congr rfl fun _ _ => congrArg (fun X : Submodule F F => _ * rdim F X) (by simp only [r])⟩

def overlap : Spin.Overlap F s t where
  g := S.g
  smul γ a b ab := by
    obtain ⟨l, h, -⟩ := exists_fresh κ (pairwise_two ab) a
    have k : Fresh ![γ • a, γ • b] (γ • l ·) := ⟨pairwise_two (ab.smul γ), fun _ _ n => (h.spectators n).smul γ, by simpa using h.apart⟩
    obtain ⟨d, K, st⟩ := S.steady
    obtain ⟨Ω, _, P, A, L, m, sp, lim, e⟩ := S.isFreq h
    exact (st k).unique ⟨Ω, _, _, A, L, m, sp.smul γ fun x v => S.smul γ x v ab (h.apart x 0) (h.apart x 1), lim, by simp [← e]⟩ (S.isFreq k)
  small {a _} ab := (S.isFreq (exists_fresh κ (pairwise_two ab) a).choose_spec.1).small
  symm ab := by
    obtain ⟨Ω, _, P, L, m, e, b, i⟩ := S.exists_cycle (pairwise_two ab)
    refine (e 0).symm.trans (.trans (P.map_congr ?_) (e 1))
    simp only [Nat.reduceAdd, Fin.prod_univ_two] at i
    simpa using (b 0).1.ae_eq (b 1).1 1 (by rw [(b 0).2, (b 1).2, i]; ring)
  commute {a b c} ab ac bc := by
    obtain ⟨l, h, -⟩ := exists_fresh κ (a := ![a, b, c]) (by simp [Pairwise, Fin.forall_fin_succ, ab, ac, bc, ab.symm, ac.symm, bc.symm]) a
    let q (j : ℕ) : Fin 3 := if Even j then 1 else 2
    obtain ⟨Ω, _, P, A, sp, -⟩ := (S.distributive 0 q h fun j => by simp only [q]; split <;> simp).exists_splits inferInstance (mul_one 1) fun _ => one_mem _
    obtain ⟨L, m, -, (e : _ = S.g a b), -⟩ := S.exists_lim (f := (2 * ·)) (i := 0) (j := 1) h sp (by simp [Injective]) (by simp) (by simp [q])
    obtain ⟨L', m', -, (e' : _ = S.g a c), -⟩ := S.exists_lim (f := (2 * · + 1)) (i := 0) (j := 2) h sp (by simp [Injective]) (by simp) (by simp [q])
    simp [← e, ← e']
  cycle p := by
    obtain ⟨Ω, _, P, L, m, e, b, i⟩ := S.exists_cycle p
    simpa only [e, i] using Spin.moment_ofFn P m fun i => (b i).1.le

structure Beside (X : Submodule F F) (a b l : Frame) : Prop where
  finite : Module.Finite F X
  keeps (y) : (a, b, l) ⫫ y → y ∈ keeping X
  distributive {c l'} : Fresh ![a, b, c] l' → l ⫫ c → (∀ x, l' x ⫫ l) →
    ∃ j, Distributive fun x : Option (ℕ × κ) => x.elim X fun x => S.V (x.1 + j, x.2) a c (l' (x.1 + j, x.2))

theorem keeps_beside {X} {a b d l : Frame} (h : S.Beside X a b l) (p : Pairwise (![a, b, d] · ⫫ ![a, b, d] ·)) (ap : l ⫫ d) : (S.g a d).In (keeping X) := fun B => by
  obtain ⟨l', f, fr⟩ := exists_fresh κ p l
  obtain ⟨j, dis⟩ := h.distributive f ap fr
  obtain ⟨Ω, _, P, A, sp, -⟩ := dis.exists_splits (Option.rec h.finite fun _ => S.finite ..) (mul_one 1) fun _ => one_mem _
  obtain ⟨_, _, st⟩ := S.steady
  replace f := f.two (i := 0) (j := 2) (by simp)
  obtain ⟨L, m, lim⟩ := ((st f).comp (add_left_injective j)).exists_lim (sp.comp some)
  have e : _ = S.g a d := ((st f).comp (add_left_injective j)).unique ⟨Ω, _, P, _, L, m, sp.comp some, lim, rfl⟩ ((st f).subsequence (S.isFreq f) (add_left_injective j))
  by_cases b : MeasurableSet B
  · simpa [← e, b] using (sp.projects none).keeps (P.commute_apply _ (L ⁻¹' B))
  · simp [Label.junk _ b]

theorem moment_eq_zero {Z : F} (ab : a ⫫ b) (U : ℕ → κ → Frame → Submodule F F) [∀ i k l, Module.Finite F (U i k l)] {σ : ℕ × κ → ℕ} (inj : Injective σ)
    (eq : ∀ x l, S.V x a b l = U (2 * σ x) x.2 l) {d K m} (all : ∀ {σ : ℕ × κ → ℕ} {l}, Injective σ → Fresh ![a, b] l →
      Distributive (fun x => U (σ x) x.2 (l x)) ∧ Steady (fun x => U (σ x) x.2 (l x)) c d K m) (idem : Z * Z = Z) (z : Frame × Frame)
    (each : ∀ i, ∃ u : κ → ℝ, ∑ k, c k * u k = 0 ∧ ∀ k l, l ⫫ z → Z ∈ keeping (U i k l) ∧ rdim F (img (U i k l) Z) = u k) : Spin.moment Z [S.g a b] = 0 := by
  choose u null e using each
  obtain ⟨l, f, off⟩ := exists_fresh κ (pairwise_two ab) z
  obtain ⟨v, -, φ, mono, t⟩ := (isCompact_Icc (a := (0 : κ → ℝ)) (b := 1)).tendsto_subseq (x := fun i => u (2 * i + 1)) fun i => forall_and.1 fun k =>
    (e _ k _ (off (0, k))).2 ▸ ⟨realModuleDim_nonneg, (dim_mono le_top).trans (by simp)⟩
  let τ (x : ℕ × κ) := if x.1 % 2 = 0 then 2 * σ (x.1 / 2, x.2) else 2 * φ (σ (x.1 / 2, x.2)) + 1
  obtain ⟨dis, st⟩ := all (σ := τ) (fun x y => by have := mono.injective; simp only [τ]; clear * - this inj; grind) f
  obtain ⟨Ω, _, P, A, sp, B, mB, rfl⟩ := dis.exists_splits inferInstance idem fun x => (e _ _ _ (off x)).1
  obtain ⟨L, m, lim⟩ := st.exists_lim sp
  have even : Injective (2 * · : ℕ → ℕ) := mul_right_injective₀ two_ne_zero
  have odd : Injective (2 * · + 1 : ℕ → ℕ) := (add_left_injective 1).comp even
  obtain ⟨L', m', lim'⟩ := (st.comp odd).exists_lim (sp.comp fun x : ℕ × κ => (2 * x.1 + 1, x.2))
  rw [← (st.comp even).unique (g' := S.g a b) (st.subsequence ⟨Ω, _, P, A, L, m, sp, lim, rfl⟩ even) (by
      simpa [τ, eq] using S.isFreq (l := fun x => l (2 * x.1, x.2)) ⟨f.1, f.2.comp_of_injective (even.prodMap injective_id), fun _ => f.3 _⟩),
    (st.comp odd).unique (st.subsequence ⟨Ω, _, P, A, L, m, sp, lim, rfl⟩ odd) ⟨Ω, _, P, _, L', m', sp.comp fun x : ℕ × κ => (2 * x.1 + 1, x.2), lim', rfl⟩]
  have w : Bdd P.law (B.indicator 1) := ⟨(measurable_one.indicator mB).aestronglyMeasurable, .of_forall fun ω => by by_cases h : ω ∈ B <;> simp [h]⟩
  have bd k := (Bdd.mean lim'.1 k).mul w
  have mean := (tendsto_integral_of_dominated_convergence _ (bd · |>.1) (integrable_const 1) (bd · |>.2) (lim'.2.mono fun ω t => t.mul_const _)).congr (integral_mean lim'.1 w)
  have sum {x : ℕ → κ → ℕ} (h : ∀ k, Injective (x · k)) := tendsto_finsetSum .univ fun k _ => ((t.apply_nhds k).comp (h k).nat_tendsto_atTop).const_mul (c k)
  have zero := sum (x := fun j k => σ (j, k)) fun k => inj.comp (Prod.mk_left_injective k)
  rw [tendsto_nhds_unique ((sum (x := fun j _ => j) fun _ => injective_id).congr fun _ => null _) tendsto_const_nhds] at zero
  refine (Spin.moment_map P (fun _ : Unit => m') (fun _ => lim'.bdd.le) [()] mB).trans ?_
  simpa [← indicator_mul_right, integral_indicator mB] using tendsto_nhds_unique mean (hasMean_zero (zero.congr fun j => .symm <| .trans
    (by simp [← indicator_mul_left, integral_indicator mB]) ((sp.integral c (2 * j + 1, ·) mB).trans (Finset.sum_congr rfl fun k _ => by
      rw [(e _ _ _ (off _)).2]; simp [τ, show (2 * j + 1) / 2 = j by omega]))))
end Trials
end GaussianVarieties.Descent
