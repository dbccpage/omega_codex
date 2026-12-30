import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.SamePlaces
import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.EquationBarycentre
import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.BarycentreOrbits
import Gln.Reciprocity.FontaineMazur.Local.Transport.Shrinking

noncomputable section

open Real NumberField Filter MeasureTheory CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Boxes FontaineMazurTheory.Traces FontaineMazurTheory.Local.Lattice
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.NoPoles

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} [Registers G] {T : Tower K Ω G} {B : Base} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {V : Rep T B ι} {σ : InfinitePlace B.E} {bad : Finset ℕ}

open Set

section Together

variable (T) in
def together : Filter (T.Place × T.Place) := ⨅ A : {A : Set T.Place // MeasurableSet A}, 𝓟 {z | z.1 ∈ A.1 → z.2 ∈ A.1}

theorem together_mem {A : Set T.Place} (m : MeasurableSet A) : ∀ᶠ z in together T, z.1 ∈ A → z.2 ∈ A :=
  mem_iInf_of_mem ⟨A, m⟩ (mem_principal_self _)

theorem together_level (N : Level Ω) : ∀ᶠ z in together T, T.gal ((T.sheet z.1)⁻¹ * T.sheet z.2) ∈ N := by
  filter_upwards [eventually_all.2 fun g => together_mem (Poles.measurable_res T N (.singleton g))] with z h
  simp only [← N.res_eq_one, map_mul, map_inv, inv_mul_eq_one]
  exact (h _ rfl).symm

theorem together_near {K' : Type} [Group K'] [TowerGroup K'] (g : Gauge K') {f : T.Place → Pt K'} (m : Measurable f) (a b : ℝ) :
    ∀ᶠ z in together T, (f z.1).u ∈ Icc a b → g.dist (f z.1) (f z.2) < 1 := by
  obtain ⟨s, -, net⟩ := Principle.exists_net g (Z := {φ | φ.u ∈ Icc a b}) (fun _ h => h) one_half_pos
  filter_upwards [s.eventually_all.2 fun x _ => together_mem (m (g.isOpen_ball x (1 / 2)).measurableSet)] with z h mem
  obtain ⟨x, hx, lt⟩ := net _ mem
  have : g.dist x (f z.2) < 1 / 2 := h x hx lt
  linarith [g.dist_triangle (f z.1) x (f z.2), g.dist_comm x (f z.1)]

variable {W W' : Type} [Fintype W] [Fintype W']

theorem exists_cells (C : Probe T.toSites W) {R : T.Place × T.Place → Prop} (hR : ∀ᶠ z in together T, R z) {Q : T.Place → Prop} (hQ : ∀ᵐ v, Q v) :
    ∃ (W' : Type) (_ : Fintype W') (C' : Probe T.toSites W') (f : W' → W) (v : W' → T.Place), Poles.Refines C' C f ∧
      (∀ w, C'.fn w (v w) ≠ 0) ∧ ∀ w x, C'.fn w x ≠ 0 → Q x ∧ R (v w, x) := by
  classical
  obtain ⟨t, fin, sub⟩ := (hasBasis_iInf_principal_finite _).mem_iff.1 hR
  obtain ⟨S, full, mS, good⟩ := hQ.exists_measurable_mem
  have := fin.fintype
  let pattern x (A : t) := x ∈ A.1.1
  have mp : Measurable pattern := measurable_pi_iff.2 fun A => A.1.2.mem
  let piece (z : W × (t → Prop)) := (S ∩ pattern ⁻¹' {z.2}).indicator (C.fn z.1)
  have spec {z x} (h : piece z x ≠ 0) : (x ∈ S ∧ pattern x = z.2) ∧ C.fn z.1 x ≠ 0 := indicator_apply_ne_zero.1 h
  have int z : Integrable (piece z) := (C.integrable _).indicator (mS.inter (mp (.singleton _)))
  have nonneg z x : 0 ≤ piece z x := indicator_nonneg (fun _ _ => C.nonneg ..) x
  let W' := {z // ∃ x, piece z x ≠ 0}
  have disjoint {a b : W'} {x} (h : piece a x ≠ 0) (k : piece b x ≠ 0) : a = b :=
    Subtype.ext (Prod.ext (C.disjoint (spec h).2 (spec k).2) ((spec h).1.2.symm.trans (spec k).1.2))
  refine ⟨W', inferInstance, ⟨fun z => piece z, fun _ => nonneg _, fun _ => (C.measurable _).indicator (mS.inter (mp (.singleton _))), fun _ => int _, disjoint,
    T.chart.apart (fun _ _ => int _) (fun _ _ => nonneg _) fun _ _ _ _ ne _ => by by_contra! h; exact ne (disjoint h.1 h.2), fun z => C.rep z.1.1⟩,
    fun z => z.1.1, fun z => z.2.choose, ⟨fun _ => rfl, fun h => indicator_of_mem (s := S ∩ _) (spec h).1 _, fun k => ?_⟩, fun z => z.2.choose_spec,
    fun z x h => ⟨good x (spec h).1.1, sub <| mem_iInter₂.2 fun A m => (congrFun ((spec z.2.choose_spec).1.2.trans (spec h).1.2.symm) ⟨A, m⟩).mp⟩⟩
  refine (T.chart.map_sum fun (z : W') _ => int z).symm.trans (T.chart.congr_ae (C.integrable k) ?_).symm
  filter_upwards [full] with x hx
  have e : piece (k, pattern x) x = C.fn k x := indicator_of_mem (s := S ∩ pattern ⁻¹' {pattern x}) ⟨hx, rfl⟩ _
  rw [Finset.sum_apply]
  by_cases zero : C.fn k x = 0
  · exact zero.trans (Finset.sum_eq_zero fun z m => by_contra fun h => (spec h).2 ((Finset.mem_filter.1 m).2 ▸ zero)).symm
  rw [Finset.sum_eq_single_of_mem (⟨_, x, e.trans_ne zero⟩ : W') (by simp) fun z _ ne => by_contra fun h => ne (disjoint h (e.trans_ne zero)), e]

theorem upper_refines {C : Probe T.toSites W} {C' : Probe T.toSites W'} {f} (h : Poles.Refines C' C f) {A α : Type} [Finite A] [Nonempty A]
    (s : ℕ) (κ : W → A → α) : (upper G C'.apart s fun w => κ (f w)) = upper G C.apart s κ := by
  classical
  refine congrArg₂ (fun (a : ℝ) (x : G.points.Point A) => a⁻¹.toNNReal • x) h.total (Registers.Point.ext ?_)
  rw [Registers.Point.filt_gradient, Registers.Point.filt_gradient]
  refine barycentre_eq_barycentre fun y => (Finset.sum_fiberwise _ f _).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [← Probe.depth, ← h.sum_eq k, pairing_sum_depth (fun w _ => C'.apart.nonneg w (by simp)) fun a _ b _ => C'.apart.disjoint a (by simp) b (by simp)]
  exact Finset.sum_congr rfl fun w m => by beta_reduce; rw [(Finset.mem_filter.1 m).2]

end Together

theorem eventually_eq_of_dvd (x y : B.Adic) : ∀ᶠ m in atTop, B.gen ^ m ∣ x - y → x = y := by
  by_cases e : x = y
  · simp [e]
  obtain ⟨t, -, -, h⟩ := Transport.exists_order (sub_ne_zero.2 e)
  exact (eventually_gt_atTop t).mono fun m lt dvd => absurd (h m dvd) lt.not_ge

theorem reduced_of_level {a b : K} {n : ℕ} (ha : T.gal a ∈ V.sub) (h : T.gal (a⁻¹ * b) ∈ V.level n) :
    T.gal b ∈ V.sub ∧ reduced V n b = reduced V n a := by
  rw [← mul_inv_cancel_left a b, reduced_mul ha (V.of_mem h).1, show reduced V n (a⁻¹ * b) = 1 from V.map_eq_one h, map_mul]
  exact ⟨mul_mem ha (V.of_mem h).1, mul_one _⟩

theorem together_trace (twist : Poles.IsTwist V bad) (p : ℕ) : ∀ᶠ z in together T, T.prime z.1 = p → p.Prime → p ∉ bad → T.gal (T.sheet z.1) ∈ V.sub →
    T.prime z.2 = p ∧ (V.adic (T.gal (T.sheet z.2))).trace * p = (V.adic (T.gal (T.sheet z.1))).trace * p := by
  obtain ⟨C, traces⟩ := twist.traces
  have fin := (B.finite_box (R := fun _ => max 1 (C * exp ((V.β + 1) * ((1 : ℕ) * log p)))) fun _ => le_max_left ..).1
  obtain ⟨m, inj⟩ := (fin.eventually_all.2 fun a _ => fin.eventually_all.2 fun b _ => eventually_eq_of_dvd (B := B) (algebraMap _ _ a) (algebraMap _ _ b)).exists
  filter_upwards [together_mem (T.measurable_prime (.singleton p)), together_level (V.level m)] with z same level eq hp good mem
  have each v (e : T.prime v = p) (mem : T.gal (T.sheet v) ∈ V.sub) := traces p (T.gal (T.sheet v)) 1 ⟨hp, good, e ▸ T.isFrobenius v (e ▸ hp)⟩ (by simpa)
  simp only [pow_one] at each
  obtain ⟨mem', red⟩ := reduced_of_level mem level
  obtain ⟨a, ea, la⟩ := each _ (same eq) mem'
  obtain ⟨b, eb, lb⟩ := each _ eq mem
  refine ⟨same eq, ea.trans (.trans (inj a (fun w => le_max_of_le_right ((norm_le_pi_norm _ w).trans la)) b
    (fun w => le_max_of_le_right ((norm_le_pi_norm _ w).trans lb)) ?_) eb.symm)⟩
  rw [← ea, ← eb, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_mul, map_mul, AddMonoidHom.map_trace, AddMonoidHom.map_trace]
  exact congrArg (·.trace * _) red

namespace Effective

variable (F : Effective V bad σ)

abbrev frob (x : T.Place) : Pt F.Sheets := F.tower.frob (F.same.equiv x)

theorem frob_u (x : T.Place) : (F.frob x).u = log (T.prime x) := by rw [← F.same.prime_eq]; rfl

theorem measurable_frob : Measurable F.frob :=
  (TowerGroup.measurableProd.measurable.comp (((measurable_of_countable fun p : ℕ => log p).comp F.tower.measurable_prime).prodMk
    F.tower.measurable_sheet)).comp F.same.equiv.measurable

structure Factors (N : ℕ) (x : T.Place) (c : F.Index → 𝓞 B.E) : Prop where
  mem : T.gal (T.sheet x) ∈ V.sub
  mem' : F.tower.gal (F.frob x).sheet ∈ V.sub
  size : ∀ j, ‖B.emb (c j)‖ ≤ T.prime x ^ N
  form : ∀ j n e, residue B n (c j) * traceForm (F.twist j) n (F.frob x).sheet e = traceForm V n (T.sheet x) e
  trace : ∀ {a : 𝓞 B.E}, (V.adic (T.gal (T.sheet x))).trace * T.prime x = algebraMap _ _ a → ∀ {Q : F.Index → Matrix ι ι ℂ}, ∑ j, Q j = 1 →
    ∑ j, B.emb (c j) σ * ((F.twist j).real (F.frob x).sheet * Q j).trace = B.emb a σ / T.prime x

variable {F} in
theorem Factors.form_eq_iff {N x c} (h : F.Factors N x c) (j n e e') :
    traceForm (F.twist j) n (F.frob x).sheet e = traceForm (F.twist j) n (F.frob x).sheet e' ↔ traceForm V n (T.sheet x) e = traceForm V n (T.sheet x) e' := by
  obtain ⟨m, one⟩ := traceForm_surjective (n := n) h.mem 1
  rw [← h.form j, ← h.form j, (IsUnit.of_mul_eq_one _ ((h.form j n m).trans one)).mul_right_inj]

theorem eventually_factors (twist : Poles.IsTwist V bad) : ∀ᶠ N in atTop, ∀ᵐ x, (T.prime x).Prime → T.prime x ∉ bad →
    T.gal (T.sheet x) ∈ V.sub ∨ F.tower.gal (F.frob x).sheet ∈ V.sub → ∃ c, F.Factors N x c := by
  obtain ⟨C, factor⟩ := F.factor
  filter_upwards [eventually_ge_atTop C] with N large
  filter_upwards [ae_all_iff.2 fun n => F.same.ae_res_eq F.places_eq F.emb_eq (V.level n)] with x res hp good either
  obtain ⟨γ, e⟩ : ∃ γ, F.tower.gal (F.tower.sheet (F.same.equiv x)) = T.gal (T.sheet x) * γ := ⟨_, (mul_inv_cancel_left ..).symm⟩
  have level n : γ ∈ V.level n := by
    have := res n hp fun m => good (twist.ramified n m)
    rwa [e, map_mul, mul_eq_left, Level.res_eq_one] at this
  have hγ := (V.of_mem (level 0)).1
  have mem : T.gal (T.sheet x) ∈ V.sub := either.elim id fun h => (V.sub.mul_mem_cancel_right hγ).1 (e ▸ h)
  have mem' : F.tower.gal (F.tower.sheet (F.same.equiv x)) ∈ V.sub := e ▸ mul_mem mem hγ
  have same : V.adic (F.tower.gal (F.tower.sheet (F.same.equiv x))) = V.adic (T.gal (T.sheet x)) := by
    rw [e, V.adic_mul mem hγ, show V.adic γ = 1 from Matrix.ext fun j l => (eventually_eq_of_dvd ..).exists.elim fun m h => h ((V.of_mem (level m)).2 j l), mul_one]
  specialize factor (F.same.equiv x)
  rw [F.same.prime_eq, same] at factor
  choose U c size real adic using factor hp good mem'
  refine ⟨c, mem, mem', fun j => (size j).trans (pow_le_pow_right₀ (mod_cast hp.pos) large), fun j n m => ?_, fun {a} ha Q sum => ?_⟩
  · rw [traceForm_apply, traceForm_apply, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, reduced, reduced, ← adic j]; rfl
  obtain ⟨j, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (sum.trans_ne one_ne_zero)
  obtain ⟨b, _, traces⟩ := (F.weightZero j).traces
  have := fun h k => traces (F.same.equiv x) h k 1
  simp only [F.same.prime_eq, inv_one, one_mul, mul_one, F.sub_eq, (F.weightZero j).weight, zero_mul, exp_zero, Complex.ofReal_one] at this
  obtain ⟨a', ha', -, value⟩ := this hp good mem'
  have eq : a * T.prime x ^ b - c j * a' * T.prime x = 0 := by_contra fun ne => Transport.algebraMap_ne_zero B ne <| by
    simp only [map_sub, map_mul, map_pow, map_natCast, ← ha, ← ha', ← adic j, Matrix.trace_smul, smul_eq_mul]; ring
  have ne : (T.prime x : ℂ) ≠ 0 := mod_cast hp.ne_zero
  rw [Finset.sum_congr rfl fun j _ => show _ = (U * Q j).trace by rw [← real j, Matrix.smul_mul, Matrix.trace_smul]; rfl,
    ← Matrix.trace_sum, ← Finset.mul_sum, sum, mul_one, ← real j, Matrix.trace_smul, smul_eq_mul, eq_div_iff ne]
  replace eq := congrArg (B.emb · σ) eq
  simp [← value trivial] at eq
  exact mul_right_cancel₀ (pow_ne_zero b ne) (by linear_combination -eq)

end Effective

variable (F : ∀ σ, Effective V bad σ)

structure Cells (N c n h : ℕ) (u l e : ℝ) where
  W : Type
  [fintype : Fintype W]
  probe : Probe T.toSites W
  place : W → T.Place
  factor : W → ∀ σ, (F σ).Index → 𝓞 B.E
  factors : ∀ w σ, (F σ).Factors N (place w) (factor w σ)
  mem : ∀ w, probe.fn w (place w) ≠ 0
  total : exp (l - e) ≤ totalSize probe.depth
  good : ∀ w x, probe.fn w x ≠ 0 → (T.prime x).Prime ∧ T.prime x ∉ bad ∧ T.gal (T.sheet x) ∈ V.sub ∧ |log (T.prime x) + u - l| ≤ e ∧ probe.fn w x ≤ exp u
  same : ∀ w x, probe.fn w x ≠ 0 → reduced V n (T.sheet x) = reduced V n (T.sheet (place w)) ∧ T.prime x = T.prime (place w) ∧
    (V.adic (T.gal (T.sheet x))).trace * T.prime (place w) = (V.adic (T.gal (T.sheet (place w)))).trace * T.prime (place w)
  isSpanningTraceSystem₂ : ∀ σ j, IsSpanningTraceSystem ((F σ).twist j) bad n (fineGauge ((F σ).twist j) c h) u l e ((F σ).same.probe probe fun w => (F σ).frob (place w))

attribute [instance] Cells.fintype

theorem eventually_cells (twist : Poles.IsTwist V bad) (j : (F σ).Index) : ∃ N, ∀ᶠ c in atTop, ∃ a ≥ (0 : ℝ), ∀ (n h : ℕ) (u l : ℝ), n ≤ h → u ≤ l →
    Nonempty (Cells F N c n h u l (a * log (h + 2) + 1)) := by
  obtain ⟨N, factors⟩ := (eventually_all.2 fun σ => (F σ).eventually_factors twist).exists
  refine ⟨N, ?_⟩
  filter_upwards [((F σ).weightZero j).eventually_hasProbes_of_isWeightZero, eventually_gt_atTop 0] with c ⟨a, probes⟩ pos
  refine ⟨|a|, abs_nonneg a, fun n h u l nh ul => ?_⟩
  obtain ⟨W₀, _, C₀, base⟩ := probes n h u l nh ul
  replace base := base.mono (mul_le_mul_of_nonneg_right (le_abs_self a) (log_nonneg (by norm_cast; omega)))
  generalize |a| * log (h + 2) = e at base ⊢
  obtain ⟨W, _, C, f, v, refines, mem, each⟩ := exists_cells ((F σ).same.symm.probe C₀ 1)
    ((together_level (V.level n)).and <| ((finite_Iic ⌊exp (l - u + (e + 1))⌋₊).eventually_all.2 fun p _ => together_trace twist p).and <|
      eventually_all.2 fun σ => eventually_all.2 fun j => together_near (fineGauge ((F σ).twist j) c h) (f := (F σ).frob)
        (F σ).measurable_frob 0 (l - u + (e + 1))) (ae_all_iff.2 factors)
  have key w x (ne : C.fn w x ≠ 0) : (T.prime x).Prime ∧ T.prime x ∉ bad ∧ T.gal (T.sheet x) ∈ V.sub ∧ |log (T.prime x) + u - l| ≤ e + 1 ∧
      C.fn w x ≤ exp u ∧ reduced ((F σ).twist j) n ((F σ).frob x).sheet = reduced ((F σ).twist j) n (C₀.rep (f w)).sheet := by
    obtain ⟨hp, good, le, near⟩ := base.fits (f w) ((F σ).same.equiv x) (refines.ne_zero ne)
    rw [(F σ).same.prime_eq] at hp good
    rw [pow_one] at near
    obtain ⟨sub, red⟩ := reduced_of_level (n := n) (base.mem (f w)) (Rep.antitone _ (by nlinarith) (of_len_lt near).1)
    obtain ⟨_, k⟩ := (each w x ne).1 σ hp good (.inr ((F σ).sub_eq j ▸ sub))
    have : |-(C₀.rep (f w)).u + ((F σ).frob x).u| < 1 := (Gauge.abs_u_le ..).trans_lt near
    rw [Effective.frob_u] at this
    exact ⟨hp, good, k.mem, by have := base.near (f w); grind, (refines.fn_eq ne).trans_le le, red⟩
  choose hp good sub near le red using key
  choose factor hf using fun w σ => (each w _ (mem w)).1 σ (hp _ _ (mem w)) (good _ _ (mem w)) (.inl (sub _ _ (mem w)))
  have top w : log (T.prime (v w)) ≤ l - u + (e + 1) := by linarith [le_of_abs_le (near _ _ (mem w))]
  have total : totalSize C.depth = totalSize C₀.depth := by rw [refines.total, SamePlaces.depth_transport_samePlaces]
  refine ⟨W, C, v, factor, hf, mem, ?_, fun w x ne => ⟨hp w x ne, good w x ne, sub w x ne, near w x ne, le w x ne⟩, fun w x ne =>
    ⟨(reduced_of_level (sub _ _ (mem w)) (each w x ne).2.1).2,
      (each w x ne).2.2.1 _ (Nat.le_floor (le_exp_of_log_le (top w))) rfl (hp _ _ (mem w)) (good _ _ (mem w)) (sub _ _ (mem w))⟩, fun τ k => ?_⟩
  · rw [total, ← le_log_iff_exp_le base.pos]; linarith [neg_le_of_abs_le base.total]
  refine ⟨fun w => (F τ).sub_eq k ▸ (hf w τ).mem', fun w => log_natCast_nonneg _, fun w => ?_, fun w x ne => ?_, ?_, ?_, ?_⟩
  · rw [SamePlaces.probe_rep, Effective.frob_u]; exact near _ _ (mem w)
  · obtain ⟨x, rfl⟩ := (F τ).same.equiv.surjective x
    rw [SamePlaces.probe_fn, MeasurableEquiv.symm_apply_apply] at ne ⊢
    rw [(F τ).same.prime_eq, pow_one]
    exact ⟨hp w x ne, good w x ne, le w x ne, (each w x ne).2.2.2 τ k ⟨log_natCast_nonneg _, ((F τ).frob_u _).trans_le (top w)⟩⟩
  · rw [SamePlaces.depth_transport_samePlaces, total]; exact base.le_total
  · rw [SamePlaces.depth_transport_samePlaces, total]; linarith [base.total]
  rw [SamePlaces.upper_apart_transport_samePlaces, upper_congr _ (κ' := fun w => ⇑(traceForm ((F σ).twist j) n (C₀.rep (f w)).sheet)) fun w a b => by
    rw [SamePlaces.probe_rep, (hf w τ).form_eq_iff, ← (hf w σ).form_eq_iff j]; simp only [traceForm_apply, red _ _ (mem w)],
    upper_refines refines _ fun w => ⇑(traceForm ((F σ).twist j) n (C₀.rep w).sheet), SamePlaces.upper_apart_transport_samePlaces]
  linarith [base.spans]

end FontaineMazurTheory.Local.Infinity.NoPoles
