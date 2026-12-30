import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Covers
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Frobenius
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Main
import Gln.GaussianModel.FiniteCovers.Square.Construction.PrimeParts

noncomputable section
namespace AbelianMotives.Periods
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.GaloisCurveConstruction GaussianFoundations.Integers GaussianFoundations.Places Filter MeasureTheory Set Topology
open FiniteCoverTheory.Square.Build (ae_over order_split ae_part ae_over_smul exists_primes div_mono div_nonneg)
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Z Z' : Flow} {D : PrimeDivisors L Nat.Primes}
  {p : Nat.Primes} {V : L.Div} {Θ : Integers.Theta L} {N : Cover Θ Z}

theorem ae_period {q : Onto Z Z'} {C : FullCurve D Z'} (i : Inside N.act q C) (g : p ∈ C.good) :
    ∀ᵐ v ∂placesOver D p, ∀ u ∈ N.act.periods v, Z.pos u = Real.log p → q u = C.frob (p, v) := by
  filter_upwards [C.crossing_all p g, C.apart_all p g] with v c s u m e
  exact (Separates.eq_frob (D := D) (K := C.K) s C.rk_K c (by rw [q.pos_hom, e, C.pos_frob])
    fun w ψ o l => (congrArg (val v ·) (i.act u o l).symm).trans (m _ _ (i.mem ..))).symm

theorem ae_inClass {F : Frobenii Θ.primes} (G : SlidingFunctions.Ground Θ F) (E : SlidingFunctions.Extension Θ F Z) (p : Nat.Primes) :
    ∀ᵐ v ∂placesOver Θ.primes p, ∀ u ∈ E.act.periods v, Z.pos u = Real.log p → (G.tower E).InClass p u := by
  have := (G.tower E).normal p
  let f := Z.toQuotient ((G.tower E).inertia p) ((G.tower E).isClosed_inertia p) ((G.tower E).pos_inertia p)
  have kf u : f u = 1 ↔ u ∈ (G.tower E).inertia p := Flow.toQuotient_eq_one
  choose Y g lie ker using fun n : ℕ => exists_lie_hom (Metric.ball_mem_nhds (1 : Z.quotient ((G.tower E).inertia p)
    ((G.tower E).isClosed_inertia p) ((G.tower E).pos_inertia p)) (Nat.one_div_pos_of_nat (n := n)))
  let q n : Onto Z (Y n) := (Onto.ofHom (g n)).comp (.ofHom f)
  have qe n u : q n u = g n (f u) := rfl
  have good n : p ∈ ((G.old E).curve (q n) (lie n)).good := ((G.old E).good_iff ..).2 fun u m => by
    rw [qe, (kf u).2 m, map_one]
  filter_upwards [ae_all_iff.2 fun n => ae_period (N := E.toCover) ⟨(G.old E).mem_K (q n) (lie n), (G.old E).act_K (q n) (lie n)⟩ (good n),
    SlidingFunctions.Packets.ae_inClass (G.tower E) p] with v h ⟨a, k⟩ u m e
  have i : ((G.tower E).θ (p, v))⁻¹ * u ∈ (G.tower E).inertia p := by
    refine (kf _).1 (eq_of_forall_dist_le fun ε pos => ?_)
    obtain ⟨n, l⟩ := exists_nat_one_div_lt pos
    refine (lt_trans (ker n _ ?_) l).le
    have := (h n u m e).trans ((G.old E).frob_curve ..)
    rw [← qe, map_mul, map_inv, this]
    exact inv_mul_cancel _
  exact ⟨a, by simpa [mul_assoc] using mul_mem k i⟩

theorem charpoly_conj {G : Type*} [Group G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (a x : G) {i : G} (h : ρ i = 1) :
    (ρ (a * x * a⁻¹ * i)).charpoly = (ρ x).charpoly := by
  rw [map_mul, h, mul_one, map_mul, Matrix.charpoly_mul_comm, ← map_mul, inv_mul_cancel_left]

open SlidingFunctions SlidingFunctions.Packets in
theorem roots_of_inClass {T : SlidingFunctions.Tower D Z} {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : SlidingFunctions.System k ℓ} {ι}
    {U : Motive S ι} {w π} (h : T.Realises U w π) : ∀ᶠ p : Nat.Primes in cofinite, ∀ z, T.InClass p z →
      ∀ (n : ℕ) (g : T.above k) (σ : k.fixingSubgroup), g = Z.phase (z ^ n) → σ = T.galois (z ^ n) →
        (π g).1.charpoly.roots = (U.ρ σ).charpoly.roots.map (· / ((((p : ℝ) ^ n) ^ ((w : ℝ) / 2) : ℝ) : ℂ)) := by
  have := Systems.calculus T
  obtain ⟨W, nW, small⟩ := Local.noSmall_unitary (ι := Fin U.d)
  obtain ⟨W', nW', sub⟩ := (mem_nhds_subtype _ _ _).1 (π.continuous.tendsto' 1 1 (map_one π) nW)
  have a := U.isMotive.eventually_good
  have b := Systems.inertia_le_of_isOpen k.fixingSubgroup_isOpen
  rw [← eventually_primes_iff] at a b
  filter_upwards [h.roots, inertia_small T nW', a, b] with p roots un good le z cls n g σ eg eσ
  obtain ⟨v, ⟨a, m, e⟩, roots⟩ := ((frequently_orbit cls k.fixingSubgroup_isOpen).and_eventually roots).exists
  obtain ⟨i, mi, e⟩ : ∃ i ∈ T.inertia p, T.θ (p, v) ^ n = a * z ^ n * a⁻¹ * i := by
    refine ⟨_, ?_, (mul_inv_cancel_left ..).symm⟩
    rw [← QuotientGroup.eq] at e ⊢
    rw [← conj_pow, QuotientGroup.mk_pow, QuotientGroup.mk_pow, e]
  have gi := T.galois_inertia p i mi
  let a' : T.above k := ⟨Z.phase a, Z.pos_phase _, show T.galois (Z.phase a) ∈ k.fixingSubgroup from (galois_phase T a).symm ▸ m⟩
  let i' : T.above k := ⟨i, T.pos_inertia p i mi, le gi⟩
  have one : π i' = 1 := (small (((T.inertia p).subgroupOf (T.above k)).map π.toMonoidHom)
    (image_subset_iff.2 fun u m => sub (un m))).le ⟨i', mi, rfl⟩
  have one' : U.ρ ⟨_, le gi⟩ = 1 := (Systems.mem_kernel_char U.irreducible.semisimple).1 (good.le gi)
  have pi : Z.phase i = i := by simp [Z.phase_apply, T.pos_inertia p i mi]
  have := roots n (a' * g * a'⁻¹ * i') (⟨_, m⟩ * σ * (⟨_, m⟩ : k.fixingSubgroup)⁻¹ * ⟨_, le gi⟩)
    (by rw [e, map_mul, map_mul, map_mul, map_inv, pi, ← eg]; rfl) (by rw [e, map_mul, map_mul, map_mul, map_inv, ← eσ]; rfl)
  rw [charpoly_conj U.ρ _ _ one'] at this
  exact (congrArg Polynomial.roots (charpoly_conj ((Matrix.unitaryGroup (Fin U.d) ℂ).subtype.comp π.toMonoidHom) a' g
    (congrArg Subtype.val one))).symm.trans this

variable [HasCopies L] (R : Realisation N L')

variable (D p) in
theorem measure_stab_le {S : Set Z} (s : IsCompact S) :
    placesOver (R.ext.weak.primes D) p {v | ∃ u ∈ S, u ∈ R.curve.stab v} ≤ placesOver D p {v | ∃ u ∈ S, u ∈ N.act.periods v} := by
  have c : IsClosed {x : L'.Place × Z | x.2 ∈ R.curve.stab x.1} := by
    simp only [GaussianFoundations.Curve.mem_stab, ← dist_eq_zero (x := val _ _), ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_dist_val₂ continuous_fst (R.curve.continuous_tr _).snd' continuous_const) continuous_const
  have := tsub_le_tsub_left (measure_periods_le R D p s) 1
  rw [← prob_compl_eq_one_sub (by exact (isClosed_exists_mem (Γ := (R.curve.stab ·)) s c).measurableSet.compl),
    ← prob_compl_eq_one_sub (by exact (isClosed_exists_mem s (isClosed_periods N.act)).measurableSet.compl)] at this
  simpa [compl_ofPred] using this

theorem ae_stab {t : ℝ} {A : Set Z} (c : IsClosed A) (h : ∀ᵐ v ∂placesOver D p, ∀ u ∈ N.act.periods v, Z.pos u = t → u ∈ A) :
    ∀ᵐ v ∂placesOver (R.ext.weak.primes D) p, ∀ u ∈ R.curve.stab v, Z.pos u = t → u ∈ A := by
  obtain ⟨F, cl, sub, all, -⟩ := c.isOpen_compl.exists_iUnion_isClosed
  have k n : ∀ᵐ v ∂placesOver (R.ext.weak.primes D) p, ¬∃ u ∈ Z.pos ⁻¹' {t} ∩ F n, u ∈ R.curve.stab v := by
    refine compl_mem_ae_iff.2 (nonpos_iff_eq_zero.1 ((measure_stab_le D p R ((Z.isCompact_preimage_pos isCompact_singleton).inter_right (cl n))).trans_eq ?_))
    exact compl_mem_ae_iff.1 (h.mono fun v h ⟨u, m, e⟩ => sub n m.2 (h u e m.1))
  filter_upwards [ae_all_iff.2 k] with v k u m e
  by_contra no
  obtain ⟨n, f⟩ := mem_iUnion.1 (all.superset no)
  exact k n ⟨u, ⟨e, f⟩, m⟩

variable {q : Onto Z Z'} {θ : L.Place → Z'} {θ' : L'.Place → Z'} {t : ℝ} (m : Measurable θ) (m' : Measurable θ')
  (h : ∀ᵐ v ∂placesOver D p, ∀ u ∈ N.act.periods v, Z.pos u = t → q u = θ v)
  (h' : ∀ᵐ v ∂placesOver (R.ext.weak.primes D) p, ∃ u ∈ R.curve.stab v, Z.pos u = t ∧ q u = θ' v) {U : Set Z'}
include m m' h h'

theorem map_eq : (placesOver (R.ext.weak.primes D) p).map θ' = (placesOver D p).map θ := by
  refine measure_eq_of_le fun B c => ?_
  rw [Measure.map_apply m c.measurableSet, Measure.map_apply m' c.measurableSet]
  refine (measure_mono_ae (h'.mono fun v ⟨u, s, e, f⟩ b => ?_)).trans ((measure_stab_le D p R
    ((Z.isCompact_preimage_pos (isCompact_singleton (x := t))).inter_right (c.preimage q.hom.continuous))).trans
      (measure_mono_ae (h.mono fun v h ⟨u, s, e⟩ => ?_)))
  · exact ⟨u, ⟨e, show q u ∈ B from f ▸ b⟩, s⟩
  · exact show θ v ∈ B from h u e s.1 ▸ s.2

theorem ae_mem (u : MeasurableSet U) (a : ∀ᵐ v ∂placesOver D p, θ v ∈ U) : ∀ᵐ v ∂placesOver (R.ext.weak.primes D) p, θ' v ∈ U := by
  refine ae_of_ae_map (p := (· ∈ U)) m'.aemeasurable ?_
  rw [map_eq R m m' h h']
  exact (ae_map_iff m.aemeasurable u).2 a

theorem ae_mem_part (u : MeasurableSet U) (n : 0 ≤ V) (l : V ≤ D.div p) (a : ∀ᵐ v, 0 < order V v → θ v ∈ U) :
    ∀ᵐ v, 0 < order (R.ext.div V) v → θ' v ∈ U := by
  have n' := div_nonneg R.ext n
  obtain z | z := (divisor_degree_nonneg n).eq_or_lt
  · filter_upwards [(integral_eq_zero_iff_of_nonneg (order_nonneg _) (integrable_order _)).1
      ((integral_order n').trans ((R.ext.divisorDegree_div V).trans z.symm))] with v e k using absurd e k.ne'
  obtain ⟨E, e⟩ := exists_primes n l z
  have e' : (R.ext.weak.primes E).div p = (ddeg V)⁻¹ • R.ext.div V := by rw [WeakExt.primes_div, Ext.weak_div, e, map_smul]
  have z := inv_pos.2 z
  exact (ae_over_smul n' z e').1 (ae_mem R m m' ((ae_over_smul n z e).2 (ae_part n l h))
    ((ae_over_smul n' z e').2 (ae_part (D := R.ext.weak.primes D) n' (div_mono R.ext l) h')) u ((ae_over_smul n z e).2 a))

theorem isPart (u : MeasurableSet U) (part : IsPart D p (θ ⁻¹' U)) : IsPart (R.ext.weak.primes D) p (θ' ⁻¹' U) := by
  obtain ⟨V₀, n₀, e₀⟩ := part.exists_div
  obtain ⟨V, n, l, e⟩ : ∃ V : L.Div, 0 ≤ V ∧ V ≤ D.div p ∧ ∀ᵐ v, order V v = (θ ⁻¹' U).indicator (D.ord p) v := by
    refine ⟨V₀ ⊓ D.div p, le_inf n₀ (D.div_nonneg p), inf_le_right, ?_⟩
    filter_upwards [e₀, order_inf n₀ (D.div_nonneg p)] with v a b
    rw [b, a, min_eq_left (indicator_le_self' (fun v _ => order_nonneg (D.div p) v) v)]
  have a := ae_mem_part R m m' h h' u n l (e.mono fun v e k => mem_of_indicator_ne_zero (s := θ ⁻¹' U) (e.symm.trans_ne k.ne'))
  have b := ae_mem_part R m m' h h' u.compl (sub_nonneg.2 l) (sub_le_self _ n) <| by
    filter_upwards [e, order_split n l] with v e s k (i : v ∈ θ ⁻¹' U)
    rw [indicator_of_mem i] at e
    have : order V v = order (D.div p) v := e
    linarith
  refine ⟨m' u, R.ext.div V, div_nonneg R.ext n, ?_⟩
  filter_upwards [a, b, order_split (div_nonneg R.ext n) (div_mono R.ext l)] with v a b s
  rw [← map_sub] at s
  by_cases i : v ∈ θ' ⁻¹' U
  · rw [indicator_of_mem i]
    have := (order_nonneg _ v).antisymm (not_lt.1 fun k => b k i)
    rw [← this, add_zero] at s
    exact s.symm
  · rw [indicator_of_notMem i]
    exact (not_lt.1 fun k => i (a k)).antisymm (order_nonneg _ v)

end AbelianMotives.Periods
