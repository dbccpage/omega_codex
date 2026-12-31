import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.CompactGroupLine

noncomputable section
namespace GaussianFoundations.Motives.Classic
open Filter Topology Set

def bohr : Filter ℝ := comap (fun t ω => Circle.exp (ω * t)) (𝓝 1) ⊓ atTop

theorem tendsto_bohr (ω : ℝ) : Tendsto (fun t => Circle.exp (ω * t)) bohr (𝓝 1) :=
  (tendsto_comap.apply_nhds ω).mono_left (inf_le_left : bohr ≤ _)

instance : bohr.NeBot := by
  have := neBot_inf_comap_iff_map'.2 (mapClusterPt_one_atTop_pow fun ω => Circle.exp ω)
  refine @Tendsto.neBot _ _ _ _ _ (.inf (tendsto_comap_iff.2 (tendsto_comap.congr fun n => ?_)) tendsto_natCast_atTop_atTop) this
  ext1 ω; simp [mul_comm ω, Circle.exp_natCast_mul]

def nearest (P t : ℝ) : ℕ := (round (P⁻¹ * t)).toNat

theorem tendsto_nearest {P : ℝ} (p : 0 < P) : Tendsto (fun t => t - nearest P t * P) bohr (𝓝 0) := by
  have : Tendsto (fun t : ℝ => (t : AddCircle P)) bohr (𝓝 0) := (AddCircle.homeomorphCircle p.ne').isInducing.tendsto_nhds_iff.2 <| by
    simpa [Function.comp_def, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk] using tendsto_bohr (2 * Real.pi / P)
  rw [tendsto_zero_iff_norm_tendsto_zero] at this ⊢
  refine this.congr' (((eventually_ge_atTop 0).filter_mono inf_le_right).mono fun t l => ?_)
  dsimp only
  rw [AddCircle.norm_eq, nearest, ← Int.cast_natCast, Int.toNat_of_nonneg (by rw [round_eq]; positivity), Real.norm_eq_abs]

theorem tendsto_pow_nearest {P : ℝ} (p : 0 < P) {z : ℂ} (h : ‖z‖ = 1) : Tendsto (z ^ nearest P ·) bohr (𝓝 1) := by
  obtain ⟨a, rfl⟩ := (Complex.norm_eq_one_iff z).1 h
  have := (tendsto_bohr (a / P)).div' ((Circle.exp.continuous.tendsto _).comp ((tendsto_nearest p).const_mul (a / P)))
  simp only [mul_zero, Circle.exp_zero, div_one, Function.comp, ← Circle.exp_sub] at this
  refine (tendsto_subtype_rng.1 this).congr fun t => ?_
  rw [show a / P * t - a / P * (t - nearest P t * P) = nearest P t * a by field_simp; ring, Circle.exp_natCast_mul]; rfl

theorem exists_seq {ι : Type} [Countable ι] {P : ι → ℝ} (p : ∀ i, 0 < P i) {s : ι → Multiset ℂ} (unit : ∀ i, ∀ z ∈ s i, ‖z‖ = 1) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ i, ∃ k : ℕ → ℕ,
      Tendsto (fun n => t n - k n * P i) atTop (𝓝 0) ∧ ∀ z ∈ s i, Tendsto (z ^ k ·) atTop (𝓝 1) := by
  let l := atTop ⊓ ⨅ i, comap (fun t => t - nearest (P i) t * P i) (𝓝 0) ⊓ ⨅ z : (s i).toFinset, comap (z.1 ^ nearest (P i) ·) (𝓝 1)
  have : l.NeBot := neBot_of_le (f := bohr) (le_inf inf_le_right (le_iInf fun i => le_inf (tendsto_nearest (p i)).le_comap
    (le_iInf fun z => (tendsto_pow_nearest (p i) (unit i z (Multiset.mem_toFinset.1 z.2))).le_comap)))
  obtain ⟨t, h⟩ := l.exists_seq_tendsto
  simp only [l, tendsto_inf, tendsto_iInf, tendsto_comap_iff, Subtype.forall, Multiset.mem_toFinset] at h
  exact ⟨t, h.1, fun i => ⟨_, h.2 i⟩⟩

variable {p : Fin 3 → ℕ} (inj : p.Injective) (prime : ∀ a, (p a).Prime) {s : Fin 3 → Multiset ℂ} (unit : ∀ a, ∀ z ∈ s a, ‖z‖ = 1)
  (alg : ∀ a, ∀ z ∈ s a, IsAlgebraic ℚ z) {ε : ℝ} (pos : 0 < ε)
include inj prime unit alg pos

theorem exists_triples {V : Set (ℝ → Circle)} (near : V ∈ 𝓝 1) : ∃ K : Fin 3 → ℕ, ∀ ξ : ℝ, ∃ k ≤ K,
    (fun ω => Circle.exp (ω * (ξ - ∑ a, k a * Real.log (p a)))) ∈ V ∧ ∀ a, ∀ z ∈ s a, dist (z ^ k a) 1 < ε := by
  simp only [← Multiset.mem_toFinset (α := ℂ)] at unit alg ⊢
  let H := (ℝ ⊕ Σ a, (s a).toFinset) → Circle
  let u : AddChar ℝ H := ⟨fun t => Sum.elim (fun ω => Circle.exp (ω * t)) 1, funext (by rintro (_ | _) <;> simp <;> rfl),
    fun _ _ => funext (by rintro (_ | _) <;> simp [H, mul_add])⟩
  let e (a) : H := Sum.elim 1 fun x => if x.1 = a then Circle.exp x.2.1.arg else 1
  have arg {a z} (m : z ∈ (s a).toFinset) : (Circle.exp z.arg : ℂ) = z := by simpa [unit a z m] using Complex.norm_mul_exp_arg_mul_I z
  let g (a) := u (Real.log (p a)) / e a
  let K := (Subgroup.closure (range g)).topologicalClosure
  have mem : ∀ t, u t ∈ K := mem_of_three_primes (A := ℂ) (fun i => ⟨Circle.coeHom.comp (Pi.evalMonoidHom _ i), (continuous_apply i).subtype_val⟩)
    (fun a b h => funext fun i => Circle.ext (h i)) (Y := ⊤) (Subgroup.isClosed_topologicalClosure _) (by simp) u
    (continuous_pi (by rintro (_ | _) <;> simp only [u, AddChar.coe_mk, Sum.elim_inl, Sum.elim_inr] <;> fun_prop)) (by simp) inj prime fun a =>
      ⟨e a, trivial, subset_closure (Subgroup.subset_closure ⟨a, rfl⟩), fun i => show IsIntegral ℚ (e a i : ℂ) by
        obtain _ | x := i
        · exact isIntegral_one
        simp only [e, Sum.elim_inr]; split
        exacts [(arg x.2.2).symm ▸ (alg _ _ x.2.2).isIntegral, isIntegral_one]⟩
  obtain ⟨O, hO, o, one⟩ := eventually_nhds_iff.1 <| show ∀ᶠ h : H in 𝓝 1, (h <| .inl ·) ∈ V ∧ ∀ x, dist (h (.inr x) : ℂ) 1 < ε from
    .and ((continuous_pi fun _ => continuous_apply _).tendsto 1 near)
      (eventually_all.2 fun x => (continuous_apply (Sum.inr x)).tendsto (1 : H) (Metric.ball_mem_nhds _ pos))
  obtain ⟨T, cover⟩ := (Subgroup.isClosed_topologicalClosure _ : IsClosed (K : Set H)).isCompact.elim_finite_subcover
    (fun k : Fin 3 → ℕ => (· / ∏ a, g a ^ k a) ⁻¹' O) (fun _ => o.preimage (by fun_prop)) fun h (m : h ∈ closure _) => by
      rw [← closure_submonoidClosure_eq_closure_subgroupClosure] at m
      obtain ⟨x, k, m⟩ := mem_closure_iff.1 m ((h / ·) ⁻¹' O) (o.preimage (by fun_prop)) (by simpa)
      obtain ⟨j, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 m
      exact mem_iUnion.2 ⟨j, k⟩
  refine T.exists_le.imp fun M le ξ => ?_
  obtain ⟨k, m, h⟩ := mem_iUnion₂.1 (cover (mem ξ))
  refine ⟨k, le k m, ?_, fun a z m => ?_⟩
  · simpa [H, u, g, e, Fin.sum_univ_three, Fin.prod_univ_three, mul_sub, mul_add, mul_left_comm _ (k _ : ℝ), Circle.exp_natCast_mul] using (hO _ h).1
  · have := (hO _ h).2 ⟨a, z, m⟩
    dsimp only at this
    rw [show (u ξ / ∏ a, g a ^ k a) (.inr ⟨a, z, m⟩) = Circle.exp z.arg ^ k a by simp [H, u, g, e]] at this
    rwa [Circle.coe_pow, arg m] at this

theorem three_primes : ∃ K : ℕ, ∀ᶠ ξ : ℝ in atTop, ∃ k : Fin 3 → ℕ, k 1 ≤ K ∧ k 2 ≤ K ∧ |∑ a, k a * Real.log (p a) - ξ| < ε ∧
    ∀ a, ∀ z ∈ s a, dist (z ^ k a) 1 < ε := by
  have P := (prime 0).log_pos
  obtain ⟨⟨V, R⟩, ⟨near, -⟩, h⟩ := (((𝓝 1).basis_sets.comap _).inf atTop_basis).eventually_iff.1 <| (Metric.tendsto_nhds.1 (tendsto_nearest P) ε pos).and
    ((s 0).finite_toSet.eventually_all.2 fun z m => Metric.tendsto_nhds.1 (tendsto_pow_nearest P (unit 0 z m)) _ (half_pos pos))
  obtain ⟨K, triple⟩ := exists_triples inj prime unit alg (half_pos pos) near
  refine ⟨K 1 + K 2, (eventually_ge_atTop (R + ∑ a, K a * Real.log (p a))).mono fun ξ big => ?_⟩
  obtain ⟨k, le, m, small⟩ := triple ξ
  obtain ⟨a, b⟩ := @h (ξ - ∑ a, k a * Real.log (p a)) ⟨m, le_sub_iff_add_le.2 (le_trans (by gcongr; apply le) big)⟩
  generalize nearest _ _ = j at a b
  refine ⟨k + Pi.single 0 j, by simpa using (le 1).trans le_self_add, by simpa using (le 2).trans le_add_self, ?_, fun i z m => ?_⟩
  · rw [dist_comm] at a
    exact lt_of_eq_of_lt (congrArg abs (by simp [Fin.sum_univ_three]; ring)) a
  obtain rfl | ne := eq_or_ne i 0
  · have : dist (z ^ (k 0 + j)) (z ^ k 0) = dist (z ^ j) 1 := by simp [dist_eq_norm, pow_add, ← mul_sub_one, unit 0 z m]
    rw [Pi.add_apply, Pi.single_eq_same]
    linarith [dist_triangle (z ^ (k 0 + j)) (z ^ k 0) 1, b z m, small 0 z m]
  · simpa [ne] using (small i z m).trans (half_lt_self pos)

end GaussianFoundations.Motives.Classic
