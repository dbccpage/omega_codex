import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Crossings

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Curves
open Filter Topology MeasureTheory Set Places Graphs Rules TopologicalSpace Motives Motives.GaloisCurveConstruction
open Integers (placesOver log_prime_pos)
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {D : PrimeDivisors L Nat.Primes}
  {D' : PrimeDivisors L' Nat.Primes} {Z : Flow} {p : Nat.Primes} {v : L.Place}

theorem ae_tendsto {Ω Ω' A : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [TopologicalSpace A] [SeparableSpace A] {𝒰 μ μ'} {J : Joint 𝒰 μ μ'}
    {f : Ω → A → ℝ × ℝ} {g : Ω' → A → ℝ × ℝ} (s : ∀ a, J.Same (f · a) (g · a)) (e : Equicontinuous f) (c : ∀ v, Continuous (g v))
    {G : Ω → Prop} (h : ∀ᵐ x ∂μ, G x) :
    ∀ᵐ v ∂μ', ∃ l : Ultrafilter Ω, (∀ᶠ x in l, G x) ∧ ∀ {a F}, Tendsto F l (𝓝 a) → Tendsto (fun x => f x (F x)) l (𝓝 (g v a)) := by
  obtain ⟨S, count, d⟩ := exists_countable_dense A
  have := count.to_subtype
  let τ x (a : S) := f x a
  filter_upwards [((Joint.Same.pi fun a : S => s a).ae_iff (P := (· ∈ closure (τ '' {x | G x}))) isClosed_closure.measurableSet).1
    (h.mono fun x h => subset_closure ⟨x, h, rfl⟩)] with v m
  have : (comap τ (𝓝 fun a => g v a) ⊓ 𝓟 {x | G x}).NeBot := by
    rw [← map_neBot_iff τ, Filter.push_pull', map_principal]; exact mem_closure_iff_clusterPt.1 m
  obtain ⟨l, k⟩ := Ultrafilter.exists_le (comap τ (𝓝 fun a => g v a) ⊓ 𝓟 {x | G x})
  rw [le_inf_iff, ← tendsto_iff_comap, le_principal_iff] at k
  refine ⟨l, k.2, fun {a F} t => Tendsto.congr_uniformity (closure_minimal (fun a i => tendsto_pi_nhds.1 k.1 ⟨a, i⟩) (e.isClosed_setOfPred_tendsto (c v)) (d a))
    fun U u => (t.eventually (e a U u)).mono fun x h => h x⟩

def sees (v : L.Place) (o Δ : ℝ) (X Y : L.Sub Unit) : ℝ × ℝ := (excessUpToDepth X Y v (Δ * o) / o, dist (val v X) (val v Y))

theorem excTo_le_add (X Y X' Y' : L.Sub Unit) (v a b) : excessUpToDepth X Y v a ≤ excessUpToDepth X' Y' v b + |a - b| + (dist X X' + dist Y Y') * |a| := by
  obtain n | n := le_total a 0
  · rw [excessUpToDepth_of_nonpos _ _ _ n]; have := excessUpToDepth_nonneg X' Y' v b; positivity
  grw [excessUpToDepth_le X Y X' Y' v n, excess_le_dist₂, excess_le_dist₂, dist_comm Y', abs_of_nonneg n, add_le_add_iff_right]
  obtain l | l := le_total a b
  · exact le_add_of_le_of_nonneg (monotone_excessUpToDepth _ _ _ l) (abs_nonneg _)
  have := (Crossings.excTo_sub X' Y' v (le_max_right b 0) (max_le l n)).trans_le (intervalIntegral.integral_mono (max_le l n) (monotone_excAt ..).intervalIntegrable
    (intervalIntegrable_const (c := 1)) fun x => (excessAt_le_excess ..).trans (by rw [exc]; linarith [rk_le_one (X' ⊔ Y'), rk_nonneg Y']))
  have z := excessUpToDepth_nonneg X' Y' v b
  obtain k | k := le_total b 0 <;> simp [k] at this <;> linarith [le_abs_self (a - b)]

theorem equicontinuous_sees {P : Lin} [World P] (i : Ext P L) (V : L.Div) (S : Set (P.Sub Unit)) :
    Equicontinuous fun v (a : ℝ × S × S) => sees v (order V v) a.1 (i a.2.1.1) (i a.2.2.1) := fun a => by
  refine Metric.equicontinuousAt_of_continuity_modulus (fun b : ℝ × S × S => |a.1 - b.1| + (dist a.2.1.1 b.2.1.1 + dist a.2.2.1 b.2.2.1) * (1 + |a.1| + |b.1|))
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)) _ <| .of_forall fun b v => max_le ?_ ((dist_dist_dist_le ..).trans ?_)
  · obtain z | z := (order_nonneg V v).eq_or_lt
    · simp only [sees, ← z, div_zero, dist_self]; positivity
    have h := excTo_le_add (i a.2.1.1) (i a.2.2.1) (i b.2.1.1) (i b.2.2.1) v (a.1 * order V v) (b.1 * order V v)
    have k := excTo_le_add (i b.2.1.1) (i b.2.2.1) (i a.2.1.1) (i a.2.2.1) v (b.1 * order V v) (a.1 * order V v)
    simp only [← sub_mul, abs_mul, abs_of_pos z, i.dist_eq, abs_sub_comm b.1, dist_comm b.2.1.1, dist_comm b.2.2.1] at h k
    have n : 0 ≤ (dist a.2.1.1 b.2.1.1 + dist a.2.2.1 b.2.2.1) * order V v := by positivity
    simp only [sees, Real.dist_eq, ← sub_div, abs_div, abs_of_pos z, div_le_iff₀ z, abs_sub_le_iff]
    constructor <;> nlinarith [abs_nonneg a.1, abs_nonneg b.1]
  grw [(val v).dist_le, (val v).dist_le, i.dist_eq, i.dist_eq]
  exact le_add_of_nonneg_of_le (abs_nonneg _) (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg a.1, abs_nonneg b.1]))

theorem same_sees (s : Span L' L) {U} (e : s.i.div U = D'.div p) (e' : s.j.div U = D.div p) (Δ : ℝ) (X Y : s.P.Sub Unit) :
    (SubspaceLimitRule.overSpan s.i s.j e e').joint.Same (fun x => sees x (D'.ord p x) Δ (s.i X) (s.i Y)) fun v => sees v (D.ord p v) Δ (s.j X) (s.j Y) := by
  refine .prod ?_ ((SubspaceLimitRule.overSpan s.i s.j e e').same_dist_val (SubspaceLimitRule.to_ofSpan ..) (SubspaceLimitRule.to_ofSpan ..))
  obtain n | n := le_or_gt Δ 0
  · simpa only [excessUpToDepth_of_nonpos _ _ _ (mul_nonpos_of_nonpos_of_nonneg n (order_nonneg ..)), zero_div] using Joint.Same.const (0 : ℝ)
  refine (((SubspaceLimitRule.overSpan s.i s.j e e').same_locDist (SubspaceLimitRule.to_ofSpan _ _ X) (SubspaceLimitRule.to_ofSpan _ _ Y) n).comp
    (Φ := fun d => Δ * (d + rk X - rk Y) / 2) (by fun_prop)).congr ?_ ?_
  all_goals
    filter_upwards [Integers.ae_order_pos _ p] with v h
    simp only [excTo_eq_locDist _ _ _ (mul_pos n h).le, Emb.rk_eq, PrimeDivisors.ord]; field_simp

theorem eventually_zpow {S : Set Z} (s : IsCompact S) {θ : Z} (n : 0 < Z.pos θ) : ∀ᶠ u in 𝓝 θ, Z.pos u = Z.pos θ → ∀ k : ℤ, u ^ k ∈ S → θ ^ k ∈ S := by
  have fin := tendsto_cofinite_cocompact_iff.1 Int.tendsto_coe_cofinite _ (s.image (Z.continuous_pos.div_const (Z.pos θ)))
  filter_upwards [fin.eventually_all.2 fun k _ => eventually_imp_distrib_left.2 fun h : θ ^ k ∉ S =>
    (continuous_zpow k).continuousAt.eventually (s.isClosed.isOpen_compl.eventually_mem h)] with u h e k m
  exact not_imp_not.1 (h k ⟨_, m, by simp [e, n.ne']⟩) m

theorem sharp_copy (s : Span L' L) (div : ∀ p, ∃ U, s.i.div U = D'.div p ∧ s.j.div U = D.div p) (M : FullCurve D' Z) [M.Sharp] (C : FullCurve D Z)
    (good : C.good ⊆ M.good) (rel : ∀ {w : ℕ} {ψ}, IsOpenProfile ψ → mass ψ < w → s.Rel (M.K w ψ) (C.K w ψ)) : C.Sharp ∧
      ∀ p ∈ C.good, ∀ G : Set Z, (∀ᵐ x ∂placesOver D' p, M.frob (p, x) ∈ G) → ∀ᵐ v ∂placesOver D p, C.frob (p, v) ∈ closure G := by
  have key {p} (g : p ∈ C.good) {G : L'.Place → Prop} (h : ∀ᵐ x ∂placesOver D' p, G x) : ∀ᵐ v ∂placesOver D p, ∃ l : Ultrafilter L'.Place, (∀ᶠ x in l, G x) ∧
      Tendsto (fun x => M.frob (p, x)) l (𝓝 (C.frob (p, v))) ∧ (∀ k : ℤ, IsPeriod C.K v (C.frob (p, v) ^ k)) ∧
      ∀ {w : ℕ} {φ α u z} (Δ), IsOpenProfile φ → IsOpenProfile α → mass φ < w → mass α < w → Tendsto u l (𝓝 z) →
        Tendsto (fun x => sees x (D'.ord p x) Δ (M.K w (Z.shift (u x) φ)) (M.K w α)) l (𝓝 (sees v (D.ord p v) Δ (C.K w (Z.shift z φ)) (C.K w α))) := by
    let S : Set (s.P.Sub Unit) := (s.i ·) ⁻¹' ⋃ w : ℕ, range fun ψ : {ψ : Z → ℝ // IsOpenProfile ψ ∧ mass ψ < w} => M.K w ψ
    have : SeparableSpace S := (s.i.isometry.isEmbedding.isSeparable_preimage (.iUnion (isSeparable_K M))).separableSpace
    replace rel {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) : ∃ X : S, s.i X.1 = M.K w ψ ∧ s.j X.1 = C.K w ψ :=
      let ⟨X, h⟩ := rel o m; ⟨⟨X, mem_iUnion.2 ⟨w, ⟨ψ, o, m⟩, h.1.symm⟩⟩, h⟩
    choose K up down using @rel
    obtain ⟨U, e, e'⟩ := div p
    filter_upwards [ae_tendsto (fun a : ℝ × S × S => same_sees s e e' a.1 a.2.1 a.2.2) (equicontinuous_sees s.i _ S)
      (equicontinuous_sees s.j _ S).continuous (h.and (M.sharp (good g))), C.crossing_all p g, C.apart_all p g] with v ⟨l, h, t⟩ cr (sep : Separates C.K p v)
    replace t {w : ℕ} {φ α u z} (Δ) (o : IsOpenProfile φ) (o' : IsOpenProfile α) (m : mass φ < w) (m' : mass α < w) (k : Tendsto u l (𝓝 z)) :
        Tendsto (fun x => sees x (D'.ord p x) Δ (M.K w (Z.shift (u x) φ)) (M.K w α)) l (𝓝 (sees v (D.ord p v) Δ (C.K w (Z.shift z φ)) (C.K w α))) := by
      have c : Continuous fun z => K (w := w) (o.shift z) (by simpa) := continuous_induced_rng.2
        (s.i.isometry.isEmbedding.continuous_iff.2 ((M.uniformContinuous_K o m).continuous.congr fun _ => (up ..).symm))
      simpa only [Function.comp, up, down] using t ((tendsto_const_nhds (x := Δ)).prodMk_nhds (((c.tendsto z).comp k).prodMk_nhds (tendsto_const_nhds (x := K o' m'))))
    obtain ⟨θ, pos, (lim : Tendsto (fun x => M.frob (p, x)) l _)⟩ := (Z.isCompact_preimage_pos (isCompact_singleton (x := Real.log p))).ultrafilter_le_nhds'
      (l.map fun x => M.frob (p, x)) (Ultrafilter.mem_map.2 (univ_mem' fun x => M.pos_frob (p, x)))
    have per (k : ℤ) : IsPeriod C.K v (θ ^ k) := fun w ψ o m => dist_eq_zero.1 (tendsto_nhds_unique (t 0 o o m m (lim.zpow k)).snd_nhds
      (tendsto_nhds_of_eventually_eq (h.mono fun x h => dist_eq_zero.2 (h.2.period k o m))))
    obtain rfl := sep.eq_frob C.rk_K cr (pos.trans (C.pos_frob (p, v)).symm) (zpow_one θ ▸ per 1)
    exact ⟨l, h.mono fun _ => And.left, lim, per, t⟩
  refine ⟨⟨fun p g => ?_⟩, fun p g G h => (key g h).mono fun v ⟨l, h, t, _⟩ => mem_closure_of_tendsto t h⟩
  filter_upwards [key g (M.sharp (good g)), Integers.ae_order_pos D p, ae_excAt_K C p] with v ⟨l, H, lim, per, t⟩ (pos : 0 < D.ord p v) zero
  have t₁ {w : ℕ} {φ α} (Δ) (o : IsOpenProfile φ) (o' : IsOpenProfile α) (m : mass (φ ⊔ α) < w) :
      Tendsto (fun x => w * (excessUpToDepth (M.K w φ) (M.K w α) x (Δ * D'.ord p x) / D'.ord p x)) l (𝓝 (w * (excessUpToDepth (C.K w φ) (C.K w α) v (Δ * D.ord p v) / D.ord p v))) := by
    simpa [sees] using (t Δ o o' (masses o o' m).1 (masses o o' m).2 (tendsto_const_nhds (x := 1))).fst_nhds.const_mul (w : ℝ)
  have P := log_prime_pos p
  refine ⟨pos, fun k => per k _ _, fun {w ψ α h} k o o' m n le => ?_, zero, fun {w w' χ φ α} x o o' m m' => ?_, fun {w φ α d} o o' c c' m far n le => ?_⟩
  · have m' : mass α < w := (mass_mono o'.profile (o.shift (C.frob (p, v) ^ k)).profile fun z => (le_or_gt (α z) 0).elim (·.trans (o.1 _)) fun q => by
      simpa [Flow.shift] using le_of_add_le_of_nonneg_left (le (z * (C.frob (p, v) ^ k)⁻¹) (by simpa using q)) (div_pos n (Z.exp_pos _)).le).trans_lt (by simpa)
    have := tendsto_nhds_unique (t (h * Real.log p) o o' m m' ((lim.pow k).inv.const_mul (C.frob (p, v) ^ k))).fst_nhds <|
      tendsto_nhds_of_eventually_eq (H.mono fun x H => div_eq_zero_iff.2 (.inl ((reductionLE_iff_excTo (mul_pos (mul_pos n P) H.ord_pos)).1
        (H.crossing k (o.shift _) o' (by simpa) n fun z q => by
          simpa [Flow.shift, mul_assoc, Flow.exp, C.pos_frob, M.pos_frob] using le (z * M.frob (p, x) ^ k * (C.frob (p, v) ^ k)⁻¹) (by simpa using q)))))
    exact (reductionLE_iff_excTo (by positivity)).2 (by simpa [sees, pos.ne'] using this)
  · refine Crossings.excAt_of_excTo fun a => ?_
    have := tendsto_nhds_unique_of_eventuallyEq (t₁ (w := w) (a / D.ord p v) (x.add o) (x.add o') (by rwa [← add_sup, mass_add x.profile (o.sup o').profile]))
      (t₁ (a / D.ord p v) o o' m') (H.mono fun y H => by simp only [← mul_div_assoc, excessUpToDepth, ← integral_const_mul, H.twist x o o' m m'])
    simpa [← mul_div_assoc, pos.ne'] using this
  have co : Continuous fun u => ∫ z, Z.exp z * φ z * α (z * u) := continuousOn_univ.1 (continuousOn_integral_of_compact_support o.compact
    (Continuous.continuousOn (by have := Z.continuous_exp; fun_prop)) fun _ z _ h => by simp [image_eq_zero_of_notMem_tsupport h])
  have := tendsto_nhds_unique_of_eventuallyEq ((t₁ (d * Real.log p) o o' m).const_sub (d * Real.log p * mass α))
      (((co.tendsto _).comp lim).const_mul (Real.log p)) <| by
    filter_upwards [H, lim.eventually (eventually_zpow (IsCompact.mul (IsCompact.inv o.compact) o'.compact) ((C.pos_frob (p, v)).symm ▸ P))] with x H near
    have := H.length o o' c c' m (fun k ne z i j => by
      obtain ⟨a, i, b, j, e⟩ := near (by rw [M.pos_frob, C.pos_frob]) k ⟨z⁻¹, inv_mem_inv.2 i, _, j, by simp⟩
      exact far k ne _ i (by simpa [← e] using j)) n le
    have _ := H.ord_pos
    simp only [Function.comp]; generalize ∫ z, Z.exp z * φ z * α (z * M.frob (p, x)) = I at *
    generalize excessUpToDepth (M.K w φ) _ _ _ = X at *; field_simp; linarith
  generalize ∫ z, Z.exp z * φ z * α (z * C.frob (p, v)) = I at *
  generalize excessUpToDepth (C.K w φ) _ _ _ = X at *; field_simp at this; linarith

end GaussianFoundations.SlidingFunctions.Curves
