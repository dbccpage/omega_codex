import Gln.GaussianModel.MaassForms.Descent.RationalFrames
import Gln.GaussianModel.MaassForms.Descent.Limit.Rigidity
import Gln.GaussianModel.MaassForms.RichFields.CauchyCriterion
import Mathlib.MeasureTheory.Measure.SeparableMeasure

namespace Maass.Descent.Limit
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {k Ω : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor Ω] [Complete Ω] [IsRich Ω] {I : Type} {N : Ω.Sub Unit} {S : Set Site}
  {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {T : Frame Ω G P} {π : I → Divisor G P}

theorem exists_frame {X : I → Ω.Sub Unit} (f : Surjective π) (w : 0 < T.width) (l : ∀ i, X i ≤ N) (c : S.Countable) (o : ∀ i, On S (X i))
    (h : ∀ s, ∀ δ > 0, Near s δ N X (T.K 0) fun i => T.K (π i)) : ∃ U, T.IsCopy U ∧ U.sites = S ∧ ∀ i, U.K (π i) = X i := by
  classical
  have z : T.K 0 ≠ ⊥ := by simpa [T.K_eq_bot]
  have pT := rk_pos z; have pN := rk_pos (near_rk (h ∅ 1 one_pos) z fun _ => l _).1; have pu := T.unit_pos
  have r (a b) : rk (X a ⊓ X b) = rk N / rk (T.K 0) * rk (T.K (π a ⊔ π b)) := by
    have : rk (X a ⊓ X b) / rk N = rk (T.K (π a) ⊓ T.K (π b)) / rk (T.K 0) := eq_of_forall_dist_le fun δ p =>
      ((near_rk (h {a, b} _ (half_pos p)) z fun _ => l _).2 ⟨a, by simp⟩ ⟨b, by simp⟩).trans (by linarith)
    rw [T.K_sup, (div_eq_iff pN.ne').1 this]; ring
  have r₁ (a) : rk (X a) = rk N / rk (T.K 0) * rk (T.K (π a)) := by simpa using r a a
  have anti {a b} (h : π b ≤ π a) : X a ≤ X b := inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (by rw [r, r₁, sup_eq_left.2 h]))
  choose σ e using f
  have top : X (σ 0) = N := eq_of_le_of_rk_le (l _) (by rw [r₁, e, div_mul_cancel₀ _ pT.ne'])
  refine ⟨⟨fun E => X (σ E), T.width, rk N / rk (T.K 0) * T.unit, S, by positivity, c, fun _ => o _, fun E => by rw [r₁, e, T.rk_K E, mul_assoc],
    fun E E' => eq_of_le_of_rk_le (le_inf (anti (by simp [e])) (anti (by simp [e]))) (by simp [r, r₁, e])⟩, .symm ⟨rfl, fun n E δ p => ?_⟩, rfl,
    fun i => (anti (e _).ge).antisymm (anti (e _).le)⟩
  simpa only [top, e] using near_comp (h (.image (fun i => σ (E i)) .univ) δ p) (fun i => ⟨σ (E i), by simp⟩) le_rfl

theorem exists_sequence (f : Surjective π) (m : T ∈ C.frames) (t : T.K 0 = ⊤) (j : SitedFieldEmbedding k Ω) (a : ℕ → I)
    (h : ∀ s, ∀ δ > 0, ∃ X : I → k.Sub Unit, Near s δ ⊤ (fun i => j (X i)) ⊤ fun i => T.K (π i)) :
    ∃ Θ : ℕ → Ω.Sub (Unit ⊕ Unit), (∀ n, IsPacking (Θ n)) ∧ ∀ i, ∃ Z, Tendsto (fun n => turn (Θ n) (T.K (π (a i)))) atTop (𝓝 (j Z)) := by
  classical
  let A (n) := (Finset.range n).image a
  choose s δ p r using fun n => rigid_top f m t j (A n) (δ := 2⁻¹ ^ n) (by positivity)
  let ε (n) := min (δ n) (2⁻¹ ^ n)
  have pε (n) : 0 < ε n := lt_min (p n) (by positivity)
  let Good (n) (X : I → k.Sub Unit) := Near (s n ∪ A n) (ε n) ⊤ (fun i => j (X i)) ⊤ fun i => T.K (π i)
  have step (n X) (x : Good n X) : ∃ Y, Good (n + 1) Y ∧ ∀ i : A n, dist (Y i) (X i) ≤ 2⁻¹ ^ n := by
    obtain ⟨Y, y⟩ := h (s n ∪ (s (n + 1) ∪ A (n + 1))) _ (lt_min (p n) (pε (n + 1)))
    obtain ⟨Θ, θ, d⟩ := exists_turn (r n Y X (y.mono (by simp) (min_le_left ..)) (x.mono (by simp) (min_le_left ..)))
    have e := Near.of_exact (near_of_turn (X := Y) (X' := fun i => turn Θ (Y i)) θ (by simp)) (s (n + 1) ∪ A (n + 1))
    exact ⟨fun i => turn Θ (Y i), (Near.trans (δ := 0) (by simpa using (e.symm (by simp) (by simp)).map j)
      (y.mono Finset.subset_union_right (min_le_right ..)) (by simp)).mono le_rfl (by simp), d⟩
  choose! F g d using step
  obtain ⟨X₀, x₀⟩ : ∃ X, Good 0 X := h _ _ (pε 0)
  let X (n : ℕ) : I → k.Sub Unit := n.rec X₀ F
  have x (n : ℕ) : Good n (X n) := n.rec x₀ fun n => g n _
  choose Θ θ e using fun n => exists_turn ((x n).symm (by simp) (by simp))
  refine ⟨Θ, θ, fun i => ?_⟩
  have mem {n} (l : i < n) : a i ∈ A n := Finset.mem_image_of_mem a (Finset.mem_range.2 l)
  have sum : Summable fun n : ℕ => (2⁻¹ : ℝ) ^ n := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨Z, z⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_summable_dist (f := (X · (a i))) <| sum.of_norm_bounded_eventually_nat <|
    (eventually_gt_atTop i).mono fun n l => by rw [Real.norm_of_nonneg dist_nonneg, dist_comm]; exact d n _ (x n) ⟨_, mem l⟩
  refine ⟨Z, (((Isometry.of_dist_eq j.dist_eq).continuous.tendsto Z).comp z).congr_dist (squeeze_zero' (by simp) ?_ sum.tendsto_atTop_zero)⟩
  exact (eventually_gt_atTop i).mono fun n l => (dist_comm ..).trans_le ((e n ⟨_, Finset.mem_union_right _ (mem l)⟩).trans (min_le_right ..))

theorem exists_limit (f : Surjective π) (m : T ∈ C.frames) (w : 0 < T.width) (j : SitedFieldEmbedding k Ω) {a : ℕ → I}
    (dense : ∀ i, ∀ ε > 0, ∃ n, ∀ U : Frame Ω G P, dist (U.K (π i)) (U.K (π (a n))) ≤ U.unit * ε)
    (h : ∀ s, ∀ δ > 0, ∃ (N : k.Sub Unit) (X : I → k.Sub Unit), (∀ i, X i ≤ N) ∧ Near s δ (j N) (fun i => j (X i)) (T.K 0) fun i => T.K (π i)) :
    ∃ U, T.IsCopy U ∧ ∀ i, j.range (U.K (π i)) := by
  obtain ⟨U, c, t, e⟩ := exists_frame_top T w
  obtain ⟨Θ, θ, l⟩ := exists_sequence (C := C.full) f ⟨T, m, c⟩ t j a fun s δ p =>
    let ⟨_, _, l, x⟩ := h s δ p; (x.rescale w l e).imp fun _ => And.right
  have near (i) (ε) (p : 0 < ε) : ∃ Z, ∀ᶠ n in atTop, dist (turn (Θ n) (U.K (π i))) (j Z) < ε := by
    obtain ⟨b, d⟩ := dense i _ (div_pos (half_pos p) U.unit_pos)
    refine (l b).imp fun Z z => (Metric.tendsto_nhds.1 z _ (half_pos p)).mono fun n x => ?_
    specialize d U
    rw [mul_div_cancel₀ _ U.unit_pos.ne', ← (turnEmb (θ n)).dist_eq, turnEmb_apply, turnEmb_apply] at d
    exact (dist_triangle ..).trans_lt ((add_lt_add_of_le_of_lt d x).trans_eq (add_halves ε))
  choose X x using fun i => exists_tendsto_of_near fun ε p => (near i ε p).elim fun Z z => ⟨j Z, z⟩
  obtain ⟨S, s, o⟩ := exists_on_family Θ
  obtain ⟨V, v, -, e⟩ := exists_frame (T := U) (X := X) f (width_pos t) (fun _ => le_top) (s.union U.countable)
    (fun i => On.of_tendsto (x i) (.of_forall fun n => turn_unit (Θ n) _ ▸ (On _).relImage (On.inl (o n)) (On.inr (U.on_K _)))) fun s δ p => by
      obtain ⟨n, d⟩ := (eventually_all.2 fun i : s => Metric.tendsto_nhds.1 (x i) δ p).exists
      rw [t]; exact Near.symm (near_of_turn (θ n) fun i => (d i).le) (by simp) (by simp)
  refine ⟨V, c.trans v, fun i => e i ▸ (j.range.closed Unit).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)⟩
  obtain ⟨Z, z⟩ := near i _ (half_pos p)
  exact ⟨j Z, j.range_self Z, (le_of_tendsto ((x i).dist tendsto_const_nhds) (z.mono fun _ => le_of_lt)).trans_lt (half_lt_self p)⟩

variable (G) in
theorem exists_dense : ∃ a : ℕ → Profile G, ∀ ψ, ∀ ε > 0, ∃ n, (ψ - a n).mass + (a n - ψ).mass < ε := by
  let f (ψ : Profile G) := ψ.integrable.toL1 ψ
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : Nonempty (Profile G) := ⟨0⟩
  obtain ⟨u, d⟩ := TopologicalSpace.exists_dense_seq (Set.range f)
  choose a e using fun n => (u n).2
  refine ⟨a, fun ψ ε p => (d.exists_dist_lt ⟨f ψ, ψ, rfl⟩ p).imp fun n l => Eq.trans_lt ?_ l⟩
  rw [Subtype.dist_eq, ← e, dist_eq_norm, Divisor.mass_eq_integral, Divisor.mass_eq_integral, ← MeasureTheory.integral_add (Divisor.integrable _) (Divisor.integrable _)]
  simp only [f, ← MeasureTheory.Integrable.toL1_sub, MeasureTheory.L1.norm_of_fun_eq_integral_norm]
  congr 1; ext g; simp [← max_zero_add_max_neg_zero_eq_abs_self]

variable (G) in
theorem exists_orbit (x : P) : ∃ (O : Type) (_ : MulAction G O) (_ : Points G O) (i : O →[G] P) (y : O), Injective i ∧ i y = x ∧
    Surjective fun ψ : Profile G => ψ.about y := by
  let i : MulAction.orbit G x →[G] P := ⟨Subtype.val, fun _ _ => rfl⟩
  let y : MulAction.orbit G x := ⟨x, MulAction.mem_orbit_self x⟩
  have h : Injective i := Subtype.val_injective
  have := Nonempty.intro y; have p := Points.of_injective i h
  refine ⟨_, _, p, i, y, h, rfl, fun E => ?_⟩
  obtain ⟨ψ, e⟩ := Divisor.exists_about (E := E.push i h) (x := x) fun z n => (Divisor.mem_range_of_push i h n).elim fun z e => e ▸ z.2
  exact ⟨ψ, Divisor.ext fun z => by rw [← E.push_apply i h, ← e, ← Divisor.push_apply i h, Divisor.push_about]; rfl⟩

theorem exists_extension {O : Type} [MulAction G O] [Points G O] {i : O →[G] P} {h : Injective i} {U} (m : T ∈ C.frames) (c : (T.restrict i h).IsCopy U) :
    ∃ V, T.IsCopy V ∧ V.restrict i h = U := by
  obtain ⟨V, v, rfl⟩ := C.exists_extend i h m c
  exact ⟨V, C.full.isCopy ⟨T, m, .refl T⟩ v c.width, rfl⟩

instance : ExactFrames where
  exists_copy {Ω k} _ _ _ _ _ _ {G P} _ _ {C T} j x m w h := by
    obtain ⟨O, _, _, i, y, n, rfl, f⟩ := exists_orbit G x
    obtain ⟨a, d⟩ := exists_dense G
    obtain ⟨U, c, o⟩ := exists_limit (C := C.restrict i n) f ⟨T, m, rfl⟩ w j (a := a)
      (fun ψ ε p => (d ψ ε p).imp fun n l U => (U.dist_K_about_le ..).trans (mul_le_mul_of_nonneg_left l.le U.unit_pos.le))
      (by simpa [Near, NearFrame] using h)
    obtain ⟨V, v, rfl⟩ := exists_extension m c
    exact ⟨V, v, fun ψ => by simpa using o ψ⟩
  image {Ω Ω' k} _ _ _ _ _ _ _ _ _ {G P P'} _ _ _ _ {C C' T T'} j j' x x' e t p U m m' w w' h u := by
    classical
    obtain ⟨O, _, _, i, y, n, rfl, f⟩ := exists_orbit G x
    obtain ⟨O', _, _, i', y', n', rfl, f'⟩ := exists_orbit G x'
    have sur : Surjective (HaarGroup.Level.ofEquiv e t p).profile :=
      fun ψ => ⟨(HaarGroup.Level.ofEquiv e.symm t⁻¹ (inv_pos.2 p)).profile ψ, by ext; simp [p.ne']⟩
    generalize HaarGroup.Level.ofEquiv e t p = l at *
    have le (ψ) : U ψ ≤ U 0 := j.le_iff.1 (by simpa only [← u, Divisor.about_zero] using T.K_le _)
    obtain ⟨V, c, s, v⟩ := exists_frame (T := T'.restrict i' n') (X := fun ψ => j' (U ψ)) (N := j' (U 0)) (f'.comp sur)
      ((mul_pos l.scale_pos w).trans_eq w'.symm) (by simp [le]) T.countable (fun ψ => j'.on (j.on_iff.1 (u ψ ▸ T.on_K _))) fun s δ q => by
        obtain ⟨s', δ', q', r⟩ := rigid (C := C.restrict i n) f ⟨T, m, rfl⟩ w j s (half_pos q)
        obtain ⟨N, K, k, a, b⟩ := h s' (s.image l.profile) _ (lt_min q' (half_pos q))
        have z : T.K 0 = j (U 0) := by simpa using u 0
        have self := near_comp ((Frame.IsCopy.refl T).near _ (fun a => (s'.equivFin.symm a).1.about (i y)) q') s'.equivFin le_rfl
        replace r := r (U 0) N U (fun ψ => K (l.profile ψ)) le (fun _ => k _) (by simpa [Near, u, z] using self)
          (by simpa [Near] using near_comp a id (min_le_left ..))
        rw [← add_halves δ]
        exact (r.map j').trans (by simpa [Near] using near_comp b (fun ψ : s => ⟨_, Finset.mem_image_of_mem _ ψ.2⟩) (min_le_right ..)) (by simp [k])
    obtain ⟨W, c', rfl⟩ := exists_extension m' c
    exact ⟨W, c', s, by simpa using v⟩

end Maass.Descent.Limit
