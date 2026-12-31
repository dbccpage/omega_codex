import Gln.GaussianModel.SteinbergForms.FilledFibre.Ergodic.RandomWalkMean
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ergodic.SpectralGapMixing
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.ValuesAndJets

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set Limit SteinbergForms.Filling.Ergodic
open MeasureTheory (MeasureSpace Measure volume)
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open SteinbergForms.Leaf (Roots Shtuka)
open scoped MatrixGroups Pointwise BigOperators
set_option linter.unusedSectionVars false
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {Λ G I O : Type} [Group Λ] [Countable Λ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def Ergodic.Mixes {H : Type} [Group H] [TopologicalSpace H] (d : Λ →* G × H) {k : ℕ} (g : Fin (k + 1) → G) (ε : ℝ) : Prop :=
  ∃ (β : G → Λ) (C : _), IsCompact C ∧ (∀ h, d (β h) * (h, 1) ∈ C) ∧ ∀ δ > 0, ∀ V ∈ 𝓝 1,
    ∃ (S : Finset G) (p : G → ℝ), 0 ≤ p ∧ ∑ h ∈ S, p h = 1 ∧ ∀ T > 0, ∀ f : G × H → ℝ, (∀ x, f x ∈ Icc 0 T) →
      (∀ γ, ∀ x ∈ C, ∀ y ∈ C, (d γ * x)⁻¹ * y ∈ V → |f y - f x| ≤ δ * T) → ∀ x,
        let ν (f : G × H → ℝ) (x) := ∑ h ∈ S, p h * f (d (β (x * h)) * (x * h, 1))
        (∀ y, ν f y ≤ ν f x + 6 * δ * T) ∧ ∀ c, ν (fun y => max (avg (fun j => (g j, 1)) f y - c) 0) x ≤ max (ν f x - c) 0 + (ε + 5 * δ) * T

theorem Ergodic.exists_mixes {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasureSpace (G × H)] [BorelSpace (G × H)] [T2Space (G × H)]
    [SecondCountableTopology (G × H)] [LocallyCompactSpace (G × H)] [(volume : Measure (G × H)).IsHaarMeasure] [(volume : Measure (G × H)).IsMulRightInvariant]
    {d : Λ →* G × H} [IsLattice d] (gap : IsLattice.Gap d fun s : G => (s, 1)) {ε : ℝ} (e : 0 < ε) : ∃ (k : ℕ) (g : Fin (k + 1) → G), Mixes d g ε := by
  obtain ⟨k, g, h⟩ := exists_mix (ι := .inl G H) gap (π := Prod.fst) (continuous_fst.prodMk continuous_const) rfl (by simp [Commute, SemiconjBy]) e
  obtain ⟨C, c, m⟩ := IsLattice.cocompact (d := d)
  choose β m using m
  refine ⟨k, g, (β ⟨·, 1⟩), _, c.union (c.mul (finite_range fun j => (g j, 1)).isCompact), fun _ => .inl (m _), fun δ pos V v => ?_⟩
  obtain ⟨S, p, p0, p1, h⟩ := h δ pos V v
  refine ⟨S, p, p0, p1, fun T t f b s x => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ F : _ → ℝ, f = (F · * T) := ⟨(f · / T), by simp [t.ne']⟩
  simp only [← sub_mul, abs_mul, abs_of_pos t, mul_le_mul_iff_left₀ t] at s
  obtain ⟨M, h⟩ := h (fun x => f (d (β x) * x)) (fun x => by simpa [t] using b _) fun γ x y k =>
    s (β y * γ * (β x)⁻¹) _ (.inl (m x)) _ (.inl (m y)) (by simpa [mul_assoc] using k)
  replace h (x : G) := h (x, 1)
  simp only [MonoidHom.inl_apply, Prod.mk_mul_mk, mul_one, abs_le] at h
  simp only [← mul_assoc (p _), ← Finset.sum_mul, ← add_mul, avg, ← Finset.expect_mul]
  refine ⟨fun y => mul_le_mul_of_nonneg_right (by linarith [(h x).1.1, (h y).1.2]) t.le, (mul_right_surjective₀ t.ne').forall.2 fun c => ?_⟩
  have q (a : ℝ) : max (a * T) 0 = max a 0 * T := by rw [max_mul_of_nonneg _ _ t.le, zero_mul]
  simp only [← sub_mul, q, ← mul_assoc (p _), ← Finset.sum_mul, ← add_mul, mul_le_mul_iff_left₀ t]
  have l (y) : max (𝔼 j, f (d (β y) * y * (g j, 1)) - c) 0 ≤ max (avg (MonoidHom.inl G H ∘ g) (fun x => f (d (β x) * x)) y - c) 0 + δ := by
    have := Finset.expect_le Finset.univ_nonempty fun j _ => (abs_le.1 (s (β y * (β (y * (g j, 1)))⁻¹) _ (.inl (m (y * (g j, 1)))) _
      (.inr (mul_mem_mul (m y) ⟨j, rfl⟩)) (by convert mem_of_mem_nhds v; simp only [_root_.map_mul, map_inv]; group))).2
    rw [Finset.expect_sub_distrib] at this
    simp only [avg, Function.comp, MonoidHom.inl_apply]; grind only [max_def]
  refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (l _) (p0 y)).trans ?_
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p1]
  have a := (h x).1.1; have b := (h x).2 c
  clear * - a b pos; grind only [max_def]

variable {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K] {V : ValuedPow 𝒰 1 K} {out : I → O} {y : O → Roots Cl} {d : Λ →* G × SL(n, ℚ_[ℓ])}
  [IsScaled V] [IsLattice d] [LocallyCompactSpace (G × SL(n, ℚ_[ℓ]))] {Y : Filled d.range V out y} (S : Y.Stationary)
include S

theorem Filled.Stationary.exists_modulus {D q} (m : q ∈ Y.regular D) (b r) {C : Set (G × SL(n, ℚ_[ℓ]))} (c : IsCompact C) (ne : C.Nonempty) :
    ∃ N : O → Set _, (∀ o, N o ∈ 𝓝 1) ∧ ∀ᶠ x in (Y.toric.vertex b r).mean.ae, ∀ s t, ∀ δ > 0, ∀ᶠ i in 𝒰, ∀ γ, ∀ u ∈ C, ∀ v ∈ C, (d γ * u)⁻¹ * v ∈ N (out i) →
      |lenIn s t (q i (v.1, v.2 • (Y.pt x i).2)) - lenIn s t (q i (u.1, u.2 • (Y.pt x i).2))| ≤ δ := by
  obtain ⟨A, U, ρ, p, near⟩ := Y.regular_near m
  obtain ⟨B, cB, lim⟩ := S.limited m
  obtain ⟨R, l, bdd⟩ := S.bounded b r
  obtain ⟨N, cN, nN⟩ := exists_compact_mem_nhds (1 : G × SL(n, ℚ_[ℓ]))
  refine ⟨_, fun o => inter_mem nN (prod_mem_nhds (p o).1 (eventually_dist (c.image continuous_snd) l (p o).2)), ?_⟩
  filter_upwards [bdd, S.fine b r A.countable_toSet, S.fine b r cB] with x bdd a b s t δ e
  have := ne.to_subtype
  have H (γ) : ∀ᶠ i in 𝒰, ∀ u : C × C, ((d γ * u.1)⁻¹ * u.2.1).1 ∈ U (out i) ∧
      dist ((d γ).2 • u.1.1.2 • (Y.pt x i).2).entry (u.2.1.2 • (Y.pt x i).2).entry < ρ (out i) →
        |lenIn s t (q i (u.2.1.1, u.2.1.2 • (Y.pt x i).2)) - lenIn s t (q i (u.1.1.1, u.1.1.2 • (Y.pt x i).2))| ≤ δ := by
    refine Weight.eventually_forall fun u => Ultrafilter.eventually_imp.2 fun k => ?_
    have v (i) := (u i).1.2; have w (i) := (u i).2.2
    have := near _ _ (a c v).1 (a c v).2 (a c w).1 (a c w).2 _ ⟨γ, rfl⟩ k
    exact ((tendsto_lenIn (V := V) (lim _ (b c w).1 (b c w).2) s t).sub (tendsto_lenIn (V := V) (lim _ (b c v).1 (b c v).2) s t)).abs.eventually_le_const
      (by unfold limFun at this; simpa [this])
  filter_upwards [bdd, (IsLattice.finite (d := d) ((c.mul cN.inv).mul c.inv)).eventually_all.2 fun γ _ => H γ] with i l h γ u x v z k
  exact h γ ⟨_, mul_mem_mul z (inv_mem_inv.2 k.1), _, inv_mem_inv.2 x, by group⟩ (⟨u, x⟩, ⟨v, z⟩) ⟨k.2.1, by simpa [mul_smul] using k.2.2 _ ⟨v, z, rfl⟩ _ l.1⟩

variable {k : ℕ} {g : Fin (k + 1) → G} {ε : ℝ}

theorem Filled.Stationary.exists_walk (mix : Mixes d g ε) : ∀ b r D, ∀ q ∈ Y.regular D, ∀ δ > 0, ∃ W : Walk O d.range,
    ∀ s t, s < t → ∀ᶠ x in (Y.toric.vertex b r).mean.ae, let f := fun z => lenIn s t (limFun V q (Y.pt z))
      (∀ h : I → G, W.length 𝒰 out s t q (fun i => (h i, (Y.pt x i).2)) ≤ W.kernel Y x f + 6 * δ * (t - s)) ∧
      ∀ c, (W.kernel Y x fun z => max (𝔼 j, f (Y.toric.move (g j, 1) z) - c) 0) ≤ max (W.kernel Y x f - c) 0 + (ε + 5 * δ) * (t - s) := by
  obtain ⟨β, C, c, m, H⟩ := mix
  intro b r D q reg δ pos
  obtain ⟨N, nN, near⟩ := S.exists_modulus reg b r c ⟨_, m 1⟩
  obtain ⟨B, cB, lim⟩ := S.limited reg
  choose T p p0 p1 H using fun o => H δ pos _ (nN o)
  let W : Walk O d.range := ⟨T, p, fun o g _ => p0 o g, p1, d ∘ β, fun _ => ⟨_, rfl⟩, C, c, m⟩
  refine ⟨W, fun s t l => ?_⟩
  filter_upwards [near, S.fine b r cB] with x near fine
  replace H := (near s t _ (mul_pos pos (sub_pos.2 l))).mono fun i h =>
    H (out i) _ (sub_pos.2 l) (fun u => lenIn s t (q i (u.1, u.2 • (Y.pt x i).2))) (fun _ => lenIn_mem _ l.le) h (Y.pt x i).1
  have A := W.tendsto_kernel (x := x) (F := fun z => lenIn s t (limFun V q (Y.pt z))) (fun i z => lenIn s t (q i z)) fun g =>
    tendsto_lenIn (lim _ (W.fine fine g).1 (W.fine fine g).2) s t
  simp only [Walk.law, Weight.ofFinset_apply] at A
  refine ⟨fun h => ?_, fun a => ?_⟩
  · obtain ⟨B, k⟩ := FilledFibreForms.bdd_lenIn (K := K) id s t
    have := Eventually.of_forall (f := 𝒰) fun i => (W.law (out i)).abs_le_const fun g => k (q i (W.step g (h i, (Y.pt x i).2)))
    simp only [Walk.law, Weight.ofFinset_apply] at this
    exact le_of_tendsto_of_tendsto (tendsto_nhds_limUnder ⟨_, tendsto_ultrafilterLimitMean_of_le this⟩) (A.add_const _) (H.mono fun i k => by simpa [W, Walk.step] using k.1 (h i))
  · refine le_of_tendsto_of_tendsto (W.tendsto_kernel (fun i z => max (𝔼 j, lenIn s t (q i (z.1 * g j, z.2)) - a) 0) (fun h => ?_) ?_)
      (((A.sub_const a).max tendsto_const_nhds).add_const _) (H.mono fun i k => by simpa [W, Walk.step, Walk.law, avg] using k.2 a) <;>
      simp only [Fintype.expect_eq_sum_div_card]
    swap; · fun_prop
    refine (((tendsto_finsetSum _ fun j _ => ?_).div_const _).sub_const a).max tendsto_const_nhds
    have := fine (c.mul isCompact_singleton) fun i => mul_mem_mul (m ((Y.pt x i).1 * h i)) (mem_singleton (g j, 1))
    simpa [limFun, Y.pt_move, Walk.next, Walk.step, W, shift] using tendsto_lenIn (V := V) (lim _ this.1 this.2) s t

theorem Filled.Stationary.mixes [Unbounded (𝒰 : Filter I)] (irr : Y.Irreducible) (mix : Mixes d g (ε / 2)) (e : 0 < ε) (b r D a) (ha : a ∈ Y.forms D) (s t) :
    (Y.toric.vertex b r).mean (fun y => |(∑ j, lenIn s t (a (Y.toric.move (g j, 1) y))) / (k + 1) - (Y.toric.vertex b r).length s t a|) ≤ ε * |t - s| := by
  have H := S.exists_walk mix
  obtain l | l := le_or_gt t s
  · simp [Frames.List.length, lenIn_eq_max, fun a : Bop V.K => a.len_depth_mono l]; positivity
  rw [abs_of_pos (sub_pos.2 l)]
  wlog int : (Y.toric.vertex b r).Integral D a ∧ -(Y.toric.vertex b r).height D < s generalizing a s t
  · obtain ⟨c, h⟩ := (Y.toric.vertex b r).exists_vanishes ha
    obtain ⟨u, x, z⟩ := ((eventually_ge_atTop (-c)).and (eventually_gt_atTop (-(Y.toric.vertex b r).height D - s))).exists
    have m : pw u * a ∈ Y.forms D := Y.mul_mem' (Y.const_mem _) ha
    simpa [Frames.List.length, lenIn, FilledFibreForms.len_twist_inf_ball] using this _ m (s + u) (t + u) (by simpa) ⟨⟨m, h.le.mono fun y h => by
      simpa [Bop.Deep] using (Bop.Deep.power u).mul (θ := -(Y.toric.vertex b r).weight y D) (Bop.deep_iff.2 (FilledFibreForms.norm_le_iff_ball.1 h))⟩, by linarith⟩
  obtain ⟨q, reg, eq⟩ := Y.exists_lattice_eq ha
  have ha' (j) : a ∘ Y.toric.move (g j, 1) ∈ Y.ring := ⟨_, Y.toric.move_mem _ ha⟩
  have len (j s t) := Y.toric.length_move (g j, 1) b r s t ha
  replace irr (W) := irr W b r D q reg; replace H := H b r D q reg
  have ae (W : Walk O d.range) := W.ae_le S b r; have same (W : Walk O d.range) (a) (h : a ∈ Y.ring) := W.mean_form S b r h
  have stat (W : Walk O d.range) := W.mean_regular S b r reg
  have deep (W : Walk O d.range) (j) : ∀ᶠ y in (W.mean Y b r).ae ⊔ (Y.toric.vertex b r).mean.ae,
      (a (Y.toric.move (g j, 1) y)).lattice ≤ ball (-(Y.toric.vertex b r).height D) := by
    have e (l) := (Y.toric.ord_move (g j, 1) l).filter_mono (sup_le (ae W) (Y.toric.vertex b r).ae_le)
    simp only [Y.toric.vertex_zero, Y.gauss_metric, one_smul, Pi.zero_apply, add_zero] at e
    filter_upwards [eventually_sup.2 ⟨W.ae_weight S b r D, (Y.toric.vertex b r).ae_weight D⟩, D.support.eventually_all.2 fun l _ => e l,
      eventually_all.2 fun k => eventually_all.2 fun i => e (b • .coord k i),
      ((Y.toric.tendsto_move (g j, 1)).eventually int.1.le).filter_mono (sup_le (ae W) (Y.toric.vertex b r).ae_le)] with x h u c l
    refine Bop.deep_iff.1 (l.trans_eq ?_)
    simp +contextual [← h, Frames.List.weight, Y.toric.metric_eq, c, Forms.weight, Finsupp.linearCombination_apply, Finsupp.sum, u]
  dsimp only at len; rw [one_mul] at len; unfold Walk.mean at ae same stat deep
  generalize Y.toric.vertex b r = v at *
  have iq : v.Integral D (limFun V q ∘ Y.pt) := ⟨Y.regular_mem reg, (int.1.le.and eq).mono fun _ h => by
    rw [← neg_neg (v.weight _ D), ← Bop.Deep, Bop.deep_iff] at h ⊢; exact h.2 ▸ h.1⟩
  replace eq : ∀ᶠ x in Y.large, lenIn s t (a x) = lenIn s t (limFun V q (Y.pt x)) := eq.mono fun _ e => by simp only [lenIn, e]
  have split {u} (p : u ≤ s) (a : Bop V.K) : lenIn u t a = lenIn u s a + lenIn s t a := by
    simp [lenIn_eq_max, a.len_depth_mono p, a.len_depth_mono l.le, a.len_depth_mono (p.trans l.le)]
  set M := v.length s t a with hM
  let ψ (y) := max ((∑ j, lenIn s t (a (Y.toric.move (g j, 1) y))) / (k + 1) - M) 0
  have bψ : Bdd ψ := by fun_prop
  suffices v.mean ψ ≤ ε / 2 * (t - s) by
    have abs (x : ℝ) : |x| = 2 * max x 0 - x := by grind
    simp only [Frames.List.length, Function.comp] at len hM
    simp [abs, len, ← hM, Nat.cast_add_one_ne_zero]; linarith
  refine le_of_forall_pos_le_add fun η pη => ?_
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt pη (5 * (t - s) + 7 * (t + s + 2 * v.height D))
  obtain ⟨W, H⟩ := H δ pos
  specialize irr W; specialize ae W; specialize same W; specialize stat W
  set w := v.mean.bind (W.kernel Y) (by simp; fun_prop)
  have low {u} (p : -v.height D < u) : ∀ᶠ x in v.mean.ae, v.length (-v.height D) u (limFun V q ∘ Y.pt) ≤
      (W.kernel Y x fun z => lenIn (-v.height D) u (limFun V q (Y.pt z))) + 7 * δ * (u + v.height D) := by
    by_contra! h
    linarith [mul_pos pos (sub_pos.2 p), irr u (v.length (-v.height D) u (limFun V q ∘ Y.pt) - δ * (u + v.height D)) iq
      (v.mean.frequently_iff.1 ((h.and_eventually (H _ _ p)).mono fun x h g => by linarith [h.1, h.2.1 g]))]
  have A : w ψ ≤ ε / 2 * (t - s) + η := by
    rw [w.congr_ae (g := fun z => max ((∑ j, lenIn s t (limFun V q (Y.pt (Y.toric.move (g j, 1) z)))) / (k + 1) - M) 0)
      (((eventually_all.2 fun j => (Y.toric.tendsto_move (g j, 1)).eventually eq).filter_mono ae).mono fun _ h => by simp only [ψ, h])]
    have m : v.length (-v.height D) t (limFun V q ∘ Y.pt) = v.length (-v.height D) s (limFun V q ∘ Y.pt) + M := by
      simp [hM, Frames.List.length, split int.2.le, v.mean.congr_ae (eq.filter_mono v.ae_le)]
    refine (v.mean.mono_ae (g := fun x => (W.kernel Y x fun z => lenIn (-v.height D) t (limFun V q (Y.pt z))) +
      (ε / 2 * (t - s) + η - v.length (-v.height D) t (limFun V q ∘ Y.pt))) ?_ (show Bdd fun x => W.kernel Y x _ by fun_prop)).trans_eq ?_
    · filter_upwards [H s t l, low int.2, low (int.2.trans l)] with x h a b
      have c := h.2 M; have := mul_pos pos (sub_pos.2 l); have := mul_pos pos (sub_pos.2 int.2)
      simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_add_one, split int.2.le, Weight.map_add] at b c ⊢
      exact c.trans (le_sub_iff_add_le.1 (max_le (by linarith) (by linarith)))
    · rw [← stat]; simp [w]
  have B := Centre.mean_le same (.sum fun j => .form (ha' j) (deep W j) (int.2.trans l).le M) (.sum fun j => .form (ha' j) (deep W j) int.2.le 0) (by fun_prop)
  have e (y) : min (∑ j, (M - lenIn (-v.height D) t ((a ∘ Y.toric.move (g j, 1)) y))) (∑ j, (0 - lenIn (-v.height D) s ((a ∘ Y.toric.move (g j, 1)) y))) =
      -∑ j, lenIn (-v.height D) s ((a ∘ Y.toric.move (g j, 1)) y) - (k + 1) * ψ y := by
    simp only [ψ, mul_max_of_nonneg _ _ (Nat.cast_add_one_pos (α := ℝ) k).le, ← min_sub_sub_left]
    simp [split int.2.le, Finset.sum_add_distrib]; congr 1; field_simp; ring
  simp only [e, Weight.map_sub, Weight.map_neg, Weight.map_sum, Weight.const_mul, fun j => same _ (ha' j)] at B
  exact (le_of_mul_le_mul_left (by linarith) (Nat.cast_add_one_pos (α := ℝ) k)).trans A

theorem Filled.Stationary.ergodic [MeasureSpace (G × SL(n, ℚ_[ℓ]))] [BorelSpace (G × SL(n, ℚ_[ℓ]))] [T2Space (G × SL(n, ℚ_[ℓ]))]
    [SecondCountableTopology (G × SL(n, ℚ_[ℓ]))] [(volume : Measure (G × SL(n, ℚ_[ℓ]))).IsHaarMeasure]
    [(volume : Measure (G × SL(n, ℚ_[ℓ]))).IsMulRightInvariant] [Unbounded (𝒰 : Filter I)] (irr : Y.Irreducible)
    (gap : IsLattice.Gap d fun s : G => (s, 1)) : Y.toric.Ergodic := fun _ e =>
  let ⟨k, g, h⟩ := exists_mixes gap (half_pos e); ⟨k, g, S.mixes irr h e⟩

end SteinbergForms.Filling
