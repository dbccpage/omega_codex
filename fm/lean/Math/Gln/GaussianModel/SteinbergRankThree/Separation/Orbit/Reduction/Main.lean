import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Reduction.GoodPoints
import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Reduction.ReducedLimits
import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Reduction.LargePrimeComponent

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Separation Separation.Orbit
open scoped Pointwise

variable [Datum] {K : Lin} [Tensor K] [Complete K] {Z : Flow} {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {𝒞 : Coords K} {H : Set 𝔾}

namespace Separation.Orbit
variable {V : Set 𝔾} {b : ℝ} {I : Type} {𝒰 : Ultrafilter I} {P : I → Val K} (r : 𝓜.Reads 𝒞) (v : V ∈ 𝓝 1)
include r v

theorem eventually_gap {l : Filter 𝔾} {w w' : 𝔾 → I → CMPoint} (e : ∀ g (p : 𝓜.v.Tiny V b), limit 𝒰 P (w g) p = limit 𝒰 P (w' g) p)
    (t : Tendsto (fun q => (P q.2, w q.1 q.2)) (l.curry 𝒰) (general 𝓜 V b)) (t' : Tendsto (fun q => (P q.2, w' q.1 q.2)) (l.curry 𝒰) (general 𝓜 V b))
    (a) {δ : ℝ} (pos : 0 < δ) : ∀ᶠ q in l.curry 𝒰, 𝒞.gap (P q.2) a (w q.1 q.2) (w' q.1 q.2) 0 0 ≤ δ := by
  have d : 0 < δ / 3 := by positivity
  obtain ⟨n, p, R, h⟩ := (tame_val r a 0).exists_expr b v d
  have k : ∀ᶠ q in l.curry 𝒰, dist ((P q.2).toPoint (kernels p (w q.1 q.2))) ((P q.2).toPoint (kernels p (w' q.1 q.2))) ≤ δ / 3 :=
    eventually_curry_iff.2 (.of_forall fun g => Tendsto.eventually_le_const d (by
      simpa [kernels] using tendsto_finsetSum .univ fun j _ => limit_eq_iff.1 (e g (p j))))
  filter_upwards [t.eventually h, t'.eventually h, k] with q h h' k
  exact (dist_triangle4_right ..).trans ((add_le_add_three h.2 h'.2 (dist_relImage ..)).trans (by rw [dist_self]; linarith))

omit r in
theorem tendsto_one (s : Tendsto P 𝒰 (sound K))
    (c : ∀ ψ : Profile 𝔾, ψ ≠ 0 → tsupport ψ ⊆ V → ∃ w, ∀ T ∈ 𝓜.v.frames, w ≤ T.width → 𝓜.v.Contacts V T ψ) {C} (compact : IsCompact C) (sub : C ⊆ V)
    {y y' : I → CMPoint} {γ h : I → 𝔾} {g : 𝔾} (lim : Tendsto γ 𝒰 (𝓝 g)) (e : ∀ p : 𝓜.v.Tiny V b, limit 𝒰 P (g • y ·) p = limit 𝒰 P y' p)
    (k : ∀ᶠ i in 𝒰, h i ∈ C ∧ h i • γ i • y i = y' i) : Tendsto h 𝒰 (𝓝 1) := by
  obtain ⟨u, m, t⟩ := compact.ultrafilter_le_nhds' (𝒰.map h) (k.mono fun _ => And.left)
  replace t : Tendsto h 𝒰 (𝓝 u) := t
  suffices u = 1 from this ▸ t
  refine eq_one_of_limit s v c (b := b) (y := (g • y ·)) (sub m) fun p => ?_
  simp only [smul_smul]
  rw [e, ← limit_smul (t.mul lim) y p, limit_eq_iff]
  exact tendsto_const_nhds.congr' (k.mono fun i k => by dsimp only; rw [mul_smul, k.2, dist_self])

theorem exists_smul (s : Tendsto P 𝒰 (sound K)) (dense : 𝓜.v.DenseOrbits H)
    (c : ∀ ψ : Profile 𝔾, ψ ≠ 0 → tsupport ψ ⊆ V → ∃ w, ∀ T ∈ 𝓜.v.frames, w ≤ T.width → 𝓜.v.Contacts V T ψ)
    {good : Val K → CMPoint → Prop} (most : ∀ᶠ q in general 𝓜 V b, good q.1 q.2) (ord : I → CMPoint → Prop)
    (move : ∀ g : 𝔾, ∃ γ, Tendsto γ 𝒰 (𝓝 g) ∧ ∀ i y, ord i y → ord i (γ i • y))
    (A : ∀ C ∈ 𝓝 (1 : 𝔾), ∃ t : Finset 𝒞.A, ∃ δ > 0, ∀ᶠ i in 𝒰, ∀ y y', good (P i) y → good (P i) y' → ord i y → ord i y' →
      (∀ a ∈ t, 𝒞.gap (P i) a y y' 0 0 ≤ δ) → ∃ g ∈ C, g • y = y')
    {y y' : I → CMPoint} (o : ∀ i, ord i (y i)) (o' : ∀ i, ord i (y' i)) {u : 𝔾}
    (e : ∀ (g : 𝔾) (p : 𝓜.v.Tiny V b), limit 𝒰 P ((g * u) • y ·) p = limit 𝒰 P (g • y' ·) p) {O} (n : O ∈ 𝓝 u) : ∃ i, ∃ g ∈ O, g • y i = y' i := by
  obtain ⟨C, m, sub, compact⟩ := local_compact_nhds v
  obtain ⟨t, δ, d, A⟩ := A C m
  choose γ lim move using move
  obtain ⟨l, _, gen⟩ := exists_general s dense V b y'
  have a g p := (limit_smul (P := P) (lim (g * u)) y p).trans (e g p)
  have a' g (p : 𝓜.v.Tiny V b) := limit_smul (P := P) (lim g) y' p
  have f := gen (fun g i => γ (g * u) i • y i) a
  have f' := gen (fun g i => γ g i • y' i) a'
  have near c := eventually_gap r v (w := fun g i => γ (g * u) i • y i) (w' := fun g i => γ g i • y' i) (fun g p => (a g p).trans (a' g p).symm) f f' c d
  obtain ⟨g, k⟩ := (eventually_curry_iff.1 ((f.eventually most).and ((f'.eventually most).and ((eventually_all_finset t).2 fun c _ => near c)))).exists
  replace k : ∀ᶠ i in 𝒰, ∃ h ∈ C, h • γ (g * u) i • y i = γ g i • y' i := by
    filter_upwards [A, k] with i A k
    exact A _ _ k.1 k.2.1 (move _ _ _ (o i)) (move _ _ _ (o' i)) k.2.2
  obtain ⟨h, k⟩ := k.choice
  replace t := (lim g).inv.mul ((tendsto_one v s c compact sub (lim (g * u)) (fun p => (e g p).trans (a' g p).symm) k).mul (lim (g * u)))
  rw [one_mul, inv_mul_cancel_left] at t
  obtain ⟨i, k, m⟩ := (k.and (t.eventually_mem n)).exists
  exact ⟨i, _, m, by rw [mul_smul, mul_smul, k.2, inv_smul_smul]⟩

end Separation.Orbit

theorem Model.separated_of_dense (dense : 𝓜.v.DenseOrbits H) (c : 𝓜.v.HasContacts) (m : 𝒞.Measures (𝓜.S.generic.comap 𝓜.cm)) (r : 𝓜.Reads 𝒞)
    (A : ∀ δ > 0, ∀ᶠ R₀ in atTop, ∀ᶠ R₁ in atTop, 𝒞.Distinct (𝒞.Good δ R₀ R₁) W σ) : 𝓜.Separated := by
  classical
  obtain ⟨V, v, c⟩ := c
  refine ⟨V ∩ 𝓜.S.nhd, inter_mem v 𝓜.S.nhd_mem, fun ψ z small => ?_⟩
  rw [Set.subset_inter_iff] at small
  obtain ⟨w, laws⟩ := c ψ z small.1
  refine ⟨max w (𝓜.S.bound * ψ.peak), fun T mem wide O n => ?_⟩
  obtain ⟨δ, d, most⟩ := eventually_good r (T.width / ψ.peak) v m
  obtain ⟨R₀, most, A⟩ := (most.and (A δ d)).exists
  obtain ⟨R₁, A⟩ := A.exists
  by_contra! bad
  choose p large _ P H 𝒟 s pl isAt int keep fix y y' X X' o o' e e' share bad using fun i : Finset (K.Sub Unit) × ℕ =>
    frequently_atTop.1 (bad i.1 (1 / (i.2 + 1)) Nat.one_div_pos_of_nat) i.2
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le ((atTop : Filter (Finset (K.Sub Unit))) ×ˢ (atTop : Filter ℕ))
  have big : Tendsto p 𝒰 atTop := tendsto_atTop_mono large (tendsto_snd.mono_left le)
  have sd : Tendsto P 𝒰 (sound K) := sound_of_unit 𝓜 fun X Y ε e => le <|
    ((eventually_ge_atTop {X, Y}).prod_mk (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const e)).mono fun i k =>
      (keep i X (k.1 (by simp)) Y (k.1 (by simp))).trans (add_le_add le_rfl k.2)
  have mem' := 𝓜.frames_eq.ge mem
  obtain ⟨u, m, same⟩ := exists_translate sd (y := y) (y' := y') (laws T mem' (le_of_max_le_left wide)) mem' ⟨mem, small.2, le_of_max_le_right wide⟩
    (by simpa only [← e, ← e', down_const])
  obtain ⟨i, g, m, e⟩ := exists_smul r v sd dense c (most R₁) (fun i y => y.Ordinary (𝒟 i).emb (s i))
    (fun g => (exists_commuting big int g).imp fun _ k => ⟨k.1, fun i _ o => o.smul (k.2 i)⟩)
    (fun C n => have ⟨t, δ, d, A⟩ := A C n; ⟨t, δ, d, (big.eventually A).mono fun i A => A _ (𝒟 i) _ _ (isAt i) (int i) (fix i)⟩) o o' same
    (mem_nhdsSet_iff_forall.1 n u m)
  exact bad i g m e

end SteinbergRankThree
