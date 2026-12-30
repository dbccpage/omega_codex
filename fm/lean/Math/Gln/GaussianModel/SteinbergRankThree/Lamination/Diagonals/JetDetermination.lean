import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Kernels
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Nets

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Function Filter
open scoped NNReal

variable [Datum] {σ : Scale} {t : ℝ} {𝕜 : Coef}

theorem exists_countable_isNull {P : Type} [Leaf P] (z : P) (p : 0 < t) : ∃ S : Set P, S.Countable ∧ (∀ y ∈ S, ∀ 𝕜 : Coef, 𝕜.Has z → 𝕜.Has y) ∧
    ∀ f : σ → P → Cl, IsMult f → (∀ y ∈ S, NullJets (expo t) f y) → IsNull f := by
  obtain ⟨R₀, m⟩ := exists_region z
  choose S s h using fun R => exists_finset_gain (σ := σ) (region_mono (le_max_right R R₀) m)
  refine ⟨⋃ (R) (m), S R m, Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Finset.countable_toSet _,
    fun y m => let ⟨R, m, q⟩ := Set.mem_iUnion₂.1 m; s R m y q, fun f b j => isNull_of_under p fun R r => ?_⟩
  obtain ⟨⟨𝕜, o⟩, c, l⟩ := And.intro b.1 (b.2 (R ⊔ R₀ + 1))
  obtain ⟨k, q⟩ := exists_size_le_pow (σ := σ) p c
  refine Eventually.mono ((h R (k - r).toNat _ f k (.expo t) (o.mono fun _ o => ⟨_, o⟩) (fun y m => j y (Set.mem_iUnion₂.2 ⟨_, _, m⟩)) ?_).mono
    (d := r) (by omega)) fun i l y m => l y (region_mono le_sup_left m)
  filter_upwards [l, q] with i l q y m using by simpa using (l y m).trans q

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι}

theorem coeff_taylorAlong_point {y : ι → Hs} {f} (h : 𝕜.Has (y a)) (o : IsFn 𝕜 f) {n d} (l : d.degree < n) :
    (Half.taylor y f).coeff d = (Half.taylor y (taylorAlong n a (fun _ => y a) f)).coeff d := by
  have g := isGraph_const h a
  have k : g.ideal ≤ RingHom.ker (MvPowerSeries.constantCoeff.comp (taylorHom 𝕜 y)) :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun v => ((mem_Fn.1 (g.eqn v).2).constantCoeff_taylor y).trans (sub_self _))
  have k (n : ℕ) : ∀ f ∈ g.ideal ^ n, n ≤ (taylorHom 𝕜 y f).order := by
    induction n with
    | zero => simp
    | succ n i =>
      rw [pow_succ]; refine fun f m => Submodule.mul_induction_on m (fun f p g q => ?_) fun f g p q => ?_
      · rw [map_mul]; exact (add_le_add (i f p) (MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.2 (k q))).trans MvPowerSeries.le_order_mul
      · rw [map_add]; exact (le_min p q).trans MvPowerSeries.min_order_le_add
  have := MvPowerSeries.coeff_of_lt_order ((Nat.cast_lt.2 l).trans_le (k n _ (g.sub_tay_mem n ⟨f, mem_Fn.2 o⟩)))
  rwa [map_sub, map_sub, sub_eq_zero] at this

theorem Cuts.eq_zero_of_along {L : Cuts K (ι → Hs) (ι → G)} {s : L.Fun} (e : L.only .univ s = s) (p : 0 < t)
    (h : ∀ y, L.along a (fun _ => y) t s = 0) : s = 0 := by
  obtain ⟨z, -⟩ := exists_vertex
  obtain ⟨S, c, r, k⟩ := exists_countable_isNull (σ := σ) (fun _ : ι => z) p
  obtain ⟨B, l⟩ := exists_le e
  have w := (isMetric_stair (σ := σ) (H := ι → G) (P := ι → Hs) B).toIsWeight
  refine (Models.var ()).eq_zero (s := fun _ => s) (fun _ => w) (fun _ => l) ((Coef.eventually_has fun _ : ι => z).mono fun 𝕜 q => ?_)
  have r (y) (m : y ∈ S) : 𝕜.Has (y a) := fun v => r y m 𝕜 q ⟨a, v⟩
  filter_upwards [shadow_obeys .., (eventually_countable_ball c).2 fun y m => ((Models.var (L := L) ()).app (isOper_point a (y a) t)).null_over
    (s := fun _ => s) (h _) (.of_forall fun i g f o => (isLinear_taylorAlong (isFn_point (r y m)) _).isFn (o _))] with x ⟨x₁, x₂, x₃⟩ N
  have b : IsMult (x.f · ()) := ⟨⟨𝕜, .of_forall (x₂ · ())⟩, fun R => (w.eventually_le R L.bounded).exists.imp fun t l => by
    filter_upwards [l, x₃ () R] with i l q z m using (q.2 z m).trans (l _ (subset_closure (x₁ i)) z m)⟩
  exact k _ b fun y m => ⟨_, .of_forall fun i => ⟨𝕜, (isLinear_taylorAlong (isFn_point (r y m)) _).isFn (x₂ i ())⟩, N y m,
    .of_forall fun i _ => coeff_taylorAlong_point (r y m) (x₂ i ())⟩

end SteinbergRankThree.Lam
