import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.Surjectivity
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Extension.DecayingWeights

noncomputable section

namespace SteinbergRankThree.Lam.Twists
open GaussianFoundations Maass RankTwoForms Half Filter Topology Finset Wronskian Extension
open scoped NNReal Pointwise

abbrev Two := Option Unit

abbrev leaf : Two := some ()

abbrev pair {α : Type*} (a b : α) : Two → α := (·.elim a fun _ => b)

def rect {α : Type*} (V W : Set α) : Set (Two → α) := {g | g none ∈ V ∧ g leaf ∈ W}

theorem pi_eq_rect {α : Type*} (Z : Two → Set α) : Set.univ.pi Z = rect (Z none) (Z leaf) := by ext; simp [rect, Option.forall, Unique.forall_iff]

theorem measurable_rect {α : Type*} [MeasurableSpace α] {V W : Set α} (v : MeasurableSet V) (w : MeasurableSet W) : MeasurableSet (rect V W) :=
  (measurable_pi_apply none v).inter (measurable_pi_apply leaf w)

theorem rect_inter {α : Type*} (V W V' W' : Set α) : rect V W ∩ rect V' W' = rect (V ∩ V') (W ∩ W') := Set.ext fun _ => and_and_and_comm

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {t : ℝ} {y : Hs}

structure Small where
  W : Set G
  V : Set Gt
  Δ : Set (GL (Fin 3) ℚ_[ℓ])
  y : Hs
  mem : y ∈ region Hs 0
  compact : IsCompact W
  W_mem : W ∈ 𝓝 1
  V_mem : V ∈ 𝓝 1
  covered : V ⊆ onLeaf 1 '' W
  distant : Distant Δ
  far {g g' u u' δ} : g ∈ W → g' ∈ W → u ∈ V → u' ∈ V → u' * u⁻¹ = shift g g' δ → δ ≠ 1 → unitMat δ ∈ Δ
  apart {γ : Γ} {g} : g ∈ W → γ • g ∈ W → γ ≠ 1 → ∀ z ∈ region Hs 0, γ • z ∉ region Hs 6

theorem exists_small {Y : Set G} (h : Y ∈ 𝓝 1) : ∃ S : Small, S.W ⊆ Y := by
  obtain ⟨N, n, far⟩ := exists_distant
  obtain ⟨Δ, D, far⟩ := far 1
  obtain ⟨V, v, div⟩ := exists_nhds_split_inv (inter_mem n (eventually_far ((ℓ ^ 0 * ℓ ^ 6) ^ 2 + 1)))
  obtain ⟨W, w, l, c⟩ := local_compact_nhds (inter_mem h (G.isOpenEmbedding_toGt.continuous.tendsto' 1 1 (map_one _) (inter_mem n v)))
  obtain ⟨y, m⟩ := exists_vertex
  refine ⟨⟨W, V ∩ onLeaf 1 '' W, Δ, y, m, c, w, inter_mem v (by simpa [onLeaf] using (isOpenEmbedding_onLeaf 1).image_mem_nhds.2 w), Set.inter_subset_right, D,
    fun {g g' u u' δ} a b p q e => far g g' δ (by simpa using (l a).2.1) (by simpa using (l b).2.1) (e ▸ div_eq_mul_inv u' u ▸ (div _ q.1 _ p.1).1),
    fun {γ g} a b e z p q => ?_⟩, fun _ m => (l m).1⟩
  refine ((div _ (l b).2.2 _ (l a).2.2).2 1 γ (by simp [Γ.smul_G]) (by simpa) z).not_gt (lt_of_le_of_lt ?_ (lt_add_one _))
  grw [spread_le_height, ← Γ.smul_eq_unitMat, mem_region_iff_height.1 p, mem_region_iff_height.1 q]

theorem Small.unitMat_mem_of_smul_mem (S : Small) {γ : Γ} {g} (a : g ∈ S.W) (b : γ • g ∈ S.W) (n : γ ≠ 1) : unitMat γ ∈ S.Δ :=
  S.far a b (mem_of_mem_nhds S.V_mem) (mem_of_mem_nhds S.V_mem) (by simp [shift, Γ.smul_G]) (by simpa)

theorem Small.measurable (S : Small) : MeasurableSet S.W := S.compact.measurableSet

theorem onto_of_apart {ι : Type} [Fintype ι] [DecidableEq ι] {L : Label K (ι → Hs) (ι → Γ) (ι → G)} {w : ι → ℝ} {Z} (two : Fintype.card ι = 2)
    (m : y ∈ region Hs 0) (p : 0 < t) (l : ∀ a, 12 * t ≤ w a) (s : Z ⊆ L.window) (n : MeasurableSet Z)
    (k : ∀ γ : ι → Γ, γ ≠ 1 → ∀ g ∈ Z, γ • g ∈ Z → ∀ z ∈ region (ι → Hs) 0, γ • z ∉ region _ 6) (u) :
    ∃ s ∈ L.sections (bundle w), L.only Z (box L.toCuts (fun _ => y) (fun _ => t) s) = L.only Z (box L.toCuts (fun _ => y) (fun _ => t) u) := by
  let τ (i : σ) (z : ι → Hs) := ∏ a, ‖decayingWeightFunction (z a)‖₊ ^ expo (w a / 2) i * (ℓ * (ℓ * height (z a)) ^ expo t i)
  have le : ∀ᶠ i in σ.𝒰, ∀ z, τ i z * height z ^ expo t i ≤ size (∑ _ : ι, 2 * t) i * ∏ a, canon (z a) ^ expo (w a) i := by
    filter_upwards [pow_exponent_le_size (σ := σ) (s := t) (t := 1.5 * t) (by positivity) (by linarith), mul_size_le (σ := σ) ℓ (show 1.5 * t < 2 * t by linarith),
      eventually_all.2 fun a => eventually_exponent_nat_mul 2 (w a / 2), eventually_all.2 fun a => scaledExponent_mono (l a), eventually_exponent_nat_mul 12 t] with i k₀ k e l f z
    grw [height_le_prod z, size_sum, ← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
    gcongr 1 with a
    simp only [Nat.cast_ofNat, mul_div_cancel₀ _ (two_ne_zero' ℝ)] at e f
    grw [e a, ← k, ← k₀, ← spike_mul_height (z a) (n := 2 * expo t i) (by linarith [l a, e a])]; exact le_of_eq (by ring)
  have d : (bundle w).Decays fun i (_ : ι → G) => τ i :=
    decays_bundle (.pi (ρ := fun a i _ z => ‖decayingWeightFunction z‖₊ ^ expo (w a / 2) i * (ℓ * (ℓ * height z) ^ expo t i)) fun a => by ordinary) p _ le
  have P : (bundle w).Patches (fun _ : Unit => Z) (fun _ => region _ 0) 1 (fun _ => τ) t :=
    ⟨p, fun _ => n, fun _ => ⟨0, le_rfl⟩, fun _ => ⟨0, by simp⟩, fun _ => d, fun {γ} _ _ e ⟨x, a, b⟩ => by
      have keep : (bundle w).Keeps (piWeight fun a => metric (σ := σ) (w a)) := .pi fun _ => keeps_metric _
      filter_upwards [le, keep γ, size_le_pow_exponent (σ := σ) (s := 5 * t) (t := (6 : ℕ) * t) (by push_cast; linarith), eventually_exponent_nat_mul 6 t] with i le keep big six z m
      have far := (not_le.1 (mt mem_region_iff_height.2 (k γ⁻¹ (by simpa) _ b (by simpa) z m))).le
      replace keep : ‖bundle w γ i z‖₊ * ∏ a, canon ((γ⁻¹ • z) a) ^ expo (w a) i = 1 :=
        (keep 1 z).trans (by simp [piWeight, metric, fun a => canon_of_mem_region (mem_region_pi.1 m a)])
      refine le_of_mul_le_mul_right (a := size (5 * t) i) (le_trans (b := size (∑ _ : ι, 2 * t) i) ?_ ?_) (size_pos ..)
      · grw [big, six, pow_mul, far, mul_assoc, le, mul_left_comm, keep, mul_one]
      · simp [← size_add, two]; linarith⟩
  refine (P.onto (L := L) (fun _ => s) (fun _ => isOper_taylorBox (fun _ => y) fun _ => t) (fun _ => ?_) fun _ => u).imp fun _ h => ⟨h.1, h.2 ()⟩
  filter_upwards [(isOper_taylorBox (σ := σ) (fun _ : ι => y) fun _ => t).eventually, Coef.eventually_has y] with 𝕜 T Y R
  filter_upwards [T.1, taylorBox_outer (fun _ : ι => y) fun _ => t] with i T E f b
  let θ (a z) := decayingWeightFunction z ^ expo (w a / 2) i
  have A (a) : IsFn 𝕜 (θ a) := by unfold θ; is_fn
  have B (a) : IsFn 𝕜 (θ⁻¹ a) := by change IsFn 𝕜 fun z => (decayingWeightFunction z ^ _)⁻¹; is_fn
  have C {f} (h : IsFn 𝕜 f) : IsFn 𝕜 (outer θ⁻¹ * f) := (isFn_outer B).mul h
  have D {f} (h : IsFn 𝕜 f) : IsFn 𝕜 (outer θ * _) := (isFn_outer A).mul (T.isFn (C h))
  refine ⟨_, ⟨D b.1, fun z _ => ?_⟩, ?_, by simp⟩
  · have := onFactors_le (A := fun _ : ι => taylorPoly (expo t i) y) (fun _ _ l => isLinear_taylorPoly (fun v => l (Y v)) _) (Y := fun _ => region Hs 0)
      (Z := fun a => {z a}) (C := fun a => (ℓ * height (z a)) ^ expo t i) ?_ (D := 1) ⟨C b.1, fun x r => by
        simpa [outer, θ, fun a => nnnorm_spike (r a trivial)] using b.2 x (mem_region_pi.2 (r · trivial))⟩ fun _ => rfl
    · grw [Pi.mul_apply, nnnorm_mul, taylorBox, this, mul_one, outer, nnnorm_prod, ← prod_mul_distrib]; simp only [θ, nnnorm_pow]; rfl
    rintro a 𝕜 f b _ rfl
    refine (taylorPoly_le_pow b m (one_le_mul one_lt_ell.le (one_le_height (z a))) ?_ _).trans_eq (one_mul _)
    grw [zero_add, pow_one]; gcongr
    exact pi_nnnorm_le_iff.2 fun v => by
      grw [Pi.sub_apply, sub_eq_add_neg, IsUltrametricDist.nnnorm_add_le_max, nnnorm_neg, coord_le_height, coord_le_height, mem_region_iff_height.1 m]; simp
  have M (f g : ι → Hs → Cl) : outer f * outer g = outer (f * g) := by ext; simp [outer, prod_mul_distrib]
  refine outer_induction (f := f) b.1 (fun c m f h => ?_) fun f g a b p q => by rw [mul_add, T.add (C a) (C b), mul_add, T.add (D a) (D b), T.add a b, p, q]
  replace h (a) := (h a).mono (bot_le (a := 𝕜))
  have o := isFn_outer h
  have F (a) : IsFn 𝕜 ((θ⁻¹ * f) a) := (B a).mul (h a)
  rw [mul_smul_comm, T.smul m (C o), mul_smul_comm, T.smul m (D o), T.smul m o, M, E _ _ F, M, E _ _ h,
    E 𝕜 (θ * _) fun a => (A a).mul ((isLinear_taylorPoly Y _).isFn (F a))]
  congr! 3 with a
  exact (taylorPoly_mul (A a) (F a) _ _).trans (congrArg _ (by ext; simp [θ]))

variable {L : Label K (Two → Hs) (Two → Γ) (Two → G)} {F e : L.Fun} {w : Two → ℝ} {j : Cocycle σ (Two → Hs) (Two → Γ)} (S : Small)

abbrev Small.box (L : Label K (Two → Hs) (Two → Γ) (Two → G)) (a b : ℝ) : L.End := Wronskian.box L.toCuts (fun _ => S.y) (pair a b)

theorem Small.fills (p : 0 < t) (l : ∀ a, 12 * t ≤ w a) (o : rect S.W S.W ⊆ L.window) (T : L.Source (bundle w)) :
    Fills L.toCuts (rect S.W S.W) (S.box L t t) T.sec := fun u => by
  obtain ⟨s, m, h⟩ := onto_of_apart (by simp) S.mem p l o (measurable_rect S.measurable S.measurable) (fun γ n g a b z p q => by
    obtain ⟨i, n⟩ := Function.ne_iff.1 n
    rw [← pi_eq_rect fun _ => S.W] at a b
    exact S.apart (a i trivial) (b i trivial) n _ (mem_region_pi.1 p i) (mem_region_pi.1 q i)) u
  exact ⟨.op (T.code s), by simpa only [← map_smul, T.code_smul_sec m, Small.box, show pair t t = fun _ => t by ext (_ | _) <;> rfl] using h⟩

theorem fills_mul {Z y τ θ} (h : Fills L.toCuts Z (box L.toCuts y τ) e) (a : IsMult θ) (b : IsMult θ⁻¹) (n : ∀ i z, θ i z ≠ 0) :
    Fills L.toCuts Z (box L.toCuts y τ) (L.mul θ e) := fun u => (h (L.mul θ⁻¹ u)).imp fun c h => by
  simp only [← map_smul] at h ⊢
  rw [← box_mul a, only_box, L.only_mul _ a, h, ← L.only_mul _ a, ← only_box, box_mul a, ← Module.End.mul_apply (L.mul θ), ← L.mul_mul a b]
  simp [show ∀ i, θ i * (θ i)⁻¹ = 1 from fun i => by ext; simp [n]]

structure Small.IsTerm (j : Cocycle σ (Two → Hs) (Two → Γ)) (t : ℝ) (F : L.Fun) : Prop where
  decays : L.Decays j F
  other {γ} : γ ∈ S.Δ → L.along leaf (γ • · none) (2 * t) F = 0

namespace Small.IsTerm
variable {S}

theorem smul (h : S.IsTerm j t F) (c : (Bop K)ᵐᵒᵖ) : S.IsTerm j t (c • F) := ⟨h.1.smul c, fun m => by rw [map_smul, h.2 m, smul_zero]⟩

theorem «only» (h : S.IsTerm j t F) {Z} (m : MeasurableSet Z) : S.IsTerm j t (L.only Z F) :=
  ⟨decays_only h.1 m, fun k => by rw [Cuts.along, ← L.only_app _ (by ordinary), ← Cuts.along, h.2 k, map_zero]⟩

theorem sum {α : Type*} {s : Finset α} {F : α → L.Fun} (h : ∀ a ∈ s, S.IsTerm j t (F a)) : S.IsTerm j t (∑ a ∈ s, F a) :=
  ⟨by simpa only [Label.Decays, map_sum] using summable_sum fun a m => (h a m).1, fun k => by rw [map_sum]; exact sum_eq_zero fun a m => (h a m).2 k⟩

theorem near (h : S.IsTerm j t F) (p : 0 ≤ t) {U} (n : U ∈ 𝓝 (0 : L.Fun)) : ∀ᶠ V in (𝓝 (1 : G)).smallSets, MeasurableSet V → ∃ r ∈ U,
    S.box L t t (L.only (rect V S.W) (L.series j (L.only (rect V S.W) F)) - r) = S.box L t t (L.only (rect V S.W) F) := by
  classical
  obtain ⟨⟨R, c⟩, -, l⟩ := L.hasBasis_ball.mem_iff.1 n
  filter_upwards [eventually_smallSets_return_of_cofinite Hs (1 : G) ((Set.Finite.image (· none) (Jets.summable_iff.1 h.1 R c)).eventually_cofinite_notMem)] with V k v
  have m := measurable_rect v S.measurable
  have s := (decays_only h.1 m).hasSum.map (L.only (rect V S.W)) (L.continuous_only _)
  simp only [Function.comp_def, L.act_only _ m, L.only_only m (L.measurable_smul m _)] at s
  refine ⟨_, l (tsum_mem (AddSubgroup.isClosed_of_isOpen _ (AddSubgroup.isOpen_of_mem_nhds _ (L.ball_mem_nhds R c))) fun γ => ?_),
    (((s.sub (s.summable.indicator {γ | γ none ≠ 1}).hasSum).map (S.box L t t) (Jets.continuous_app (isOper_taylorBox ..))).unique
      (hasSum_single 1 fun γ n => ?_)).trans (by simp [Label.act_one, L.only_only, m])⟩
  all_goals
    obtain e | ⟨_, a, x, b, rfl⟩ := (rect V S.W ∩ γ • rect V S.W).eq_empty_or_nonempty
    · simp [Set.indicator, e]
    by_cases o : γ none = 1
  · simp [o]
  · simpa [o] using only_mem_ball (by_contra fun n => k _ o ⟨_, b.1, a.1⟩ ⟨γ, n, rfl⟩) _
  · have d := S.unitMat_mem_of_smul_mem (γ := (γ leaf)⁻¹) a.2 (by simpa using b.2) (inv_ne_one.2 fun e => n (funext (Option.rec o fun _ => e)))
    have : S.box L t t (L.act j γ F) = 0 := by
      rw [← box_act, ← box_mul_graph (y := γ⁻¹ • _) (a := none) (b := leaf) nofun (γ := unitMat ((γ leaf)⁻¹ : Γ)) (by simp [o, Γ.smul_eq_unitMat])
        (Option.rec p fun _ => p) (two_mul t).ge, Module.End.mul_apply, h.2 d]; simp
    simp [o, ← only_box, this]
  · simp [o]

theorem fills (h : S.IsTerm j t F) (p : 0 ≤ t) (f : Fills L.toCuts (rect S.W S.W) (S.box L t t) e) : ∀ᶠ V in (𝓝 (1 : G)).smallSets, MeasurableSet V →
    Fills L.toCuts (rect V S.W) (S.box L t t) (L.series j (L.only (rect V S.W) F) + (e - F)) := by
  filter_upwards [h.near p (f.eventually (isProjection_taylorBox _ (Option.rec p fun _ => p))), eventually_smallSets_subset.2 S.W_mem] with V k l v u
  obtain ⟨r, f, k⟩ := k v
  have m := measurable_rect v S.measurable
  refine (Fills.mono f (measurable_rect S.measurable S.measurable) m (fun _ h => ⟨l h.1, h.2⟩) u).imp fun a q => (congrArg _ ?_).trans q
  replace k := congrArg (L.only (rect V S.W)) k
  simp only [map_sub, ← only_box, L.only_only m m, Set.inter_self] at k
  simp only [← Wronskian.box.eq_1, map_add, map_sub, ← k]; abel

end Small.IsTerm
end SteinbergRankThree.Lam.Twists
