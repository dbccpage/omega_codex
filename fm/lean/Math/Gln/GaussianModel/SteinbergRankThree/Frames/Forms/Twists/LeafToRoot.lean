import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Twists.RootToLeaf
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Twists.Shear

noncomputable section

namespace SteinbergRankThree.Lam.Twists
open GaussianFoundations Maass RankTwoForms Half Filter Topology Function Wronskian Extension
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {L : Label K (Two → Hs) (Two → Γ) (Two → G)} (S : Small)
  {t τ u w w' δ : ℝ} {s : L.Fun} {χ θ : σ → (Two → Hs) → Cl} {β ψ : Profile 𝔾}

theorem along_mul_congr (a : IsMult χ) (b : IsMult θ) (n : IsNull fun i => taylorAlong (expo t i) leaf (· none) (χ i - θ i)) (s) :
    L.along leaf (· none) t (L.mul χ s - L.mul θ s) = 0 := by
  have O := isOper_taylorAlong (σ := σ) (P := fun _ : Two => Hs) (𝕜 := ⊥) (a := leaf) (.expo t) (isFn_apply none)
  have d : IsMult fun i => χ i - θ i := a.sub b
  have k : L.along leaf (· none) t * L.mul (fun i => χ i - θ i) = L.along leaf (· none) t * L.mul fun i => taylorAlong (expo t i) leaf (· none) (χ i - θ i) := by
    have A := IsOper.id.mul_left d
    have B := IsOper.id.mul_left (O.isMult d)
    obtain ⟨𝕜, h⟩ := d.isFn
    refine (L.app_comp O A).symm.trans ((L.app_congr (O.comp A) (O.comp B) (h.mono fun i h f k => ?_)).trans (L.app_comp O B))
    simpa only [Pi.mul_def, mul_comm (f _)] using (taylorAlong_mul (a := leaf) (φ := (· none)) (by simp) (k.mono bot_le) h (expo t i)).symm
  rw [← LinearMap.sub_apply, ← L.mul_sub' a b, ← Module.End.mul_apply, k, L.mul_eq_of_null (g := fun i => χ i - χ i) (O.isMult d) (a.sub a) (by simpa), L.mul_sub' a a]; simp

variable (L) in
theorem Small.exists_cutoff (p : 0 < t) (l : extensionWidthCost 2 * (2 * t) ≤ u) : ∃ χ θ : σ → (Two → Hs) → Cl, IsMult χ ∧ IsMult θ ∧ IsMult θ⁻¹ ∧ (∀ i z, θ i z ≠ 0) ∧
    (∀ s, L.along leaf (· none) (2 * t) (L.mul χ s - L.mul θ s) = 0) ∧ ∀ R, ∀ᶠ i in σ.𝒰, ∀ z ∈ region (Two → Hs) R,
      ‖χ i z‖₊ ≤ (‖decayingWeightFunction (z none)‖₊ ^ 9) ^ expo t i * moved 2 S.Δ none {leaf} (2 * t) u (fun _ => u) i z := by
  have U : 0 ≤ u := le_trans (by positivity) l
  have n : Nef ⊥ fun z : Two → Hs => ‖decayingWeightFunction (z none)‖₊ ^ 9 := (isFn_spike.comp (isFn_apply none)).nef.pow 9
  let θ (i : σ) (z : Two → Hs) := (decayingWeightFunction (z none) ^ 9) ^ expo t i * decayingWeightFunction (z none) ^ expo u i
  have b : IsMult θ := by unfold θ; ordinary
  obtain ⟨χ, h, null⟩ := (extends_star (k := 2) (a := none) (B := [leaf].toFinset) (t := 2 * t) (u := u) (v := fun _ => u) S.distant (by simp) (by positivity)
    (by simpa) (fun _ _ => l) fun R => .power (n R) (.expo t)).sequence (f := θ) (by simp) fun R => (scaledExponent_add U U).mono fun i e =>
      ⟨by unfold θ; is_fn, fun z _ => by
        simp only [θ, nnnorm_mul, nnnorm_pow, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.sum_singleton, e, ← two_mul (expo u i), pow_mul]
        gcongr _ * ?_ ^ _; exact spike_le _⟩
  have a : IsMult χ := ⟨⟨⊥, (h 0).mono fun _ h => h.1⟩, fun R => (((n.isWeight.power (.expo t)).mul (isWeight_moved ..)).le R (1 : G)).imp fun _ k =>
    (k.and (h R)).mono fun _ k z m => (k.2.2 z m).trans (k.1 z m)⟩
  have v : IsFn ⊥ fun z : Two → Hs => (decayingWeightFunction (z none))⁻¹ := isInv_spike.isFn.comp (isFn_apply none)
  exact ⟨χ, θ, a, b, by simpa only [θ, Pi.inv_def, mul_inv, ← inv_pow] using ((v.pow 9).isMult_pow (.expo t)).mul (v.isMult_pow (.expo (σ := σ) u)), by simp [θ],
    along_mul_congr a b null, fun R => (h R).mono fun _ h => h.2⟩

theorem Small.isTerm_upper (p : 0 < t) (U : 0 ≤ u) (W : 0 ≤ w) (W' : 0 ≤ w') (m : s ∈ L.sections (bundle (pair w w'))) (o : τ ≤ t) (x : IsMult χ)
    (h : ∀ R, ∀ᶠ i in σ.𝒰, ∀ z ∈ region (Two → Hs) R, ‖χ i z‖₊ ≤ (‖decayingWeightFunction (z none)‖₊ ^ 9) ^ expo t i * moved 2 S.Δ none {leaf} (2 * t) u (fun _ => u) i z) :
    S.IsTerm (bundle (pair (w + w' + u + 18 * t) u)) t (L.mul χ (sheared L.toCuts S.y τ s)) := by
  have N := IsMetric.pi (P := fun _ => Hs) fun a : Two => isMetric_metric (σ := σ) (pair w w' a)
  obtain ⟨a, l⟩ := L.exists_le_of_mem m N (.pi fun _ => keeps_metric _)
  let ρ (i : σ) (_ : Two → G) (z : Two → Hs) := size a i * (canon (z none) ^ expo w i * canon (z none) ^ expo w' i) * (2 * height z ^ 2) ^ expo t i
  have c := (nef_eval ⊥ (none : Two)).isWeight (σ := σ) (H := Two → G)
  have r : IsWeight ρ := by unfold ρ; ordinary
  have n := r.mul (((isFn_spike.comp (isFn_apply (𝕜 := ⊥) (none : Two))).nef.pow 9).isWeight.power (.expo t))
  replace l : L.Le (sheared L.toCuts S.y τ s) ρ := l.app ((IsMetric.size a).mul N).1 (isOper_sheared ..) <| .of_forall fun 𝕜 R ε e =>
    ⟨R, (scaledExponent_mono o).mono fun i o _ _ f k z m => by
      have H := (height_pi_le (z := z)).1 le_rfl
      refine le_mul_of_one_le_of_le (one_le_size.2 e.le) (shear_le (φ := fun z => z) (φ' := fun _ => S.y) (z := z) k.1 (fun y e => ?_) (H.2 none)
        ((mem_region_iff_height.1 S.mem).trans (by simp)) (H.2 leaf) o)
      exact (k.2 _ (update_mem_region m (mem_region_iff_height.2 (height_congr e ▸ mem_region_iff_height.1 (mem_region_pi.1 m none))))).trans_eq
        (by simp [piWeight, metric, canon_congr e])⟩
  replace l : L.Le _ fun i g z => ρ i g z * (‖decayingWeightFunction (z none)‖₊ ^ 9) ^ expo t i * moved 2 S.Δ none {leaf} (2 * t) u (fun _ => u) i z :=
    (l.mul r x).mono fun R => (h R).mono fun i h g _ z m => by grw [h z m]; exact le_of_eq (by ring)
  unfold ρ at l n
  refine ⟨L.decays_of_le l (decays_bundle (n.mul (isWeight_moved ..)) p (a + extensionWidthCost 2 * (2 * t) + 2 * t) ?_),
    fun k => S.distant.along_eq_zero nofun (Finset.mem_singleton_self _) k n l⟩
  filter_upwards [scaledExponent_add W W', scaledExponent_add (add_nonneg W W') U, scaledExponent_add (s := w + w' + u) (t := 18 * t) (by positivity) (by positivity), eventually_exponent_nat_mul 18 t,
    eventually_exponent_nat_mul 2 t, pow_exponent_le_size (σ := σ) (s := t) (t := 2 * t) (by positivity) (by linarith)] with i e₁ e₂ e₃ e₄ e₅ k z
  push_cast at e₄ e₅
  have := spread_pos (z none) (z leaf)
  simp only [moved, Finset.prod_singleton, Fintype.prod_option, Fintype.prod_unique, pair, Option.elim, e₁, e₂, e₃, e₄, e₅, size_add, pow_add]
  grw [height_le_pair z none, otherGap_le_one, ← k, ← show (2 : ℝ≥0) ≤ ℓ from mod_cast (Fact.out : ℓ.Prime).two_le,
    show 18 * expo t i = 2 * (3 * (3 * expo t i)) by ring, ← spike_mul_height (z none) le_rfl, div_pow]
  exact (le_mul_of_one_le_right' (one_le_pow₀ (n := expo t i) (one_le_spread (z none) (z leaf)))).trans_eq (by field_simp; ring)

theorem upper_mem {x x' y V Z} (o : IsMult χ) (k : s ∈ cells L (fun _ => x) β ψ) (v : MeasurableSet V) (m : MeasurableSet Z)
    (h : 0 < τ → ∀ g ∈ V, ∀ g' ∈ Z, ∀ u, 0 < β (onLeaf u g) → β (onLeaf u g) + τ ≤ ψ (onLeaf u g')) :
    L.only (rect V Z) (L.mul χ (sheared L.toCuts y τ s)) ∈ cells L (pair x x') β ψ := mem_boxKer.2 fun Y y a c => by
  rw [← only_box, pi_eq_rect, L.only_only (measurable_rect (c _).1 (c _).1) (measurable_rect v m), rect_inter]
  obtain e | ⟨g, n⟩ := (rect (Y none ∩ V) (Y leaf ∩ Z)).eq_empty_or_nonempty
  · rw [e, L.only_empty]; rfl
  obtain z | z := le_or_gt (a none) 0
  · rw [← box_mul_at none z, L.along_of_nonpos le_rfl]; simp
  obtain p | p := le_or_gt τ 0
  · rw [← sheared_mul_graph, L.along_of_nonpos p]; simp
  obtain ⟨M, u, e, r⟩ := c none
  rw [← box_mul o, ← box_sheared _ (b := pair (a none) (a none + τ)) z.le p.le le_rfl le_rfl, only_box, L.only_mul _ o, only_box, only_sheared]
  erw [← pi_eq_rect (pair (Y none ∩ V) (Y leaf ∩ Z)), mem_boxKer.1 k]
  · simp
  rintro (_ | _)
  exacts [⟨M.inter v, u, e, fun g m => r g m.1⟩,
    ⟨(c _).1.inter m, u, e, fun g' m => (add_le_add_left (r _ n.1.1) τ).trans (h p _ n.1.2 g' m.2 u (z.trans_le (r _ n.1.1)))⟩]

theorem exists_margin (ψ : Profile 𝔾) (p : 0 < δ) : ∃ N ∈ 𝓝 (1 : G), ∀ᶠ β : Profile 𝔾 in thin 𝔾, ∀ g ∈ N, ∀ g' u, 0 < β (onLeaf u g) →
    0 < ψ.lower δ (onLeaf 1 g') → β (onLeaf u g) + ψ.lower δ (onLeaf 1 g') ≤ ψ (onLeaf u g') := by
  have c := ψ.continuous
  have : ∀ᶠ u : 𝔾 in 𝓝 1, ∀ a ∈ tsupport ψ, ψ a < ψ (a * u) + δ / 2 := IsCompact.eventually_forall_of_forall_eventually ψ.hasCompactSupport fun a _ =>
    (isOpen_lt (f := fun p : 𝔾 × 𝔾 => ψ p.2) (g := fun p => ψ (p.2 * p.1) + δ / 2) (by fun_prop) (by fun_prop)).mem_nhds (by simpa)
  obtain ⟨V, v, h⟩ := exists_nhds_one_split this
  refine ⟨_, G.isOpenEmbedding_toGt.continuous.tendsto' 1 1 (map_one _) v, ?_⟩
  filter_upwards [thin_support v, tendsto_peak_thin.eventually (ge_mem_nhds (half_pos p))] with β small low g m g' u a b
  replace b : δ < ψ (onLeaf 1 g') := And.left (by simpa using b)
  have e : onLeaf 1 g' * (G.toGt g * onLeaf u g) = onLeaf u g' := by simp [onLeaf]
  have := (h _ m _ (small (subset_closure a.ne')) _ (subset_closure (p.trans b).ne')).trans_eq (congrArg (ψ · + δ / 2) e)
  rw [show ψ.lower δ (onLeaf 1 g') = ψ (onLeaf 1 g') - δ by simp [b.le, p.le]]
  linarith [β.le_peak (onLeaf u g)]

end SteinbergRankThree.Lam.Twists
