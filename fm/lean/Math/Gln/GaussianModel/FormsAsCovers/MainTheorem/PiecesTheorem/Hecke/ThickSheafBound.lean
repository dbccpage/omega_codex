import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.ImagesCokernels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FixedThickness
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Hecke
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Set Transport
open Grand.Limit (Divisors IsConvex)
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {Y : X.Over} {h : Deg H} {ω : ℝ → ℝ} {C c m : ℝ} {E A : Y.Cx H}

theorem tendsto_modulus (l : Tendsto ω (𝓝[>] 0) (𝓝 0)) : Tendsto (fun x => ω x + x) (𝓝[>] 0) (𝓝 0) := by
  simpa using l.add (tendsto_id.mono_left nhdsWithin_le_nhds)

theorem share_modulus {σ} (s : IsShare σ E A h C c (Y.all.rich H)) (pos : 0 ≤ c) (n : h ∈ (Y.all.rich H).nef) (k : HasModulus h ω m E) :
    HasModulus h (fun x => ω x + x) (c * m) A := by
  refine ⟨by grw [s.size_le, k.size], fun x o => ?_⟩
  have := o.1; have := size_nonneg h E; have := thin_nonneg (injective Y H) h (x • h) E
  trans c * (thinAt h x E + x * size h E)
  · exact thin_le_of (by positivity) fun y u m => by grw [s.loss_le y o.1.le o.2 (.refl ((Y.all.rich H).nef.smul_mem o.1.le n)), loss_le_thin u m]
  · grw [k.thin x o, k.size]; linarith

theorem share_thick {σ} (s : IsShare σ E A h C c (Y.all.rich H)) (pos : 0 ≤ c) (am : IsAmple (Y.all.rich H) h) (t : IsThick E) : IsThick A := by
  have := size_nonneg h E
  have k := share_modulus (ω := (thinAt h · E)) (m := size h E + 1) s pos am.nef ⟨by linarith, fun x _ => le_mul_of_one_le_left (thin_nonneg ..) (by linarith)⟩
  exact (isThick_iff am).2 <| squeeze_zero' (.of_forall fun _ => thin_nonneg ..) (eventually_of_mem (Ioc_mem_nhdsGT one_pos) k.thin)
    (by simpa using (tendsto_modulus (t.tendsto am.nef)).const_mul _)

theorem exists_modulus (l : Tendsto ω (𝓝[>] 0) (𝓝 0)) : ∃ ω', Tendsto ω' (𝓝[>] 0) (𝓝 0) ∧ ∀ ⦃ι : Type⦄ [Fintype ι] ⦃Y : ι → X.Over⦄ ⦃F : ∀ i, (Y i).Cx H⦄
    ⦃a : ι → ℝ⦄ ⦃h : Deg H⦄ ⦃m⦄, IsConvex h.1 → (∀ i, 0 < a i) → ∑ i, a i * size h (F i) ≤ m → (∀ x ∈ Ioc (0 : ℝ) 1, ∑ i, a i * thinAt h (x / 4) (F i) ≤ m * ω x) →
      ∃ μ : ι → ℝ, (∀ i, HasModulus h ω' (μ i) (F i)) ∧ ∑ i, a i * μ i ≤ 3 * m := by
  choose θ small mem using fun k : ℕ => ((l.eventually_le_const (show 0 < (2⁻¹ ^ k / 2 ^ k : ℝ) by positivity)).and (Ioc_mem_nhdsGT one_pos)).exists
  have c0 := cost_twist_constant_pos d 1
  let g (x : ℝ) (k : ℕ) : ℝ := if x ≤ θ k / 4 then 2⁻¹ ^ k else 1
  have g0 (x k) : 0 ≤ g x k := by unfold g; positivity
  refine ⟨fun x => (1 + cost d 1) * ⨅ k, g x k, ?_, fun ι _ Y F a h m n pos size thin => ?_⟩
  · rw [← congrArg 𝓝 (mul_zero (1 + cost d 1))]
    refine .const_mul _ (tendsto_order.2 ⟨fun _ l => .of_forall fun x => l.trans_le (le_ciInf (g0 x)), fun ε p => ?_⟩)
    obtain ⟨k, l⟩ := exists_pow_lt_of_lt_one p two_inv_lt_one
    filter_upwards [Ioc_mem_nhdsGT (div_pos (mem k).1 four_pos)] with x o
    exact (ciInf_le ⟨0, forall_mem_range.2 (g0 x)⟩ k).trans_lt (by simpa only [g, o.2, ↓reduceIte])
  have t0 (i k) : 0 ≤ 2 ^ k * thinAt h (θ k / 4) (F i) := mul_nonneg (by positivity) (thin_nonneg ..)
  have m0 := (Finset.sum_nonneg fun i _ => mul_nonneg (pos i).le (size_nonneg h (F i))).trans size
  have le (k) : ∑ i, a i * (2 ^ k * thinAt h (θ k / 4) (F i)) ≤ m * 2⁻¹ ^ k := by
    simp only [mul_left_comm (a _), ← Finset.mul_sum]; grw [thin _ (mem k), small]; exact le_of_eq (by field_simp)
  have geo := (hasSum_geometric_of_lt_one (r := 2⁻¹) (by simp) two_inv_lt_one).mul_left m
  have sum (i) : Summable fun k => 2 ^ k * thinAt h (θ k / 4) (F i) := (summable_mul_left_iff (pos i).ne').1 <|
    geo.summable.of_nonneg_of_le (fun k => mul_nonneg (pos i).le (t0 i k)) fun k =>
      (Finset.single_le_sum (fun i _ => mul_nonneg (pos i).le (t0 i k)) (Finset.mem_univ i)).trans (le k)
  refine ⟨fun i => Transport.size h (F i) + ∑' k, 2 ^ k * thinAt h (θ k / 4) (F i), fun i => ?_, ?_⟩
  · have s0 := size_nonneg h (F i); have := tsum_nonneg (L := .unconditional ℕ) (t0 i)
    refine ⟨by linarith, fun x o => ?_⟩
    rw [← mul_assoc, Real.mul_iInf_of_nonneg (by positivity)]
    refine le_ciInf fun k => ?_
    dsimp only [g]; split <;> rename_i e
    · grw [← s0, ← (sum i).le_tsum k fun k _ => t0 i k, thinAt_mono n e (by linarith [(mem k).2, o.1])]
      exact le_of_eq (by rw [inv_pow]; field_simp; ring)
    · grw [← this, thinAt, thin_le_size (A := (Y i).all.rich H) (K := 1) n (.of_abs n (by rw [abs_of_pos o.1]; exact o.2))]; linarith
  · simp only [mul_add, Finset.sum_add_distrib]
    linarith [hasSum_le le (hasSum_sum fun i _ => (sum i).hasSum.mul_left (a i)) geo]

theorem exists_splits (l : Tendsto ω (𝓝[>] 0) (𝓝 0)) : ∃ ω', Tendsto ω' (𝓝[>] 0) (𝓝 0) ∧ ∀ ⦃Y : X.Over⦄ ⦃A : Y.Cx H⦄ ⦃t : Test H⦄ ⦃D⦄ ⦃h W : Deg H⦄ ⦃c m a b θ : ℝ⦄,
    IsConvex h.1 → 0 ≤ c → 0 ≤ a → 0 ≤ b → θ ∈ Ioc 0 1 → 0 ≤ W.1 → Dom (Y.all.rich H) (θ • h) W → Splits D h 2 c A → HasModulus h ω m A →
    (∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄ ⦃m⦄, IsFine D ((2 : ℝ) • h) E → HasModulus ((2 : ℝ) • h) ω' m E →
      |value t E| ≤ a * m + b * (along ((2 : ℝ) • h) W E + θ * size ((2 : ℝ) • h) E)) →
    |value t A| ≤ 3 * cost d 2 * c * (a * m + b * (along h W A + θ * size h A)) := by
  obtain ⟨ω', lim, k⟩ := exists_modulus (X := X) (H := H) (tendsto_modulus l)
  refine ⟨ω', lim, fun Y A t D h W c m a b θ nef c0 a0 b0 o W0 dom ⟨n, Y', F, w, fine, chi, size, thin, al⟩ mod bound => ?_⟩
  have := cost_twist_constant_pos d 2; have := o.1
  have two (Y : X.Over) : Dom (Y.all.rich H) ((2 : ℝ) • h) ((2 : ℝ) • h) := .refl (Divisors.smul_mem two_pos.le nef)
  have sub (f : Fin n → ℝ) : ∑ i : {i // w i ≠ 0}, |w i| * f i = ∑ i, |w i| * f i :=
    Fintype.sum_of_injective _ Subtype.val_injective _ _ (by simp +contextual) fun _ => rfl
  have up {f g : Fin n → ℝ} {x} (l : ∀ i, f i ≤ cost d 2 * g i) (s : ∑ i, |w i| * g i ≤ x) : ∑ i : {i // w i ≠ 0}, |w i| * f i ≤ cost d 2 * x := by
    grw [sub, ← s, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => by grw [l, mul_left_comm]
  replace size := up (fun i => size_le (A := (Y' i).all.rich H) nef (two _) (F i)) size
  replace al := up (fun i => loss_le (A := (Y' i).all.rich H) nef (two _) _ _ (F i)) (al θ o W W0 dom)
  obtain ⟨μ, mods, total⟩ := k (F := fun i : {i // w i ≠ 0} => F i) (a := (|w ·|)) (h := (2 : ℝ) • h) (m := cost d 2 * (c * m)) (two Y).nef
    (fun i => abs_pos.2 i.2) (by grw [← mod.size]; exact size) fun x o => by
      have := o.1
      refine (up (f := fun i => thinAt ((2 : ℝ) • h) (x / 4) (F i)) (fun i => ?_) (thin x o)).trans (by grw [mod.thin x o, mod.size]; linarith)
      rw [thinAt, show (x / 4) • (2 : ℝ) • h = (x / 2) • h by module]
      exact thin_le (A := (Y' i).all.rich H) nef (two _) ..
  have : |value t A| ≤ ∑ i : {i // w i ≠ 0}, |w i| * |value t (F i)| := by
    rw [sub fun i => |value t (F i)|, value, show A.obj.chi = ∑ i, w i • (F i).obj.chi by ext; simp [chi], map_sum]
    simpa using Finset.abs_sum_le_sum_abs (fun i => w i * value t (F i)) .univ
  grw [this, Finset.sum_le_sum fun (i : {i // w i ≠ 0}) _ => mul_le_mul_of_nonneg_left (bound (fine i) (mods i)) (abs_nonneg (w i))]
  simp only [mul_add, mul_left_comm |w _|, Finset.sum_add_distrib, ← Finset.mul_sum]
  grw [total, al, size]
  have := loss_nonneg h W (Y.all.of W 1) A; have := size_nonneg h A
  linarith [show 0 ≤ b * cost d 2 * c * (2 * along h W A + θ * Transport.size h A) by positivity]

end FormsAsCovers.Summit.Hecke
