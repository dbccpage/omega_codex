import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.StrongNormOfTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.RankExtension
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.EvenSites

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Strong
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Filter Topology Set
open Transport hiding along
open Robustness.Hodge (Under HasDeepSizeBound thinOf)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Tests.Space (polar)
open FormsAsCovers.Tests.Filtration (of_mem)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {R : Type} [Ring R] [BigLength R] {E F : (Y.all.axes H).Mod R}
  {b g h h' k : Deg H} {a c m r K : ℝ} {ω : ℝ → ℝ} {κ : Robustness.Ranks.Kind (Y.all.deg H)} {n₀ : ℕ} {ζ : ℝ}
open Robustness.Ranks (Kind Stage IsDeep IsDeepTest)

variable (κ h g n₀) in
def Sees : Prop := ∀ n ≥ n₀, ∃ z ∈ Y.all.deg H ((n : ℝ)⁻¹ • (h - g)), ∀ x ∈ injective Y H, x ∈ Y.all.deg H ((n : ℝ)⁻¹ • g) → z * x ∈ κ.U ∧ x * z ∈ κ.U

variable (Y) in
theorem exists_injective (n : g ∈ (Y.all.rich H).nef) : ∃ z ∈ injective Y H, z ∈ Y.all.deg H g :=
  let ⟨_, mem, u⟩ := Y.exists_central (U := g.1) (by exact n); ⟨_, ⟨_, _, mem, u, rfl⟩, of_mem ..⟩

theorem Holds.sees (o : Holds (X := X) h k r) (e : κ.U = injective Y H) : Sees (r • k) h κ 0 := fun n _ =>
  let ⟨z, i, m⟩ := exists_injective Y ((Y.all.rich H).nef.smul_mem (show 0 ≤ (n : ℝ)⁻¹ by positivity) o.rest)
  ⟨z, m, fun _ j _ => e ▸ ⟨mul_mem_injective i j, mul_mem_injective j i⟩⟩

theorem Sees.thin_le (s : Sees (r • k) h κ n₀) (o : Holds (X := X) h k r) {n : ℕ} (big : max n₀ 2 ≤ n) (l : Dom (Y.all.rich H) (((n : ℝ)⁻¹ * r) • k) g) :
    thin (injective Y H) h g E ≤ (1 + cost d 1) ^ 2 * thin κ.U h ((n : ℝ)⁻¹ • h) E := by
  obtain ⟨z, m, mul⟩ := s n (le_of_max_le_left big)
  have := cost_twist_constant_pos d 1; have p : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have dom : Dom (Y.all.rich H) ((1 : ℝ) • h) ((n : ℝ)⁻¹ • (h - r • k)) :=
    ((Dom.of_nef (A := Y.all.rich H) o.rest ((sub_sub_cancel h _).symm ▸ (Y.all.rich H).nef.smul_mem o.pos.le o.low)).smul p).of_le o.nef n.cast_inv_le_one
  grw [thin_le_of_dom o.nef l (o.dom p (.refl l.nef)) (by rw [one_div]; gcongr; exact mod_cast le_of_max_le_right big), sq, mul_assoc, mul_smul,
    show (n : ℝ)⁻¹ • h = (n : ℝ)⁻¹ • r • k + (n : ℝ)⁻¹ • (h - r • k) by module]
  gcongr
  generalize (n : ℝ)⁻¹ • (h - r • k) = a at m dom; generalize (n : ℝ)⁻¹ • r • k = g at mul
  refine thin_le_of (mul_nonneg (by positivity) (thin_nonneg ..)) fun s u n => ?_
  grw [one_add_mul, ← thin_tw o.nef dom.neg]
  refine le_trans ?_ (add_le_add (loss_le_thin (mul s u n).1 (add_comm a g ▸ SetLike.mul_mem_graded m n)) (loss_le_thin (mul s u n).2 (SetLike.mul_mem_graded n m)))
  simp only [loss_eq_sum, ← Finset.sum_add_distrib, lossAt_tw, ← add_assoc, add_neg_cancel_right]
  exact Finset.sum_le_sum fun _ _ => lossAt_factor (by simpa) (by simpa)

theorem tendsto_inv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop

theorem Sees.thick (s : Sees (r • k) h κ n₀) (o : Holds (X := X) h k r) (am : IsAmple (Y.all.rich H) k) (has : κ.Has h E) : Thick E h := by
  refine thick_iff.2 (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_)
  obtain ⟨n, big, le⟩ := ((eventually_ge_atTop (max n₀ 2)).and (((has.thick.comp tendsto_inv).const_mul ((1 + cost d 1) ^ 2)).eventually_le_const (by simpa using p))).exists
  have : 0 < n := by omega
  filter_upwards [(tendsto_inv_nhdsGT_zero.atTop_mul_const (r := (n : ℝ)⁻¹ * r) (mul_pos (by positivity) o.pos)).eventually (am.eventually h), eventually_mem_nhdsWithin] with θ l (q : 0 < θ)
  replace l := l.smul q.le
  rw [smul_smul, mul_inv_cancel_left₀ q.ne'] at l
  simpa [abs_of_nonneg (show 0 ≤ thinOf h θ E from thin_nonneg ..)] using (s.thin_le o big l).trans le

variable {𝒯 : Deg H → Set (Test H)} {U : P → ℝ} {𝒟 : Set (P → ℝ)} {ι : Type} {Y : ι → X.Over} {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)]
  {h : ι → Deg H} {κ : ∀ i, Kind ((Y i).all.deg H)} {E : ∀ i, ((Y i).all.axes H).Mod (R i)}

variable (b U h κ) in
structure AreLong (l : Filter ι) : Prop where
  base : IsConvex b.1
  out : ∃ r > 0, ∃ (n₀ : _) (N : ι → ℝ), Tendsto N l atTop ∧ ∀ᶠ i in l, Holds (X := X) (h i) (polar H + N i • b) r ∧ IsConvex ((h i).1 - U) ∧ Sees (r • (polar H + N i • b)) (h i) (κ i) n₀

theorem HasNorm.deep (norm : HasNorm X 𝒯 U 𝒟 b a) {l} (long : AreLong b U h κ l) {μ : ι → ℝ} (has : ∀ᶠ i in l, (κ i).Has (h i) (E i))
    (small : ∀ ε > 0, ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ i in l, (κ i).gauge (h i) θ (E i) ≤ ε * μ i) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ i in l, IsAnnihilatedByEquations 𝒟 (E i) → ∀ τ ∈ 𝒯 (h i), |τ (E i).obj.chi| ≤ a * size (h i) (E i) + ε * μ i := by
  obtain ⟨nb, r, r0, n₀, N, lim, all⟩ := long
  obtain ⟨x, bounded, (x0 : 0 < x)⟩ := ((small 1 one_pos).and eventually_mem_nhdsWithin).exists
  have := cost_twist_constant_pos d 1
  choose M big thin using fun j : ℕ => ((eventually_ge_atTop (max n₀ 2)).and (tendsto_inv.eventually (small ((j + 1 : ℝ)⁻¹ / x / (1 + cost d 1) ^ 2) (by positivity)))).exists
  have M0 (j) : 0 < M j := by have := big j; omega
  obtain ⟨ζ, le, (ζ0 : 0 < ζ)⟩ := ((norm r r0 (ω := fun η => (M ⌈η⁻¹⌉₊ : ℝ)⁻¹ * r) (fun η _ => by have := M0 ⌈η⁻¹⌉₊; positivity) (ε * x) (by positivity)).and eventually_mem_nhdsWithin).exists
  filter_upwards [lim.eventually (le.and (eventually_ge_atTop 0)), all, has, bounded, (finite_Iic ⌈ζ⁻¹⌉₊).eventually_all.2 fun j _ => thin j]
    with i ⟨le, N0⟩ ⟨o, inside, sees⟩ has bounded thin on τ admits
  have sz := size_nonneg (h i) (E i)
  replace bounded : size (h i) (E i) ≤ μ i / x := (le_div_iff₀' x0).2 ((le_add_of_nonneg_left (thin_nonneg ..)).trans (bounded.trans_eq (one_mul _)))
  refine (le o inside ⟨sees.thick o (IsAmple.polar.add ((X.self.all.rich H).nef.smul_mem (x := b) N0 nb)) has, bounded, fun η p z θ m => ?_⟩ on τ admits).trans_eq (by field_simp)
  have := sz.trans bounded
  refine (sees.thin_le o (big _) (.of_abs o.low ((abs_of_pos m.1).trans_le m.2))).trans ((mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (by positivity)).trans (thin ⌈η⁻¹⌉₊ (mem_Iic.2 (by gcongr)))) (by positivity)).trans ?_)
  exact le_of_eq_of_le (by field_simp) (mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ p ((Nat.le_ceil _).trans (lt_add_one _).le)) this)

variable [NeZero d] {am : ∀ i, IsAmple ((Y i).all.rich H) (h i)} {𝒰 : Ultrafilter ι} {τ : ι → Test H}

variable (R am κ) in
noncomputable abbrev stage (i : ι) : Stage d := ⟨⟨(Y i).all.rich H, ⟨R i⟩⟩, Frame.moves (Y i) H, h i, am i, κ i⟩

theorem HasNorm.isDeep (norm : HasNorm X 𝒯 U 𝒟 b a) (long : AreLong b U h κ 𝒰) (deep : IsDeep (L := stage R κ am) 𝒰 E) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ i in 𝒰, IsAnnihilatedByEquations 𝒟 (E i) → ∀ τ ∈ 𝒯 (h i), |τ (E i).obj.chi| ≤ a * size (h i) (E i) + ε := by
  simpa only [mul_one] using norm.deep (E := E) (μ := fun _ => 1) long ((deep 1 one_pos).exists.choose_spec.mono fun _ => And.left)
    (fun δ p => (deep δ p).mono fun _ k => k.mono fun _ l => l.2.trans_eq (mul_one _).symm) ε0

theorem HasNorm.isDeepTest (norm : HasNorm X 𝒯 U ∅ b a) (l : |c| * a ≤ 1) (long : AreLong b U h κ 𝒰) (admits : ∀ᶠ i in 𝒰, τ i ∈ 𝒯 (h i)) :
    IsDeepTest (L := stage R κ am) 𝒰 fun i E => c * τ i E.obj.chi := by
  refine ⟨.of_forall fun i _ _ _ e _ _ _ => ?_, fun E deep ε p => ?_⟩
  · rw [← mul_add, ← map_add]; exact congrArg (c * τ i ·) (funext fun a => chi_additive _ _ a e)
  obtain ⟨δ, q, lt⟩ := exists_pos_mul_lt p |c|
  filter_upwards [norm.isDeep long deep q, admits] with i le admits
  grw [abs_mul, le (by simp [IsAnnihilatedByEquations]) _ admits, mul_add, lt, ← mul_assoc, l, one_mul]; exact size_nonneg ..

end FormsAsCovers.Summit.Strong
