import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.SmoothedSubsheaves
import Gln.GaussianModel.Foundations.Ultralimits.Diagonal

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Stages
open Lin.Sub Filter Topology
open scoped NNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι κ : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [Finite ι] [Finite κ] [FiniteDimensional ℝ U] {V : Type} [AddCommGroup V] [Module ℝ V]
  [ShiftRightModule c.spectrum V] [FiniteDimensional ℝ V] (W : Stages c U I) (𝒰 : Ultrafilter I) (u : ShiftEquivariantMap V U) (P : Mixture V) (P₀ : Mixture U) (q : Form V)

variable (ι) in
def Restricts : Prop := ∃ C ≥ 0, ∀ᶠ n in 𝒰, ∀ δ : ℝ≥0, 0 < δ → δ ≤ 1 → ∀ (X : (W n).J → L.Sub ι) (s b : ℝ) (e e' : (W n).J → ℝ), 0 ≤ s → 0 < b →
  (∀ j, (W n j).Fin (X j)) → (let N j := (W n j).Nearly (.map u P + δ • P₀) (X j); ∀ j, N j 0 (e j) ∧ N j s (e' j) ∧ N j b 0) →
    ∀ x, b * (W n).price (u x) X (b * q x) ≤ C * (s * (W n).sum e + b * (W n).sum e' + 1) * q x

def Tight (X Y : W.Family ι) (b η : ℝ) : Prop :=
  W.Fin Y ∧ ∀ᶠ n in 𝒰, b * (W n).dist (Y n) (X n) ≤ η ∧ ∀ x, (W n).price (u x) (Y n) (b * q x) ≤ η * q x

variable {W 𝒰 u P P₀ q} {X : W.Family ι} {B η : ℝ}

theorem Neutral.exists_le_ht (h : W.Neutral 𝒰) (ι : Type) [Finite ι] :
    ∃ g : Form U, (∀ x, 0 ≤ g x) ∧ ∀ᶠ n in 𝒰, ∀ X : (W n).J → L.Sub ι, (∀ j, (W n j).Fin (X j)) → ∀ x, -g x ≤ (W n).ht x X := by
  obtain ⟨g, p⟩ := Form.exists_posDef U
  refine ⟨(Nat.card ι : ℝ) • g, fun x => mul_nonneg (by positivity) (p.nonneg x), (h.defect g p).mono fun n d X f x => ?_⟩
  grw [Form.smul_apply, ← d x]; gather_sums; exact (W n).sum_le fun j => (f j).le_ht x

theorem Restricts.exists_tight (r : W.Restricts ι 𝒰 u P P₀ q) (h : W.Neutral 𝒰) (pos : P₀.Positive (forms U)) (d : q.PosDef) (f : W.Fin X)
    (l : ∀ᶠ n in 𝒰, (W n).mix (.map u P) (X n) ≤ B) (p : 0 < η) : ∀ᶠ b in atTop, ∃ Y, W.Tight 𝒰 u q X Y b η := by
  obtain ⟨C, hC, r⟩ := r
  obtain ⟨g, hg, low⟩ := h.exists_le_ht ι
  have small n : ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧ δ * (W n).mix P₀ (X n) ≤ 1 := by
    refine ⟨(1 + ‖(W n).mix P₀ (X n)‖₊)⁻¹, by positivity, inv_le_one_of_one_le₀ (by simp), ?_⟩
    push_cast; rw [inv_mul_le_one₀ (by positivity)]; linarith [Real.le_norm_self ((W n).mix P₀ (X n))]
  choose δ δ₀ δ₁ δX using small
  let Q n : Mixture U := .map u P + δ n • P₀
  choose Y fin sm using fun b : ℝ≥0 => f.exists_smooths (Q := Q) (fun n => (pos.smul (δ₀ n)).add_left _) b.coe_nonneg
  let m (b : ℝ≥0) n j := (W n j).mix (Q n) (Y b n j) + b * dist (Y b n j) (X n j)
  let M b n := (W n).sum (m b n)
  have eq b n : M b n = (W n).mix (Q n) (Y b n) + b * (W n).dist (Y b n) (X n) := by rw [Stage.mix_eq]; gather_sums; rfl
  have le {A} (a : W.Fin A) b n : M b n ≤ (W n).mix (Q n) (A n) + b * (W n).dist (A n) (X n) := by
    rw [Stage.mix_eq]; gather_sums; exact (W n).sum_le fun j => (sm b n j).le (a.piece n j)
  have mix n (A : _ → L.Sub ι) : (W n).mix (Q n) A = (W n).mix (.map u P) A + δ n * (W n).mix P₀ A := by simp [Stage.mix, Q]
  have up : ∀ᶠ n in 𝒰, ∀ b, M b n ≤ B + 1 := l.mono fun n l b => by grw [le f, mix, l, δX]; simp
  obtain ⟨D, down⟩ : ∃ D, ∀ᶠ n in 𝒰, -D ≤ M 0 n := by
    refine ⟨(Mixture.map u P).eval g + P₀.eval g, low.mono fun n low => ?_⟩
    have k R : -Mixture.eval R g ≤ (W n).mix R (Y 0 n) := R.eval_fun_neg g ▸ R.eval_mono (low _ ((fin 0).piece n))
    grw [eq, mix, ← k, ← k]; push_cast
    linarith [mul_le_of_le_one_left (P₀.eval_nonneg hg) (NNReal.coe_le_one.2 (δ₁ n))]
  obtain ⟨θ, hθ, θη⟩ := exists_pos_mul_lt p (2 * C + 2)
  obtain ⟨s, flat⟩ : ∃ s, ∀ b, ∀ᶠ n in 𝒰, M b n ≤ M s n + θ := by
    by_contra! k
    have grow (i : ℕ) : ∃ b, ∀ᶠ n in 𝒰, i * θ - D ≤ M b n := by
      induction i with
      | zero => exact ⟨0, by simpa using down⟩
      | succ i ih =>
        obtain ⟨s, ih⟩ := ih
        exact (k s).imp fun b k => (Eventually.and k ih).mono fun n k => by push_cast; linarith [k.1, k.2]
    obtain ⟨i, hi⟩ := exists_nat_gt ((B + 1 + D) / θ)
    obtain ⟨b, k⟩ := grow i
    obtain ⟨n, k, up⟩ := (k.and up).exists
    linarith [up b, (div_lt_iff₀ hθ).1 hi]
  filter_upwards [eventually_gt_atTop (2 * s : ℝ), eventually_ge_atTop ((s * (B + 1 + D) + 1) / θ)] with b bs big
  have b₀ : 0 < b := by linarith [s.coe_nonneg]
  lift b to ℝ≥0 using b₀.le
  refine ⟨Y b, fin b, ?_⟩
  filter_upwards [flat b, up, down, r] with n flat up down r
  constructor
  · nlinarith [le (fin b) s n, eq b n, (W n).dist_nonneg (Y b n) (X n), mul_nonneg hC hθ.le]
  intro x
  have k := r _ (δ₀ n) (δ₁ n) (Y b n) s b (fun j => m b n j - m 0 n j) (fun j => m b n j - m s n j) s.2 b₀ ((fin b).piece n) (fun j =>
    ⟨(sm 0 n j).nearly le_rfl b.2 _, (sm s n j).nearly s.2 (by linarith [s.coe_nonneg]) _, by simpa using (sm b n j).nearly b.2 le_rfl (Y b n j)⟩) x
  rw [Stage.sum_sub, Stage.sum_sub] at k
  have e : s * (M b n - M 0 n) + b * (M b n - M s n) + 1 ≤ 2 * b * θ := by
    linear_combination (s : ℝ) * up b + (s : ℝ) * down + (b : ℝ) * flat + (div_le_iff₀ hθ).1 big
  have := d.nonneg x
  refine le_of_mul_le_mul_left ?_ b₀
  linear_combination k + C * q x * e + b * q x * θη.le + 2 * b * q x * hθ.le

variable [Unbounded (𝒰 : Filter I)]

theorem Neutral.exists_least (h : W.Neutral 𝒰) (f : W.Fin X) {Q : Mixture U} (l : ∀ᶠ n in 𝒰, (W n).mix Q (X n) ≤ B) :
    ∃ Y, W.Fin Y ∧ Tendsto (fun n => (W n).dist (Y n) (X n)) 𝒰 (𝓝 0) ∧
      ∀ η > 0, ∃ δ > 0, ∀ A, W.Fin A → ∀ᶠ n in 𝒰, (W n).dist (A n) (X n) ≤ δ → (W n).mix Q (Y n) ≤ (W n).mix Q (A n) + η := by
  let T := {A : W.Family ι // W.Fin A}
  have : Nonempty T := ⟨X, f⟩
  let S := {r | ∀ δ > 0, ∀ᶠ n in 𝒰, ∃ A : T, (W n).dist (A.1 n) (X n) ≤ δ ∧ (W n).mix Q (A.1 n) ≤ r}
  have ne : S.Nonempty := ⟨B, fun δ p => l.mono fun n l => ⟨⟨X, f⟩, by simpa using p.le, l⟩⟩
  obtain ⟨g, -, low⟩ := h.exists_le_ht ι
  have bdd : BddBelow S := ⟨Q.eval fun x => -g x, fun r m =>
    let ⟨n, ⟨A, _, l⟩, low⟩ := ((m 1 one_pos).and low).exists; (Q.eval_mono (low _ (A.2.piece n))).trans l⟩
  obtain ⟨Y, k⟩ := exists_diagonal_pos (l := (𝒰 : Filter I)) (A := fun _ => T)
    (p := fun ε n A => (W n).dist (A.1 n) (X n) ≤ ε ∧ (W n).mix Q (A.1 n) ≤ sInf S + ε)
    (fun ε p => let ⟨r, m, l⟩ := Real.lt_sInf_add_pos ne p; (m ε p).mono fun n k => k.imp fun _ k => ⟨k.1, k.2.trans l.le⟩)
    fun _ l k => ⟨k.1.trans l, by linarith [k.2]⟩
  refine ⟨fun n => (Y n).1 n, Fin.splice (fun A : T => A.2) Y, Metric.tendsto_nhds.2 fun ε p => (k _ (half_pos p)).mono fun n k => ?_, fun η p => ?_⟩
  · rw [dist_zero_right, Real.norm_of_nonneg (Stage.dist_nonneg ..)]; linarith [k.1]
  have out : sInf S - η / 2 ∉ S := fun m => by linarith [csInf_le bdd m]
  change ¬∀ δ > 0, _ at out
  push Not at out
  obtain ⟨δ, d, out⟩ := out
  exact ⟨δ, d, fun A a => (Eventually.and out (k _ (half_pos p))).mono fun n k l => by linarith [k.1 ⟨A, a⟩ l, k.2.2]⟩

theorem Restricts.exists_best (r : W.Restricts ι 𝒰 u P P₀ q) (h : W.Neutral 𝒰) (pos : P.Positive (forms V)) (pos₀ : P₀.Positive (forms U)) (d : q.PosDef)
    (f : W.Fin X) (l : ∀ᶠ n in 𝒰, (W n).mix (.map u P) (X n) ≤ B) : ∃ Y, W.Fin Y ∧ Tendsto (fun n => (W n).dist (Y n) (X n)) 𝒰 (𝓝 0) ∧
      ∀ ε > 0, ∃ b ≥ 0, ∀ᶠ n in 𝒰, ∀ x, (W n).price (u x) (Y n) (b * q x) ≤ ε * q x := by
  obtain ⟨Y, y, t, least⟩ := h.exists_least f l
  refine ⟨Y, y, t, fun ε p => ?_⟩
  obtain ⟨C, hC, bound⟩ := pos.uniform_bound d
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt p (2 * C * (1 + 3 * P.eval q))
  obtain ⟨δ, hδ, least⟩ := least η hη
  obtain ⟨b, ⟨A, a, tight⟩, big⟩ := ((r.exists_tight h pos₀ d f l hη).and (eventually_ge_atTop (η / δ))).exists
  have b₀ : 0 < b := (div_pos hη hδ).trans_le big
  refine ⟨b, b₀.le, ?_⟩
  filter_upwards [tight, least A a, (t.const_mul b).eventually_le_const (u := η) (by simpa)] with n ⟨near, price⟩ least t x
  have least := least (le_of_mul_le_mul_left (near.trans ((div_le_iff₀ hδ).1 big)) b₀)
  have cost x : (W n).price (u x) (A n) (b * q x) + b * q x * (W n).dist (A n) (Y n) ≤ 3 * η * q x := by
    have k := (W n).dist_triangle (A n) (X n) (Y n)
    rw [(W n).dist_comm (X n)] at k
    have := d.nonneg x
    linear_combination price x + q x * (near + t + b * k)
  let g := Form.comap u ((W n).htForm (Y n) - (W n).htForm (A n)) + (3 * η) • q
  have e : ⇑g = fun x => (W n).ht (u x) (Y n) - (W n).ht (u x) (A n) + 3 * η * q x := funext fun x => by simp [g, y.htForm_apply, a.htForm_apply]
  have k := bound g (fun x => by simp only [e]; linarith [cost x, a.price_height_le_add_stageDegreeExcess y n (u x) (b * q x)]) x
  simp only [e, Mixture.eval_fun_add, Mixture.eval_fun_sub, Mixture.eval_const_mul] at k
  simp only [Stage.mix, Mixture.eval_map] at least
  have := d.nonneg x
  linear_combination y.price_stageDegreeExcess_le a n (u x) (mul_nonneg b₀.le this) + 2 * cost x + 2 * k + 2 * C * q x * least + q x * small.le +
    2 * b * q x * (W n).dist_comm (Y n) (A n)

end GaussianFoundations.Points.Construction.Flat.Stages
