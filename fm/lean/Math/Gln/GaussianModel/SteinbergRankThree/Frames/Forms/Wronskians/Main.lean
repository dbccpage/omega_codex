import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.PoincareSeries
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Casimir.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Plateau
import Gln.GaussianModel.SteinbergRankThree.Frames.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.GenericTranslates

noncomputable section

namespace SteinbergRankThree.Lam
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter Topology MeasureTheory Extension Stars SteinbergRankThree.Lam.Wronskian

theorem Wronskian.plateau_share {G : HaarGroup} {t a b : ℝ} (p : 0 < t) (l : a < b) (m : ℕ) :
    ∀ᶠ ψ : Profile G in plateau G t, a * ψ.area ^ m ≤ b * (volume.real {u | ψ u = t} * t ^ 2) ^ m := by
  filter_upwards [((tendsto_area_plateau (G := G) (t := t)).pow m |>.const_mul a).eventually_lt
    (((tendsto_share_plateau.mul_const (t ^ 2)).pow m).const_mul b) (by rw [one_mul]; gcongr)] with ψ h
  rw [div_mul_eq_mul_div, div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc] at h
  contrapose! h; gcongr

variable [Datum] {σ : Scale} {K Ω : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction 𝔾 P]
  {S₀ : Surface K 𝔾 Point} {S : Surface Ω 𝔾 P} {e : S₀.Ext S} {v : S.Var} (L : Label K Hs Γ G) (o : 1 ∈ L.window) (lam : S₀.frames = frames K)
  (under : e.Under v)
include o lam under

theorem Label.exists_wronskians : ∃ M > (0 : ℝ), ∀ h > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ {t u w : ℝ}, 0 < t → m * (M * t) ≤ u → M * t ≤ w →
    ∀ᶠ ψ in plateau 𝔾 t, ∀ᶠ α in Maass.thin 𝔾, ∃ W ∈ v.frames, ∃ U : Option (Fin m) → Frame Ω 𝔾 P, W.width = rate * (u + m * (w + t / 3)) ∧ S.Fits W α ∧
      (∀ a, U a ∈ v.frames ∧ S.Fits (U a) (a.elim α fun _ => ψ) ∧ (U a).width = rate * a.elim (u + 12 * (h * m * t)) fun _ => w) ∧
        Into v.const (12 * (2 * h)) (v.pad W α) (∏ a, v.pad (U a) (a.elim α fun _ => ψ)) := by
  obtain ⟨M, a, b, c⟩ := ((eventually_ge_atTop (12 : ℝ)).and ((eventually_ge_atTop (extensionWidthCost 1 * 2 : ℝ)).and (eventually_ge_atTop (S₀.bound / rate)))).exists
  refine ⟨M, by positivity, fun h p => ?_⟩
  filter_upwards [eventually_slow σ Casimir.hasRows p, eventually_ge_atTop 1] with m R n t u w z hu hw
  obtain ⟨R⟩ := R t z
  have pos : 0 < M * t := by positivity
  have lu : M * t ≤ u := (le_mul_of_one_le_left pos.le (mod_cast n)).trans hu
  have wide {x : ℝ} (p : 0 ≤ x) : ∀ a : Option (Fin m), M * t ≤ a.elim (u + x) fun _ => w := Option.rec (le_add_of_le_of_nonneg lu p) fun _ => hw
  have w₁ := wide (x := ∑ _ : Fin m, (w + t / 3)) (Finset.sum_nonneg fun _ _ => by linarith)
  have w₂ := wide (x := 12 * (h * m * t)) (by positivity)
  obtain ⟨L, s, s', T, U, o, x, y⟩ := exists_products L o (fun a => pos.trans_le (w₁ a)) fun a => pos.trans_le (w₂ a)
  obtain ⟨V, k, f⟩ := R.exists_spreads (ε := 2 * h) (by positivity) p.le (by grw [← hu, ← b]; simp [mul_assoc]) (by grw [← hw, ← b, mul_assoc])
    (fun i => by grw [a, w₁ i]) o x y
  filter_upwards [plateau_bounds, plateau_support (inter_mem k S₀.nhd_mem), plateau_share z (show 1 - 2 * h < 1 - h by linarith) m] with ψ b sψ share
  filter_upwards [thin_ne_zero, thin_le z, thin_support (inter_mem k S₀.nhd_mem)] with α n l sα
  let A (a : Option (Fin m)) := a.elim α fun _ => ψ
  have small : ∀ a, tsupport (A a) ⊆ V ∩ S₀.nhd := Option.rec sα fun _ => sψ
  have thin : ∀ a u, A a u ≤ t := Option.rec l fun _ => b.2
  obtain ⟨f, i⟩ := f A (fun a => (small a).trans Set.inter_subset_left) thin (by simpa [A] using share)
  have fits {w s T} (x : IsProduct (L := L) w s T) (l : ∀ a, M * t ≤ w a) (a) : S₀.Fits (T a) (A a) :=
    ⟨lam ▸ x.mem a, (small a).trans Set.inter_subset_right, by
      have := rate_pos; have := S₀.bound_pos
      grw [x.width, ← l, show (A a).peak ≤ t from ciSup_le (thin a), ← mul_assoc, ← (div_le_iff₀' rate_pos).1 c]⟩
  exact ⟨_, under.frames (fits x w₁ none).mem, fun a => e.frame (U a), by simp [e.width_eq (fits x w₁ _).mem, x.width, mul_add], e.fits (fits x w₁ none),
    fun a => ⟨under.frames (fits y w₂ a).mem, e.fits (fits y w₂ a), (e.width_eq (fits y w₂ a).mem).trans (y.width a)⟩,
    i.into under (fits x w₁) (fits y w₂) (Option.rec n fun _ => b.1) x.disjoint y.disjoint
      (by simp only [jets, Finset.prod_mul_distrib, x.unit, y.unit]) (by positivity)⟩

theorem Label.hasWronskians (c : v.Corrects) : v.HasWronskians (rate / 3) := by
  obtain ⟨M, m, H⟩ := L.exists_wronskians o lam under
  have r := rate_pos
  refine ⟨rate * (M + 1), by positivity, fun h p => ?_⟩
  obtain ⟨μ, E⟩ : ∃ μ, rate * μ = min h (rate / 3) := ⟨_, mul_div_cancel₀ _ r.ne'⟩
  have μ₀ : 0 < μ := pos_of_mul_pos_right (E ▸ by positivity) r.le
  have μ₁ : μ ≤ 1 := by nlinarith [min_le_right h (rate / 3)]
  obtain ⟨k, z, l⟩ := exists_between (show 0 < min (h / 48) (μ / 12) by positivity)
  obtain ⟨l, l'⟩ := lt_min_iff.1 l
  obtain ⟨b, b₀, rfl⟩ : ∃ b > 0, 2 * b + 12 * k = μ := ⟨(μ - 12 * k) / 2, by linarith, by ring⟩
  filter_upwards [H k z, eventually_gt_atTop 0] with m H n t w w' q hw hw'
  obtain ⟨w, rfl⟩ : ∃ x, rate * x = w := ⟨_, mul_div_cancel₀ _ r.ne'⟩
  obtain ⟨w', rfl⟩ : ∃ x, rate * x = w' := ⟨_, mul_div_cancel₀ _ r.ne'⟩
  rw [mul_assoc, mul_le_mul_iff_right₀ r] at hw hw'
  have mt : 0 < m * t := by positivity
  filter_upwards [H (u := w' - (b + 12 * k) * (m * t)) (w := w - b * t) q (by nlinarith) (by nlinarith)] with ψ H
  filter_upwards [H] with α ⟨W, a, U, width, fits, u, i⟩ ε ε' X Y x y
  refine ⟨(x.over.pow m).mul y.over, y.ne_zero, fun δ d => ⟨W, a, by rw [width, ← E]; ring, fits, ?_⟩⟩
  obtain ⟨η, s, small⟩ := exists_pos_mul_lt p (4 * (m + 1))
  have step {ε w X} (a) (x : v.Has ε w (Option.elim a α fun _ => ψ) X) (l : (U a).width < w) :
      Into v.const (η + (ε + η)) (v.pad (U a) (a.elim α fun _ => ψ)) X :=
    let ⟨T, m, e, _, i⟩ := x.into _ (lt_add_of_pos_right _ s); (c.widen (u a).1 m (u a).2.1 x.ne_zero (e ▸ l) η s).trans i
  have j := (Into.prod (s := .univ) fun j _ => step (some j) x ((u _).2.2.trans_lt (mul_lt_mul_of_pos_left (sub_lt_self _ (by positivity)) r))).mul
    (step none y ((u _).2.2.trans_lt (mul_lt_mul_of_pos_left (by simp only [Option.elim]; linarith [mul_pos b₀ mt]) r)))
  rw [Fintype.prod_option, mul_comm (v.pad ..)] at i
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at j
  exact (i.trans j).mono (by linarith)

omit under in
theorem _root_.SteinbergRankThree.Surface.AtGeneric.hasWronskians (X : S₀.AtGeneric) (c : X.v.Corrects) : X.v.HasWronskians (rate / 3) :=
  L.hasWronskians (e := X.e.comp (.ofFull S₀)) o lam ⟨X.const_eq.ge, fun m => by rw [X.frames_eq, X.image_eq]; exact ⟨_, S₀.subset_full m, rfl⟩⟩ c

end SteinbergRankThree.Lam
