import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Exponents
import Gln.GaussianModel.RankTwo.Congruence.Rows.MarkedPoints.LatticeLaws
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Filter Topology Finset MeasureTheory
open ValuedField hiding move
open Lin.Sub (mem_relImage mem_relPreimage)
open scoped Classical

section
variable {K : Lin} [Tensor K] [ValuedField K] {α : Type} {R : K.Sub (Unit ⊕ Unit)} {Θ : ℝ}

theorem Line.length_relImage_le (X : Line K α) {n S} {Y Y' : K.Mod Unit} {Z Z' : α → K.Mod Unit} (r : On X.sitesᶜ R) (o : ∀ a, Lies X.sitesᶜ (Z a))
    (w : ∀ a, ball 0 ≲ Z a) (y : Lies X.sitesᶜ Y) (v : Y ≲ ball 0) (h : Y' ≤ (sub R).relImage Y) (k : ∀ a, (sub R).relImage (Z a) ≤ Z' a) :
    X.length n Y' Z' S ≤ X.length n Y Z S := by
  have i : sub (X.P n) ⊓ Y ≲ _ := (inf_le_right.trans_within v).trans (X.within_inf w S)
  refine (len_mono ?_ (Finset.le_inf fun a m => ?_) (Within.rfl.relImage i)).trans (len_relImage_le (sub R) _ _ i)
  · have := X.on_P n
    grw [h, ← lat_mul, ← lat_mul, mul_eq_smul, smul_relImage]; exact inf_le_left
  · have := X.on_E a; have := X.lies_jets a
    have e := smul_relImage (I := X.jets a) (Y := Z a) (R := R)
    rw [show span (X.jets a) = ⊤ by simp [Line.jets], ← mul_eq_smul, ← mul_eq_smul, X.jets_mul a (o a) (w a), Line.jets, sup_mul_eq] at e
    grw [Finset.inf_le m, ← k a]
    exact (le_inf le_rfl (by simp)).trans (e.ge.trans (sup_le_sup (by simp [twist_zero]) (by simp)))

theorem len_lat_sup_twist (C B : K.Sub Unit) (z : 0 ≤ Θ) : len (lat C) (twist Θ (lat C) ⊔ sub B) = Θ * exc C B := by
  have k := len_twist_eq_fibreRank (lat C ⊔ sub B) z
  rw [lat_sup_sub, len_sup_of_le (by simp)] at k
  simpa using k

structure IsChart (R : K.Sub (Unit ⊕ Unit)) : Prop where
  onto : ball 0 ≲ (sub R).relImage (ball 0)
  bounded : lat (R.map .fst) ≲ (sub R).relPreimage (ball 0)

theorem IsChart.exists_pair (h : IsChart R) {S} (r : On S R) (z : 0 ≤ Θ) {k : ℝ} (p : 0 < k) : ∃ j > 0, ∃ (t : ℝ) (Y Y' : K.Mod Unit), Y' ≤ Y ∧ Y ≤ ball 0 ∧ Lies S Y ∧
    Lies S Y' ∧ ball t ≤ (sub R).relImage Y ∧ ∀ B, On S B → ∃ Z, Lies S Z ∧ ball 0 ≲ Z ∧ (sub R).relImage Z ≤ modulo (t + Θ) (R.relImage B) ∧ ∀ θ,
      len Y (Y' ⊔ modulo θ B) ≤ Θ * (exc (R.map .fst) B - excMod k (R.relPreimage ⊥) B) ∧
      len (Y ⊓ (Y' ⊔ modulo θ B)) Z ≤ j * exc (R.map .fst) B - len (lat (R.map .fst)) (twist j (lat (R.map .fst)) ⊔ modulo θ B) := by
  have dom {x y} (m : (sub R).Rel x y) : x ∈ sub (R.map .fst) := by rw [Hom.map_map, Lin.Sub.mem_map_fst]; exact ⟨y, m⟩
  have oC : On S (R.map .fst) := by sites
  have oD : On S (R.relPreimage ⊥) := by sites
  have hD : sub (R.relPreimage ⊥) = (sub R).relPreimage ⊥ := by simp
  have b := h.bounded
  generalize R.map .fst = C, R.relPreimage ⊥ = D at *
  have pre (X) : (sub R).relPreimage X ≤ sub C := fun x m => let ⟨_, _, m⟩ := mem_relPreimage.1 m; dom m
  have DC : lat D ≤ lat C := inf_le_inf_right _ (hD ▸ pre _)
  obtain ⟨t, onto⟩ := ball_within_iff.1 h.onto
  obtain ⟨M, hM⟩ : ∃ M, M = (sub R).relPreimage (ball t) ⊓ ball 0 := ⟨_, rfl⟩
  have MC : M ≤ lat C := hM ▸ inf_le_inf_right _ (pre _)
  have oM : Lies S M := by rw [hM]; sites
  obtain ⟨j, hj, U⟩ : ∃ j, 0 < j ∧ twist j (lat C) ≤ twist (k + Θ) M :=
    (within_twist_iff.2 (hM ▸ (b.trans (Within.rfl.relPreimage (ball_within_ball ..))).inf (lat_within_ball ..))).exists_pos
  have YC : twist k M ⊔ lat D ≤ lat C := sup_le ((twist_le _ p.le).trans MC) DC
  have le : twist (k + Θ) M ⊔ lat D ≤ twist k M ⊔ lat D := by gcongr; simpa
  refine ⟨j, hj, k + t, _, _, le, YC.trans (lat_le_ball _), by sites, by sites, ?_, fun B o => ?_⟩
  · have : ball t ≤ (sub R).relImage M := fun y m => let ⟨x, a, b⟩ := mem_relImage.1 (onto m); mem_relImage.2 ⟨x, hM ▸ ⟨mem_relPreimage.2 ⟨y, m, b⟩, a⟩, b⟩
    grw [← le_sup_left (a := twist k M), ← twist_ball, this]; simp
  obtain ⟨N, hN⟩ : ∃ N, N = (sub R).relPreimage (modulo (k + t + Θ) (R.relImage B)) := ⟨_, rfl⟩
  have YN : twist (k + Θ) M ⊔ lat D ≤ N := by
    grw [hN, hM, inf_le_left, lat_le_sub, hD, Hom.map_relPreimage, twist_sub, twist_ball, add_right_comm]
    exact sup_le (by gcongr; exact le_sup_left) (by gcongr; exact bot_le)
  have BN {x y} (m : (sub R).Rel x y) (i : x ∈ sub B) : y ∈ modulo (k + t + Θ) (R.relImage B) :=
    le_sup_right (a := (ball _ : K.Mod Unit)) (by rw [Hom.map_relImage]; exact mem_relImage.2 ⟨x, i, m⟩)
  have UN := U.trans (le_sup_left.trans YN)
  refine ⟨N ⊔ ball j, by rw [hN, modulo]; sites, by within, fun y m => ?_, fun θ => ⟨?_, ?_⟩⟩
  · obtain ⟨x, a, m⟩ := mem_relImage.1 m
    have : (N ⊔ ball j) ⊓ sub C ≤ N := by rw [sup_inf_assoc_of_le _ (hN ▸ pre _), _root_.inf_comm, ← twist_lat]; exact sup_le le_rfl UN
    obtain ⟨y', a, m'⟩ := mem_relPreimage.1 (hN ▸ this ⟨a, dom m⟩)
    simpa using add_mem (BN (m.sub m') (by simp)) a
  · have a := len_eq_of_le_left DC (twist k (lat C) ⊔ sub B)
    have b := le_len_sup_twist (lat C) (lat D ⊔ sub B) p.le
    have c : k * excMod k D B ≤ len (lat D) (twist k (lat C) ⊔ sub B) := by
      rw [excMod, mul_div_cancel₀ _ p.ne', sup_comm]; exact len_mono_right _ (by grw [twist_lat, inf_le_right])
    rw [len_lat_sup_twist _ _ p.le, sup_comm (twist k _), ← sup_assoc] at a; rw [sup_comm] at c
    calc _ ≤ len (twist k M ⊔ lat D) (lat D ⊔ sub B ⊔ twist Θ (twist k M)) := len_mono_right _ (by rw [twist_twist, add_comm, modulo]; order)
      _ ≤ Θ * gens (twist k (lat C)) (lat D ⊔ sub B) := by
        grw [len_sup_of_le (le_sup_of_le_left le_sup_left), len_sup_twist_le _ _ z, gens_mono (twist_le_twist le_rfl MC) le_rfl]
      _ ≤ _ := by gcongr; exact le_of_mul_le_mul_left (by linarith) p
  · have a := len_eq_of_le_right (lat C) (sup_le_sup_left (le_sup_right (a := ball θ) (b := sub B)) (twist j (lat C)))
    rw [← len_lat_sup_twist _ _ hj.le, a, add_sub_cancel_left, _root_.inf_comm, sup_inf_assoc_of_le _ le, sup_comm, len_sup_of_le (le_sup_of_le_left YN)]
    conv_rhs => rw [← len_inf_of_le inf_le_left, sup_inf_assoc_of_le _ (twist_le (lat C) hj.le)]
    refine len_mono (le_inf (inf_le_of_right_le YC) (inf_le_of_left_le le_sup_right)) (le_sup_of_le_left (sup_le UN fun x m => ?_))
    obtain ⟨y, -, i⟩ := mem_relPreimage.1 (show x ∈ (sub R).relPreimage ⊤ from by simpa using (sub_le_sub_iff_le.2 b.span_le) (by simpa using m.2.1))
    exact hN ▸ mem_relPreimage.2 ⟨y, BN i m.1, i⟩

end

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] {Λ : Levels W} {A : F.Pt → F.K.Sub Unit}
  {σ Θ δ γ γ' : ℝ} {R : F.K.Sub (Unit ⊕ Unit)}

theorem line_length (l) (n : ℕ) [NeZero n] (t B S) :
    (line F Λ l (2 * n)).length n (ball t) (fun c => modulo (t + Θ) (B c)) S = total Λ l (2 * n) Θ (1 / 2) B S := by
  rw [total, ← len_twist t _ _ ((lat_within_ball ..).trans_le ball_le_van), twist_lat, van, Hom.map_finsetInf]
  simp [Line.length, div_mul_cancel_right₀ (NeZero.ne (n : ℝ)), modulo]; ac_rfl

theorem IsChart.total_le (h : IsChart R) (r : On Λ.sitesᶜ R) (z : 0 ≤ Θ) {k : ℝ} (p : 0 < k) : ∃ j > 0, ∀ θ > 0, ∀ n > 0, ∀ l B (S T₀ T : Finset (Slope F)),
    (∀ c, On Λ.sitesᶜ (B c)) → (∀ c, rk (B c) = 1 - σ) → T₀ ⊆ S → #T₀ = n ∧ (T₀ : Set (Slope F)).Pairwise Slope.Apart → #T = n ∧ (T : Set (Slope F)).Pairwise Slope.Apart →
      2 * n * total Λ l (2 * n) Θ (1 / 2) (fun c => R.relImage (B c)) (S ∪ T) ≤ 6 * n * (total Λ l (2 * n) (θ + j) (1 / 2) B (S ∪ T) - σ * (θ + j) / 2) +
        ∑ c ∈ T₀, (Θ * (exc (R.map .fst) (B c) - excMod k (R.relPreimage ⊥) (B c)) - j * excMod θ (R.map .fst) (B c)) +
        ∑ c ∈ S, (j * exc (R.map .fst) (B c) - j * excMod θ (R.map .fst) (B c)) + ∑ c ∈ T, j * exc (R.map .fst) (B c) := by
  obtain ⟨j, hj, t, Y, Y', le, b, y, y', onto, e⟩ := h.exists_pair r z p
  refine ⟨j, hj, fun θ hθ n hn l B S T₀ T o rB sub t₀ t₁ => ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  have pn : (0 : ℝ) < n := by positivity
  choose Z oZ wZ hZ e using fun c => e (B c) (o c)
  have oC : On Λ.sitesᶜ (R.map .fst) := by sites
  generalize R.map .fst = C at *
  have max (Y) (a : Y ≤ ball 0) (b) := abs_le.1 <| (abs_sum_sub_le (Θ := θ + j) l hn (by positivity) o rB a b t₀ t₁).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (total_mono (union_subset_union_left sub)) _) (by positivity))
  have m₁ := (max (lat C) (by simp) (by simpa)).2
  have m₂ := (max (twist j (lat C)) ((twist_le _ hj.le).trans (by simp)) (by simpa)).1
  let w (c) := len (lat C) (twist j (lat C) ⊔ modulo (θ + j) (B c))
  have split (c) : len (lat C) (modulo (θ + j) (B c)) = w c + len (twist j (lat C)) (modulo (θ + j) (B c)) :=
    len_eq_of_le_left (twist_le _ hj.le) _ ((lat_within_ball ..).trans_le le_sup_left)
  have low (c) : j * excMod θ C (B c) ≤ w c := by
    have a := excMod_mono (X := C) (Y := B c) (le_add_of_nonneg_right hj.le) hθ
    have b := split c
    rw [len_twist_left _ _ _ ((lat_within_ball ..).trans_le le_sup_left)] at b
    simp only [modulo, Hom.map_sup, twist_ball, twist_sub, neg_add_cancel_comm_assoc, excMod, sup_comm (ValuedField.sub _)] at a b ⊢
    field_simp at a ⊢; rw [b] at a; linarith
  let X := line F Λ l (2 * n)
  rw [← line_sites F Λ l (2 * n)] at r y y' o oZ
  have wB (c) : ball 0 ≲ modulo (θ + j) (B c) := ball_within le_sup_left _
  have oB (c) := lies_modulo (θ + j) (o c)
  have wY (Y : F.K.Mod Unit) (c) : ball 0 ≲ Y ⊔ modulo (θ + j) (B c) := (wB c).trans_le le_sup_right
  have a₁ := X.length_relImage_le (n := n) (S := S ∪ T) r oZ wZ y b.within onto hZ
  have a₂ := X.length_le_add (n := n) (S := S ∪ T) (fun c => (Lies _).sup y' (oB c)) (wY Y') y b.within hn oZ wZ
  have a₃ := X.length_add_le (n := n) (S := S ∪ T) oB wB y b.within le
  have a₄ := X.length_add_le (n := n) (S := S ∪ T) oB wB (lies_ball _ 0) .rfl b
  have a₅ := X.sum_le_length (S := S ∪ T) oB wB y' (le.trans b).within (by simpa [X] using t₀.2) (by simp [X]; omega) (sub.trans subset_union_left)
  have a₆ := X.sum_le_length (S := S ∪ T) (fun c => (Lies _).sup y (oB c)) (wY Y) (lies_ball _ 0) .rfl (by simpa [X] using t₀.2) (by simp [X]; omega) (sub.trans subset_union_left)
  have a₇ := line_length (Λ := Λ) (Θ := θ + j) l n 0 B (S ∪ T)
  have three : ∑ c ∈ T₀, (σ * (θ + j) - Θ * (exc C (B c) - excMod k (R.relPreimage ⊥) (B c))) ≤
      ∑ c ∈ T₀, (len Y' (modulo (θ + j) (B c)) + len (ball 0) (Y ⊔ modulo (θ + j) (B c))) := sum_le_sum fun c _ => by
    have := len_eq_of_le_left b _ (wB c)
    rw [len_ball_modulo (by positivity), rB, len_eq_of_le_left le _ (b.trans_within (wB c))] at this
    linarith [(e c (θ + j)).1]
  have err := (le_add_of_nonneg_right (sum_nonneg fun _ _ => len_nonneg ..)).trans_eq
    (sum_union_inter (s₁ := S) (s₂ := T) (f := fun c => len (Y ⊓ (Y' ⊔ modulo (θ + j) (B c))) (Z c)))
  replace err := err.trans (add_le_add (sum_le_sum fun c _ => (e c _).2.trans (sub_le_sub_left (low c) _))
    (sum_le_sum (g := fun c => j * exc C (B c) - w c) fun c _ => (e c _).2))
  have lows := sum_le_sum (s := T₀) fun c _ => low c
  rw [line_length] at a₁; rw [zero_add] at a₇; rw [a₇] at a₄; rw [t₀.1] at a₅ a₆
  have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (a₁.trans a₂) (add_le_add a₃ a₄)) (add_le_add a₅ a₆)) (show 0 ≤ 2 * (n : ℝ) by positivity)
  simp only [mul_add (2 * (n : ℝ)), show X.ε = (2 * (n : ℝ))⁻¹ by simp [X], mul_inv_cancel_left₀ (show 2 * (n : ℝ) ≠ 0 by positivity)] at this
  simp only [split, sum_add_distrib, sum_sub_distrib, sum_const, t₀.1, nsmul_eq_mul] at m₁ three err ⊢
  linarith

def meanAt (A : F.Pt → F.K.Sub Unit) (v : F.K.Sub Unit → ℝ) (b : G) : ℝ := F.slope fun y => F.slope fun x => v (A (cross b (.ofNat y) (.ofNat x)))

theorem IsKernel.continuous_meanAt (k : IsKernel A) {v} (u : UniformContinuous v) (bv : Bdd v) : Continuous (meanAt A v) :=
  Metric.continuous_iff'.2 fun b _ e => let ⟨_, d, h⟩ := Metric.uniformContinuous_iff_le.1 u _ (half_pos e); (k.eventually_near b d).mono fun _ l =>
    have _ := bv
    lt_of_le_of_lt (Weight.abs_sub_le_const _ fun _ => Weight.abs_sub_le_const _ fun _ => h (l ..)) (half_lt_self e)

theorem IsKernel.meanAt_eq (k : IsKernel A) {v} (bv : Bdd v) {l b} (t : Tendsto (fun i => basis (l i)) F.𝒰 (𝓝 b)) :
    (F.slope fun y => F.slope fun x => v (A (F.point l y x))) = meanAt A v b :=
  Weight.congr _ fun y => Weight.congr_ae _ ((Slope.ofNat y).ae_apart.mono fun _ d => by rw [k.point_eq_cross t d])

theorem small_of_integral {Ψ : G → ℝ} (c : Continuous Ψ) (b : Bdd Ψ) (z : ∀ g, 0 ≤ Ψ g) (h : ∫ l, Ψ (basis l) < δ) : Small δ fun g => Ψ (basis g) := by
  obtain ⟨C, p, k⟩ := b.exists_pos
  obtain ⟨η, e, l⟩ := exists_pos_mul_lt (sub_pos.2 h) C
  refine ⟨by fun_prop, by fun_prop, fun _ => z _, (Congruence.Rows.eventually_lattice e).mono fun R a => ?_⟩
  linarith [le_of_abs_le (a (fun l => Ψ (basis l)) C (by fun_prop) fun _ => k _)]

theorem IsKernel.small_meanAt (k : IsKernel A) {v} (u : UniformContinuous v) (b : Bdd v) (z : ∀ B, 0 ≤ v B) (h : (F.w fun z => v (A z)) < δ) :
    Small δ fun g => meanAt A v (basis g) :=
  have c := k.continuous_meanAt u b
  have d : Bdd (meanAt A v) := by unfold meanAt; fun_prop
  small_of_integral c d (fun _ => Weight.nonneg _ fun _ => Weight.nonneg _ fun _ => z _)
    ((lattice_eq_integral c (by fun_prop) d fun _ _ => k.meanAt_eq b).ge.trans_lt h)

variable (Λ A σ) in
def MixedOn : Prop := ∀ Θ > 0, ∀ δ > 0, ∀ᶠ M in atTop, ∀ᶠ n in atTop, ∃ e, Small δ e ∧ ∀ (l : Lattices.Lat) (T : Finset G), (∀ g ∈ T, ↑g = l ∧ Usual g) → T.card = n →
  Set.InjOn rowOf T → (F.slope.pow (2 * n) fun y => F.slope fun x =>
    total Λ (high F M) (2 * n) Θ (1 / 2) (fun c => A (cross (basis l) c (.ofNat x))) (sampled y ∪ rowsOf T)) ≤ σ * Θ / 2 + (∑ g ∈ T, e g) / n

variable (A γ) in
def HasShare (C : F.K.Sub Unit) : Prop := Tendsto (fun θ => F.w fun z => |exc C (A z) - γ| + |excMod θ C (A z) - γ|) atTop (𝓝 0)

theorem HasShare.small {C} (h : HasShare A γ C) (k : IsKernel A) (d : 0 < δ) : ∃ θ > 0, ∃ v : _ → ℝ, Bdd v ∧ (Small δ fun g => meanAt A v (basis g)) ∧
    ∀ B, |exc C B - γ| + |excMod θ C B - γ| = v B := by
  obtain ⟨θ, p, l⟩ := ((eventually_gt_atTop 0).and (h.eventually_lt_const d)).exists
  have e (B) : excMod θ C B = len (lat C) (modulo θ B) / θ := by rw [excMod, sup_comm]
  have b₁ := bdd_len_modulo (Θ := θ) (lat_le_ball C)
  have b₂ : Bdd (exc C) := .of_le (g := fun _ => rk C) (fun _ => exc_nonneg ..) fun _ => excess_le_rk₂ ..
  have b : Bdd fun B => |exc C B - γ| + |excMod θ C B - γ| := by simp only [e]; exact ((b₂.sub (.const _)).abs).add ((b₁.div_const _).sub (.const _)).abs
  refine ⟨θ, p, _, b, k.small_meanAt (LipschitzWith.of_le_add_mul 2 fun B B' => ?_).uniformContinuous b (fun _ => by positivity) l, fun _ => rfl⟩
  have : |excMod θ C B - excMod θ C B'| ≤ dist B B' := by
    rw [e, e, ← sub_div, abs_div, abs_of_pos p, div_le_iff₀' p]; exact abs_len_modulo p.le (lat_le_ball C) ..
  have := excess_triangle₄ C B B'; have := excess_triangle₄ C B' B; have := excess_le_dist₂ B B'; have := dist_comm B B' ▸ excess_le_dist₂ B' B
  push_cast; grind

theorem Mixed.piece (h : Mixed Λ A σ) (k : IsKernel A) (o : ∀ z, On Λ.sitesᶜ (A z)) (rA : ∀ z, rk (A z) = 1 - σ) (c : IsChart R) (r : On Λ.sitesᶜ R)
    (top : HasShare A γ (R.map .fst)) (bot : HasShare A γ' (R.relPreimage ⊥)) (long : ∀ δ > 0, ∃ e, Small δ e ∧ ∀ g : G, coord g 1 1 ≠ 0 →
      (F.slope fun x => (exc (R.map .fst) (A (cross (basis g) (.ofRat (rowOf g)) (.ofNat x))) - γ)⁺) ≤ e g) : MixedOn Λ (fun z => R.relImage (A z)) (γ - γ') := by
  intro Θ hΘ δ d
  obtain ⟨t, ht, v', b', s', hv'⟩ := bot.small k (δ := δ / 2 / Θ) (by positivity)
  obtain ⟨j, hj, key⟩ := c.total_le (σ := σ) r hΘ.le ht
  obtain ⟨θ, hθ, v, b, s, hv⟩ := top.small k (δ := δ / 2 / (Θ + 3 * j)) (by positivity)
  obtain ⟨u, su, hu⟩ := long (δ / 2 / j) (by positivity)
  filter_upwards [h (θ + j) (by positivity) (δ / 12) (by positivity)] with M h
  filter_upwards [h, eventually_gt_atTop 0] with n ⟨e, se, he⟩ hn
  refine ⟨_, ((((se.const_mul zero_le_three).add (s.const_mul (c := (Θ + 3 * j) / 2) (by positivity))).add (s'.const_mul (half_pos hΘ).le)).add
    (su.const_mul (half_pos hj).le)).mono (by field_simp; norm_num), fun l T uT cT i => ?_⟩
  have hT (g m) := (uT g m).1
  have pn : (0 : ℝ) < n := by positivity
  have i : Set.InjOn (fun g => Slope.ofRat (F := F) (rowOf g)) T := fun _ a _ b e => i a b (not_not.1 fun n => (Slope.apart_ofRat n).ne e)
  have b₂ : Bdd (exc (R.map .fst)) := .of_le (g := fun _ => rk (R.map .fst)) (fun _ => exc_nonneg ..) fun _ => excess_le_rk₂ ..
  let B (x c) := A (cross (basis l) c (.ofNat x))
  have (y : Fin (2 * n) → _) (hy : Spread ∅ y) (x) : 2 * n * total Λ (high F M) (2 * n) Θ (1 / 2) (fun c => R.relImage (B x c)) (sampled y ∪ rowsOf T) ≤
      6 * n * (total Λ (high F M) (2 * n) (θ + j) (1 / 2) (B x) (sampled y ∪ rowsOf T) - σ * (θ + j) / 2) +
        ∑ a : Fin n, (Θ * (γ - γ') - j * γ + ((Θ + j) * v (B x (.ofNat (y (a.castLE (le_double _))))) + Θ * v' (B x (.ofNat (y (a.castLE (le_double _))))))) +
        ∑ a, j * v (B x (.ofNat (y a))) + ∑ g ∈ T, j * (γ + (exc (R.map .fst) (B x (.ofRat (rowOf g))) - γ)⁺) := by
    have hy' := hy.comp (Fin.castLE_injective (show n ≤ 2 * n by omega))
    refine (key θ hθ n hn _ (B x) (sampled y) _ (rowsOf T) (fun _ => o _) (fun _ => rA _) (by simp [subset_iff]) ⟨hy'.card, hy'.pairwise⟩
      ⟨(card_image_of_injOn i).trans cT, pairwise_ofRat ..⟩).trans ?_
    simp only [hy.sum, hy'.sum, rowsOf, sum_image i, ← mul_sub]
    have (B : F.K.Sub Unit) : Θ * (exc (R.map .fst) B - excMod t (R.relPreimage ⊥) B) - j * excMod θ (R.map .fst) B ≤ Θ * (γ - γ') - j * γ + ((Θ + j) * v B + Θ * v' B) := by
      have := hv B; have := hv' B
      grw [show exc (R.map .fst) B - excMod t (R.relPreimage ⊥) B ≤ γ - γ' + v B + v' B by grind only [abs, max_def], ← show γ - v B ≤ excMod θ (R.map .fst) B by grind only [abs, max_def]]
      linarith
    gcongr _ + ∑ a, ?_ + ∑ a, j * ?_ + ∑ g ∈ T, j * ?_
    exacts [this _, by rw [← hv]; grind only [abs, max_def], sub_le_iff_le_add'.1 (le_posPart _)]
  have := (F.slope.pow (2 * n)).mono_ae ((ae_spread ∅ _).mono fun y hy => F.slope.mono (this y hy))
  have one (v) (a : Fin (2 * n)) : _ = meanAt A v (basis l) := F.slope.pow_eval (fun y => F.slope fun x => v (B x (.ofNat y))) a
  simp only [Weight.const, Weight.IsMean.mass_eq, one_mul, Weight.map_add, Weight.map_sub, Weight.map_sum, Weight.const_mul, one] at this
  simp only [← mul_sum, sum_add_distrib, B] at this
  have sum : ∑ g ∈ T, (F.slope fun x => (exc (R.map .fst) (A (cross (basis l) (.ofRat (rowOf g)) (.ofNat x))) - γ)⁺) ≤ ∑ g ∈ T, u g :=
    sum_le_sum fun g m => hT g m ▸ hu g (uT g m).2.row
  grw [he l T hT cT, sum] at this
  rw [sum_congr rfl fun g i => by rw [hT g i]]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, cT, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at this ⊢
  generalize F.slope.pow (2 * n) _ = X at this ⊢
  field_simp at this ⊢; linarith

end RankTwoForms.Integers.Dense
