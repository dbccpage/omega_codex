import Gln.GaussianModel.RankTwo.Points.Skew.RigidFamilies
import Gln.GaussianModel.RankTwo.Points.Balance.NewtonInterpolation

noncomputable section
namespace RankTwoForms.Points.Skew
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Component Balance

variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] {S : Set Site} {θ k T ρ σ : ℝ} {Y : K.Mod Unit} {N E D : K.Sub Unit}

theorem gens_inf_le (Y Z Z' : K.Mod ι) (b : Y ≲ ball 0 := by within) : gens Y (Z ⊓ Z') ≤ gens Y Z + gens Y Z' := by
  rw [show Z ⊓ Z' = (Z.prod Z').comap (.pair 1 1) by ext; simp, ← gens_map, ← gens_prod]
  exact gens_mono (Lin.Sub.map_le_iff.2 fun x m => by simpa using m) le_rfl

theorem gens_le_excMod (p : 0 < θ) (A B : K.Sub ι) : gens ((ball θ ⊔ sub A) ⊓ ball 0) (ball θ ⊔ sub B) ≤ 2 * excMod (2 * θ) A B := by
  have := mul_gens_le_len (lat A) (sub B ⊔ ball (2 * θ)) p.le
  rw [← mul_excMod .., show sub B ⊔ ball (2 * θ) = twist θ (ball θ ⊔ sub B) by simp [two_mul, sup_comm], gens_twist] at this
  rw [sup_inf_assoc_of_le _ (ball_le_ball p.le), ← lat]
  refine (gens_mono (Y := lat A ⊔ (ball θ ⊔ sub B)) (by order) le_rfl).trans ?_
  rw [gens_sup]; nlinarith

theorem rk_layer (l : E ≤ N) (_ : On S E) (_ : On S N) (_ : On Sᶜ D) : rk (E ⊔ N ⊓ D) = rk E + (rk N - rk E) * rk D := by
  have := rk_sup_add_inf E (N ⊓ D)
  rw [← inf_assoc, inf_of_le_left l, Indep.rk_inf (by sites), Indep.rk_inf (by sites)] at this; linarith

theorem excMod_layer {A B : K.Sub Unit} (p : 0 < θ) (l : E ≤ N) (e : On S E) (n : On S N) (a : On Sᶜ A) (b : On Sᶜ B) :
    excMod θ (E ⊔ N ⊓ A) (E ⊔ N ⊓ B) ≤ (rk N - rk E) * excMod θ A B := by
  have i {N : K.Sub Unit} {U} (n : On S N) (u : On Sᶜ U) : rk (redMod θ N ⊓ U) = rk N * rk U := by
    have := excess_fibMod (θ := θ) (raiseMod U) (sub N)
    rw [inf_of_le_left (raiseMod_le_ball U), sup_comm, len_sup_jets n (lies_raiseMod _ |>.2 u) (lies_ball ..) (within_ball (raiseMod_le_ball U) _),
      mul_div_assoc, ← rk_eq_len U] at this
    have s := rk_sup_add_inf U (redMod θ N)
    simp [exc, inf_comm U] at this s; linarith
  have r {U} (u : On Sᶜ U) : rk (redMod θ E ⊔ redMod θ N ⊓ U) = rk E + (rk N - rk E) * rk U := by
    have := rk_sup_add_inf (redMod θ E) (redMod θ N ⊓ U)
    rw [← inf_assoc, inf_of_le_left ((redMod θ).mono l), i e u, i n u, (redMod θ).rk_eq] at this; linarith
  have q {A : K.Sub Unit} (a : On Sᶜ A) : redMod θ E ⊔ redMod θ N ⊓ redMod θ A = redMod θ (E ⊔ N ⊓ A) := by
    refine eq_of_le_of_rk_le (sup_le ((redMod θ).mono le_sup_left) (le_trans ?_ ((redMod θ).mono le_sup_right))) ?_
    · exact (eq_of_le_of_rk_le (le_inf ((redMod θ).mono inf_le_left) ((redMod θ).mono inf_le_right))
        (by rw [i n ((redMod θ).on a), (redMod θ).rk_eq, (redMod θ).rk_eq, Indep.rk_inf (by sites)])).ge
    · simp [r ((redMod θ).on a), rk_layer l e n a]
  rw [excMod_eq_excess .., excMod_eq_excess .., exc, exc, ← q a, ← q b, r ((redMod θ).on b)]
  grw [rk_mono (b := redMod θ E ⊔ redMod θ N ⊓ (redMod θ A ⊔ redMod θ B)) (by order), r ((On _).sup ((redMod θ).on a) ((redMod θ).on b))]
  linarith

theorem len_twist_lat (y : Y ≤ lat N) (l : E ≤ N) (k) : len Y (twist k (lat N) ⊔ sub E) = len Y (ball k ⊔ sub E) := by
  rw [twist_lat, sup_comm, inf_comm, ← sup_inf_assoc_of_le _ (sub_le_sub_iff_le.2 l), len_inf_of_le (y.trans (lat_le_sub _)), sup_comm]

theorem len_eq_mul_excess (y : Y ≤ ball 0) (p : 0 < k) (E) : len Y (ball k ⊔ sub E) = k * exc (fibMod k Y) (redMod k E) := by
  rw [← fibMod_sub, excess_fibMod .., inf_of_le_left y, sup_comm, mul_div_cancel₀ _ p.ne']

theorem len_lat (l : E ≤ N) (p : 0 < k) : len (lat N) (ball k ⊔ sub E) = k * (rk N - rk E) := by
  rw [sup_comm, ← mul_excMod .., excMod_swap .., excMod_of_le l, zero_add]

variable (x : Net K P) (r : x.ρ) {A B : P → K.Sub Unit} {t : Finset x.γ}

theorem total_le_rowLen {g : P → ℝ} (a : ∀ z, On x.sitesᶜ (A z)) (y : Lies x.sitesᶜ Y) (b : Y ≤ ball 0) (p : 0 ≤ ρ)
    (h : ∀ u > 0, ∀ z, g z + u * ρ ≤ gap A Y (ball (k + u)) z) (m : x.γ.mass t ≤ T) :
    x.total g r t + ρ * (T * x.γ.mass t - x.γ.mass t ^ 2 / 2) ≤ x.rowLen A Y (ball (k + T)) r t := by
  induction t using Finset.cons_induction generalizing T with
  | empty => simpa [Net.total, Axis.mass] using x.rowLen_nonneg ..
  | cons c t n ih =>
    have e : x.γ.mass (cons c t n) = x.γ.mass t + x.γ.ε := by rw [Axis.mass, card_cons, Axis.mass]; push_cast; ring
    have o : x.γ.mass {c} ≤ x.γ.ε := by simp [Axis.mass]
    have q := x.γ.pos
    have s := x.shift (A := A) (Z := ball (k + T)) (r := r) (disjoint_singleton_left.2 n) (subset_cons n) o y (lies_ball ..) (a := a)
    have u := x.rowLen_twist (A := A) (Y := Y) (Z := ball (k + (T - x.γ.ε))) (r := r) (t := t) x.γ.ε
    rw [twist_ball, show x.γ.ε + (k + (T - x.γ.ε)) = k + T by ring] at u
    have v := x.rowLen_mono (A := A) (Z := ball (k + T)) (r := r) (t := cons c t n)
      (le_inf (x.times_le o y) (x.times_le_row (A := A) (Z := ball (k + T)) (r := r) o y)) le_rfl Subset.rfl
    have one : x.rowLen A Y (ball (k + T)) r {c} = x.γ.ε * gap A Y (ball (k + T)) (x.pt r c) := by
      simpa [Net.total, Net.rowLen, Net.row] using (x.total_gap (r := r) (t := {c}) a y (lies_ball _ (k + T)) (by within)).symm
    rw [x.rowLen_split le_rfl (t₀ := {c}) (by simp), one, e, Net.total, sum_cons, mul_add, ← Net.total]
    nlinarith [ih (T := T - x.γ.ε) (by linarith), h T (by linarith [mass_nonneg x.γ t]) (x.pt r c), mul_nonneg p (sq_nonneg x.γ.ε)]

theorem gens_row_le (p : 0 < θ) (a : ∀ z, On x.sitesᶜ (A z)) (b : ∀ z, On x.sitesᶜ (B z)) :
    gens (x.row A (ball θ) r t ⊓ ball 0) (x.row B (ball θ) r t) ≤ ∑ c ∈ t, 2 * (x.μ * excMod (2 * θ) (A (x.pt r c)) (B (x.pt r c))) := by
  induction t using Finset.cons_induction with
  | empty => simp [Net.row, gens_of_le]
  | cons c t n h =>
    simp only [Net.row, inf_cons, sum_cons]
    refine (gens_inf_le ..).trans (add_le_add ?_ ((gens_mono (inf_le_inf_right _ inf_le_right) le_rfl).trans h))
    have := excMod_layer (θ := 2 * θ) (by positivity) le_top (x.cone.on_ker r c) (On _).top (a (x.pt r c)) (b (x.pt r c))
    rw [← top_sup_eq (x.cone.ker r c), ← exc, x.cone.exc_ker] at this
    simp only [top_sup_eq, top_inf_eq, sup_comm (x.cone.ker r c)] at this
    grw [← this, ← gens_le_excMod p]
    exact gens_mono (inf_le_inf_right _ (inf_le_left.trans (by simp [Net.cell, sup_assoc]))) (by simp [Net.cell, sup_assoc])

theorem row_le {Θ : ℝ} (n : On S N) (a : ∀ z, On S (A z)) (b : ∀ z, On (S ∪ x.sites)ᶜ (B z)) (d : On (S ∪ x.sites)ᶜ D) (s : Disjoint x.sites S)
    (y : Lies x.sitesᶜ Y) (l : ∀ z, A z ≤ N) (ra : ∀ z, rk N - rk (A z) = ρ) (o : 0 ≤ ρ) (lo : twist k (lat N) ≤ Y) (hi : Y ≤ lat N) (p : 0 < k)
    (m : x.γ.mass t ≤ T) (q : 2 * (k + T) ≤ Θ) :
    letI C z := A z ⊔ N ⊓ B z
    x.total (gap C Y (ball k)) r t + ρ * exc ⊤ D * (T * x.γ.mass t - x.γ.mass t ^ 2 / 2) ≤
      x.γ.ε / x.μ * len Y (twist k (lat N) ⊔ x.row C (ball (k + T)) r univ) + exc ⊤ D * x.rowLen A (lat N) (ball T) r univ +
        3 * k * ρ * x.total (fun z => distMod Θ (B z) D) r t := by
  set C := fun z => A z ⊔ N ⊓ B z
  let C' z := A z ⊔ N ⊓ D
  have t0 := (mass_nonneg ..).trans m
  have y0 := hi.trans (lat_le_ball N)
  have c (z) : On x.sitesᶜ (A z ⊔ N ⊓ B z) := by sites [a z, b z]
  have c' (z) : On x.sitesᶜ (A z ⊔ N ⊓ D) := by sites [a z]
  have near {θ} (p : 0 < θ) (q : θ ≤ Θ) (z) : excMod θ (C' z) (C z) ≤ ρ * distMod Θ (B z) D := by
    refine (excMod_layer p (l z) (a z) n (by sites) (by sites [b z])).trans ?_
    grw [ra, excMod_le_distMod .., distMod_comm, q]
  have one : x.total (gap C Y (ball k)) r t ≤ x.total (gap C' Y (ball k)) r t + k * ρ * x.total (fun z => distMod Θ (B z) D) r t := by
    simp only [Net.total, mul_left_comm _ x.γ.ε, ← mul_add]
    rw [mul_sum _ _ (k * ρ), ← sum_add_distrib]; gcongr with c; exact x.γ.pos.le
    grw [gap, gap, len_eq_mul_excess y0 p, len_eq_mul_excess y0 p, mul_assoc, ← near p (by linarith), excMod_eq_excess .., ← mul_add, ← excess_triangle₄]
  have two := total_le_rowLen x r (A := C') (k := k) (g := gap C' Y (ball k)) c' y y0 (mul_nonneg o (exc_nonneg ⊤ D)) (fun u p z => by
    rw [gap, gap, len_eq_of_le_left lo (ball (k + u) ⊔ _), len_twist_left _ _ _]
    refine add_le_add (len_mono_right _ ?_) ?_
    · have := ball_le_ball (K := K) (ι := Unit) (le_add_of_nonneg_right p.le : k ≤ k + u)
      rw [twist_lat]; order
    · rw [Hom.map_sup, twist_sub, twist_ball, neg_add_cancel_left, len_lat (sup_le (l z) inf_le_left) p, rk_layer (l z) (a z) n (by sites), ← ra z]
      simp [exc]; linarith) m
  rw [Net.rowLen, len_eq_of_le_left lo _ (by within [x.le_row C' (ball (k + T)) r t]),
    len_twist_left _ _ _ (by within [x.le_row C' (ball (k + T)) r t]), x.twist_row, twist_ball, neg_add_cancel_left] at two
  have three : len (lat N) (x.row C' (ball T) r t) ≤ exc ⊤ D * len (lat N) (x.row A (ball T) r univ) := by
    have := x.le_row A (ball T) r univ; have := x.le_row C' (ball T) r t
    have j : Lies (S ∪ x.sites) (x.row A (ball T) r univ) := (Lies _).finsetInf fun c _ => by unfold Net.cell; sites [a (x.pt r c), x.cone.on_ker r c]
    rw [← len_inf_of_le (Z := x.row A ..) (lat_le_sub N), ← len_sup_jets d (by sites) (by sites) (by within), ← len_inf_of_le (Z := _ ⊔ _) (lat_le_sub N),
      sup_inf_assoc_of_le _ inf_le_right]
    refine len_mono_right _ (Finset.le_inf fun c _ => ?_)
    have : x.row A (ball T) r univ ≤ x.cell A (ball T) r c := inf_le (mem_univ c)
    simp only [Net.cell, C', Hom.map_sup, Hom.map_inf] at this ⊢; order
  have four := len_le_add_gens (Y := Y) (Z := twist k (lat N)) p.le (by gcongr) (x.row C (ball (k + T)) r t ⊓ ball 0) (x.row C' (ball (k + T)) r t)
  rw [← sup_inf_assoc_of_le _ (lo.trans y0), len_inf_of_le y0] at four
  have five : x.γ.ε / x.μ * gens (x.row C (ball (k + T)) r t ⊓ ball 0) (x.row C' (ball (k + T)) r t) ≤ 2 * ρ * x.total (fun z => distMod Θ (B z) D) r t := by
    have := x.pos; have := x.γ.pos
    have near (z) : excMod (2 * (k + T)) (C z) (C' z) ≤ ρ * distMod Θ (B z) D := by
      refine (excMod_layer (by positivity) (l z) (a z) n (by sites [b z]) (by sites)).trans ?_
      grw [ra, excMod_le_distMod .., q]
    grw [gens_row_le x r (by positivity) c c', sum_le_sum fun c _ => by grw [near]]
    simp only [← mul_sum, Net.total]; apply le_of_eq; field_simp
  have six := len_mono_right Y (sup_le_sup_left (x.row_mono (A := C) (Z := ball (k + T)) (r := r) le_rfl (subset_univ t)) (twist k (lat N)))
  have u := x.unit_pos
  rw [Net.rowLen]
  linear_combination one + two + x.γ.ε / x.μ * (three + four + six) + k * five

end RankTwoForms.Points.Skew
