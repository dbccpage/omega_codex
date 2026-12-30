import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.SignActionFlags
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.FlagSmoothing
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds
open GaussianFoundations Flag Lin.Sub Filter Fintype Real
open Maass.HardSubspace₂ (moved Separating)
open Maass.HardSubspace₂.Permutations (Halves Small exists_moved_swap_ge_and_small exists_message_test exists_wide_cut walshMatrix)
open scoped BigOperators
variable {K L : Lin} [Tensor K] [Ranked L]

theorem moved_emb {ι κ : Type} [Finite ι] [Finite κ] (e : Emb K L) (X : K.Sub ι) (g : Mat (κ × ι) (κ × ι)) : moved (e X) g = moved X g := by
  rw [moved, moved, ← e.excess_hom_eq]; simp

theorem exists_wide (h : Separating (⊤ : Class K)) (two : Halves K) (e : Emb K L) : ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ε' > (0 : ℝ), ∃ δ' > (0 : ℝ),
    ∃ᶠ b : ℕ in atTop, ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A), card A ≤ 2 ^ (b ^ 2 / 4) ∧
      ∀ {I M κ : Type} [Fintype I] [Fintype M] [Fintype κ] [Nonempty I] [Nonempty M] [Nonempty κ] (f : I → A → M) (g : Mat (κ × A) (κ × A)),
        log (card (I × M)) ≤ δ * b ^ 2 → log (card κ) ≤ δ' * b ^ 2 → ∃ (X : L.Sub A) (B : I → L.Sub A), (∃ S, c * card A ≤ width S X) ∧
          (∀ i S, (B i).map (signs (f i ⁻¹' S)) = B i) ∧ 𝔼 i, dist X (B i) ≤ ε * card A ∧ moved X g ≤ ε' := by
  classical
  obtain ⟨c, c0, h⟩ := exists_moved_swap_ge_and_small h
  refine ⟨c / 6, by positivity, fun ε p => ⟨(c * ε / 8) ^ c⁻¹ / 48, by positivity, fun ε' p' => ⟨(c * ε' / 8) ^ c⁻¹ / 48, by positivity, ?_⟩⟩⟩
  let η := c * min (c / 2) (min ε ε') / 8
  let b (n : ℕ) := 2 * (n.sqrt + 1)
  have t : Tendsto b atTop atTop := tendsto_atTop_atTop.2 fun k => ⟨k * k, fun n l => by have := Nat.le_sqrt.2 l; simp only [b]; omega⟩
  have small {x} (p : 0 < x) (l : min (c / 2) (min ε ε') ≤ x) : ∀ᶠ n in atTop, ∀ (N : ℕ) d, log N ≤ (c * x / 8) ^ c⁻¹ / 48 * b n ^ 2 → Small c η n N d → d ≤ x := by
    set δ := (c * x / 8) ^ c⁻¹
    have δ0 : 0 < δ := by positivity
    filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop.const_mul_atTop δ0).eventually_ge_atTop 3] with n n0 big N d k s
    have u : (b n : ℝ) ^ 2 ≤ 16 * n := by norm_cast; simp only [b]; nlinarith [n.sqrt_le, Nat.sqrt_pos.2 n0]
    have v := s ⌊δ * n⌋₊ <| by
      rify; refine le_pow_of_log_le two_pos ?_
      nlinarith [Nat.lt_floor_add_one (δ * n), log_two_gt_d9]
    have w : (⌊δ * n⌋₊ / n : ℝ) ^ c ≤ δ ^ c := by gcongr; exact div_le_of_le_mul₀ n.cast_nonneg δ0.le (Nat.floor_le (by positivity))
    rw [rpow_inv_rpow (by positivity) c0.ne'] at w
    exact le_of_mul_le_mul_left (by simp only [η] at v; linear_combination v + 4 * w + c / 2 * l) c0
  refine t.frequently (((h η (by positivity)).and_eventually ((small p (by simp)).and (small p' (by simp)))).mono fun n ⟨h, s, s'⟩ => ?_)
  refine ⟨Fin n → Bool, inferInstance, inferInstance, ?_, fun {I M κ} _ _ _ _ _ _ f g l l' => ?_⟩
  · simp only [card_fun, card_bool, card_fin]; gcongr
    rw [Nat.le_div_iff_mul_le four_pos]; simp only [b]; nlinarith [n.lt_succ_sqrt]
  obtain ⟨m, k⟩ := exists_message_test (K := K) f
  obtain ⟨X, far, x₁, x₂, x₃⟩ := h ((walshMatrix n).right Unit) m g
  obtain ⟨B, cut, near⟩ := k X
  obtain ⟨S, wide⟩ := exists_wide_cut two X
  refine ⟨e X, fun i => e (B i), ⟨S, ?_⟩, fun i S => ?_, ?_, ?_⟩
  · have a := x₁ 0 (by simp)
    rw [Nat.cast_zero, zero_div, zero_rpow c0.ne'] at a
    have : 2 * moved X ((walshMatrix n).right Unit) ≤ c / 4 := le_of_mul_le_mul_left (by simp only [η] at a; linear_combination a + c / 2 * min_le_left (c / 2) (min ε ε')) c0
    rw [← Halved.width_eq two.mem] at wide
    rw [show width S (e X) = width S X by rw [width, width, ← e.excess_hom_eq]; simp, ← le_div_iff₀ (by positivity)]
    simp only [card_fun, card_bool, card_fin]; push_cast; linarith
  · have {x} (m : x ∈ B i) : (signs (f i ⁻¹' S)).app x ∈ B i := by
      convert sub_mem (sub_mem m (cut i S x m)) (cut i S x m) using 1; ext a; by_cases h : f i a ∈ S <;> simp [h]
    simpa using congrArg (fun X : K.Sub _ => e X) (show (B i).map (signs (f i ⁻¹' S)) = B i by
      ext; rw [mem_map_signs]; exact ⟨fun m => by simpa using this m, this⟩)
  · rw [← div_le_iff₀ (by positivity)]; simpa using near.trans (s _ _ l x₂)
  · rw [moved_emb]; linarith [s' _ _ l' x₃]

variable [Complete L]

theorem lawSupportedIn_convexCombination {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] {x y : GaussianFoundations.Flag α} {s : ℝ}
    (a : x.LawSupportedIn (.Icc 0 1)) (b : y.LawSupportedIn (.Icc 0 1)) (p : 0 < s) (q : 0 < 1 - s) : ((1 - s) • x + s • y).LawSupportedIn (.Icc 0 1) := by
  rw [lawSupportedIn_Icc_iff] at a b ⊢
  refine ⟨top_unique ?_, fun t l => bot_unique ?_⟩
  · simpa [Flag.smul_apply _ p, Flag.smul_apply _ q, a.1, b.1] using inf_le_add ((1 - s) • x) (s • y) (add_zero 0).ge
  · simpa [Flag.smul_apply _ p, Flag.smul_apply _ q, p.ne', q.ne', a.2 t l, b.2 t l] using
      add_le_sup ((1 - s) • x) (s • y) (by linarith : (1 - s) * t + s * t ≤ t)

theorem exists_smoothed {A I κ : Type} [Fintype A] [Fintype I] [Fintype κ] [Nonempty I] [Nonempty κ] {Q : I → Set A} {g g' : Mat (κ × A) (κ × A)}
    (inv : g'.comp g = 1) (comm : ∀ S : Set A, g.comp (signs (Prod.snd ⁻¹' S)) = (signs (Prod.snd ⁻¹' S)).comp g) {r} (r0 : 0 < r) {X : L.Sub A}
    {B : (Fin r → I) → L.Sub A} (fix : ∀ w j, (B w).map (signs (Q (w j))) = B w) {E} (p : 0 < E) (near : 𝔼 w, dist X (B w) ≤ E) :
    ∃ y : GaussianFoundations.Flag (L.Sub A), y.LawSupportedIn (.Icc 0 1) ∧ d2 y (ind X) ^ 2 + r / 4 * 𝔼 i, d2 y (y.map (signMap (Q i))) ^ 2 ≤ 20 * E ∧
      ∃ v ≤ moved X g, Integrates (fun t => moved (y t) g) v := by
  classical
  let R : Flag.Map (L.Sub A) (L.Sub (κ × A)) := .ofScale (·.right κ) (fun _ _ l x m => mem_right.2 fun k => l (mem_right.1 m k)) (by ext; simp) _ rk_right
  have eR (X) : R X = X.right κ := rfl
  have hR : R.Scales (Nat.card κ) := ⟨by simp [card_pos], rk_right⟩
  let G := matMap (L := L) g (Function.LeftInverse.injective (g := g'.app) fun x => by rw [← Mat.comp_app, inv, Mat.one_app])
  have hG : G.IsEmb := isEmb_matMap ..
  let μ (y : GaussianFoundations.Flag (L.Sub A)) := dist ((y.map R).map G) (y.map R)
  have int (y) : Integrates (fun t => moved (y t) g) (μ y / (2 * (Nat.card κ * Nat.card A))) :=
    ((integrates_meanExcess 0 ((y.map R).map G) (y.map R)).mul (Nat.card κ * Nat.card A)⁻¹).congr (fun t => by rw [add_zero, inv_mul_eq_div]; rfl)
      (by simp only [μ, dist_eq_two_mul_meanExcess (hG.mean _)]; ring)
  have unit : (ind X).LawSupportedIn (.Icc 0 1) := lawSupportedIn_Icc_iff.2 ⟨by simp [ind_apply], fun t l => by simp [ind_apply, l.not_ge, (one_pos.trans l).not_ge]⟩
  obtain ⟨y, ⟨s, m⟩, l⟩ := exists_smooth (g := fun i => signMap (Q i)) (𝒞 := {y | y.LawSupportedIn (.Icc 0 1) ∧ μ y ≤ μ (ind X)}) (C := rk (⊤ : L.Sub A))
    (F := ind X) (B := fun w => ind (B w)) (fun _ => isEmb_signMap _) (fun _ _ => by ext; simp [-Lin.Sub.mem_map, mem_map_signs])
    (fun y ⟨s, m⟩ i => ⟨s.map _, le_of_eq_of_le (by
      have a : (y.map (signMap (Q i))).map R = (y.map R).map (signMap (Prod.snd ⁻¹' Q i)) := by
        ext t x; simp only [Flag.map_apply, signMap_apply, eR, mem_right, mem_map_signs]
        congr! 2; ext; simp
      refine Eq.trans ?_ ((isEmb_signMap (Prod.snd ⁻¹' Q i)).dist _ _)
      simp only [μ, a]; congr 1; ext t : 1; simp [G, Lin.Sub.map_map, comm]) m⟩)
    (fun x a y b s p q => ⟨lawSupportedIn_convexCombination a.1 b.1 p q, by
      have add (x y : GaussianFoundations.Flag _) := hR.map_add (y := x) (z := y) fun _ _ => by ext; simp [eR, forall_and]
      simp only [μ, add, hG.map_add, Flag.map_smul] at a b ⊢
      grw [dist_triangle _ ((1 - s) • x.map R + s • (y.map R).map G), dist_add_le, add_comm ((1 - s) • _), add_comm ((1 - s) • _), dist_add_le,
        Flag.dist_smul _ _ p.le, Flag.dist_smul _ _ q.le]
      linear_combination (1 - s) * a.2 + s * b.2⟩)
    (fun x a y b => by nlinarith [d2_sq_le_dist a.1 b.1, dist_sq_le x y, rk_nonneg (⊤ : L.Sub A), dist_nonneg (x := x) (y := y)])
    ⟨unit, le_rfl⟩ r0 (by simp [fix]) p (by simpa)
  refine ⟨y, s, l, _, ?_, int y⟩
  grw [m]
  simpa using (int (ind X)).le (integrates_unit.mul (moved X g)) fun t => by
    have a : (⊤ : L.Sub A).right κ = ⊤ := R.top
    have b : (⊥ : L.Sub A).right κ = ⊥ := R.bot
    rw [ind_apply]; split_ifs with c d
    · simp [c.not_gt, moved, a, excess_eq_zero₂.2 le_top]
    · simp [not_le.1 c, d]
    · simp [d, moved, b]

theorem exists_flag (h : Separating (⊤ : Class K)) (two : Halves K) (e : Emb K L) : ∃ c > (0 : ℝ), ∃ R : ℝ, ∀ C > 0, ∀ D, ∀ ε > (0 : ℝ),
    ∃ᶠ b : ℕ in atTop, ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A), card A ≤ 2 ^ (b ^ 2 / 4) ∧
      ∀ {I κ : Type} [Fintype I] [Fintype κ] [Nonempty I] [Nonempty κ] (Q : I → Set A) {g g' : Mat (κ × A) (κ × A)},
        card I ≤ 2 ^ (C * b) → card κ ≤ b ^ (D * b) → g'.comp g = 1 → (∀ S : Set A, g.comp (signs (Prod.snd ⁻¹' S)) = (signs (Prod.snd ⁻¹' S)).comp g) →
          ∃ y : GaussianFoundations.Flag (L.Sub A), y.LawSupportedIn (.Icc 0 1) ∧ (∃ S, c * card A ≤ lag 0 y (y.map (signMap S))) ∧
            𝔼 i, d2 y (y.map (signMap (Q i))) ^ 2 ≤ R * C / b * card A ∧ ∃ v ≤ ε, Integrates (fun t => moved (y t) g) v := by
  obtain ⟨c, c0, h⟩ := exists_wide h two e
  obtain ⟨δ, δ0, h⟩ := h (c ^ 2 / 80) (by positivity)
  refine ⟨c / 2, by positivity, 4 * c ^ 2 / δ, fun C C0 D ε p => ?_⟩
  obtain ⟨δ', p', h⟩ := h ε p
  have big := tendsto_natCast_atTop_atTop.eventually (((isLittleO_log_id_atTop.const_mul_left (D : ℝ)).bound p').and
    ((tendsto_id.const_mul_atTop (by positivity : 0 < δ / (2 * C))).eventually_ge_atTop 2))
  refine (h.and_eventually (big.and (eventually_gt_atTop 0))).mono fun b ⟨⟨A, _, _, a, h⟩, ⟨u, v⟩, b0⟩ => ⟨A, _, ‹_›, a, ?_⟩
  intro I κ _ _ _ _ Q g g' i k inv comm
  let r := ⌊δ / (2 * C) * b⌋₊
  have lr : δ / (2 * C) * b / 2 ≤ r := by dsimp at v; linarith [Nat.lt_floor_add_one (δ / (2 * C) * b)]
  have r0 : 0 < r := Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) lr)
  obtain ⟨X, B, ⟨S, wide⟩, fix, near, m⟩ := h (fun (w : Fin r → I) a j => a ∈ Q (w j)) g (by
    calc _ ≤ log (((2 ^ (C * b)) ^ r * (2 ^ (C * b)) ^ r : ℕ)) := by
          gcongr; simp only [card_prod, card_fun, card_fin, card_prop]; gcongr; exact Nat.le_self_pow (by positivity) 2
      _ = r * (2 * C * b) * log 2 := by push_cast; rw [log_mul (by positivity) (by positivity)]; simp; ring
      _ ≤ δ / (2 * C) * b * (2 * C * b) * 1 := by gcongr; exacts [Nat.floor_le (by positivity), by linarith [log_two_lt_d9]]
      _ = _ := by field) (by
    calc _ ≤ log (b ^ (D * b) : ℕ) := by gcongr
      _ ≤ _ := by have := (le_norm_self _).trans u; simp at this ⊢; linear_combination (b : ℝ) * this)
  obtain ⟨y, s, l, v, lv, int⟩ := exists_smoothed (Q := Q) inv comm r0 (fun w j => fix w {x | x j}) (by positivity) near
  have e0 : 0 ≤ r / 4 * 𝔼 i, d2 y (y.map (signMap (Q i))) ^ 2 := by positivity
  refine ⟨y, s, ⟨S, ?_⟩, ?_, v, lv.trans m, int⟩
  · have d : dist y (ind X) ≤ c / 2 * card A := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <| by
      have := dist_sq_le y (ind X); simp only [rk_top, Nat.card_eq_fintype_card] at this
      linear_combination this + (card A : ℝ) * (l + e0)
    have w := (integrates_unit.mul (width S X)).le (integrates_width S (ind X)) fun t => by
      by_cases m : t ∈ Set.Ioc 0 1
      · simp [m, ind_apply, m.1.not_ge, m.2]
      · simp [m, width]
    linarith [lag_map_le_add_dist (isEmb_signMap S) (ind X) y, dist_comm y (ind X)]
  · calc _ ≤ c ^ 2 * card A / r := by rw [le_div_iff₀ (by positivity)]; linarith [sq_nonneg (d2 y (ind X))]
      _ ≤ c ^ 2 * card A / (δ / (2 * C) * b / 2) := by gcongr
      _ = _ := by field
