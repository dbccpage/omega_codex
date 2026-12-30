import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.Domination
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.Saturation

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology
open scoped BigOperators

variable {K L : Lin} [Tensor K] [Tensor L] {α ι P : Type} [Finite α] [Finite ι] {t θ θ₀ D δ η r : ℝ} (R : K.Sub (α ⊕ ι)) (X : K.Sub α)

def ranks : ℝ := 2 * rk (R ⊓ X.comap .fst) - rk (pack R X)

theorem rk_pack_eq : rk (pack R X) = rk R - rk (R ⊓ .ker .snd) - exc (R.map .fst) X + exc ((R ⊓ .ker .snd).map .fst) X ∧
    ranks R X = rk R + rk (R ⊓ .ker .snd) - exc (R.map .fst) X - exc ((R ⊓ .ker .snd).map .fst) X := by
  have (R : K.Sub (α ⊕ ι)) : exc (R.map .fst) X = rk R - rk (R ⊓ X.comap .fst) := by
    have := rk_exact .fst (R ⊓ X.comap .fst)
    rw [Lin.Sub.map_inf_comap, inf_assoc, inf_of_le_right (a := X.comap .fst) (Lin.Sub.comap_mono _ bot_le)] at this
    rw [excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact .fst R]
  rw [ranks, pack, this, this, inf_right_comm]; constructor <;> linarith [rk_exact .snd (R ⊓ X.comap .fst)]

theorem ranks_eq : ranks R X = rk R + rk (R ⊓ .ker .snd) - exc (R.map .fst) X - exc ((R ⊓ .ker .snd).map .fst) X := (rk_pack_eq R X).2

theorem dist_pack_le (y : Galois.Point K L) : dist (y (pack R X)) (pack (y R) (y X)) ≤ ranks (y R) (y X) - ranks R X := by
  have l : y (R ⊓ X.comap .fst) ≤ y R ⊓ (y X).comap .fst := le_inf (y.mono inf_le_left) ((y.mono inf_le_right).trans (y.comap_le ..))
  have : exc (pack (y R) (y X)) (y (pack R X)) ≤ exc (y R ⊓ (y X).comap .fst) (y (R ⊓ X.comap .fst)) := (excess_mono₃ le_rfl (y.map_le ..)).trans (excess_map_le₃ ..)
  simp only [dist_eq_excess_add_excess, ranks, exc, sup_of_le_left l, y.rk_eq, sup_comm (y _)] at this ⊢
  linarith

variable [ValuedField K]

theorem mark_bot (p : 0 < θ) : mark θ X ⊥ = rk X := by rw [mark, bot_sup_eq, len_lat_ball _ p.le, mul_div_cancel_left₀ _ p.ne']

theorem mark_le_add (X' Y) (p : 0 < θ) : mark θ X Y ≤ mark θ X' Y + excMod θ X X' := by
  rw [mark, mark, excMod, ← add_div]; gcongr ?_ / _
  grw [len_triangle _ (lat X' ⊔ ball θ) _, len_sup_of_le le_sup_right, add_comm]
  rw [lat.eq_def X', sup_comm (_ ⊓ _), ← sup_inf_assoc_of_le _ (ball_le_ball p.le), len_inf_of_le (by simp), sup_comm (ball θ)]

theorem abs_mark_sub (X' Y) (p : 0 < θ) : |mark θ X Y - mark θ X' Y| ≤ distMod θ X X' := by
  rw [abs_sub_le_iff, distMod]
  constructor <;> linarith [mark_le_add X X' Y p, mark_le_add X' X Y p, excMod_nonneg (θ := θ) X X', excMod_nonneg (θ := θ) X' X]

theorem len_sup_sub {M Z : K.Mod α} (p : 0 < t) (m : M ≤ ball (-t)) (lo : ball t ≤ Z) (hi : Z ≤ ball (-t)) :
    len M (Z ⊔ sub X) = len M Z + 2 * t * (mark (2 * t) X (twist t (M ⊔ Z)) - mark (2 * t) X (twist t Z)) := by
  have e {Z : K.Mod α} (l : ball t ≤ Z) : 2 * t * mark (2 * t) X (twist t Z) = len (sub X ⊓ ball (-t)) Z := by
    rw [mul_mark _ _, ← len_twist t _ Z, sup_of_le_left (by grw [← l]; simp [two_mul])]; simp [lat]
  rw [mul_sub, e lo, e (le_sup_of_le_right lo), ← len_inf_of_le m, sup_inf_assoc_of_le _ hi]
  have := len_sup_eq M (sub X ⊓ ball (-t)) Z
  rw [sup_comm M, len_sup_eq _ M Z, sup_comm (_ ⊓ _)] at this
  linarith

variable (D) in
def cut (N : K.Mod (α ⊕ ι)) (X : K.Sub α) : ℝ := len (N ⊓ (ball D ⊔ sub X).comap .fst) (ball D)

variable (D) in
def error : ℝ := cut D (rough (ball D ⊔ sub R) D .snd) X / D - ranks R X

theorem error_eq : error D R X = excess ((ball D ⊔ sub R) ⊓ (ball D ⊔ sub X).comap .fst) (R ⊓ X.comap .fst) D .snd := by
  unfold error cut excess ranks rough pack; ac_rfl

theorem exact_le : sub (R ⊓ X.comap .fst) ≤ (ball D ⊔ sub R) ⊓ (ball D ⊔ sub X).comap .fst := by rw [Hom.map_inf, Hom.map_comap]; gcongr <;> simp
theorem ball_le_near : (ball D : K.Mod (α ⊕ ι)) ≤ (ball D ⊔ sub X).comap .fst := by grw [← le_sup_left]; simp

theorem eventually_error (e : 0 < η) : ∀ᶠ D in atTop, error D R X ≤ η := by
  have t := ((((tendsto_excMod_atTop R (X.comap .fst)).comp (tendsto_id.const_mul_atTop two_pos)).const_sub (exc R (X.comap .fst))).const_mul 2).add
    ((tendsto_test_atTop .snd (R ⊓ X.comap .fst)).const_sub (rk ((R ⊓ X.comap .fst).map .snd)))
  filter_upwards [t.eventually_le_const (u := η) (by simpa), eventually_gt_atTop 0] with D l p
  have n : (ball D : K.Mod (α ⊕ ι)) ≤ ball (-D) := ball_le_ball (by linarith)
  have c : (ball D ⊔ sub X).comap .fst = (ball D : K.Mod (α ⊕ ι)) ⊔ sub (X.comap .fst) := by
    have e (Z : K.Mod α) : Z.comap .fst = Z.prod (⊤ : K.Mod ι) := by ext; simp
    rw [Hom.map_comap, e, e, ← ball_prod, ← Lin.Sub.prod_sup, sup_top_eq]
  have split := len_eq_of_le_right (ball (-D) ⊓ (ball D ⊔ sub R)) (le_sup_left (a := ball D) (b := sub (X.comap .fst)))
  have k (Z : K.Mod (α ⊕ ι)) (l : ball D ≤ Z) : len (ball (-D) ⊓ (ball D ⊔ sub R)) Z = len (lat R) (twist D Z) := by
    rw [inf_comm, sup_inf_assoc_of_le _ n, sup_comm, len_sup_of_le l, ← len_twist D _ Z]; simp [lat]
  rw [k _ le_rfl, k _ le_sup_left, Hom.map_sup, twist_ball, twist_sub, ← two_mul, sup_comm (ball (2 * D)), ← mul_excMod _ _, len_lat_ball _ (by positivity)] at split
  grw [error_eq, excess_le _ (exact_le R X) (le_inf le_sup_left (ball_le_near X)) p, c, ← inf_assoc, eq_sub_of_add_eq' split.symm, ← l, excess_eq_rank_sub_rank_inf₂]
  simp only [Function.comp, id]; generalize excMod _ R _ = x; field_simp; linarith

theorem mark_near (Y) (p : 0 < θ) (l : θ ≤ D) : letI N := rough (ball D ⊔ sub R) D .snd
    |(cut D N X - cut D (N ⊓ (Y ⊔ ball θ).comap .snd) X) / θ - mark θ (pack R X) Y| ≤ 2 * error D R X := by
  rw [error_eq]
  refine le_of_eq_of_le ?_ (mark_rough .snd (exact_le R X) (le_inf le_sup_left (ball_le_near X)) (p.trans_le l) p l (le_sup_right (a := Y)))
  unfold cut rough mark pack; ac_rfl

variable {N : ℕ} {A A' : Fin N → K.Sub α} {𝓕 : Filter P} {X : P → K.Sub α}

variable (θ δ A 𝓕 X) in
def Close : Prop := ∀ Y, ∀ᶠ y in 𝓕, 𝔼 b, |mark θ (A b) Y - mark θ (X y) Y| ≤ δ

namespace Close

theorem len {M Z : K.Mod α} (h : Close (2 * t) δ A 𝓕 X) (p : 0 < t) (m : M ≤ ball (-t)) (lo : ball t ≤ Z) (hi : Z ≤ ball (-t)) :
    ∀ᶠ y in 𝓕, 𝔼 b, |len M (Z ⊔ sub (A b)) - len M (Z ⊔ sub (X y))| ≤ 4 * t * δ := by
  filter_upwards [h (twist t (M ⊔ Z)), h (twist t Z)] with y a b
  simp only [len_sup_sub _ p m lo hi, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, sub_sub_sub_comm _ (mark _ _ (twist t Z))]
  grw [← Finset.mul_expect, Finset.expect_le_expect fun _ _ => abs_sub _ _, Finset.expect_add_distrib, a, b, abs_of_pos p, abs_two]
  linarith

theorem cut {M : K.Mod (α ⊕ ι)} (h : Close (2 * D) δ A 𝓕 X) (p : 0 < D) (m : M ≤ ball (-D)) : ∀ᶠ y in 𝓕, 𝔼 b, |cut D M (A b) - cut D M (X y)| ≤ 4 * D * δ := by
  have e (X) : Types.cut D M X = ValuedField.len M (ball D) - ValuedField.len (M.map .fst) (ball D ⊔ sub X) := by
    rw [len_eq_of_le_right M (ball_le_near (D := D) X), len_map _ _ _ (by have := map_le_ball .fst m; within), add_sub_cancel_left]; rfl
  simpa only [e, sub_sub_sub_cancel_left, abs_sub_comm] using h.len p (map_le_ball .fst m) le_rfl (ball_le_ball (by linarith))

variable [NeZero N] {R}

theorem cut_le (h : Close (2 * D) η A 𝓕 X) (p : 0 < D) (k : ∀ b, error D R (A b) ≤ η ∧ ranks R (A b) ≤ r + η) :
    ∀ᶠ y in 𝓕, error D R (X y) + ranks R (X y) ≤ r + 6 * η := by
  filter_upwards [h.cut p (M := rough (ball D ⊔ sub R) D .snd) (inf_le_left.trans inf_le_left)] with y l
  obtain ⟨b, -, l⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty l
  rw [abs_sub_le_iff, mul_right_comm, ← div_le_iff₀ p, ← div_le_iff₀ p, sub_div, sub_div] at l
  unfold error at *; linarith [k b]

theorem pack (h : Close (2 * D) (η * θ / D) A 𝓕 X) (p : 0 < θ) (l : θ ≤ D) (k : ∀ b, r - η ≤ ranks R (A b)) (lo : ∀ y, r ≤ ranks R (X y))
    (hi : ∀ᶠ y in 𝓕, error D R (X y) + ranks R (X y) ≤ r + 6 * η) : Close θ (42 * η) (pack R <| A ·) 𝓕 (pack R <| X ·) := fun Y => by
  have q := p.trans_le l
  have bdd : rough (ball D ⊔ sub R) D .snd ≤ ball (-D) := inf_le_left.trans inf_le_left
  have near (X) := mark_near R X Y p l
  filter_upwards [hi, h.cut q bdd, h.cut q ((inf_le_left (b := (Y ⊔ ball θ).comap .snd)).trans bdd)] with y hi u v
  simp only [error] at near hi
  generalize Types.cut D (rough (ball D ⊔ sub R) D .snd) = f, Types.cut D (rough (ball D ⊔ sub R) D .snd ⊓ _) = g at *
  refine (Finset.expect_le_expect (g := fun b => 26 * η + (3 * |f (A b) - f (X y)| + |g (A b) - g (X y)|) / θ) fun b _ => ?_).trans ?_
  · have a : (f (A b) - f (X y)) / D ≤ |f (A b) - f (X y)| / θ := div_le_div₀ (abs_nonneg _) (le_abs_self _) p l
    have c (x : ℝ) := abs_le.1 (show |x / θ| ≤ |x| / θ by rw [abs_div, abs_of_pos p])
    have c₁ := c (f (A b) - f (X y)); have c₂ := c (g (A b) - g (X y))
    have n₁ := abs_le.1 (near (A b)); have n₂ := abs_le.1 (near (X y))
    simp only [sub_div, add_div, mul_div_assoc] at a c₁ c₂ n₁ n₂ ⊢
    rw [abs_le]; constructor <;> linarith [k b, lo y]
  · grw [Finset.expect_add_distrib, ← Finset.expect_div, Finset.expect_add_distrib, ← Finset.mul_expect _ _ 3, u, v, Fintype.expect_const]
    apply le_of_eq; field_simp; ring

theorem near {X' : P → K.Sub α} (h : Close θ δ A 𝓕 X) (p : 0 < θ) (k : ∀ᶠ y in 𝓕, dist (X y) (X' y) ≤ η) : Close θ (δ + η) A 𝓕 X' := fun Y => by
  filter_upwards [h Y, k] with y a b
  grw [Finset.expect_le_expect fun _ _ => abs_sub_le _ (mark θ (X y) Y) _, Finset.expect_add_distrib, a, Fintype.expect_const, abs_mark_sub _ _ _ p, distMod_le_dist _ _, b]

end Close
end SteinbergForms.Canonical.Types
