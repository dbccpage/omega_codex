import Gln.GaussianModel.SteinbergRankThree.Separation.Contacts.Lattices
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Defs

noncomputable section
namespace SteinbergRankThree.Gauss.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology RankTwoForms RankTwoForms.ValuedField ENNReal

section
variable {L : Lin} [Tensor L] [ValuedField L] {R : Set Site} {N A A₁ A' X Y Z : L.Sub Unit} {θ : ℝ} (p : 0 < θ)
include p

theorem rk_le_redMod (i : Indep X Y) : rk (X ⊔ Y) ≤ rk (redMod θ X ⊔ redMod θ Y) := by
  have := red_le_excMod X Y p
  rwa [excMod_eq_excess, exc, exc, ← red.map_sup_of_indep i, red.rk_eq, red.rk_eq, (redMod θ).rk_eq, sub_le_sub_iff_right] at this

theorem redMod_sup (i : Indep X Y) : redMod θ (X ⊔ Y) = redMod θ X ⊔ redMod θ Y :=
  (eq_of_le_of_rk_le (sup_le ((redMod θ).mono le_sup_left) ((redMod θ).mono le_sup_right)) (by simpa using rk_le_redMod p i)).symm

theorem redMod_inf (i : Indep X Y) : redMod θ (X ⊓ Y) = redMod θ X ⊓ redMod θ Y :=
  eq_of_le_of_rk_le (le_inf ((redMod θ).mono inf_le_left) ((redMod θ).mono inf_le_right)) <| by
    have := excess_eq_rank_sub_rank_inf₂ (redMod θ X) (redMod θ Y)
    have k := excess_eq_rank_sub_rank_inf₂ X Y
    simp only [exc, (redMod θ).rk_eq] at this k ⊢
    linarith [rk_le_redMod p i]

theorem excMod_source (z : Z ≤ N) (l : X ≤ N ⊓ Y) (e : exc N X ≤ exc (red N) (red Y)) : excMod θ Z X = excMod θ Z Y := by
  have e := (reducedExcess_le_excess N X p).trans (e.trans (red_le_excMod N Y p))
  have le := le_inf ((redMod θ).mono (le_inf_iff.1 l).1) ((redMod θ).mono (le_inf_iff.1 l).2)
  simp only [excMod_eq_excess _ _ p, excess_eq_rank_sub_rank_inf₂, inf_of_le_right (le_inf_iff.1 le).1] at e ⊢
  rw [eq_of_le_of_rk_le le (by linarith), ← inf_assoc, inf_of_le_left ((redMod θ).mono z)]

theorem excMod_sup_right (a : On R A) (b : On R A₁) (c : On Rᶜ A') : excMod θ Z (A₁ ⊔ A') ≤ excMod θ Z (A ⊔ A') + excMod θ A A₁ := by
  simp only [excMod_eq_excess _ _ p, redMod_sup p ⟨R, a, c⟩, redMod_sup p ⟨R, b, c⟩]
  grw [excess_triangle₄ _ (redMod θ A ⊔ redMod θ A'), excess_sup_sup, excess_self₃, add_zero]

variable (n : On R N) (a : On R A) (y : On Rᶜ Y) (c : On Rᶜ A') (l : A ≤ N)
include n a y c l

theorem excMod_product : excMod θ (N ⊓ Y) (A ⊔ A') = exc N A * excMod θ Y A' := by
  refine mul_left_cancel₀ p.ne' ?_
  rw [mul_left_comm, mul_excMod, mul_excMod, ← Contact.len_cancel n a (lies_lat.2 y) ((Lies _).sup (lies_sub.2 c) (lies_ball _ θ)) l (by within) (by simp)]
  simp [lat, inf_assoc, sup_assoc]

variable (b : On R A₁) (source : Z ≤ N) (z : Z ≤ A ⊔ Y)
include b source z

theorem excMod_frozen : excMod θ Z (A₁ ⊔ A') ≤ exc N A * excMod θ Y A' + excMod θ A A₁ ∧
    exc N A * excMod θ Y A' ≤ excMod θ Z (A₁ ⊔ A') + excMod θ A₁ A + (exc N A * rk Y - exc (red Z) (red A)) := by
  have le : redMod θ Z ≤ redMod θ (N ⊓ Y) ⊔ redMod θ A := by
    rw [redMod_inf p ⟨R, n, y⟩, inf_sup_assoc_of_le _ ((redMod θ).mono l), sup_comm, ← redMod_sup p ⟨R, a, y⟩]
    exact le_inf ((redMod θ).mono source) ((redMod θ).mono z)
  have total := excMod_product p n a y (A' := ⊥) (On _).bot l
  rw [sup_bot_eq, excMod_bot] at total
  have key : excMod θ Z (A ⊔ A') ≤ excMod θ (N ⊓ Y) (A ⊔ A') ∧
      excMod θ (N ⊓ Y) (A ⊔ A') + excMod θ Z A ≤ excMod θ Z (A ⊔ A') + excMod θ (N ⊓ Y) A := by
    have le := sup_le le (le_sup_right (b := redMod θ A))
    have h := excess_sup_right_le (redMod θ (N ⊓ Y) ⊔ redMod θ A) (redMod θ Z ⊔ redMod θ A) (redMod θ A')
    rw [excess_of_ge₂ le, excess_of_ge₂ (sup_le_sup_right le _)] at h
    simp only [excMod_eq_excess _ _ p, redMod_sup p ⟨R, a, c⟩, exc, ← sup_assoc]
    constructor <;> linarith [rk_mono (sup_le_sup_right le (redMod θ A'))]
  rw [excMod_product p n a y c l] at key
  constructor <;> linarith [excMod_sup_right (Z := Z) p a b c, excMod_sup_right (Z := Z) p b a c, red_le_excMod Z A p]

end

def ordOf (r : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ := ⨆ θ > (0 : ℝ), .ofReal (θ * (r - f θ))

variable {f g h : ℝ → ℝ} {r r' ρ θ a C η : ℝ}

theorem le_ordOf (p : 0 < θ) (l : a ≤ θ * (r - f θ)) : .ofReal a ≤ ordOf r f := le_iSup₂_of_le θ p (ofReal_le_ofReal l)

theorem mul_ordOf_le {c} (q : 0 ≤ ρ) (k : ∀ θ > 0, f θ < r → .ofReal (ρ * (θ * (r - f θ))) ≤ c) : .ofReal ρ * ordOf r f ≤ c := by
  simp only [ordOf, ENNReal.mul_iSup, iSup_le_iff]
  intro θ p
  obtain l | l := lt_or_ge (f θ) r
  · exact ofReal_mul q ▸ k θ p l
  · simp [ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos p.le (sub_nonpos.2 l))]

theorem ordOf_le_ordOf (q : 0 ≤ ρ) (k : ∀ θ > 0, f θ < r → ρ * (r - f θ) ≤ r' - g θ) : .ofReal ρ * ordOf r f ≤ ordOf r' g :=
  mul_ordOf_le q fun θ p l => le_ordOf p (by nlinarith [k θ p l])

theorem inf_le_ordOf (q : 0 ≤ ρ) (c : 0 < C) (e : 0 ≤ η) (pos : 0 < a) (mono : MonotoneOn f (.Ioi 0)) (nonneg : ∀ θ > 0, 0 ≤ h θ)
    (k : ∀ θ > 0, h θ < a → ∀ s ∈ Set.Ioc 0 (C * θ), g s ≤ ρ * f s + η) :
    .ofReal ρ * ordOf r f ⊓ .ofReal (C * η / a) * ordOf a h ≤ ordOf (ρ * r + 2 * η) g := by
  refine inf_le_iff.2 (or_iff_not_imp_right.2 fun n => mul_ordOf_le q fun s p l => by_contra fun m => n (mul_ordOf_le (by positivity) fun θ t i => ?_))
  obtain le | le := le_total s (C * θ)
  · exact (m (le_ordOf p (by nlinarith [k θ t i s ⟨p, le⟩]))).elim
  have u := mul_pos c t
  refine le_ordOf u (le_trans (b := C * θ * η) ?_ (mul_le_mul_of_nonneg_left (by nlinarith [k θ t i _ ⟨u, le_rfl⟩, mono u p le]) u.le))
  grw [← nonneg θ t]
  exact le_of_eq (by rw [sub_zero]; field_simp)

theorem exists_doubling {P : ℝ → Prop} (small : ∀ᶠ s in 𝓝[>] 0, P s) (p : 0 < θ) (n : ¬P θ) : ∃ s > 0, 2 * s ≤ θ ∧ P s ∧ ¬P (2 * s) := by
  obtain ⟨ε, e, k⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 small
  obtain ⟨i, l⟩ := pow_unbounded_of_one_lt (θ / ε) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ e] at l
  induction i generalizing θ with
  | zero => exact (n (k ⟨p, by simpa using l⟩)).elim
  | succ i ih =>
    by_cases half : P (θ / 2)
    · exact ⟨_, half_pos p, by linarith, half, by rwa [mul_div_cancel₀ _ two_ne_zero]⟩
    · exact (ih (half_pos p) half (by rw [pow_succ] at l; linarith)).imp fun _ h => ⟨h.1, by linarith [h.2.1], h.2.2⟩

end SteinbergRankThree.Gauss.Count
