import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Depth

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Motives Maass RankTwoForms.Planes Filter Topology Finset Lin.Sub
open scoped BigOperators Classical

variable {ι α : Type} [Finite ι] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} [Q.Linear] {p : Nat.Primes} {κ x q g t D N δ : ℝ}

theorem sum_jetCorank_le {K : Lin} [Ranked K] {S : Finset α} (N C : α → K.Sub ι) (h : ∀ a ∈ S, ∀ b ∈ S, b ≠ a → C a ≤ N b) :
    ∑ a ∈ S, corank₃ (N a) ≤ corank₃ (S.inf N) + ∑ a ∈ S, corank₃ (N a ⊔ C a) := by
  induction S using Finset.cons_induction with
  | empty => simp [corank_nonneg₃]
  | cons a S n ih =>
    have l : C a ≤ S.inf N := Finset.le_inf fun b m => h a (by simp) b (by simp [m]) (ne_of_mem_of_not_mem m n)
    grw [sum_cons, sum_cons, inf_cons, ih fun a m b k => h a (by simp [m]) b (by simp [k]), ← corank_anti₂ (sup_le_sup_left l (N a))]
    rw [corank₃, corank₃, corank₃, corank₃, rk_sup_eq]; linarith

namespace Depth
variable (d : Depth W p) (F : Frame W Q) {Z : Qbar → L.Sub ι} {A C : L.Sub ι} {S : Finset Qbar}

def miss (X C : L.Sub ι) : ℝ := corank₃ (d.red X ⊔ d.red C)

theorem miss_nonneg : 0 ≤ d.miss A C := corank_nonneg₃ _
theorem miss_le : d.miss A C ≤ corank₃ A := (corank_anti₂ le_sup_left).trans_eq (by rw [corank₃, corank₃, Spec.rk_eq])

theorem corank_sup_cell {X} (o : On F.sitesᶜ X) (k : κ ∈ Set.Icc 0 1) (c) : corank₃ (X ⊔ (d.red (cells F κ {c})).pow ι) = κ * corank₃ X := by
  rw [corank₃, corank₃, rk_sup_eq, rk_inf_pow_redAt o (by simpa using on_cells F), rk_pow, Spec.rk_eq, rk_cells F k.1, max_eq_left (by simpa using k.2)]; simp; ring

theorem excess_reduction_cell_le (o : On F.sitesᶜ C) (c) : exc (d.red A) (d.red C ⊔ (d.red (cells F κ {c})).pow ι) ≤ exc A (C ⊔ (cells F κ {c}).pow ι) := by
  have := on_cells F (κ := κ) (U := {c})
  rw [← Lax.map_pow, ← redAt_sup_iff.2 (by rw [redAt_inf_pow (by sites), Lax.map_pow])]; exact Spec.excess_spec_le ..

variable (z : ∀ c, On F.sitesᶜ (Z c)) (o : On F.sitesᶜ C) (k : κ ∈ Set.Icc 0 1) (a : ∀ c ∈ S, exc A (Z c ⊔ (cells F κ {c}).pow ι) ≤ κ * x)
include z o k a

theorem sum_miss_le (l : ∀ c ∈ S, corank₃ (Z c) ≤ q) (gap : ∀ c ∈ S, corank₃ (d.red (cells F κ {c}) ⊔ d.red (cells F κ (S.erase c))) ≤ κ * g) :
    κ * ∑ c ∈ S, d.miss (Z c) C ≤ d.miss A C + #S * κ * (x + q * g) := by
  have := sum_jetCorank_le (S := S) (fun c => d.red (Z c) ⊔ d.red C ⊔ (d.red (cells F κ {c})).pow ι) (fun c => (d.red (cells F κ (S.erase c))).pow ι)
    fun a _ b m n => le_sup_of_le_right (by gcongr Lin.Sub.pow ι ?_; exact d.red.mono (cells_anti F (by simp [m, n])))
  simp only [d.corank_sup_cell F (Class.sup _ (on_redAt (z _)) (on_redAt o)) k, ← mul_sum] at this
  refine this.trans ?_
  grw [corank_eq_exc_top, excess_triangle₄ _ (d.red A ⊔ d.red C), ← corank_eq_exc_top, excess_finsetInf_le₃, add_assoc, ← sum_add_distrib,
    sum_le_card_nsmul _ _ (κ * x + q * (κ * g)) fun c m => add_le_add ?_ ?_]
  · rw [nsmul_eq_mul, miss]; exact le_of_eq (by ring)
  · grw [sup_right_comm, excess_sup_sup, excess_self₃, add_zero, d.excess_reduction_cell_le F (z c), a c m]
  refine le_trans (corank_anti₂ (Y := d.red (Z c) ⊔ (d.red (cells F κ {c}) ⊔ d.red (cells F κ (S.erase c))).pow ι) (by rw [Lin.Sub.pow_sup]; order))
    (le_of_eq_of_le ?_ (mul_le_mul (l c m) (gap c m) (corank_nonneg₃ _) ((corank_nonneg₃ _).trans (l c m))))
  rw [corank₃, corank₃, corank₃, rk_sup_eq, rk_redAt_inf_pow (Class.sup _ (on_redAt (on_cells F)) (on_redAt (on_cells F))) (z c), rk_pow, Spec.rk_eq]; simp; ring

theorem miss_le_sum (full : #S * κ = 1) (l : ∀ c ∈ S, q ≤ corank₃ (Z c)) (gap : ∀ c ∈ S, corank₃ (d.red (cells F κ {c}) ⊔ d.red (cells F κ (S.erase c))) ≤ 0) :
    d.miss A C ≤ corank₃ A - q + x + κ * ∑ c ∈ S, d.miss (Z c) C := by
  have bot : (S.inf fun c => d.red (cells F κ {c})) = ⊥ := rk_eq_zero.1 <| (rk_nonneg _).antisymm' <| by
    have := sum_jetCorank_le (S := S) (fun c => d.red (cells F κ {c})) (fun c => d.red (cells F κ (S.erase c))) fun a _ b m n => d.red.mono (cells_anti F (by simp [m, n]))
    grw [sum_nonpos gap] at this
    simpa [corank₃, rk_cells F k.1, k.2, full] using this
  have := excess_finsetInf_le₃ (d.red A ⊓ d.red C) S fun c => (d.red (cells F κ {c})).pow ι
  rw [show (S.inf fun c => (d.red (cells F κ {c})).pow ι) = ⊥ from (apply_inf_eq_inf_comp (Lin.Sub.pow ι) (fun _ _ => Lin.Sub.pow_inf ..) (by simp)).symm.trans
    (by rw [bot]; simp), exc, sup_bot_eq, rk_bot] at this
  grw [sum_le_sum (g := fun c => κ * (x + rk C - q) + κ * d.miss (Z c) C) fun c m => ?_, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_assoc, full, ← mul_sum] at this
  · rw [miss, corank₃, corank₃, rk_sup_eq, Spec.rk_eq, Spec.rk_eq]; linarith
  have e₁ := d.corank_sup_cell F (on_redAt (z c)) k c
  have e₂ := d.corank_sup_cell F (on_redAt o) k c
  have e₃ := d.corank_sup_cell F (Class.sup _ (on_redAt (z c)) (on_redAt o)) k c
  have e₄ := d.corank_sup_cell (ι := ι) F (Class.bot _) k c
  have e₅ := (d.excess_reduction_cell_le F (z c) c).trans (a c m)
  generalize (d.red (cells F κ {c})).pow ι = K at *
  grw [excess_triangle₄ _ ((d.red (Z c) ⊔ K) ⊓ (d.red C ⊔ K)), excess_inf_inf, e₅, excess_eq_zero₂.2 le_sup_left]
  rw [exc, sup_eq_left.2 (le_inf le_sup_right le_sup_right)]
  rw [sup_sup_distrib_right, corank₃, rk_sup_eq] at e₃
  have := mul_le_mul_of_nonneg_left (l c m) k.1
  simp only [miss, corank₃, Spec.rk_eq, rk_bot, bot_sup_eq, red] at *
  linarith

end Depth

variable (W) in
structure IsPencil (q D N δ : ℝ) (Z : Qbar → L.Sub ι) : Prop where
  out : ∃ (T : Set Site) (Y : (line W).Ω.Sub ι) (B : Finset Qbar), T.Countable ∧ (∀ c, On T (Z c)) ∧ Bdl Y ∧ ht Y ≤ q * D ∧ |corank₃ Y - q| ≤ q * δ ^ 2 ∧ #B ≤ N ∧
    ∀ c ∉ B, distAt ((D / N) • (line W).div c) Y ((line W).emb (Z c)) ≤ q * δ ^ 2

variable (W p) in
def Spaced (t : ℝ) (S : Finset Qbar) : Prop := ∀ c ∈ S, Whole W p c ∧ ∃ f, Whole W p f ∧ HasDepth W p t (f * ∏ u ∈ S.erase c, (c - u))

theorem IsPencil.schwarz {Z : Qbar → L.Sub ι} (h : IsPencil W q D N δ Z) (q0 : 0 < q) (D0 : 0 < D) (N1 : 1 ≤ N) (d0 : 0 < δ) (d1 : δ ≤ 1 / 20) :
    ∃ B : Finset Qbar, #B ≤ N ∧ (∀ c ∉ B, corank₃ (Z c) ≤ q * (1 + δ)) ∧ ∀ (d : Depth W p) (C : L.Sub ι) {S U : Finset Qbar} {n : ℕ} {t}, Disjoint S B → Disjoint U B → #S = n → #U = n →
      3 * N ≤ δ ^ 4 * n → Spaced W p t S → Spaced W p 0 U → D * t ≤ δ ^ 3 * n * d.θ → ∑ c ∈ S, d.miss (Z c) C ≤ ∑ c ∈ U, d.miss (Z c) C + n * (q * (25 * δ)) := by
  obtain ⟨T, Y, B, count, on, bdl, deg, rank, few, near⟩ := h
  have sq : δ ^ 2 ≤ δ / 20 := by nlinarith
  have qs := mul_le_mul_of_nonneg_left sq q0.le
  have qd := mul_pos q0 d0
  rw [abs_le] at rank
  have co {c} (n : c ∉ B) : q * (1 - δ) ≤ corank₃ (Z c) ∧ corank₃ (Z c) ≤ q * (1 + δ) := by
    have a := (abs_rk_sub_le ..).trans (distAt_eq ((line W).posDiv c (show 0 < D / N by positivity)) Y _ ▸ near c n)
    simp only [Spec.rk_eq, Emb.rk_eq, abs_le, corank₃] at a rank ⊢
    constructor <;> linarith
  refine ⟨B, few, fun _ n => (co n).2, fun d C S U n t s u cs cu many small big deep => ?_⟩
  obtain ⟨T', c', o'⟩ := exists_on C
  obtain ⟨T'', c'', o''⟩ := exists_on Y
  obtain ⟨Λ, fresh⟩ := Levels.exists_fresh (W := W) (count.union (c'.union c''))
  have l0 : 0 < D / δ ^ 2 := by positivity
  have sc := Λ.scale_width l0
  simp only [← Λ.sites_frame (D / δ ^ 2), Set.union_subset_iff, ← Set.subset_compl_iff_disjoint_right] at fresh
  generalize Λ.frame (D / δ ^ 2) = F at fresh
  have z c := On.mono (on c) fresh.1
  have n0 : (0 : ℝ) < n := pos_of_mul_pos_right (lt_of_lt_of_le (by linarith) many) (by positivity)
  obtain ⟨j, lo, hi⟩ : ∃ j : ℕ, 2 * N ≤ j * δ ^ 2 ∧ j * δ ^ 2 ≤ 3 * N := ⟨⌈2 * N / δ ^ 2⌉₊, (div_le_iff₀ (by positivity)).1 (Nat.le_ceil _), by
    grw [Nat.ceil_lt_add_one (by positivity)]; field_simp; linarith⟩
  have j0 : (0 : ℝ) < j := pos_of_mul_pos_left (lt_of_lt_of_le (by linarith) lo) (by positivity)
  have jk : j * (n : ℝ)⁻¹ ≤ δ ^ 2 := (mul_inv_le_iff₀ n0).2 (le_of_mul_le_mul_right (by linarith) (sq_pos_of_pos d0))
  have k : (n : ℝ)⁻¹ ≤ δ ^ 2 := (le_mul_of_one_le_left (by positivity) (mod_cast j0)).trans jk
  have t0 : 0 < (1 + δ) * (D / δ ^ 2) / j := by positivity
  obtain ⟨A, a, b⟩ := roch F (sc.symm ▸ l0) z (On.mono o'' fresh.2.2) bdl (B := B) (ε := q * δ ^ 2) t0 (fun c n => by
    have := loss_red_anti (U := (line W).div c) ⟨(line W).div_nonneg c, by simp⟩ t0 (t := D / N) (by field_simp; nlinarith) Y ((line W).emb (Z c))
    rw [loss_red_eq ((line W).posDiv c t0), loss_red_eq ((line W).posDiv c (by positivity))] at this
    linarith [near c n]) (inv_pos.2 n0) (by linarith) (j := j) d0 (by rw [sc]; field_simp)
  have y : corank₃ Y ≤ q * (1 + δ / 20) := by linarith
  have y0 := corank_nonneg₃ Y
  replace a : corank₃ A ≤ q * (1 + 2 * δ) := by grw [a, jk, y, sq]; nlinarith
  replace b c (m : c ∉ B) : exc A (Z c ⊔ (cells F (n : ℝ)⁻¹ {c}).pow ι) ≤ (n : ℝ)⁻¹ * (7 * q * δ) := by
    refine (b c m).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    grw [sc, deg, k, y]; field_simp; linarith
  have gap {S t} (h : Spaced W p t S) (e : #S = n) c (m : c ∈ S) := let ⟨a, _, b, k⟩ := h c m
    show _ ≤ (n : ℝ)⁻¹ * (2 * (n : ℝ)⁻¹ * _ * t / d.θ) from d.corank_cells_le F k (inv_pos.2 n0).le (notMem_erase c S)
      (by rw [← Nat.cast_add_one, card_erase_add_one m, e]; exact mul_inv_le_one) a (fun u m => (h u (mem_of_mem_erase m)).1) b rfl
  have I : (n : ℝ)⁻¹ ∈ Set.Icc 0 1 := ⟨by positivity, by linarith⟩
  have first := d.sum_miss_le F z (On.mono o' fresh.2.1) I (fun c m => b c (disjoint_left.1 s m)) (fun c m => (co (disjoint_left.1 s m)).2) (g := 2 * δ)
    fun c m => (gap small cs c m).trans (by have := d.pos; rw [sc]; field_simp; linarith)
  have second := d.miss_le_sum F z (On.mono o' fresh.2.1) I (fun c m => b c (disjoint_left.1 u m)) (by rw [cu, mul_inv_cancel₀ n0.ne'])
    (fun c m => (co (disjoint_left.1 u m)).1) fun c m => by simpa using gap big cu c m
  rw [cs, mul_inv_cancel₀ n0.ne'] at first
  refine le_of_mul_le_mul_left ?_ (inv_pos.2 n0)
  rw [mul_add, inv_mul_cancel_left₀ n0.ne']
  linarith

end FormsAsCovers.Blur.Gauss
