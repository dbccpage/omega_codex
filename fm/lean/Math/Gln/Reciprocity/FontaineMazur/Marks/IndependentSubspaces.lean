import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.Amplification
import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Basic

noncomputable section

open Finset MetricLattice CompleteMetricLattice

namespace FontaineMazurTheory.Windows

variable {Λ : DepthSpace} {G : Ground Λ} {δ : Λ} {C C' e : ℝ} {Φ Ψ : G.Sub → G.Sub} {K : Type}

theorem val_le_one (S : G.Sub) : val S ≤ 1 := (val_mono le_top).trans_eq G.dim_eq

theorem val_sup_le_card_mul (t : Finset K) {M : K → G.Sub} (h : ∀ i, val (M i) ≤ e) : val (t.sup M) ≤ #t * e := by
  have := relVal_finset_sup_le_sum t M ⊥
  simp only [relVal_of_ge bot_le, Bundle.val_bot, sub_zero] at this
  simpa using this.trans (sum_le_sum fun i _ => h i)

structure Steady (C : ℝ) (Φ : G.Sub → G.Sub) : Prop where
  nonneg : 0 ≤ C
  degGE : ∀ {S : G.Sub} {a}, S.DegGE a → (Φ S).DegGE (C * a)
  dist_le : ∀ S T, dist (Φ S) (Φ T) ≤ C * dist S T
  dist_red_le : ∀ {δ : Λ}, 0 ≤ δ → ∀ S T, dist ((Φ S).red δ) ((Φ T).red δ) ≤ C * dist (S.red δ) (T.red δ)
  contact_le : ∀ {δ : Λ}, 0 ≤ δ → ∀ S T, contact δ (Φ S) (Φ T) ≤ C * contact δ S T

theorem Steady.comp (h : Steady C Φ) (h' : Steady C' Ψ) : Steady (C * C') fun S => Φ (Ψ S) :=
  have := h.nonneg
  ⟨mul_nonneg this h'.nonneg, fun k => mul_assoc C _ _ ▸ h.degGE (h'.degGE k),
    fun S T => by grw [h.dist_le, h'.dist_le, mul_assoc], fun hδ S T => by grw [h.dist_red_le hδ, h'.dist_red_le hδ, mul_assoc],
    fun hδ S T => by grw [h.contact_le hδ, h'.contact_le hδ, mul_assoc]⟩

variable (G) in
theorem exists_half : ∃ Φ : G.Sub → G.Sub, Steady 1 Φ ∧ (∀ S, val (Φ S) = 2⁻¹) ∧ ∀ S T, dist S T / 2 ≤ dist (Φ S) (Φ T) := by
  obtain ⟨p⟩ := G.nonempty_cells (w := fun _ : Fin 2 => 2⁻¹) (by simp) (by simp)
  obtain ⟨U, deg, dim, chain⟩ : ∃ U : G.Sub → G.Sub, (∀ S, (U S).DegGE 0) ∧ (∀ S, val (U S) = 1 - val S) ∧
      ∀ S T, U S ≤ U T ∨ U T ≤ U S := ⟨fun S => G.uniform.above (val S), fun _ => G.uniform.degGE_above _,
    fun S => by simp [Uniform.val_above, val_le_one, val_nonneg],
    fun _ _ => (le_total ..).imp (G.uniform.anti ·) (G.uniform.anti ·)⟩
  refine ⟨fun S => p.directSum G.tensor ![S, U S], ⟨zero_le_one, fun {S a} h => ?_, fun S T => ?_, fun {δ} hδ S T => ?_,
    fun {δ} hδ S T => ?_⟩, fun S => ?_, fun S T => ?_⟩
  · exact (p.degGE_directSum _ _ (a := fun _ => a) (Fin.forall_fin_two.2 ⟨h, (deg S).mono h.nonpos⟩)).mono (by simp)
  · simp [Cells.dist_directSum, dist_eq_dist_val (chain S T), dim, Real.dist_eq]
    rw [show 1 - val S + val T - 1 = val T - val S by ring]
    linarith [abs_val_sub_val_le T S, dist_comm S T]
  · obtain le | le := chain S T <;>
    · simp [dist_red, Cells.lengthMod_directSum _ _ _ _ hδ, lengthMod_of_le le, lengthMod_of_ge hδ le, dim]
      linarith [le_lengthMod hδ S T, le_lengthMod hδ T S, lengthMod_nonneg δ S T, lengthMod_nonneg δ T S]
  · simp [contact, Cells.lengthMod_directSum _ _ _ _ hδ, Cells.relVal_directSum, lengthMod_eq_of_degGE hδ (deg S) (deg T)]
    linarith [lengthMod_le hδ S T]
  · simp [Cells.val_directSum, dim]; ring
  · simp [Cells.dist_directSum, div_eq_inv_mul]

theorem contact_product_le (hδ : 0 ≤ δ) (S S' T T' : G.Sub) :
    contact δ (G.tensor.left S ⊓ G.tensor.right T) (G.tensor.left S' ⊓ G.tensor.right T') ≤
      contact δ S S' + contact δ T T' := by
  rw [← relVal_red_inf hδ, inf_inf_inf_comm (G.tensor.left S), ← map_inf, ← map_inf]
  simp only [G.tensor.red_inf hδ]
  rw [inf_inf_inf_comm, map_inf, map_inf]
  refine (le_of_add_le_of_nonneg_left (relVal_inf_add_relVal_sup_le ..) (relVal_nonneg ..)).trans ?_
  simp [relVal_red_inf hδ, Tensor.contact_left, Tensor.contact_right]

theorem le_lengthMod_product (hδ : 0 ≤ δ) (S S' T T' : G.Sub) : relVal S S' * lengthMod δ T T' - contact δ S S' ≤
    lengthMod δ (G.tensor.left S ⊓ G.tensor.right T) (G.tensor.left S' ⊔ G.tensor.right T') := by
  have eq : G.tensor.left S ⊓ G.tensor.right T ⊔ G.tensor.left S' ⊓ G.tensor.right T =
      G.tensor.left (S ⊔ S') ⊓ G.tensor.right T := by
    refine eq_of_le_of_val_le (by rw [map_sup]; order) ?_
    have := val_sup_add_val_inf (G.tensor.left S ⊓ G.tensor.right T) (G.tensor.left S' ⊓ G.tensor.right T)
    rw [← inf_inf_distrib_right, ← map_inf] at this
    simp only [Tensor.val_inf] at this ⊢
    linear_combination val T * val_sup_add_val_inf S S' - this
  have := lengthMod_sup_le hδ (G.tensor.left S ⊓ G.tensor.right T) (G.tensor.left S' ⊓ G.tensor.right T)
    (G.tensor.left S' ⊔ G.tensor.right T')
  rw [eq, G.tensor.lengthMod_inf_sup_of_le hδ le_sup_right, ← relVal_eq_val_sup_sub,
    lengthMod_of_le (inf_le_left.trans (le_sup_left (a := G.tensor.left S')))] at this
  linarith [contact_product_le hδ S S' T T, contact_of_le (le_refl T) δ]

def power : ℕ → G.Sub → G.Sub
  | 0, _ => ⊤
  | k + 1, S => G.tensor.left S ⊓ G.tensor.right (power k S)

theorem val_power (k : ℕ) (S : G.Sub) : val (power k S) = val S ^ k := by
  induction k with
  | zero => simp [power]
  | succ k ih => rw [power, Tensor.val_inf, ih, pow_succ']

theorem power_inf (k : ℕ) (S T : G.Sub) : power k (S ⊓ T) = power k S ⊓ power k T := by
  induction k with
  | zero => simp [power]
  | succ k ih => simp only [power, ih, map_inf]; exact inf_inf_inf_comm ..

variable (G) in
theorem steady_power (k : ℕ) : Steady k (power (G := G) k) := by
  induction k with
  | zero => constructor <;> simp [power, Bundle.Sub.DegGE.top, contact_of_le]
  | succ k ih =>
    refine ⟨by positivity, fun h => ?_, fun S T => ?_, fun {δ} hδ S T => ?_, fun hδ S T => ?_⟩ <;>
      simp only [power, Nat.cast_succ]
    · rw [G.left_eq, G.right_eq]
      exact (((G.rename _).degGE_sub h).inf ((G.rename _).degGE_sub (ih.degGE h))).mono (by linarith)
    · grw [dist_inf_inf_le_add, Tensor.dist_left, Tensor.dist_right, G.dim_eq, ih.dist_le]
      linarith
    · have := ih.dist_red_le hδ S T
      grw [G.tensor.red_inf hδ, G.tensor.red_inf hδ, dist_inf_inf_le_add]
      simp only [dist_red, Tensor.lengthMod_left, Tensor.lengthMod_right, G.dim_eq] at this ⊢
      linarith
    · grw [contact_product_le hδ, ih.contact_le hδ]
      linarith

theorem le_lengthMod_power (hδ : 0 ≤ δ) {S : G.Sub} {T : K → G.Sub} {t : Finset K} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ i ∈ t, ρ ≤ relVal S (T i) ∧ contact δ S (T i) ≤ e) :
    size δ * ρ ^ #t - #t * e ≤ lengthMod δ (power #t S) (t.sup fun i => power #t (T i)) := by
  induction t using cons_induction with
  | empty => simp [power, lengthMod_of_ge hδ]
  | cons i t _ ih =>
    obtain ⟨⟨far, small⟩, rest⟩ := (forall_mem_cons ..).1 h
    have one : ρ ≤ 1 := far.trans ((sub_le_self _ (val_nonneg _)).trans (val_le_one S))
    have he := (contact_nonneg hδ ..).trans small
    rw [card_cons, sup_cons]
    refine le_trans ?_ ((le_lengthMod_product hδ S (T i) (power #t S) (t.sup fun i => power #t (T i))).trans
      (lengthMod_mono le_rfl le_rfl (sup_le_sup inf_le_left (Finset.sup_le fun j mem =>
        inf_le_right.trans (OrderHomClass.mono _ (le_sup_of_le mem le_rfl))))))
    grw [← mul_le_mul_of_nonneg_right far (lengthMod_nonneg ..), ← ih rest, small, Nat.cast_succ, pow_succ]
    nlinarith [mul_nonneg (Nat.cast_nonneg #t) he]

variable [Fintype K] [Nonempty K] {M : K → G.Sub}

def Spans (δ : Λ) (e : ℝ) (M : K → G.Sub) : Prop := ∀ Z, relVal G.o Z ≤ ∑ i, relVal ((M i).red δ) Z + e

omit [Nonempty K] in
theorem Spans.mono (h : Spans δ e M) {e' : ℝ} (le : e ≤ e') : Spans δ e' M := fun Z => by grw [h Z, le]

omit [Nonempty K] in
theorem Spans.relVal_le (h : Spans δ e M) {Z : G.Lat} (le : ∀ i, (M i).red δ ≤ Z) : relVal G.o Z ≤ e := by
  simpa [relVal_eq_zero_iff.2 (le _)] using h Z

theorem relVal_o_red (hδ : 0 ≤ δ) (S : G.Sub) : relVal G.o (S.red δ) = size δ * (1 - val S) := by
  rw [relVal_of_ge (S.red_le_o hδ), S.val_red hδ, G.val_o, G.dim_eq]; ring

theorem spans_of_le (hδ : 0 ≤ δ) (N : K → G.Sub) (le : ∀ i j, j ≠ i → M j ≤ N i) :
    Spans δ (size δ - ∑ i, lengthMod δ (M i) (N i)) M := fun Z => by
  have key (t : Finset K) (ne : t.Nonempty) :
      relVal (t.sup' ne fun i => (M i).red δ) Z ≤ ∑ i ∈ t, relVal ((M i).red δ) Z ∧
      ∑ i ∈ t, lengthMod δ (M i) (N i) - size δ ≤ val (t.sup' ne fun i => (M i).red δ) := by
    induction ne using Nonempty.cons_induction with
    | singleton i =>
      have := (lengthMod_mono le_rfl le_rfl (bot_le (a := N i))).trans_eq (lengthMod_of_ge hδ (bot_le (a := M i)))
      simpa [Bundle.Sub.val_red hδ, mul_sub] using this
    | cons i t out ne ih =>
      rw [sup'_cons ne, sum_cons, sum_cons]
      have gain : lengthMod δ (M i) (N i) ≤ _ := relVal_mono le_rfl
        (sup'_le ne _ fun j mem => Bundle.Sub.red_mono (le i j (ne_of_mem_of_not_mem mem out)) δ)
      have sub := le_of_add_le_of_nonneg_right
        (relVal_inf_add_relVal_sup_le ((M i).red δ) Z (t.sup' ne fun i => (M i).red δ) Z) (relVal_nonneg ..)
      rw [relVal_eq_val_sup_sub] at gain
      rw [sup_idem] at sub
      constructor <;> linarith
  have := relVal_triangle G.o (univ.sup' univ_nonempty fun i => (M i).red δ) Z
  rw [relVal_of_ge (sup'_le _ _ fun i _ => (M i).red_le_o hδ), G.val_o] at this
  linarith [key univ univ_nonempty]

theorem Spans.lengthMod_sup_le (h : Spans δ e M) (hδ : 0 ≤ δ) (small : ∀ i, val (M i) ≤ (Fintype.card K : ℝ)⁻¹)
    (t : Finset K) (T : G.Sub) : lengthMod δ (t.sup M) T ≤ ∑ i ∈ t, lengthMod δ (M i) T + e := by
  classical
  have nonneg := size_nonneg hδ
  have main := h ((t.sup M).red δ ⊓ T.red δ)
  have out (i) : relVal ((M i).red δ) ((t.sup M).red δ ⊓ T.red δ) ≤ size δ * (Fintype.card K : ℝ)⁻¹ := by
    grw [← small i]
    simpa using (relVal_mono le_rfl (le_inf (Bundle.Sub.red_mono bot_le δ) (Bundle.Sub.red_mono bot_le δ))).trans_eq
      (lengthMod_of_ge hδ (bot_le (a := M i)))
  have inside (i) (mem : i ∈ t) : relVal ((M i).red δ) ((t.sup M).red δ ⊓ T.red δ) = lengthMod δ (M i) T := by
    rw [inf_comm, relVal_inf_eq_of_le (Bundle.Sub.red_mono (le_sup mem) δ), lengthMod]
  grw [← sum_add_sum_compl t, sum_congr rfl inside, sum_le_sum (s := tᶜ) fun i _ => out i, sum_const, nsmul_eq_mul,
    relVal_of_ge (inf_le_right.trans (T.red_le_o hδ)), G.val_o] at main
  have total : (#t + #tᶜ : ℝ) * (Fintype.card K : ℝ)⁻¹ = 1 := by simp [← Nat.cast_add]
  grw [lengthMod, relVal, Bundle.Sub.val_red hδ, val_sup_le_card_mul t small, G.dim_eq]
  linear_combination main + size δ * total

variable (K) in
structure Separates (c ε C : ℝ) (Φ : G.Sub → G.Sub) : Prop where
  nonneg : 0 ≤ C
  val_le : ∀ S, val (Φ S) ≤ (Fintype.card K : ℝ)⁻¹
  degGE : ∀ {S : G.Sub} {a}, S.DegGE a → (Φ S).DegGE (C * a)
  dist_le : ∀ S T, dist (Φ S) (Φ T) ≤ C * dist S T
  lengthMod_le : ∀ {δ : Λ}, 0 ≤ δ → ∀ S T, lengthMod δ (Φ S) (Φ T) ≤ C * dist (S.red δ) (T.red δ) + ε * size δ
  spans : ∀ {δ : Λ}, 0 ≤ δ → ∀ {A : K → G.Sub} {e}, (∀ i j, i ≠ j → c ≤ dist (A i) (A j) ∧ contact δ (A i) (A j) ≤ e) →
    Spans δ (ε * size δ + Fintype.card K * C * e) fun i => Φ (A i)

variable (G K) in
theorem exists_separates {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) : ∃ (C : ℝ) (Φ : G.Sub → G.Sub), Separates K c ε C Φ := by
  classical
  obtain ⟨H, steady, half, far⟩ := exists_half G
  obtain ⟨q, hq, lt, le⟩ : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ 1 - c / 2 ≤ q := ⟨max 0 (1 - c / 2), by simp, by simpa, by simp⟩
  obtain ⟨n, card⟩ : ∃ n, ∀ i : K, #(univ.erase i) = n := ⟨Fintype.card K - 1, by simp⟩
  obtain ⟨k, hk⟩ := ((((tendsto_pow_atTop_nhds_zero_of_lt_one hq lt).const_sub 1).pow n).eventually_const_le
    (u := 1 - ε / 2) (by simpa)).exists
  have one : (1 : ℝ) ≤ Fintype.card K := mod_cast Fintype.card_pos
  obtain ⟨α, hα, eq⟩ : ∃ α > (0 : ℝ), (2⁻¹ ^ k) ^ n = α := ⟨_, by positivity, rfl⟩
  obtain ⟨Θ⟩ := G.nonempty_amplifier (r := Fintype.card K * α) (ε := ε / 2 / Fintype.card K) (by positivity) (by positivity)
  have first := (steady_power G k).comp steady
  have second := (steady_power G n).comp first
  have dim (S) : val (power n (power k (H S))) = α := by rw [val_power, val_power, half, eq]
  refine ⟨n * (k * 1) / (Fintype.card K * α), fun S => Θ.sub (power n (power k (H S))), by positivity,
    fun S => (Θ.val_le _).trans_eq (by rw [dim]; field), fun h => ?_, fun S T => ?_, fun {δ} hδ S T => ?_, fun {δ} hδ A e h => ?_⟩
  · exact (Θ.degGE (second.degGE h)).mono (div_mul_eq_mul_div ..).le
  · grw [Θ.dist_le, second.dist_le, div_mul_eq_mul_div]
  · have := size_nonneg hδ
    grw [Θ.lengthMod_le hδ, le_of_add_le_of_nonneg_left ((dist_red ..).ge.trans (second.dist_red_le hδ S T)) (lengthMod_nonneg ..),
      div_le_self (half_pos hε).le one, half_le_self hε.le, div_mul_eq_mul_div]
  · have := size_nonneg hδ
    have each (i) : (size δ * (α * (1 - ε / 2)) - n * (k * 1 * e)) / (Fintype.card K * α) - ε / 2 / Fintype.card K * size δ ≤
        lengthMod δ (Θ.sub (power n (power k (H (A i))))) (Θ.sub ((univ.erase i).sup fun j => power n (power k (H (A j))))) := by
      refine le_trans ?_ (Θ.le_lengthMod hδ ?_)
      · gcongr
        grw [hk, ← eq, ← mul_pow, ← card i]
        refine le_lengthMod_power hδ (mul_nonneg (by positivity) (sub_nonneg.2 (pow_le_one₀ hq lt.le))) fun j mem => ?_
        obtain ⟨apart, small⟩ := h i j (ne_of_mem_erase mem).symm
        refine ⟨?_, by grw [first.contact_le hδ, small]⟩
        rw [relVal, ← power_inf, val_power, val_power, half, mul_one_sub, ← mul_pow]
        refine sub_le_sub_left (pow_le_pow_left₀ (val_nonneg _) ?_ k) _
        linarith [far (A i) (A j), dist_eq_val_add_sub (H (A i)) (H (A j)), half (A i), half (A j)]
      · exact (val_mono (_root_.sup_le (le_sup_of_le (mem_univ i) le_rfl) (sup_mono (subset_univ _)))).trans
          (val_sup_le_card_mul univ fun j => (dim (A j)).le)
    refine (spans_of_le hδ (fun i => Θ.sub ((univ.erase i).sup fun j => power n (power k (H (A j)))))
      fun i j ne => OrderHomClass.mono _ (le_sup_of_le (mem_erase.2 ⟨ne, mem_univ j⟩) le_rfl)).mono ?_
    grw [← sum_le_sum fun i _ => each i, sum_const, nsmul_eq_mul, card_univ]
    exact le_of_eq (by field)

end FontaineMazurTheory.Windows
