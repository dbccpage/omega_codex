import Gln.Reciprocity.FontaineMazur.Boxes.RandomWalk.MarkingValue
import Gln.Reciprocity.FontaineMazur.Boxes.Local.Barycentre

noncomputable section

open Finset Real Filter Topology FontaineMazurTheory.Traces CatZeroCone EuclideanCone
open scoped NNReal BigOperators

namespace FontaineMazurTheory.Boxes

variable {Γ : Type} [Group Γ] {Ω : Type} [Finite Ω] [Nonempty Ω] {W : FrobeniusSetting Γ} {Λ b A θ X : ℝ} {m : ℕ}
  [NeZero m]

variable (m) in
def cellOf (u : ℝ) : Fin m := Fin.ofNat m ⌊m * u⌋₊

theorem mem_cellOf {u : ℝ} (hu : u ∈ Set.Ico 0 1) :
    (cellOf m u : ℕ) / m ≤ u ∧ u < (cellOf m u : ℕ) / m + 1 / m := by
  have pos : (0 : ℝ) < m := mod_cast NeZero.pos m
  have nonneg := mul_nonneg pos.le hu.1
  rw [cellOf, Fin.val_ofNat, Nat.mod_eq_of_lt ((Nat.floor_lt nonneg).2 (by nlinarith [hu.2])), ← add_div,
    div_le_iff₀' pos, lt_div_iff₀' pos]
  exact ⟨Nat.floor_le nonneg, Nat.lt_floor_add_one _⟩

theorem cellOf_eq {u u' : ℝ} (hu : 0 ≤ u) (le : u ≤ u') (hu' : u' < 1)
    (h : ∀ i : Fin m, ((i : ℕ) : ℝ) / m ∉ Set.Icc u u') : cellOf m u = cellOf m u' := by
  have pos : (0 : ℝ) < m := mod_cast NeZero.pos m
  have h₁ := mem_cellOf (m := m) ⟨hu, le.trans_lt hu'⟩
  have h₂ := mem_cellOf (m := m) ⟨hu.trans le, hu'⟩
  have lt := lt_of_not_ge fun ge => h (cellOf m u') ⟨ge, h₂.1⟩
  have k₁ := lt.trans h₁.2
  have k₂ := (h₁.1.trans le).trans_lt h₂.2
  rw [← add_div, div_lt_div_iff_of_pos_right pos] at k₁ k₂
  norm_cast at k₁ k₂
  omega

theorem log_sub_mem_Ico {p : ℕ} {y : ℝ} (h : p ∈ window 1 (exp y)) : log p - y ∈ Set.Ico 0 1 := by
  rw [mem_window_exp] at h
  constructor <;> linarith

variable (m) in
theorem eventually_sum_cells_le : ∀ᶠ y in atTop, ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) →
    ∑ p ∈ window 1 (exp y), log p / p * f (cellOf m (log p - y)) ≤ 2 / m * ∑ i, f i := by
  have pos : (0 : ℝ) < m := mod_cast NeZero.pos m
  filter_upwards [eventually_all.2 fun i : Fin m => ((tendsto_weight_window_exp (w := 1 / m) (by positivity)).comp
    (tendsto_atTop_add_const_right _ (((i : ℕ) : ℝ) / m) tendsto_id)).eventually
    (eventually_le_nhds (div_lt_div_of_pos_right one_lt_two pos))] with y light f hf
  rw [← sum_fiberwise _ fun p : ℕ => cellOf m (log p - y), mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2], ← sum_mul]
  refine mul_le_mul_of_nonneg_right ((Window.weight_mono fun p hp => ?_).trans (light i)) (hf i)
  obtain ⟨mem, rfl⟩ := mem_filter.1 hp
  have := mem_cellOf (m := m) (log_sub_mem_Ico mem)
  exact mem_window_exp.2 ⟨(mem_window.1 mem).1, by simp only [id]; linarith, by simp only [id]; linarith⟩

theorem sq_le_sq_add_of_le {x y d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 ≤ d) (bound : x ≤ 4 * A) (le : x ≤ y + d) :
    x ^ 2 ≤ y ^ 2 + 8 * A * d := by
  nlinarith [sq_nonneg (x - y), mul_le_mul_of_nonneg_left le hx, mul_le_mul_of_nonneg_right bound hd]

theorem norm_sq_le_of_data {M : Model} {B d : ℝ} {z z' : ∀ p, M.Place p → M.Point Ω} {η η' : M.Point Ω} {y : ℝ}
    (h : M.IsBarycentre (window 1 (exp y)) B z η) (h' : M.IsBarycentre (window 1 (exp y)) B z' η')
    (bound : ∀ p v, ‖z p v‖ ≤ A) (near : (M.integral (window 1 (exp y)) fun p v => dist (z p v) (z' p v)) ≤ d) :
    ‖η‖ ^ 2 ≤ ‖η'‖ ^ 2 + 8 * A * d := by
  have hA := (EuclideanCone.norm_nonneg _).trans (bound 0 (Classical.arbitrary _))
  have le := (h.dist_le h').trans near
  refine sq_le_sq_add_of_le (EuclideanCone.norm_nonneg _) (EuclideanCone.norm_nonneg _) (dist_nonneg.trans le)
    ((h.norm_le fun _ _ _ => bound ..).trans
      (mul_le_mul_of_nonneg_right (Window.weight_le_four le_rfl (exp_pos y)) hA)) ?_
  linarith [(abs_le.1 (cone_abs_norm_sub_le η η')).2]

theorem integral_window_le {M : Model} {f : ∀ p, M.Place p → ℝ} {y : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ p ∈ window 1 (exp y), ∀ v, f p v ≤ θ) : M.integral (window 1 (exp y)) f ≤ 4 * θ :=
  (M.integral_le h).trans (mul_le_mul_of_nonneg_right (Window.weight_le_four le_rfl (exp_pos y)) hθ)

namespace FrobModel

variable (S : FrobModel Γ) {sheets : Finset Γ} {z z' : ℝ → Γ → S.Point Ω}

theorem isBarycentre_centre_exp (z : ℝ → Γ → S.Point Ω) (hb : 0 < b) (y : ℝ) (γ : Γ) :
    S.IsBarycentre (window 1 (exp y)) (b * exp y) (fun p v => z (log p - y) (γ⁻¹ * S.frob v))
      (S.centre z b (exp y) γ) := by
  simpa only [log_exp] using S.isBarycentre_centre z hb (exp_pos y) γ

theorem sum_localTerm_sub (s : Finset ℕ) (x x' : ℕ → Γ → S.Point Ω) :
    ∑ p ∈ s, log p / p * (S.localTerm sheets z b X p (x' p) - S.localTerm sheets z b X p (x p)) =
      𝔼 γ ∈ sheets, (S.gain s (b * X) (fun p v => x' p (γ⁻¹ * S.frob v)) (S.centre z b X γ) -
        S.gain s (b * X) (fun p v => x p (γ⁻¹ * S.frob v)) (S.centre z b X γ)) := by
  simp only [Model.gain, Model.integral, expect_sub_distrib, expect_sum_comm, ← mul_expect, localTerm, mul_sub,
    sum_sub_distrib]

theorem abs_localTerm_le (ne : sheets.Nonempty) (bound : ∀ u g, ‖z u g‖ ≤ A) (hb : 0 < b) (hX : 0 < X) (p : ℕ)
    {x : Γ → S.Point Ω} (hx : ∀ g, ‖x g‖ ≤ A) : |S.localTerm sheets z b X p x| ≤ 4 * A * A := by
  have hA := (EuclideanCone.norm_nonneg _).trans (hx 1)
  exact (abs_expect_le ..).trans (expect_le ne fun γ _ => (abs_expect_le ..).trans (expect_le univ_nonempty
    fun v _ => (Points.Pairing.abs_pair_le ..).trans (mul_le_mul (S.norm_centre_le_four_mul bound hb hX γ) (hx _)
      (EuclideanCone.norm_nonneg _) (by positivity))))

theorem sum_localTerm_sub_le (ne : sheets.Nonempty) (hb : 0 < b) (hθ : 0 ≤ θ) {y : ℝ} {x : ℕ → Γ → S.Point Ω}
    (bound : ∀ p g, ‖x p g‖ ≤ A) (symmetry : ∀ γ : Γ, ∃ σ : Equiv.Perm Ω, ∀ p ∈ window 1 (exp y), ∀ v : S.Place p,
      dist (x p (γ⁻¹ * S.frob v)) (S.relabel σ (z (log p - y) (γ⁻¹ * S.frob v))) ≤ θ) :
    ∑ p ∈ window 1 (exp y), log p / p * (S.localTerm sheets z b (exp y) p (x p) -
      S.localTerm sheets z b (exp y) p (z (log p - y))) ≤ 16 * A * θ := by
  rw [S.sum_localTerm_sub]
  refine expect_le ne fun γ _ => ?_
  obtain ⟨σ, near⟩ := symmetry γ
  have h := S.isBarycentre_centre_exp z hb y γ
  obtain ⟨η, h'⟩ := S.exists_isBarycentre h.prime h.pos fun p v => x p (γ⁻¹ * S.frob v)
  have := norm_sq_le_of_data h' (h.relabel σ) (fun _ _ => bound ..) (integral_window_le hθ near)
  rw [S.norm_relabel] at this
  linarith [h.le_norm_sq_sub h', sq_nonneg (dist (S.centre z b (exp y) γ) η)]

end FrobModel

namespace FrobeniusSetting.Stage

variable (S : W.Stage) {z z' : ℝ → Γ → S.Point Ω}

theorem norm_centre_sq_le_add (h : IsMarking S.toPoints S.level Λ Λ z) (bound : ∀ u g, ‖z u g‖ ≤ A) (hb : 0 < b)
    {X' : ℝ} (hX : Λ ^ W.exponent ≤ X) (hX' : Λ ^ W.exponent ≤ X') (γ γ' : Γ) :
    ‖S.centre z b X γ‖ ^ 2 ≤ ‖S.centre z b X' γ'‖ ^ 2 + 8 * A * (3 * Λ⁻¹) :=
  have : 0 < Λ := two_pos.trans_le h.two_le
  sq_le_sq_add_of_le (EuclideanCone.norm_nonneg _) (EuclideanCone.norm_nonneg _) (by positivity)
    (S.norm_centre_le_four_mul bound hb ((pow_pos this _).trans_le hX) γ) (S.norm_centre_le_add h bound hb hX hX' γ γ')

theorem norm_sq_sub_le_meanGain {sheets : Finset Γ} (ne : sheets.Nonempty)
    (h : IsMarking S.toPoints S.level Λ Λ z) (h' : IsMarking S.toPoints S.level Λ Λ z')
    (bound : ∀ u g, ‖z u g‖ ≤ A) (bound' : ∀ u g, ‖z' u g‖ ≤ A) {i : Fin m}
    (same : ∀ u, cellOf m u ≠ i → z' u = z u) (hb : 0 < b) {G : ℝ}
    (mean : HasMeanGain (S.primeGain sheets z z' b) (Λ ^ W.exponent) Λ⁻¹ G) (hX : Λ ^ W.exponent ≤ X) (γ : Γ) :
    ‖S.centre z' b X γ‖ ^ 2 - ‖S.centre z b X γ‖ ^ 2 ≤ 2 * G + ((4 * A / m) ^ 2 + (48 * A + 2) * Λ⁻¹) := by
  have hA := (EuclideanCone.norm_nonneg _).trans (bound 0 1)
  suffices (‖S.centre z' b X γ‖ ^ 2 - ‖S.centre z b X γ‖ ^ 2 - (4 * A / m) ^ 2 - 48 * A * Λ⁻¹) / 2 - Λ⁻¹ ≤ G by
    linarith
  refine mean.le (fun p y => (abs_sub ..).trans (add_le_add (S.abs_localTerm_le ne bound hb (exp_pos y) p (bound' _))
    (S.abs_localTerm_le ne bound hb (exp_pos y) p (bound _)))) ?_
  filter_upwards [eventually_sum_cells_le m, tendsto_exp_atTop.eventually_ge_atTop (Λ ^ W.exponent)] with y cells far
  simp only [FrobModel.primeGain]
  rw [S.sum_localTerm_sub]
  refine le_expect ne fun γ' _ => ?_
  have change : (S.integral (window 1 (exp y)) fun p v =>
      dist (z (log p - y) (γ'⁻¹ * S.frob v)) (z' (log p - y) (γ'⁻¹ * S.frob v))) ≤ 4 * A / m := by
    refine le_trans ?_ ((cells (fun k => if k = i then 2 * A else 0) fun k => by positivity).trans_eq
      (by simp; ring))
    rw [← S.integral_of_primes]
    refine S.integral_mono fun p _ v => ?_
    split_ifs with eq
    · exact cone_dist_le_two_mul (bound ..) (bound' ..)
    · rw [same _ eq, dist_self]
  linarith [(S.isBarycentre_centre_exp z hb y γ').norm_sq_sub_le (S.isBarycentre_centre_exp z' hb y γ'),
    pow_le_pow_left₀ (S.integral_nonneg fun _ _ _ => dist_nonneg) change 2,
    S.norm_centre_sq_le_add h bound hb far hX γ' γ, S.norm_centre_sq_le_add h' bound' hb hX far γ γ']

theorem HasVariation.sum_jumps_le {S : W.Stage} (variation : S.HasVariation) {E : Type} [AddCommGroup E]
    {x : E → Γ → S.Point Ω} (bound : ∀ e g, ‖x e g‖ ≤ A)
    (marking : ∀ c : Fin m → E, IsMarking S.toPoints S.level Λ Λ fun u => x (c (cellOf m u)))
    {net : Finset E} {ξ : ℕ → Fin m → E} (mem : ∀ p i, ξ p i ∈ net) {a n : ℝ} (hn : 0 ≤ n)
    (far : Λ ^ W.exponent ≤ exp (a - 1)) (hθ : 0 ≤ θ)
    (symmetry : ∀ y ∈ Set.Icc (a - 1) (a + n), ∀ γ : Γ, ∃ σ : Equiv.Perm Ω, ∀ p ∈ window 1 (exp y),
      ∀ (v : S.Place p) e, dist (x (e + if p ∈ window n (exp a) then ξ p (cellOf m (log p - y)) else 0)
        (γ⁻¹ * S.frob v)) (S.relabel σ (x e (γ⁻¹ * S.frob v))) ≤ θ)
    (hb : 0 < b) (hX : Λ ^ W.exponent ≤ X) (γ : Γ) (c : Fin m → E) :
    ∑ p ∈ window n (exp a), log p / p * ∑ i,
      (‖S.centre (fun u => x ((c + Pi.single i (ξ p i) : Fin m → E) (cellOf m u))) b X γ‖ ^ 2 -
        ‖S.centre (fun u => x (c (cellOf m u))) b X γ‖ ^ 2) ≤
      (n + 1) * (32 * A * θ + 64 * A ^ 2 / m + m * (2 * #net + 192 * A + 8) / Λ) := by
  have hA := (EuclideanCone.norm_nonneg _).trans (bound 0 1)
  have hΛ : 0 < Λ := two_pos.trans_le (marking c).two_le
  have hm : (0 : ℝ) < m := mod_cast NeZero.pos m
  obtain ⟨sheets, ne, variation⟩ := variation
  choose G mean using fun (i : Fin m) (e : E) => variation (marking c) (marking (c + Pi.single i e)) hb
  have total := sum_meanGain_le (c := 16 * A * θ) mean mem hn far fun y hy => by
    refine le_trans (le_of_eq ?_) (S.sum_localTerm_sub_le (z := fun u => x (c (cellOf m u))) (y := y)
      (x := fun p => x (c (cellOf m (log p - y)) + if p ∈ window n (exp a) then ξ p (cellOf m (log p - y)) else 0))
      ne hb hθ (fun _ _ => bound ..) fun γ => (symmetry y hy γ).imp fun σ h p hp v => h p hp v _)
    rw [inter_comm, ← sum_ite_mem]
    refine sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [Fintype.sum_eq_single (cellOf m (log p - y)) fun i ne => by simp [FrobModel.primeGain, ne.symm]]
      simp [FrobModel.primeGain]
    · simp
  refine (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    S.norm_sq_sub_le_meanGain ne (marking c) (marking _) (fun _ _ => bound ..) (fun _ _ => bound ..) (i := i)
      (fun u ne => by simp [ne]) hb (mean i (ξ p i)) hX γ) (Primes.weight_nonneg p)).trans ?_
  calc _ = 2 * ∑ p ∈ window n (exp a), log p / p * ∑ i, G i (ξ p i) +
        weight (window n (exp a)) * (m * ((4 * A / m) ^ 2 + (48 * A + 2) * Λ⁻¹)) := by
        rw [weight, sum_mul, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun p _ => ?_
        rw [sum_add_distrib, ← mul_sum, sum_const, card_fin, nsmul_eq_mul]
        ring
    _ ≤ _ := by
      grw [total, weight_window_exp_le hn, Fintype.card_fin]
      exact le_of_eq (by field_simp; ring)

end FrobeniusSetting.Stage

end FontaineMazurTheory.Boxes
