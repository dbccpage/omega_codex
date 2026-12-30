import Gln.Reciprocity.FontaineMazur.DeRham.Sections.Height
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor
import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts

noncomputable section

open MeasureTheory Real Set MetricLattice RealFiltration
open scoped BigOperators

namespace FontaineMazurTheory.DeRham

open Cover Bundle

open Weil (block)

variable {Λ : DepthSpace} {E W B : Bundle Λ} {δ : Λ}

def Transverse (δ : Λ) (N : B.Sub) (w : ℝ) (U : B.Sub) (e : ℝ) : Prop :=
  (N ⊓ U).DegGE (contact δ N U - w * val (N ⊓ U) - e)

theorem deg_le_of_slopesLE {N X : B.Sub} {w : ℝ} (hN : SlopesLE Sub.deg ⊥ N w) (le : X ≤ N) (fin : X.FinDeg) :
    X.deg ≤ w * val X := by
  simpa [CompleteMetricLattice.val_bot] using hN.bound fin bot_le le

namespace Transverse

variable {N U U' : B.Sub} {w e e' : ℝ}

theorem mono (h : Transverse δ N w U e) (le : e ≤ e') : Transverse δ N w U e' := ⟨h.1, by linarith [h.2]⟩

theorem contact_le (h : Transverse δ N w U e) (hN : SlopesLE Sub.deg ⊥ N (-w)) : contact δ N U ≤ e := by
  linarith [h.2, deg_le_of_slopesLE hN inf_le_left h.1]

theorem inf (h : Transverse δ N w U e) (h' : Transverse δ N w U' e') (hδ : 0 ≤ δ)
    (hN : SlopesLE Sub.deg ⊥ N (-w)) : Transverse δ N w (U ⊓ U') (e + e') := by
  have one {Z} (le : U ⊓ U' ≤ Z) : relVal (N.red δ ⊓ (U ⊓ U').red δ) ((N ⊓ Z).red δ) ≤ contact δ N Z :=
    (relVal_mono (inf_le_inf_left _ (Sub.red_mono le δ)) le_rfl).trans_eq (relVal_red_inf hδ ..)
  have both := relVal_red_inf_le hδ (N.red δ ⊓ (U ⊓ U').red δ) (N ⊓ U) (N ⊓ U')
  rw [← inf_inf_distrib_left, relVal_red_inf hδ] at both
  rw [Transverse, inf_inf_distrib_left]
  exact ⟨h.1.inf h'.1, by
    linear_combination h.2 + h'.2 + both + one inf_le_left + one inf_le_right + liouville h.1 h'.1 hδ +
      deg_le_of_slopesLE hN (sup_le inf_le_left inf_le_left) (h.1.sup h'.1) -
      w * val_sup_add_val_inf (N ⊓ U) (N ⊓ U')⟩

theorem contact_finsetInf_le {ι : Type*} {s : Finset ι} {U : ι → B.Sub} {e : ι → ℝ} (hδ : 0 ≤ δ)
    (hN : SlopesLE Sub.deg ⊥ N (-w)) (h : ∀ i ∈ s, Transverse δ N w (U i) (e i)) :
    contact δ N (s.inf U) ≤ ∑ i ∈ s, e i := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact (contact_of_le le_top δ).le
  refine contact_le ?_ hN
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using h
  | cons i s hi hs ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.inf_cons, Finset.sum_cons]
    exact h.1.inf (ih h.2) hδ hN

end Transverse

def blockConstant : ℝ := Weil.exists_Q_block_le.choose

theorem blockConstant_pos : 0 < blockConstant := Weil.exists_Q_block_le.choose_spec.1

variable {a b d γ u r v ρ H : ℝ} {p : ℕ}

theorem Q_block_le (pos : 0 < r) (le : r ≤ 1) :
    Weil.Q (block u (u + r)) ≤ blockConstant * exp u * r * (1 - log r) :=
  Weil.exists_Q_block_le.choose_spec.2 u r ⟨pos, le⟩

theorem Q_block_le_exp (le : v ≤ u + 1) (le' : u ≤ b) : Weil.Q (block u v) ≤ 2 * blockConstant * exp b := by
  have := blockConstant_pos
  obtain empty | lt := le_or_gt v u
  · rw [Weil.block_eq_zero empty, Weil.Q_zero]; positivity
  obtain ⟨r, pos, rfl⟩ : ∃ r, 0 < r ∧ v = u + r := ⟨v - u, by linarith, by ring⟩
  have two : r * (1 - log r) ≤ 2 := by linarith [(abs_lt.1 (abs_log_mul_self_lt r pos (by linarith))).1]
  linear_combination Q_block_le (u := u) pos (by linarith) + blockConstant * exp u * two +
    2 * blockConstant * exp_le_exp.2 le'

theorem exists_overlap (hp : p.Prime) (hr : r ∈ Icc (0 : ℝ) (1 / 2)) (hρ : ρ ∈ Icc (0 : ℝ) (1 / 10)) (u v : ℝ) :
    ∃ u₁ u₂, u ≤ u₁ ∧ u₁ ≤ u₂ ∧ u₂ ≤ u + r ∧ u₂ - u₁ ≤ ρ ∧
      ∀ x ∈ Ioc u (u + r), ∀ j : ℤ, x + j * log p ∈ Ioc v (v + ρ) → x ∈ Ioc u₁ u₂ := by
  have two : log 2 ≤ log p := log_le_log two_pos (by exact_mod_cast hp.two_le)
  have := log_two_gt_d9
  have pos : 0 < log p := by linarith
  obtain ⟨i, ⟨h₁, h₂⟩, -⟩ := existsUnique_sub_zsmul_mem_Ico pos v (u - ρ)
  rw [zsmul_eq_mul] at h₁ h₂
  obtain ⟨r₀, r₁⟩ := hr
  obtain ⟨ρ₀, ρ₁⟩ := hρ
  refine ⟨min (max (v - i * log p) u) (u + r), min (v - i * log p + ρ) (u + r), by grind, by grind,
    min_le_right .., by grind, fun x hx j hj => ?_⟩
  have lt : (j : ℝ) < i + 1 := lt_of_mul_lt_mul_right (by linarith [hx.1, hj.2]) pos.le
  have gt : (i : ℝ) < j + 1 := lt_of_mul_lt_mul_right (by linarith [hx.2, hj.1]) pos.le
  obtain rfl : j = i := by norm_cast at lt gt; omega
  exact ⟨min_lt_of_left_lt (max_lt (by linarith [hj.1]) hx.1), le_min (by linarith [hj.2]) hx.2⟩

variable {K : Type} [Group K] [SheetGroup K] {Q : Form K} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Cover.Places P law} {S : (Pt K → ℝ) → E.Sub} {N M : ℝ → ℝ}

theorem contact_base_le (h : IsPrecurve V d S) (hδ : 0 ≤ δ) (hM : Weil.Regular M) (M₀ : 0 ≤ M)
    (hN : Weil.Regular N) (N₀ : 0 ≤ N) (apart : ∀ u, M u = 0 ∨ N u = 0) (room : Weil.deg M + Weil.deg N ≤ d) :
    d * contact δ (S (base M)) (S (base N)) ≤
      Weil.wt N * Weil.deg M + Weil.wt M * Weil.deg N + Weil.Q N + Weil.Q M := by
  have := h.isNeutral
  have hd := h.pos
  obtain ⟨fM, dM⟩ := h.degGE_base hM M₀ (by linarith [Weil.deg_nonneg N₀])
  obtain ⟨fN, dN⟩ := h.degGE_base hN N₀ (by linarith [Weil.deg_nonneg M₀])
  rw [← neg_div, div_le_iff₀' hd, BaseCurve.exactHeight] at dM dN
  have sum := add_nonneg M₀ N₀
  have low := liouville fM fN hδ
  rw [← h.map_add (isDivisor_base M₀ hM.integrable) (isDivisor_base N₀ hN.integrable) fun x => apart x.u,
    ← base_add] at low
  have top := deg_le_of_slopesLE (h.slopesLE_bot_base (hM.add hN) sum) le_rfl (h.finDeg_base (hM.add hN) sum)
  have dim := h.val_base (hM.add hN).integrable sum
  rw [Weil.deg_add hM hN, max_eq_left (by linarith)] at dim
  rw [Weil.wt_add hM hN] at top
  linear_combination d * low + d * top + d * IsNeutral.deg_nonpos (fM.sup fN) + dM + dN -
    (Weil.wt M + Weil.wt N) * dim

section Far

variable (hp : p.Prime) (hb : 0 < b) (hN : Weil.Regular N) (N₀ : 0 ≤ N) (hρ : ρ ∈ Icc (0 : ℝ) (1 / 10))
  (lives : ∀ x, N x ≠ 0 → x ∈ Ioc v (v + ρ)) (pos : 0 < r) (short : r ≤ 1 / 2) (below : u + r ≤ v)
  (room : Weil.deg N + a * r < d)

include lives in
theorem block_apart {u₁ u₂ : ℝ} (le : u₂ ≤ v) (a x : ℝ) : (a • block u₁ u₂) x = 0 ∨ N x = 0 :=
  or_iff_not_imp_right.2 fun ne => by simp [block, (le.trans_lt (lives x ne).1).not_ge]

include hp hb hN N₀ hρ lives pos short below room

theorem contact_block_le (h : IsPrecurve V d S) (ha : 0 ≤ a) :
    d * contact (b • P p) (S (base (a • block u (u + r)))) (S (base N)) ≤
      Weil.Q N + a * ρ * Weil.wt N + exp (u + r) * (a * d + 2 * blockConstant * a ^ 2) := by
  have hd := h.pos
  have hδ : 0 ≤ b • P p := smul_nonneg hb.le (P.nonneg p)
  obtain ⟨u₁, u₂, h₁, h₂, h₃, narrow, orbit⟩ := exists_overlap hp ⟨pos.le, short⟩ hρ u v
  have all := isDivisor_smul_block ha u (u + r)
  have part := isDivisor_smul_block ha u₁ u₂
  have div : BaseCurve.IsDivisor N := ⟨N₀, hN.integrable⟩
  have le : a • block u₁ u₂ ≤ a • block u (u + r) := smul_le_smul_of_nonneg_left (Weil.block_mono h₁ h₃) ha
  have apart := block_apart (u₁ := u₁) lives (h₃.trans below) a
  have zero := h.unramified_base hp part ⟨sub_nonneg.2 le, all.integrable.sub part.integrable⟩ div hb
    fun x j => or_iff_not_imp_right.2 fun ne => by
      by_cases hx : x ∈ Ioc u (u + r)
      · simp only [Pi.sub_apply, Pi.smul_apply, block, indicator_of_mem hx,
          indicator_of_mem (orbit x hx j (lives _ ne)), sub_self]
      · simp only [Pi.sub_apply, Pi.smul_apply, block, indicator_of_notMem hx,
          indicator_of_notMem fun h => hx (Ioc_subset_Ioc h₁ h₃ h), sub_self]
  rw [add_sub_cancel, base_add, h.map_add part.base div.base fun x => apart x.u] at zero
  have chain := contact_le_add_inf hδ (h.anti part.base all.base (base_mono le)) (S (base N))
  have one := contact_base_le h hδ ((Weil.Regular.block u₁ u₂).smul a) part.nonneg hN N₀ apart
    (by rw [Weil.deg_smul, Weil.deg_block h₂]; nlinarith)
  rw [Weil.deg_smul, Weil.deg_block h₂, Weil.wt_smul, Weil.wt_block h₂, Weil.Q_smul] at one
  have := Weil.wt_nonneg N₀
  have wt : (exp u₂ - exp u₁) * Weil.deg N ≤ exp (u + r) * d :=
    mul_le_mul (by linarith [exp_pos u₁, exp_le_exp.2 h₃]) (by nlinarith) (Weil.deg_nonneg N₀) (exp_pos _).le
  linear_combination d * chain + d * zero + one + Weil.wt N * a * narrow + a * wt +
    a ^ 2 * Q_block_le_exp (u := u₁) (v := u₂) (by linarith) (h₂.trans h₃)

theorem transverse_sections [Fintype K] [IsSpace W] (t : Tensor E W B) (h : IsCurve V Q d S) (hQ : Q.ConductorLE γ)
    (hγ : 0 ≤ γ) {y : K → RealFiltration W.Sub} (hy : ∀ κ, y κ ∈ Icc (const (-a)) (const 0))
    (ht : ∀ κ, HtLE (y κ) H) :
    Transverse (b • P p) (t.left (S (base N))) (Weil.wt N) (sections t S (Ico u (u + r)) y)
      ((3 * Weil.Q N + a * ρ * Weil.wt N +
        exp (u + r) * (2 * a * d + a ^ 2 * (γ + (edgeConstant + 1 + 4 * blockConstant))) + H) / d) := by
  have hd := h.pos
  have hH := (ht 1).nonneg
  have hδ : 0 ≤ b • P p := smul_nonneg hb.le (P.nonneg p)
  obtain ⟨m₁, m₂⟩ := expect_mean_mem hy
  have ha : 0 ≤ a := by linarith
  have ur : u ≤ u + r := by linarith
  have one : r ≤ 1 := by linarith
  have div : IsDivisor (base N : Pt K → ℝ) := isDivisor_base N₀ hN.integrable
  have reg := Weil.Regular.block u (u + r)
  have all := isDivisor_smul_block ha u (u + r)
  have apart : ∀ x ∈ Ico u (u + r), N x = 0 := fun x hx => by_contra fun ne => by linarith [(lives x ne).1, hx.2]
  have span : S (base (a • block u (u + r))) ⊔ S (base N) = ⊤ := by
    rw [← h.map_inf_of_admissible all.base div (.of_le_base (c := a • block u (u + r) + N)
      (sup_le (base_mono (le_add_of_nonneg_right N₀)) (base_mono (le_add_of_nonneg_left all.nonneg)))
      (all.integrable.add hN.integrable)
      (by rw [Weil.deg_add (reg.smul a) hN, Weil.deg_smul, Weil.deg_block ur]; linarith)), ← h.map_zero]
    refine congrArg S (le_antisymm ?_ (le_inf all.base.nonneg div.nonneg))
    exact fun x => min_le_iff.2 ((block_apart lives below a x.u).imp le_of_eq le_of_eq)
  have le := left_le_sections (u := u) (v := u + r) t h.toIsPrecurve ha fun κ => (hy κ).1
  have span' := congrArg t.left span
  rw [map_sup, map_top] at span'
  have near := contact_le_of_ge hδ le (le_refl (t.left (S (base N))))
  rw [top_unique (span'.ge.trans (sup_le_sup_right le _)), span', t.contact_left, IsSpace.dim_eq,
    contact_comm hδ] at near
  refine (degGE_left_inf_sections t h hQ hγ pos hy ht one hN N₀ apart room).mono (le_of_mul_le_mul_left ?_ hd)
  have dim := val_left_inf_sections t h.toIsPrecurve ha ur hy div (admissible_base hN.integrable (by linarith))
    fun x => apart x.u
  have height := sectionsHeight_le (u := u) (H := fun _ => H) hd.le hγ le_rfl pos one hy
  rw [Fintype.expect_const] at height
  rw [deg_base] at dim
  rw [mul_sub, mul_neg, mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne', BaseCurve.exactHeight,
    Weil.form_eq hN reg, Weil.deg_block ur]
  generalize 𝔼 κ, (y κ).mean = m at *
  have cauchy := Weil.Q_nonneg (N + m • block u (u + r))
  rw [Weil.Q_add hN (reg.smul m), Weil.Q_smul, Weil.polar_smul_right] at cauchy
  have square : m ^ 2 * Weil.Q (block u (u + r)) ≤ a ^ 2 * (2 * blockConstant * exp (u + r)) :=
    mul_le_mul (by nlinarith) (Q_block_le_exp (by linarith) ur) (Weil.Q_nonneg _) (sq_nonneg a)
  have := Weil.deg_nonneg N₀
  have : 0 ≤ Weil.wt (block u (u + r)) := Weil.wt_nonneg (indicator_nonneg fun _ _ => zero_le_one)
  have half : r * sheetConductor γ r / 2 ≤ γ + edgeConstant + 1 := by
    linarith [mul_sheetConductor_le hγ pos one, edgeConstant_pos]
  linear_combination d * near + contact_block_le hp hb hN N₀ hρ lives pos short below room h.toIsPrecurve ha -
    Weil.wt N * dim + height + cauchy + square + Weil.deg N * Weil.wt (block u (u + r)) * m₂ +
    exp (u + r) * a ^ 2 * half + (exp (u + r) * d * a + H) * one

end Far

theorem slopesLE_left_base [IsSpace W] (t : Tensor E W B) (h : IsPrecurve V d S) (hN : Weil.Regular N) (N₀ : 0 ≤ N) :
    SlopesLE Sub.deg ⊥ (t.left (S (base N))) (-Weil.wt N) := by
  simpa using t.slopesLE_left (h := Sub.deg) (h.slopesLE_bot_base hN N₀)

def transverseConstant : ℝ := edgeConstant + 3 + 4 * blockConstant

theorem transverseConstant_pos : 0 < transverseConstant := by
  unfold transverseConstant; linarith [edgeConstant_pos, blockConstant_pos]

theorem contact_inf_sections_le [Fintype K] [IsSpace W] (t : Tensor E W B) (h : IsCurve V Q d S)
    (hQ : Q.ConductorLE γ) (hγ : 0 ≤ γ) {ι : Type*} {s : Finset ι} {u r a : ι → ℝ}
    {y : ι → K → RealFiltration W.Sub} {u₀ A θ : ℝ} (hp : p.Prime) (hb : 0 < b) (hθ : 0 ≤ θ) (ρ₀ : 0 < ρ)
    (ρ₁ : ρ ≤ 1 / 10) (far : u₀ ≤ v) (dA : d ≤ A)
    (low : ∀ i ∈ s, 0 < r i ∧ r i ≤ 1 / 2 ∧ u i + r i ≤ u₀ ∧ a i ≤ A ∧ θ * ρ + a i * r i < d)
    (hy : ∀ i ∈ s, ∀ κ, y i κ ∈ Icc (const (-a i)) (const 0)) (ht : ∀ i ∈ s, ∀ κ, HtLE (y i κ) H) :
    d * contact (b • P p) (s.inf fun i => sections t S (Ico (u i) (u i + r i)) (y i))
        (t.left (S (base (θ • block v (v + ρ))))) ≤
      s.card * (transverseConstant * (exp v * θ * ρ * (θ * (1 - log ρ) + A * ρ) + exp u₀ * A ^ 2 * (γ + 1)) + H) := by
  have hd := h.pos
  have hA := hd.trans_le dA
  have hδ : 0 ≤ b • P p := smul_nonneg hb.le (P.nonneg p)
  have reg := (Weil.Regular.block v (v + ρ)).smul θ
  have N₀ := (isDivisor_smul_block hθ v (v + ρ)).nonneg
  have vρ : v ≤ v + ρ := by linarith
  rw [contact_comm hδ, ← le_div_iff₀' hd, mul_div_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Transverse.contact_finsetInf_le hδ (slopesLE_left_base t h.toIsPrecurve reg N₀) fun i hi => ?_
  obtain ⟨pos, short, below, le, room⟩ := low i hi
  refine (transverse_sections hp hb reg N₀ ⟨ρ₀.le, ρ₁⟩ (fun x ne => mem_of_indicator_ne_zero (right_ne_zero_of_mul ne))
    pos short (below.trans far) (by rw [Weil.deg_smul, Weil.deg_block vρ]; linarith) t h hQ hγ (hy i hi)
    (ht i hi)).mono (div_le_div_of_nonneg_right ?_ hd.le)
  have ha : 0 ≤ a i := by linarith [(expect_mean_mem (hy i hi)).1, (expect_mean_mem (hy i hi)).2]
  have e₀ := edgeConstant_pos
  have b₀ := blockConstant_pos
  have l₀ : 0 ≤ 1 - log ρ := by linarith [log_nonpos ρ₀.le (by linarith)]
  have wt : exp (v + ρ) - exp v ≤ ρ * (exp v * 3) := (exp_add_sub_exp_le v ρ).trans (by
    rw [exp_add]; gcongr; exact (exp_le_exp.2 (by linarith)).trans exp_one_lt_three.le)
  have := sub_nonneg.2 (exp_le_exp.2 vρ)
  rw [Weil.Q_smul, Weil.wt_smul, Weil.wt_block vρ]
  calc _ ≤ 3 * (θ ^ 2 * (blockConstant * exp v * ρ * (1 - log ρ))) + A * ρ * (θ * (ρ * (exp v * 3))) +
        exp u₀ * (2 * A * A + A ^ 2 * (γ + (edgeConstant + 1 + 4 * blockConstant))) + H := by
        gcongr
        exact Q_block_le ρ₀ (by linarith)
    _ ≤ _ := by
        generalize 1 - log ρ = l at l₀
        rw [← sub_nonneg, transverseConstant]
        ring_nf
        positivity

end FontaineMazurTheory.DeRham
