import Gln.Reciprocity.FontaineMazur.Fibres.FirstVariation.DegreeAtLevel
import Gln.Reciprocity.FontaineMazur.Fibres.FirstVariation.Energy
import Gln.Reciprocity.FontaineMazur.Fibres.Barycentre

noncomputable section

open Finset Real MetricLattice RealFiltration
open scoped BigOperators

namespace FontaineMazurTheory.Fibres

open Bundle

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} {V : PlaceDepths P bad law} {S W Q : Bundle Λ} {b θ Γ T x₀ : ℝ}
  {J : Jets V S b θ Γ T} {z : Marking K W} {centres : Finset ℝ} {z' : Marking K W} {new : Finset ℝ} {y β : ℝ}

def mix (A : Finset ℕ) (z z' : Marking K W) (x : ℝ) : Marking K W := fun u =>
  if ⌊exp (x - u)⌋₊ ∈ A then z' u else z u

omit [Fintype K] [Group K] in
theorem mix_apply (A : Finset ℕ) (x : ℝ) {p : ℕ} (hp : p.Prime) :
    mix A z z' x (x - log p) = if p ∈ A then z' (x - log p) else z (x - log p) := by
  rw [mix, sub_sub_cancel, exp_log (by exact_mod_cast hp.pos), Nat.floor_natCast]

theorem Setup.carries (H : Setup J z centres x₀) (x : ℝ) : Carries (marked z x) z x := by
  refine ⟨fun p hp => (of_mem_marked hp).1, fun p hp ne => ?_⟩
  obtain ⟨a, ha⟩ := centres.bddBelow
  have fin : {p : ℕ | p.Prime ∧ z (x - log p) ≠ 0}.Finite :=
    (Set.finite_Iic ⌊exp (x - a + θ / 2)⌋₊).subset fun p hp => Nat.le_floor (le_exp_of_log_le (by
      obtain ⟨c, hc, near, -⟩ := H.exists_centre _ hp.2
      linarith [(abs_le.1 near).1, ha hc]))
  rw [marked, dif_pos fin]
  exact fin.mem_toFinset.2 ⟨hp, ne⟩

structure Pair (J : Jets V S b θ Γ T) (z z' : Marking K W) (centres new : Finset ℝ) (x₀ y β : ℝ) : Prop where
  old : Setup J z centres x₀
  both : Setup J z' (centres ∪ new) x₀
  eq_original : ∀ c ∈ centres, z' c = z c
  change : ∀ u, z u = z' u ∨ z u = 0 ∧ u ≤ y
  mem_new : ∀ c ∈ new, c ∈ Set.Icc (y - β) y
  card_le : θ * #new ≤ β

variable (V b z z') in
def mixedLat (A : Finset ℕ) (x : ℝ) (κ : K) : W.Lat := meet (marked z' x ×ˢ (univ : Finset K)) fun v =>
  filtLat ((b * exp x / v.1) • V v.1 v.2) (mix A z z' x (x - log v.1) (v.2⁻¹ * κ))

namespace Pair

variable (H : Pair J z z' centres new x₀ y β) {τ : Tensor S W Q} (A : Finset ℕ) {t s x : ℝ}
include H

theorem mix_eq (x u : ℝ) : mix A z z' x u = z' u ∨ mix A z z' x u = 0 := by
  unfold mix; split_ifs
  exacts [.inl rfl, (H.change u).imp_right And.left]

theorem isBounded_mix (x u : ℝ) (κ : K) : (mix A z z' x u κ).IsBounded Γ⁻¹ := by
  unfold mix; split_ifs
  exacts [H.both.isBounded u κ, H.old.isBounded u κ]

theorem markLat_le (x : ℝ) (κ : K) : markLat V b z' x κ ≤ mixedLat V b z z' A x κ :=
  le_meet_iff.2 ⟨meet_le_o, fun v hv => ((le_meet_iff.1 (le_refl (markLat V b z' x κ))).2 v hv).trans
    (filtLat_mono ((H.old.apart x _).nonneg v hv) (H.both.isBounded _ _) (H.isBounded_mix A _ _ _) (by
      rcases H.mix_eq A x (x - log v.1) with e | e <;> rw [e]
      exact (H.both.le_zero _ _).trans const_zero.le))⟩

theorem maps_mixedLat {M : Q.Sub} (h : Vanishes J z centres τ t M) (ht : t ∈ levels θ) (hs : 0 ≤ s) (x : ℝ) (κ : K) :
    Maps τ M (J.jet t s x (θ ^ 2) κ)
      ((∑ p ∈ A, (b * exp y) • P p) +ᵥ (s + θ) • dataDepth V b z' x +ᵥ mixedLat V b z z' A x κ) := by
  have hb := H.old.scale_pos; have hsθ := add_nonneg hs H.old.pos.le
  have hP (p) (_ : p ∈ A) : 0 ≤ (b * exp y) • P p := smul_nonneg (by positivity) (P.nonneg p)
  have hd := smul_nonneg hsθ (H.both.dataDepth_nonneg x)
  rw [vadd_vadd]
  refine maps_vadd_meet (add_nonneg (sum_nonneg hP) hd) fun v hv => ?_
  have prime := (of_mem_marked (mem_product.1 hv).1).1
  have nonneg := (H.old.apart x (marked z' x ×ˢ univ)).nonneg
  by_cases e : mix A z z' x (x - log v.1) = z (x - log v.1)
  · rw [e]
    exact (H.old.maps_place h ht hs ⟨by positivity, by linarith [sq_nonneg θ]⟩ prime v.2 κ).mono_vadd
      (le_add_of_nonneg_of_le (sum_nonneg hP) (smul_le_smul_of_nonneg_left (single_le_sum nonneg hv) hsθ))
  rw [mix_apply A x prime, ite_eq_right_iff, Classical.not_imp] at e
  have le := exp_le_exp.2 ((H.change _).resolve_left (Ne.symm e.2)).2
  rw [exp_sub, exp_log (by exact_mod_cast prime.pos)] at le
  refine ((maps_o τ).mono (Lat.neg_vadd_le_iff.1 (boundedBy_filtLat (nonneg v hv)
    ((H.isBounded_mix A _ _ _).mono (by linarith [H.old.inv_le])) zero_le_one).ge)).mono_vadd
    (le_add_of_le_of_nonneg (le_trans ?_ (single_le_sum hP e.1)) hd)
  rw [one_smul, mul_div_assoc]
  exact smul_le_smul (by gcongr) ((single_le_sum (fun g _ => V.nonneg v.1 g) (mem_univ v.2)).trans (sum_places_le v.1))
    (by positivity) (P.nonneg _)

theorem relVal_le (Y : ℝ → K → ℕ → W.Sub) (X : Q.Sub) : relVal X (conditions J τ new Y 0) ≤ 3 * β := by
  have le : ((new ×ˢ (univ : Finset K)).inf fun v => τ.left (J.jet 0 1 v.1 (θ / 2 + 3 * θ ^ 2) v.2)) ≤
      conditions J τ new Y 0 := Finset.le_inf fun i hi => (inf_le (mem_product.1 hi).1).trans (le_sup_of_le_left
    (τ.left_mono (J.jet_anti le_rfl H.old.radius_mem.1 (H.old.order_mem (mem_product.1 hi).2).1
      (H.old.order_mem (mem_product.1 hi).2).2 _ _)))
  refine (relVal_mono (a' := τ.left (J.twist 0)) (by simp [H.old.twist_zero]) le).trans
    ((relVal_finset_inf_le_sum _ _ _).trans ?_)
  simp only [τ.relVal_left, H.old.dim_eq, mul_one]
  refine (sum_le_sum fun v _ => H.old.relVal_centre le_rfl ⟨zero_le_one, le_rfl⟩ v.1 v.2).trans ?_
  simp only [sum_const, card_product, card_univ, nsmul_eq_mul]; push_cast
  field_simp
  linarith [H.card_le]

variable [W.IsNeutral]

theorem eta_mix_eq_smul_harderNarasimhan (x : ℝ) (κ : K) :
    eta V b (mix A z z' x) x κ = (b * exp x)⁻¹.toNNReal • (mixedLat V b z z' A x κ).hn := by
  have c := (H.both.carries x).of_eq_zero (z' := mix A z z' x) fun u e => (H.mix_eq A x u).elim (·.trans e) id
  rw [eta_eq V H.old.scale_pos.le c.mem c.prime, barycentre_eq_harderNarasimhan_meet (H.old.apart x _)
    (inv_nonneg.2 H.old.conductor_pos.le) (fun _ _ => H.isBounded_mix A _ _ _) fun _ _ => ?_, mixedLat]
  unfold mix; split_ifs
  exacts [H.both.le_zero _ _, H.old.le_zero _ _]

theorem eta_le_zero (x : ℝ) (κ : K) : eta V b (mix A z z' x) x κ ≤ const 0 := by
  rw [H.eta_mix_eq_smul_harderNarasimhan, const_zero]
  exact (smul_le_smul_of_le _ ((Lat.harderNarasimhan_mono meet_le_o).trans Lat.harderNarasimhan_o_eq_zero.le)).trans (RealFiltration.smul_zero _).le

theorem const_le_eta (hx : x₀ ≤ x) (κ : K) : const (-1) ≤ eta V b (mix A z z' x) x κ := by
  refine (H.both.const_le_eta hx κ).trans ?_
  rw [H.eta_mix_eq_smul_harderNarasimhan, H.both.eta_eq_smul_harderNarasimhan_markLat]
  exact smul_le_smul_of_le _ (Lat.harderNarasimhan_mono (H.markLat_le A x κ))

theorem slopeExcess_le {α : ℝ} (hx : x₀ ≤ x) (ht : 0 ≤ t) (hs : 3 * θ ≤ s) (hα : 0 ≤ α) (κ : K) :
    (1 + θ) * slopeExcess ((s + θ) • dataDepth V b z' x +ᵥ mixedLat V b z z' A x κ).deg ⊥ ⊤
        (-(b * ((1 - t + Γ * (s + θ)) * exp x + T))) ≤
      b * exp x * (above (eta V b (mix A z z' x) x κ) (t + α - 1) + (2 * α + 7 * (Γ * s))) := by
  have pos := H.old.pos; have hb := H.old.scale_pos; have hT := H.old.nonneg; have hl := H.old.mul_exp_pos₂ x
  have two := H.old.two_mul_le
  have hΓs := mul_le_mul_of_nonneg_left hs H.old.conductor_pos.le
  have far : T ≤ θ * exp x := (le_add_of_nonneg_left (by positivity)).trans (H.old.far_le.trans (by gcongr))
  rw [slopeExcess_shift (Lat.vadd_deg _ _), size_smul]
  refine (mul_le_mul_of_nonneg_left (antitone_slopeExcess _ .bot_top (a := b * exp x * (t - 1 - 3 * (Γ * s))) ?_)
    (by positivity)).trans ?_
  · linarith [mul_le_mul_of_nonneg_left far hb.le, mul_le_mul_of_nonneg_left hΓs hl.le, mul_pos hl pos,
      mul_le_mul_of_nonneg_left two hl.le, mul_le_mul_of_nonneg_left (H.both.size_dataDepth hx) (by linarith : 0 ≤ s + θ)]
  rw [slopeExcess_eq_above _ hl, ← H.eta_mix_eq_smul_harderNarasimhan, mul_left_comm]
  grw [above_le_add H.old.dim_eq _ (by linarith : t - 1 - 3 * (Γ * s) ≤ t + α - 1)]
  refine mul_le_mul_of_nonneg_left ?_ hl.le
  linarith [mul_le_mul_of_nonneg_left (above_le_one H.old.dim_eq (H.eta_le_zero A x κ) (c := t + α - 1) (by linarith)) pos.le,
    mul_le_mul_of_nonneg_left H.old.tiny (by linarith : 0 ≤ α + 3 * (Γ * s))]

theorem exists_levels (τ : Tensor S W Q) {α w : ℝ} {n : ℕ} (F : Window J x n s α) (hx : x₀ ≤ x) (hs : 3 * θ ≤ s)
    (hα : 0 ≤ α) (hn : 0 < n) {B : Finset ℕ} (disj : Disjoint A B) (hA : ∀ p ∈ A, p.Prime)
    (hB : ∀ p ∈ B, p.Prime ∧ p ∉ bad ∧ y + log p ∈ Set.Icc (x + β + 3 * θ) (x + n * θ ^ 2 - 3 * θ))
    (share : w * (s * θ ^ 2) * ∑ k ∈ range n, exp (x + k * θ ^ 2) ≤ (s - 3 * θ) * exp (y - β) * ∑ p ∈ B, log p) :
    ∃ U N M M', Sections x₀ J z centres τ U M ∧ Sections x₀ J z' (centres ∪ new) τ (U ⊓ N) M' ∧
      (∀ X, relVal X N ≤ 3 * β) ∧ ∀ t ∈ Set.Icc 0 (1 - 6 * θ - α),
      s * θ ^ 2 * ∑ k ∈ range n, exp (x + k * θ ^ 2) * ((1 - w) * val (τ.left (J.twist (t + α)) ⊓ (U ⊓ N)) +
        w * val (τ.left (J.twist (t + α)) ⊓ U) - (2 * α + 8 * (Γ * s)) -
        𝔼 κ, above (eta V b (mix A z z' (x + k * θ ^ 2)) (x + k * θ ^ 2) κ) (t + α - 1)) ≤
      (exp y * ∑ p ∈ A, log p) * (relVal (τ.left (J.twist t) ⊓ U) N - relVal (τ.left (J.twist (t + α)) ⊓ U) N) := by
  have pos := H.old.pos; have hb := H.old.scale_pos; have hs₀ : 0 ≤ s := by linarith
  have hs₃ := sub_nonneg.2 hs
  choose! steps spec using fun y : RealFiltration W.Sub => exists_steps (y := y) (b := b) H.old.dim_eq pos
  have old (c κ) := spec _ (H.old.htLE c κ) (H.old.le_zero c κ)
  have both (c κ) := spec _ (H.both.htLE c κ) (H.both.le_zero c κ)
  obtain ⟨M, HS⟩ := H.old.exists_sections_of τ (fun c κ => (old c κ).1) (fun c κ => (old c κ).2.1)
    (fun c κ => (old c κ).2.2.1) fun c κ => (old c κ).2.2.2
  obtain ⟨M', HS'⟩ := H.both.exists_sections_of τ (fun c κ => (both c κ).1) (fun c κ => (both c κ).2.1)
    (fun c κ => (both c κ).2.2.1) fun c κ => (both c κ).2.2.2
  have split : conditions J τ (centres ∪ new) (fun c κ => steps (z' c κ)) 0 =
      conditions J τ centres (fun c κ => steps (z c κ)) 0 ⊓ conditions J τ new (fun c κ => steps (z' c κ)) 0 := by
    simp only [conditions, inf_product_left, inf_union]
    congr 1
    exact inf_congr rfl fun c hc => by rw [H.eq_original c hc]
  rw [split] at HS'
  refine ⟨_, _, M, M', HS, HS', H.relVal_le _, fun t ht => ?_⟩
  have level : t ∈ levels θ := ⟨ht.1, by linarith [ht.2]⟩
  have hU := H.old.deg_conditions τ (fun c κ => (old c κ).2.1) level
  rw [← H.old.inf_conditions τ subset_rfl ht.1] at hU
  clear split
  generalize conditions J τ centres (fun c κ => steps (z c κ)) 0 = U at *
  generalize hN : conditions J τ new (fun c κ => steps (z' c κ)) 0 = N at *
  have apart : (∑ p ∈ A, (b * exp y) • P p) ⊓ ∑ p ∈ B, ((s - 3 * θ) * (b * exp (y - β))) • P p = 0 := by
    rw [← smul_sum, ← smul_sum]
    exact Depth.smul_inf_smul_eq_zero ((P.apart _).sum_inf_sum_eq_zero subset_union_left subset_union_right disj)
      (by positivity) (by positivity)
  have coarse {X : Q.Sub} {k : ℕ} {κ Z} (h : Maps τ X (J.jet t s (x + k * θ ^ 2) (θ ^ 2) κ) Z) :
      Maps τ X (F.fine t k κ) Z := MapsInto.mono h le_rfl le_rfl (τ.left_mono (F.jet_le ht.1 k κ)) le_rfl
  have key := H.both.level τ F subset_union_right (fun c κ => (both c κ).1) (fun c κ => (both c κ).2.1) ht hα hs₀
    hN.symm hU (Depth.nonneg_left apart) (Depth.nonneg_right apart)
    (fun c hc κ σ h₀ h₁ => by
      rw [sum_congr rfl fun p hp => by rw [← V.sum_eq (hB p hp).2.1, smul_sum], ← sum_product']
      refine Sub.red_le_depth_sum ((V.apart _).smul fun _ _ => by positivity) fun v hv => ?_
      obtain ⟨prime, -, l, r⟩ := hB _ (mem_product.1 hv).1
      obtain ⟨l', r'⟩ := H.mem_new c hc
      exact Sub.red_le_of_depth_le (F.red_le ht prime h₀ h₁ H.old.radius_mem (H.both.avoids c (mem_union_right _ hc))
        ⟨by linarith, by linarith⟩ v.2 κ) (smul_le_smul_of_nonneg_right (by gcongr) (V.nonneg _ _)))
    (Z := fun k κ => (s + θ) • dataDepth V b z' (x + k * θ ^ 2) +ᵥ mixedLat V b z z' A (x + k * θ ^ 2) κ)
    (fun k κ => coarse ((H.both.maps_markLat ((HS'.vanishes t level).mono (inf_assoc _ _ _).le) level hs₀
      ⟨by positivity, by linarith [sq_nonneg θ]⟩ _ κ).mono (Lat.vadd_le_vadd le_rfl (H.markLat_le A _ κ))))
    fun k κ => coarse (H.maps_mixedLat A (HS.vanishes t level) level hs₀ _ κ)
  rw [Depth.sup_eq_add apart, size_add, P.size_sum_smul hA, P.size_sum_smul fun p hp => (hB p hp).1,
    ← mul_sum, ← mul_sum] at key
  have h₁ := sum_le_sum (s := range n) fun k _ => expect_le_expect (s := univ) fun κ _ =>
    H.slopeExcess_le A (x := x + k * θ ^ 2) (le_add_of_le_of_nonneg hx (by positivity)) ht.1 hs hα κ
  simp only [← mul_expect, expect_add_distrib _ _ fun _ => 2 * α + 7 * (Γ * s), Fintype.expect_const] at h₁
  simp only [mul_assoc b (exp _), ← mul_sum, mul_add (exp _) _ (2 * α + 7 * (Γ * s)), sum_add_distrib, ← sum_mul] at h₁
  simp only [mul_sub (exp _) _ (Finset.expect _ _), sum_sub_distrib, ← sum_mul]
  have first : exp x₀ ≤ ∑ k ∈ range n, exp (x + k * θ ^ 2) := le_trans (by simpa using hx)
    (single_le_sum (f := fun k : ℕ => exp (x + k * θ ^ 2)) (fun _ _ => (exp_pos _).le) (mem_range.2 hn))
  generalize ∑ k ∈ range n, exp (x + k * θ ^ 2) = E at *
  have hE := (exp_pos _).trans_le first
  have h₂ : (T + 1) / θ ^ 4 ≤ s * θ ^ 2 * θ * E := calc
    _ = θ ^ 2 * θ ^ 2 * θ * ((T + 1) / θ ^ 9) := by field_simp
    _ ≤ _ := by
      grw [H.old.far, first]
      gcongr ?_ * _ * _ * _
      linarith [H.old.sq_le]
  have one := val_mono (le_top (a := τ.left (J.twist (t + α)) ⊓ U ⊓ N))
  rw [Bundle.val_top, τ.dim_eq, H.old.dim_eq, H.old.dim_curve] at one
  have h₃ := mul_le_mul_of_nonneg_right share (relVal_nonneg (τ.left (J.twist (t + α)) ⊓ U) N)
  have h₄ : 3 * θ ≤ Γ * s := by nlinarith [H.old.two_le]
  rw [← inf_assoc]
  refine le_of_mul_le_mul_left ?_ hb
  unfold relVal at key h₃ ⊢
  linear_combination key + (s * θ ^ 2) * h₁ + (2 * b) * h₂ + b * h₃ + (b * s * θ ^ 3 * E) * one + (b * s * θ ^ 2 * E) * h₄

theorem le_sum_energy (τ : Tensor S W Q) {α w v v' : ℝ} {n : ℕ} (F : Window J x n s α)
    (far : ∀ u ∈ J.cells, x₀ ≤ u) (hx : x₀ ≤ x) (hs : 3 * θ ≤ s) (hα : 0 < α) (hn : 0 < n)
    (hv : ∀ u ≥ x₀, v ≤ 𝔼 κ, energy (eta V b z u κ)) (hv' : ∀ u ≥ x₀, v' ≤ 𝔼 κ, energy (eta V b z' u κ))
    {B : Finset ℕ} (disj : Disjoint A B) (hA : ∀ p ∈ A, p.Prime)
    (hB : ∀ p ∈ B, p.Prime ∧ p ∉ bad ∧ y + log p ∈ Set.Icc (x + β + 3 * θ) (x + n * θ ^ 2 - 3 * θ))
    (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (share : w * (s * θ ^ 2) * ∑ k ∈ range n, exp (x + k * θ ^ 2) ≤ (s - 3 * θ) * exp (y - β) * ∑ p ∈ B, log p) :
    s * θ ^ 2 * ∑ k ∈ range n, exp (x + k * θ ^ 2) * ((1 - w) * v' + w * v - (4 * α + 14 * (Γ * s)) -
      𝔼 κ, energy (eta V b (mix A z z' (x + k * θ ^ 2)) (x + k * θ ^ 2) κ)) ≤
      α * (exp y * ∑ p ∈ A, log p) * (3 * β) := by
  have pos := H.old.pos; have hs₀ : 0 ≤ s := by linarith
  obtain ⟨U, N, M, M', HS, HS', few, key⟩ := H.exists_levels A τ F hx hs hα.le hn disj hA hB share
  obtain ⟨m, h₁, h₂⟩ : ∃ m : ℕ, m * α ≤ 1 - 6 * θ ∧ 1 - 6 * θ < (m + 1) * α :=
    ⟨_, (le_div_iff₀ hα).1 (Nat.floor_le (div_nonneg (by linarith [H.old.tiny]) hα.le)),
      (div_lt_iff₀ hα).1 (Nat.lt_floor_add_one _)⟩
  have one : m * α ≤ 1 := by linarith
  have sum := sum_le_sum (s := range m) fun i hi => key (i * α) ⟨by positivity, by
    have : (i + 1 : ℝ) ≤ m := by exact_mod_cast mem_range.1 hi
    linarith [mul_le_mul_of_nonneg_right this hα.le]⟩
  have tele := sum_range_sub' (fun i : ℕ => relVal (τ.left (J.twist (i * α)) ⊓ U) N) m
  simp only [Nat.cast_succ, add_one_mul] at tele
  rw [← mul_sum, ← mul_sum, tele, sum_comm] at sum
  rw [mul_assoc α]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum.trans (mul_le_mul_of_nonneg_left
    ((sub_le_self _ (relVal_nonneg _ _)).trans (few _)) (by positivity))) hα.le)
  rw [mul_left_comm α, mul_sum _ _ α]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (by positivity)
  rw [← mul_sum, mul_left_comm α]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have h₃ := le_expect univ_nonempty fun κ _ => (energy_sub_sum_mem H.old.dim_eq
    (H.const_le_eta A (x := x + k * θ ^ 2) (le_add_of_le_of_nonneg hx (by positivity)) κ) (H.eta_le_zero A _ κ) hα.le one).1
  rw [expect_sub_distrib, ← mul_expect, expect_sum_comm] at h₃
  have hΓ := H.old.conductor_pos
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  clear sum key
  linarith [mul_le_mul_of_nonneg_left (HS.le_sum_val far hv hα.le h₁) hw.1, H.old.two_mul_le,
    mul_le_mul_of_nonneg_left (HS'.le_sum_val far hv' hα.le h₁) (sub_nonneg.2 hw.2), mul_le_mul_of_nonneg_left hs hΓ.le,
    mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ 2 * α + 8 * (Γ * s))]

end Pair

end FontaineMazurTheory.Fibres
