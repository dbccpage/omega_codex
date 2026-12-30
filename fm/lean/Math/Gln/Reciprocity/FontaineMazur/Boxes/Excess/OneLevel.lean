import Gln.Reciprocity.FontaineMazur.Boxes.Excess.Defs
import Gln.Reciprocity.FontaineMazur.Boxes.Local.Barycentre
import Gln.Reciprocity.FontaineMazur.Traces.PrimesInIntervals

noncomputable section

open Finset Real FontaineMazurTheory.Traces CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Boxes.Excess

variable {Γ : Type} [Group Γ] {W : FrobeniusSetting Γ} {Ω : Type} [Finite Ω] [Nonempty Ω] {b X X₀ Q δ ε Λ G : ℝ}

theorem integral_le_four_mul (M : Model) {f : ∀ p, M.Place p → ℝ} (hX : 0 < X) (hε : 0 ≤ ε)
    (h : ∀ p ∈ window 1 X, 𝔼 v, f p v ≤ ε) : M.integral (window 1 X) f ≤ 4 * ε := by
  refine (M.integral_mono_mean (g := fun _ _ => ε) fun p hp => by simpa using h p hp).trans ?_
  rw [M.integral_const]
  exact mul_le_mul_of_nonneg_right (Window.weight_le_four le_rfl hX) hε

theorem le_of_mem_window {p : ℕ} (hX : 0 < X) (h : p ∈ window 1 X) : p ≤ 3 * X :=
  (mem_window.1 h).2.2.le.trans (mul_le_mul_of_nonneg_right exp_one_lt_three.le hX.le)

theorem integral_pair_sub_le (M : Model) {c η : M.Point Ω} {H : ℝ} (hc : M.HeightLE c 0)
    (hη : M.HeightLE η (δ * H)) (pos : 0 < δ) (hQ : 0 < Q) (hε : 0 ≤ ε) (le : 10 * H * ‖c‖ ^ 2 ≤ Q * ε ^ 2) :
    M.integral (window 1 Q) (fun _ v => (M.atDepth v δ).pair c η - ⟪c, η⟫) ≤ ε := by
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_right (M.height_nonneg hη) pos
  have h1 := M.liouville (s := window 1 Q) (fun p hp => (mem_window.1 hp).1) pos hc hη
  have h2 : ∑ p ∈ window 1 Q, log p ≤ 5 * Q := (Primes.sum_log_le (Y := 3 * Q) (by positivity)
    fun p hp => ⟨(mem_window.1 hp).1, le_of_mem_window hQ hp⟩).trans (by linarith)
  have h3 : ‖c‖ * √(2 * (δ * ∑ p ∈ window 1 Q, log p) * (δ * H)) ≤ δ * (Q * ε) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity)]
    grw [h2]
    linarith [mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ δ ^ 2 * Q)]
  refine le_of_mul_le_mul_left (le_trans ?_ (le_of_mul_le_mul_left (h1.trans (by rwa [zero_add])) pos)) hQ
  rw [Model.integral, mul_sum]
  refine sum_le_sum fun p hp => ?_
  have le := (mem_window.1 hp).2.1
  rw [expect_sub_distrib, Fintype.expect_const, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (le_expect univ_nonempty fun v _ =>
    (M.atDepth v δ).inner_le_pair _ _))
  rw [← mul_div_assoc, div_le_iff₀ (hQ.trans_le le), mul_comm]
  gcongr

variable {S : W.Stage} {coarse : Subgroup Γ} {x : Γ → S.Point Ω} {m top : S.Point Ω}

structure IsBounded (S : W.Stage) (coarse : Subgroup Γ) (Λ : ℝ) (x : Γ → S.Point Ω) (m top : S.Point Ω) :
    Prop where
  large : 22 ≤ Λ
  bad_lt : ∀ p ∈ W.bad, p < Λ
  index_le : coarse.index ≤ Λ
  level_le : S.level ≤ coarse
  log_card_le : log (Nat.card Ω) ≤ Λ
  top_eq : top = S.whole Ω ∨ top = S.neg Ω
  invariant : ∃ H : Subgroup Γ, H.Normal ∧ S.level ≤ H ∧ log H.index ≤ Λ ∧ ∀ h ∈ H, ∀ g, x (h * g) = x g
  symmetric : ∀ h ∈ coarse, ∃ σ : Equiv.Perm Ω, S.relabel σ m = m ∧ ∀ g, x (h * g) = S.relabel σ (x g)
  tame : ∀ g, S.IsTame Λ (x g)
  norm_le : ∀ g, ‖x g‖ ≤ Λ
  inner_le : ∀ g, ⟪top, x g⟫ ≤ ⟪m, x g⟫
  height : S.HeightLE m 0
  norm_sq_le : ‖m‖ ^ 2 ≤ log (Nat.card Ω)

def Congruent (S : W.Stage) (x : Γ → S.Point Ω) (G X₀ ε : ℝ) : Prop :=
  ∀ {b X : ℝ}, 0 < b → X₀ ≤ X → ∀ {q : ℕ}, q.Prime → q ∉ W.bad → ∀ (j : ℕ) (γ : S.Place q → Γ),
    𝔼 v, (S.atDepth v (b * X / G)).dis (S.centre (fun _ => x) b X (γ v))
      (S.centre (fun _ => x) b (q ^ j * X) (S.frob v ^ j * γ v)) ≤ ε

theorem isTame_mono {P : Points} {y : P.Point Ω} (h : P.IsTame Λ y) (le : Λ ≤ G) : P.IsTame G y :=
  fun ε pos one => let ⟨D, i, j, z, a, h1, h2, h3⟩ := h ε pos one
    ⟨D, i, j, z, a, h1, h2.trans (by gcongr), h3⟩

theorem top_inner {M : Model} {s B z} {top η : M.Point Ω} (eq : top = M.whole Ω ∨ top = M.neg Ω)
    (h : M.IsBarycentre s B z η) : ⟪top, η⟫ = M.integral s fun p v => ⟪top, z p v⟫ := by
  rcases eq with rfl | rfl <;> simp [h.mass_eq, M.integral_neg]

local notation "η" => FrobModel.centre (FrobeniusSetting.Stage.toFrobModel S) fun _ => x

namespace IsBounded

variable (h : IsBounded S coarse Λ x m top)
include h

theorem norm_le_of_sq_le {c : S.Point Ω} (le : ‖c‖ ^ 2 ≤ log (Nat.card Ω)) : ‖c‖ ≤ Λ := by
  nlinarith [h.large, h.log_card_le]

theorem good {p : ℕ} (le : Λ ≤ p) : p ∉ W.bad := fun mem => (h.bad_lt p mem).not_ge le

theorem congruent {K : ℕ} (two : 2 ≤ K) (le : K ≤ Λ) (hX₀ : (Λ ^ K) ^ W.exponent ≤ X₀) :
    Congruent S x ((Λ ^ 2) ^ W.exponent) X₀ (Λ ^ K)⁻¹ := by
  intro b X hb hX q hq good j γ
  have large := h.large
  have le₂ : Λ ≤ Λ ^ 2 := by nlinarith
  have leK : Λ ^ 2 ≤ Λ ^ K := pow_le_pow_right₀ (by linarith) two
  have pos : 0 < X := lt_of_lt_of_le (by positivity) (hX₀.trans hX)
  obtain ⟨H, h1, h2, h3, h4⟩ := h.invariant
  refine S.congruent (c := Λ ^ 2) ⟨by linarith, leK, ?_, ⟨H, h1, h2, h3.trans le₂, fun k hk _ => h4 k hk⟩,
    ⟨coarse, h.level_le, by linarith [h.index_le], fun k hk => (h.symmetric k hk).imp fun _ e _ => e.2⟩,
    fun _ g => isTame_mono (h.tame g) (le₂.trans leK), ∅, by simp; positivity, fun u u' _ hu _ _ _ => ?_⟩
    hb (hX₀.trans hX) (by positivity) (div_mul_cancel₀ _ (by positivity)).le hq good j γ
  · rw [log_pow, sq]
    exact mul_le_mul le (log_le_self (by positivity)) (log_nonneg (by linarith)) (by positivity)
  · simpa using mul_nonneg (by positivity) (sub_nonneg.2 hu)

theorem rung [coarse.Normal] (F : Congruent S x G X₀ ε) (hG : 0 < G) (hε : 0 ≤ ε) (hb : 0 < b) (hX : X₀ ≤ X)
    (one : 1 ≤ X) (hQ : Λ ≤ Q) (far : (2 * Λ) ^ W.chebotarev coarse ≤ Q) (many : 40 * G * Λ ^ 4 ≤ Q * ε ^ 2)
    {c c' : S.Point Ω} (hc : S.HeightLE c 0) (hc' : S.HeightLE c' 0) (nc : ‖c‖ ≤ Λ) (nc' : ‖c'‖ ≤ Λ) {g : Γ}
    (link : ∀ k ∈ coarse, ∃ u, S.HeightLE u 0 ∧ c ∔ u = c' ∧
      ∀ {p φ}, W.IsFrob p φ → p ≤ 9 * Q * X → -ε ≤ ⟪u, x (k * g * φ)⟫) (γ : Γ) :
    ⟪c, η b X γ⟫ ≤ ⟪c', η b X γ⟫ + Λ ^ 3 * ε := by
  classical
  have large := h.large
  have QPositive : 0 < Q := by linarith
  have : coarse.FiniteIndex := Subgroup.finiteIndex_of_le h.level_le
  set δ := b * X / G with hδ
  set D := ⟪c, η b X γ⟫ - 4 * ε - ⟪c', η b X γ⟫ with hD
  have key : ∀ q ∈ window 1 Q, ∀ v : S.Place q, D * (if (γ * g)⁻¹⁻¹ * S.frob v ∈ coarse then 1 else 0) ≤
      ((S.atDepth v δ).pair c' (η b X γ) - ⟪c', η b X γ⟫) +
        2 * Λ * (S.atDepth v δ).dis (η b X γ) (η b (q * X) (S.frob v * γ)) := by
    intro q hq v
    have d0 := (S.atDepth v δ).inducedDist_nonneg (η b X γ) (η b (q * X) (S.frob v * γ))
    split_ifs with mem
    · obtain ⟨u, hu, sum, blind⟩ := link (γ⁻¹ * (S.frob v)⁻¹ * g⁻¹) (by
        simpa [mul_assoc] using ‹coarse.Normal›.conj_mem _ (inv_mem mem) γ⁻¹)
      have qX : Λ ≤ q * X := by nlinarith [(mem_window.1 hq).2.1]
      have pos : 0 < q * X := by linarith
      have t1 := (S.isBarycentre_centre (fun _ => x) hb pos (S.frob v * γ)).test hu
      have t2 := S.le_integral (s := window 1 (q * X)) (c := -ε)
        (f := fun _ w => ⟪u, x ((S.frob v * γ)⁻¹ * S.frob w)⟫) fun p hp w => by
          simpa using blind (S.isFrob (mem_window.1 hp).1 (h.good (qX.trans (mem_window.1 hp).2.1)) w)
            ((le_of_mem_window pos hp).trans (by grw [le_of_mem_window QPositive hq]; linarith))
      have t3 := mul_le_mul_of_nonneg_right (Window.weight_le_four le_rfl pos) hε
      have t4 := sum ▸ S.le_coneAdd_pair v δ hc hu (η b X γ)
      have t5 := (abs_le.1 ((S.atDepth v δ).abs_pair_sub_le_norm_mul_pairingDist u (η b X γ) (η b (q * X) (S.frob v * γ)))).1
      have nu : ‖u‖ ≤ 2 * Λ := by
        rw [← dist_self_coneAdd c u, sum, two_mul]
        exact (dist_triangle_right _ _ 0).trans (add_le_add nc nc')
      linarith [mul_le_mul_of_nonneg_right nu d0, (S.atDepth v δ).inner_le_pair c (η b X γ),
        (S.atDepth v δ).inner_le_pair u (η b (q * X) (S.frob v * γ))]
    · rw [mul_zero]
      exact add_nonneg (sub_nonneg.2 ((S.atDepth v δ).inner_le_pair _ _)) (by positivity)
  have height : S.HeightLE (η b X γ) (δ * (4 * G * Λ ^ 2)) := by
    refine S.height_mono ((S.isBarycentre_centre (fun _ => x) hb (by linarith) γ).heightLE
      fun _ _ _ => h.norm_le _) ?_
    have := Window.weight_nonneg (window 1 X)
    grw [Window.weight_le_four le_rfl (by linarith)]
    exact le_of_eq (by rw [hδ]; field_simp)
  have i1 := integral_pair_sub_le S.toModel hc' height (by positivity) QPositive hε (by
    have := EuclideanCone.norm_nonneg c'
    grw [nc']; linarith)
  have i2 := integral_le_four_mul S.toModel QPositive hε
    (f := fun q v => (S.atDepth v δ).dis (η b X γ) (η b (q * X) (S.frob v * γ))) fun q hq => by
      simpa using F hb hX (mem_window.1 hq).1 (h.good (hQ.trans (mem_window.1 hq).2.1)) 1 fun _ => γ
  have i3 := (abs_le.1 (S.equidistributed coarse h.level_le (γ * g)⁻¹ (by linarith) far zero_le_one)).1
  have i4 := S.integral_mono key
  rw [S.integral_add, S.integral_const_mul, S.integral_const_mul] at i4
  grw [i1, i2] at i4
  have i5 : 2 * (2 * Λ)⁻¹ ≤ 1 / coarse.index := le_trans (le_of_eq (by ring))
    (one_div_le_one_div_of_le (mod_cast Nat.pos_of_ne_zero this.index_ne_zero) h.index_le)
  have i6 : D / (2 * Λ) ≤ ε + 2 * Λ * (4 * ε) := by
    rcases le_total D 0 with neg | nn
    · exact (div_nonpos_of_nonpos_of_nonneg neg (by positivity)).trans (by positivity)
    · exact le_trans (mul_le_mul_of_nonneg_left (by linarith) nn) i4
  rw [div_le_iff₀ (by positivity)] at i6
  have : 4 + 2 * Λ + 16 * Λ ^ 2 ≤ Λ ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right large (sq_nonneg Λ)]
  linarith [mul_le_mul_of_nonneg_right this hε]

theorem climb [coarse.Normal] (F : Congruent S x G X₀ ε) (hG : 0 < G) (hε : 0 ≤ ε) (hb : 0 < b) (hX : X₀ ≤ X)
    (one : 1 ≤ X) (hQ : Λ ≤ Q) (far : (2 * Λ) ^ W.chebotarev coarse ≤ Q) (many : 40 * G * Λ ^ 4 ≤ Q * ε ^ 2)
    {error 𝒞} (l : IsLadder S coarse x error top 𝒞) (mem : m ∈ 𝒞)
    (small : ∀ p : ℕ, p ≤ 9 * Q * X → error p ≤ ε) (γ : Γ) : ⟪m, η b X γ⟫ - ⟪top, η b X γ⟫ ≤ Λ ^ 5 * ε := by
  have large := h.large
  have key (n : ℕ) : ∀ c ∈ 𝒞, Λ < ‖c‖ ^ 2 + n / 2 → ⟪c, η b X γ⟫ - ⟪top, η b X γ⟫ ≤ n * (Λ ^ 3 * ε) := by
    induction n with
    | zero => intro c hc lt; push_cast at lt; linarith [l.norm_sq_le c hc, h.log_card_le]
    | succ n ih =>
      intro c hc lt
      by_cases eq : c = top
      · rw [eq, sub_self]; positivity
      obtain ⟨c', hc', grow, g, link⟩ := l.step c hc eq
      have := h.rung F hG hε hb hX one hQ far many (l.height c hc) (l.height c' hc')
        (h.norm_le_of_sq_le (l.norm_sq_le c hc)) (h.norm_le_of_sq_le (l.norm_sq_le c' hc'))
        (fun k hk => (link k hk).imp fun u hu =>
          ⟨hu.1, hu.2.1, fun fr le => (neg_le_neg (small _ le)).trans (hu.2.2 fr)⟩) γ
      push_cast at lt ⊢
      linarith [ih c' hc' (by linarith)]
  refine (key ⌊Λ ^ 2⌋₊ m mem (by nlinarith [Nat.lt_floor_add_one (Λ ^ 2), sq_nonneg ‖m‖])).trans ?_
  grw [Nat.floor_le (sq_nonneg Λ)]
  linarith

theorem lift (F : Congruent S x G X₀ ε) (hG : 1 ≤ G) (hb : 0 < b) {q : ℕ} (hq : q.Prime) (good : q ∉ W.bad)
    {X₁ e : ℝ} (hX₁ : X₀ ≤ X₁) (lt : q < X₁) (hε : 0 ≤ ε) (he : ε ≤ e)
    (plain : ∀ X, X₁ ≤ X → X ≤ q * X₁ → ∀ γ, ⟪m, η b X γ⟫ - ⟪top, η b X γ⟫ ≤ e)
    (hX : X₁ ≤ X) (hδ : b * (q * X₁) ≤ δ) (γ : S.Place q → Γ) :
    𝔼 v, ((S.atDepth v δ).pair m (η b X (γ v)) - ⟪top, η b X (γ v)⟫) ≤ Λ ^ 2 * G * e := by
  have large := h.large
  have two : (2 : ℝ) ≤ q := mod_cast hq.two_le
  have pos₁ : 0 < X₁ := by linarith
  have e0 := hε.trans he
  have : coarse.FiniteIndex := Subgroup.finiteIndex_of_le h.level_le
  have := Fintype.ofFinite (Γ ⧸ coarse)
  obtain ⟨j, Y, low, up, rfl⟩ : ∃ (j : ℕ) (Y : ℝ), X₁ ≤ Y ∧ Y ≤ q * X₁ ∧ q ^ j * Y = X := by
    obtain ⟨j, h1, h2⟩ := exists_nat_pow_near ((one_le_div pos₁).2 hX) (by linarith : (1 : ℝ) < q)
    rw [le_div_iff₀ pos₁] at h1
    rw [div_lt_iff₀ pos₁, pow_succ] at h2
    exact ⟨j, X / q ^ j, (le_div_iff₀ (by positivity)).2 (by linarith),
      (div_le_iff₀ (by positivity)).2 (by linarith), by field_simp⟩
  have pos : 0 < Y := by linarith
  set δ' := b * Y / G with hδ'
  have dpos : 0 < δ' := by positivity
  have bary := S.isBarycentre_centre (fun _ => x) hb pos
  have lower (γ : Γ) := (top_inner h.top_eq (bary γ)).trans_le (S.integral_mono fun _ _ _ => h.inner_le _)
  let f (γ : Γ) (v : S.Place q) := (S.atDepth v δ').pair m (η b Y γ) - ⟪top, η b Y γ⟫
  have nonneg (γ v) : 0 ≤ f γ v := sub_nonneg.2
    (((lower γ).trans ((bary γ).test h.height)).trans ((S.atDepth v δ').inner_le_pair _ _))
  have mean (γ) : 𝔼 v, f γ v ≤ 3 * G * e := by
    have h1 := (bary γ).expect_pair_sub_inner_le h.height hq
      (fun mem => by linarith [(mem_window.1 mem).2.1]) dpos
    have h2 := plain Y low up γ
    have h3 : 1 / 2 ≤ log q := by linarith [log_le_log two_pos two, log_two_gt_d9]
    grw [← lower γ, h2] at h1
    rw [show b * Y * e = δ' * (G * e) by rw [hδ']; field_simp, mul_assoc] at h1
    have h4 := le_of_mul_le_mul_left h1 dpos
    simp only [f]
    rw [expect_sub_distrib, Fintype.expect_const]
    nlinarith [mul_le_mul_of_nonneg_right hG e0]
  have cls (γ : Γ) (v) : f (γ : Γ ⧸ coarse).out v = f γ v := by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul coarse γ
    obtain ⟨σ, fix, move⟩ := h.symmetric _ (inv_mem k.2)
    have eq := (bary (γ * k)).unique (((bary γ).relabel σ).congr fun p _ v => by
      rw [← move, mul_inv_rev, mul_assoc])
    have fix' : S.relabel σ top = top := by rcases h.top_eq with e | e <;> simp [e]
    simp only [f]
    rw [hk, eq, ← (S.atDepth v δ').pair_relabel σ m (η b Y γ), ← S.inner_relabel σ top (η b Y γ), fix, fix']
  let γ' v := (S.frob v ^ j)⁻¹ * γ v
  have e1 : 𝔼 v, f (γ' v) v ≤ Λ * (3 * G * e) := by
    have := expect_choice_le_sum (f := fun c : Γ ⧸ coarse => f c.out) (fun _ => nonneg _) fun v => γ' v
    simp only [cls] at this
    refine this.trans ((sum_le_sum fun _ _ => mean _).trans ?_)
    rw [sum_const, nsmul_eq_mul, card_univ, ← Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_right h.index_le (by positivity)
  have e2 : 𝔼 v, (S.atDepth v δ').dis (η b Y (γ' v)) (η b (q ^ j * Y) (γ v)) ≤ e := by
    simpa [γ'] using (F hb (hX₁.trans low) hq good j γ').trans he
  have ntop : ‖top‖ ≤ Λ := h.norm_le_of_sq_le (by
    rcases h.top_eq with e | e <;> simp [e, S.norm_whole_sq, S.norm_neg_sq])
  refine (expect_le_expect (g := fun v => f (γ' v) v +
    2 * Λ * (S.atDepth v δ').dis (η b Y (γ' v)) (η b (q ^ j * Y) (γ v))) fun v _ => ?_).trans ?_
  · have a1 := S.pair_anti v dpos ((div_le_self (by positivity) hG).trans (le_trans (by gcongr) hδ)) m
      (η b (q ^ j * Y) (γ v))
    have a2 {y : S.Point Ω} (le : ‖y‖ ≤ Λ) := abs_le.1
      (((S.atDepth v δ').abs_pair_sub_le_norm_mul_pairingDist y (η b Y (γ' v)) (η b (q ^ j * Y) (γ v))).trans
        (mul_le_mul_of_nonneg_right le (Points.Pairing.inducedDist_nonneg ..)))
    have a3 (y) : (S.atDepth v δ').pair top y = ⟪top, y⟫ := by rcases h.top_eq with e | e <;> simp [e]
    have a4 := (a2 ntop).2
    simp only [a3, f] at a4 ⊢
    linarith [(a2 (h.norm_le_of_sq_le h.norm_sq_le)).1]
  · rw [expect_add_distrib, ← mul_expect]
    grw [e1, e2]
    have : 0 ≤ Λ * G * e := by positivity
    linarith [mul_le_mul_of_nonneg_right large this, mul_le_mul_of_nonneg_right hG (by positivity : 0 ≤ Λ * e)]

end IsBounded

variable (W coarse) in
theorem exists_level [coarse.Normal] : ∃ C : ℕ, ∀ {S : W.Stage} {Ω : Type} [Finite Ω] [Nonempty Ω]
    {x : Γ → S.Point Ω} {m top Λ error 𝒞}, IsBounded S coarse Λ x m top → C ≤ Λ →
    IsLadder S coarse x error top 𝒞 → m ∈ 𝒞 → (∀ p : ℕ, p ≤ Λ ^ C → error p ≤ (Λ ^ C)⁻¹) →
    ∀ {q : ℕ}, q.Prime → q ∉ W.bad → ∀ {b X δ : ℝ}, 0 < b → q * Λ ^ C ≤ X → b * q ^ 2 * Λ ^ C ≤ δ →
    ∀ γ : S.Place q → Γ, 𝔼 v, ((S.atDepth v δ).pair m (S.centre (fun _ => x) b X (γ v)) -
      ⟪top, S.centre (fun _ => x) b X (γ v)⟫) ≤ Λ⁻¹ := by
  obtain ⟨q₀, prime, good₀⟩ := Nat.infinite_setOf_prime.exists_notMem_finset W.bad
  obtain ⟨K, hK⟩ : ∃ K, K = 10 + 4 * W.exponent := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = K * W.exponent + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * W.chebotarev coarse + (2 * W.exponent + 6 + 2 * K) := ⟨_, rfl⟩
  refine ⟨a + c + 2 + q₀, fun {S Ω _ _ x m top Λ error 𝒞} h hΛ l mem small q hq good b X δ hb hX hδ γ => ?_⟩
  have large := h.large
  have one : 1 ≤ Λ := by linarith
  have mono {i j : ℕ} (le : i ≤ j) := pow_le_pow_right₀ one le
  have self {i : ℕ} (ne : i ≠ 0) := le_self_pow₀ one ne
  have F : Congruent S x _ (Λ ^ a) _ := h.congruent (K := K) (by omega)
    (le_trans (Nat.cast_le.2 (by omega)) hΛ) (by rw [← pow_mul]; exact mono (by omega))
  have G1 : 1 ≤ (Λ ^ 2) ^ W.exponent := one_le_pow₀ (one_le_pow₀ one)
  have lt₀ : q₀ < Λ := lt_of_lt_of_le (Nat.cast_lt.2 (by omega)) hΛ
  have la : Λ ≤ Λ ^ a := self (by omega)
  have e1 : (Λ ^ K)⁻¹ ≤ Λ ^ 5 * (Λ ^ K)⁻¹ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one)
  have step₁ (X) (low : Λ ^ a ≤ X) (up : X ≤ q₀ * Λ ^ a) := h.climb (Q := Λ ^ c) F (by positivity)
    (by positivity) hb low (by linarith) (self (by omega))
    (le_trans (by rw [pow_mul]; gcongr; nlinarith) (mono (i := 2 * W.chebotarev coarse) (by omega)))
    (by
      grw [← mono (i := 2 * W.exponent + 6 + 2 * K) (j := c) (by omega), show (40 : ℝ) ≤ Λ ^ 2 by nlinarith]
      exact le_of_eq (by field_simp; ring)) l mem
    fun p le => (small p (by
      grw [le, up, lt₀, show (9 : ℝ) ≤ Λ by linarith]
      exact le_trans (le_of_eq (by ring)) (mono (Nat.le_add_right _ q₀)))).trans
        (inv_anti₀ (by positivity) (mono (by omega)))
  have two : (2 : ℝ) ≤ q := mod_cast hq.two_le
  have qa : Λ ^ a ≤ q * Λ ^ a := by nlinarith
  have aC : Λ ^ a ≤ Λ ^ (a + c + 2 + q₀) := mono (by omega)
  refine (h.lift F G1 hb hq good qa (by nlinarith) (by positivity) (e1.trans (le_mul_of_one_le_left
    (by positivity) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) one) G1))) (fun X low _ γ => ?_)
    (by grw [aC, hX]) (by grw [aC]; linarith) γ).trans (le_of_eq (by rw [hK]; field_simp; ring))
  exact le_trans (le_expect univ_nonempty fun v _ => sub_le_sub_right (Points.Pairing.inner_le_pair ..) _)
    (h.lift F G1 hb prime good₀ le_rfl (by linarith) (by positivity) e1 step₁ (qa.trans low) le_rfl fun _ => γ)

end FontaineMazurTheory.Boxes.Excess
