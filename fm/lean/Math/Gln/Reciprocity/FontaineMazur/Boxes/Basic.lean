import Gln.Reciprocity.FontaineMazur.Boxes.Defs
import Gln.Reciprocity.FontaineMazur.Boxes.Reading.Basic
import Gln.Reciprocity.FontaineMazur.Traces.PrimesInIntervals

noncomputable section

open Finset Real FontaineMazurTheory.Traces CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Boxes

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {Ω Ω' 𝒮 : Type} [Finite Ω] [Nonempty Ω]
  [Finite Ω'] [Nonempty Ω'] [Finite 𝒮] [Nonempty 𝒮] {t k n N : ℕ} {b X : ℝ}

theorem Excess.cast_le_pow {Λ : ℝ} (two : 2 ≤ Λ) {a c : ℕ} (le : a ≤ c) : a ≤ Λ ^ c :=
  le_trans (mod_cast le.trans Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two two c)

theorem Excess.cast_mul_le_pow {Λ : ℝ} (two : 2 ≤ Λ) {a c : ℕ} (lt : a < c) : a * Λ ≤ Λ ^ c := by
  grw [cast_le_pow two (le_refl a), ← pow_succ]
  exact pow_le_pow_right₀ (by linarith) lt

theorem Excess.apply_out {α : Type} {H : Subgroup Γ} [H.Normal] {f : Γ → α}
    (hf : ∀ h ∈ H, ∀ g, f (h * g) = f g) (g : Γ) : f (g : Γ ⧸ H).out = f g := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H g
  simpa [hk] using hf _ (‹H.Normal›.conj_mem _ k.2 g) g

open Excess

theorem FrobModel.centre_eq_relabel (S : FrobModel Γ) {z : ℝ → Γ → S.Point Ω} {z' : ℝ → Γ → S.Point Ω'}
    (hb : 0 < b) (hX : 0 < X) {γ γ' : Γ} (σ : Ω ≃ Ω')
    (h : ∀ u g, z' u (γ'⁻¹ * g) = S.relabel σ (z u (γ⁻¹ * g))) :
    S.centre z' b X γ' = S.relabel σ (S.centre z b X γ) :=
  (S.isBarycentre_centre z' hb hX γ').unique
    (((S.isBarycentre_centre z hb hX γ).relabel σ).congr fun _ _ _ => (h _ _).symm)

variable (W) in
theorem FrobeniusSetting.abs_integral_sub_le (H : Subgroup Γ) [H.Normal] {f : Γ → ℝ}
    (hf : ∀ h ∈ H, ∀ g, f (h * g) = f g) : ∃ C : ℕ, ∀ S : W.Stage, S.level ≤ H →
    ∀ {Λ w X : ℝ}, 2 ≤ Λ → Λ ^ C ≤ X → 0 ≤ w → ∀ γ : Γ,
    |S.integral (window w X) (fun _ v => f (γ⁻¹ * S.frob v)) -
      w * ((∑ᶠ c : Γ ⧸ H, f c.out) / H.index)| ≤ Λ⁻¹ := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_ge (∑ᶠ c : Γ ⧸ H, |f c.out|)
  refine ⟨(K + 1) * W.chebotarev H, fun S le Λ w X two hX hw γ => ?_⟩
  have : H.FiniteIndex := Subgroup.finiteIndex_of_le le
  have := Fintype.ofFinite (Γ ⧸ H)
  have eq (g : Γ) : f (γ⁻¹ * g) = ∑ c : Γ ⧸ H, f c.out * if (γ * c.out)⁻¹ * g ∈ H then 1 else 0 := by
    simp only [mul_inv_rev, mul_assoc _ γ⁻¹, ← QuotientGroup.eq, QuotientGroup.out_eq', mul_boole, sum_ite_eq',
      mem_univ, if_true, apply_out hf]
  rw [finsum_eq_sum_of_fintype] at hK ⊢
  simp only [eq]
  rw [S.integral_sum, mul_div_left_comm, sum_mul, ← sum_sub_distrib]
  simp only [S.integral_const_mul, ← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ => (abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (S.equidistributed H le _ (Λ := Λ ^ (K + 1))
      (two.trans (le_self_pow₀ (by linarith) (by omega))) (by rwa [← pow_mul]) hw) (abs_nonneg _))).trans ?_)
  grw [← sum_mul, hK, cast_le_pow two (le_refl K), pow_succ, mul_inv, mul_inv_cancel_left₀ (by positivity)]

namespace AdicRep

variable (L : AdicRep Γ B) (P : Points)

theorem kernel_le_coarse (n : ℕ) : L.kernel n ≤ L.coarse := inf_le_left

theorem act_eq_one {g : Γ} (h : g ∈ L.kernel n) : L.act n g = 1 := h.2

theorem kernel_anti (h : n ≤ N) : L.kernel N ≤ L.kernel n := by
  refine fun g hg => ⟨hg.1, Equiv.ext fun f => ?_⟩
  obtain ⟨f, rfl⟩ := B.levelChange₃_surjective h f
  exact (B.levelChange₃_map (L.ρ g) f).symm.trans (congrArg _ (Equiv.congr_fun (L.act_eq_one hg) f))

theorem log_card_reg (n : ℕ) : log (Nat.card (L.Reg n)) = L.rank * B.unit * n := by
  rw [B.log_card_level, rank]; ring

theorem log_index_kernel_le : ∃ C : ℕ, ∀ n : ℕ, log (L.kernel n).index ≤ C * (n + 1) := by
  obtain ⟨C, hC⟩ := exists_nat_ge (max (log L.coarse.index) (L.rank * (L.rank * B.unit)))
  refine ⟨C, fun n => ?_⟩
  let e := Module.finBasis B.Adic L.M
  have : (L.act n).ker.index ≤ Nat.card (Fin L.rank → L.Reg n) := by
    rw [Subgroup.index_ker]
    refine Nat.card_le_card_of_injective (fun σ i => σ.1 (Submodule.Quotient.mk (e i))) ?_
    rintro ⟨_, g, rfl⟩ ⟨_, g', rfl⟩ eq
    have : L.rep n g = L.rep n g' := Submodule.linearMap_qext _ (e.ext (congrFun eq))
    ext f; simp [this]
  have le : (L.kernel n).index ≤ _ := Subgroup.index_inf_le.trans (Nat.mul_le_mul_left _ this)
  refine (log_le_log (mod_cast Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) (Nat.cast_le.2 le)).trans ?_
  rw [Nat.cast_mul, log_mul (mod_cast Subgroup.FiniteIndex.index_ne_zero) (mod_cast Nat.card_pos.ne'),
    Nat.card_fun, Nat.cast_pow, log_pow, log_card_reg, Nat.card_fin]
  linarith [(max_le_iff.1 hC).1, mul_le_mul_of_nonneg_right (max_le_iff.1 hC).2 n.cast_nonneg]

variable (W) in
theorem congruent_pow (A : ℕ) : ∃ C : ℕ, ∀ (S : W.Stage) {n : ℕ}, S.level ≤ L.kernel n →
    ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {z : ℝ → Γ → S.Point Ω} {Λ : ℝ}, n + 2 ≤ Λ →
    (∀ h ∈ L.kernel n, ∀ u g, z u (h * g) = z u g) →
    (∀ h ∈ L.coarse, ∃ σ : Equiv.Perm Ω, ∀ u g, z u (h * g) = S.relabel σ (z u g)) →
    (∀ u g, S.IsTame (Λ ^ A) (z u g)) →
    (∃ J : Finset ℝ, (J.card : ℝ) ≤ Λ ∧ ∀ u u', 0 ≤ u → u ≤ u' → u' < 1 →
      (∀ t ∈ J, t ∉ Set.Icc u u') → ∀ g, dist (z u g) (z u' g) ^ 4 ≤ Λ ^ A * (u' - u)) →
    ∀ {b X δ : ℝ}, 0 < b → Λ ^ C ≤ X → 0 < δ → δ * (n + 2 + log Λ) ^ C ≤ b * X →
    ∀ {q : ℕ}, q.Prime → q ∉ W.bad → ∀ (j : ℕ) (γ : S.Place q → Γ),
    𝔼 v, (S.atDepth v δ).dis (S.centre z b X (γ v)) (S.centre z b (q ^ j * X) (S.frob v ^ j * γ v)) ≤
      Λ⁻¹ := by
  obtain ⟨C, hC⟩ := L.log_index_kernel_le
  obtain ⟨a, ha⟩ : ∃ a, a = C + 2 + L.coarse.index + A := ⟨_, rfl⟩
  refine ⟨(a + 1) * W.exponent, fun S n le Ω _ _ z Λ hΛ inv symm tame ⟨J, card, cont⟩ b X δ hb hX pos hδ
    q hq good j γ => ?_⟩
  have n0 := n.cast_nonneg (α := ℝ)
  have C0 := C.cast_nonneg (α := ℝ)
  have two : 2 ≤ Λ := by linarith
  have one : 1 ≤ Λ := by linarith
  have log0 := log_nonneg one
  have self : Λ ≤ Λ ^ a := le_self_pow₀ one (by omega)
  have mono : Λ ^ A ≤ Λ ^ a := pow_le_pow_right₀ one (by omega)
  refine (S.congruent (Λ := Λ ^ a) (c := max (log (Λ ^ a)) ((C + 1 : ℕ) * (n + 2)))
    ⟨le_max_of_le_right (by push_cast; nlinarith), max_le (log_le_self (by positivity))
      (by grw [hΛ]; exact cast_mul_le_pow two (by omega)), le_max_left _ _,
    ⟨_, inferInstance, le, le_max_of_le_right (by push_cast; linarith [hC n]), inv⟩,
    ⟨_, le.trans (L.kernel_le_coarse n), cast_le_pow two (by omega), symm⟩, fun u g => (tame u g).mono mono,
    J, card.trans self, fun u u' h1 h2 h3 h4 g => (cont u u' h1 h2 h3 h4 g).trans
      (mul_le_mul_of_nonneg_right mono (by linarith))⟩
    hb (le_trans ?_ hX) pos (le_trans ?_ hδ) hq good j γ).trans (inv_anti₀ (by positivity) self)
  · rw [← pow_mul]; exact pow_le_pow_right₀ one (by gcongr; omega)
  · rw [pow_mul]
    gcongr
    refine le_trans (max_le ?_ ?_) (cast_mul_le_pow (by linarith) a.lt_succ_self)
    · rw [log_pow]; gcongr; linarith
    · exact mul_le_mul (Nat.cast_le.2 (by omega)) (by linarith) (by positivity) (by positivity)

variable (W) in
theorem congruent : ∃ C : ℕ, ∀ (S : W.Stage) {n : ℕ}, S.level ≤ L.kernel n →
    ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {z : ℝ → Γ → S.Point Ω} {Λ : ℝ}, n + 2 ≤ Λ →
    (∀ h ∈ L.kernel n, ∀ u g, z u (h * g) = z u g) →
    (∀ h ∈ L.coarse, ∃ σ : Equiv.Perm Ω, ∀ u g, z u (h * g) = S.relabel σ (z u g)) →
    (∀ u g, S.IsTame Λ (z u g)) →
    (∃ J : Finset ℝ, (J.card : ℝ) ≤ Λ ∧ ∀ u u', 0 ≤ u → u ≤ u' → u' < 1 →
      (∀ t ∈ J, t ∉ Set.Icc u u') → ∀ g, dist (z u g) (z u' g) ^ 4 ≤ Λ * (u' - u)) →
    ∀ {b X δ : ℝ}, 0 < b → Λ ^ C ≤ X → 0 < δ → δ * (n + 2 + log Λ) ^ C ≤ b * X →
    ∀ {q : ℕ}, q.Prime → q ∉ W.bad → ∀ (j : ℕ) (γ : S.Place q → Γ),
    𝔼 v, (S.atDepth v δ).dis (S.centre z b X (γ v)) (S.centre z b (q ^ j * X) (S.frob v ^ j * γ v)) ≤
      Λ⁻¹ := by
  simpa only [pow_one] using L.congruent_pow W 1

theorem isUniform_pow_smul (k n : ℕ) : IsUniform fun f : L.Reg n => B.gen ^ k • f :=
  B.isUniform_pow_smul _ _ _

@[simp] theorem low_coneAdd_whole : L.low P k n ∔ P.whole _ = L.high P k n := P.noise_infoSubWhole_coneAdd_whole _

theorem low_inner (y : P.Point (L.Reg n)) : ⟪L.low P k n, y⟫ = ⟪L.high P k n, y⟫ - P.mass y :=
  P.noise_inner_infoSubWhole_left _ _

@[simp] theorem relabel_high (g : Γ) : P.relabel (L.act n g) (L.high P k n) = L.high P k n :=
  P.relabel_info_eq _ fun _ _ => by rw [← (L.act n g).injective.eq_iff]; simp

@[simp] theorem relabel_low (g : Γ) : P.relabel (L.act n g) (L.low P k n) = L.low P k n :=
  P.noise_relabel_infoSubWhole_eq _ fun _ _ => by rw [← (L.act n g).injective.eq_iff]; simp

theorem high_of_le (h : n ≤ k) : L.high P k n = 0 := by
  obtain ⟨j, rfl⟩ := exists_add_of_le h
  simp [high, pow_add, mul_smul]

@[simp] theorem low_self : L.low P n n = P.neg _ :=
  (congrArg (· ∔ P.neg _) (L.high_of_le P le_rfl)).trans (zero_coneAdd _)

theorem norm_low_sq (h : k ≤ n) : ‖L.low P k n‖ ^ 2 = L.rank * B.unit * k := by
  rw [low, P.norm_noise_sq (L.isUniform_pow_smul k n), B.logRange_pow_smul _ h, log_card_reg, rank]; ring

theorem mass_low (h : k ≤ n) : P.mass (L.low P k n) = -(L.rank * B.unit * k) := by
  rw [low, P.mass_noise (L.isUniform_pow_smul k n), B.logRange_pow_smul _ h, log_card_reg, rank]; ring

namespace Reader

variable {L} (R : L.Reader) {h : Γ}

include R in
theorem rank_pos : 0 < L.rank :=
  have := (R.surjective 1).nontrivial
  Module.finrank_pos

theorem exists_weight_le : ∃ C : ℕ, ∀ g, R.weight g ≤ C := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun c : Γ ⧸ L.coarse => R.weight c.out
  exact ⟨⌈C⌉₊, fun g => ((apply_out R.weight_mul g).ge.trans (hC g)).trans (Nat.le_ceil C)⟩

theorem total_nonneg : 0 ≤ R.total :=
  div_nonneg (finsum_nonneg fun _ => NNReal.coe_nonneg _) (Nat.cast_nonneg _)

theorem read_form_mul (hh : h ∈ L.coarse) (g : Γ) (f : L.Reg n) :
    B.read n (R.form (h * g)) (L.rep n h f) = B.read n (R.form g) f := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  simp [R.form_mul h hh]

theorem fills (le : t ≤ n) (g : Γ) : Fills t (B.read n (R.form g)) :=
  fills_read (R.surjective g) le

theorem fills_displaced (le : t ≤ n) (g : Γ) (d : 𝒮 → B.Torus) :
    Fills t fun x : L.Reg n × 𝒮 => B.read n (R.form g) x.1 - d x.2 := (R.fills le g).sub_snd d

theorem exists_isTame : ∃ C : ℕ, ∀ (P : Points) [P.Descends] {Ω : Type} [Finite Ω] [Nonempty Ω] {t A : ℕ}
    {ξ : Ω → B.Torus} {Λ : ℝ}, Fills t ξ → t + 2 ≤ Λ → C ≤ A →
    ∀ g, P.IsTame (Λ ^ A) (R.weight g • P.reading t ξ) := by
  obtain ⟨w, hw⟩ := R.exists_weight_le
  obtain ⟨c, one, hc⟩ := B.exists_isTame_reading
  obtain ⟨C, hC⟩ := exists_nat_ge ((1 + (w : ℝ)) ^ 2 * c)
  refine ⟨C + 1, fun P _ Ω _ _ t A ξ Λ fills le lt g => ((hc P fills).smul _).mono ?_⟩
  grw [show (R.weight g : ℝ) ≤ w from hw g, ← mul_assoc, hC, show (t : ℝ) + 1 ≤ Λ by linarith]
  exact cast_mul_le_pow (by linarith [t.cast_nonneg (α := ℝ)]) lt

variable [P.Descends]

theorem mark_mul (le : t ≤ n) (hh : h ∈ L.coarse) (g : Γ) :
    R.mark P t n (h * g) = P.relabel (L.act n h) (R.mark P t n g) := by
  rw [mark, mark, P.relabel_smul, R.weight_mul h hh,
    P.relabel_reading_eq (R.fills le g) (L.act n h) (R.read_form_mul hh g)]

theorem displaced_mul (le : t ≤ n) (hh : h ∈ L.coarse) (g : Γ) (d : 𝒮 → B.Torus) :
    R.displaced P t n (h * g) d =
      P.relabel ((L.act n h).prodCongr (.refl 𝒮)) (R.displaced P t n g d) := by
  rw [displaced, displaced, P.relabel_smul, R.weight_mul h hh]
  exact congrArg _ (P.relabel_reading_eq (R.fills_displaced le g d) _ fun x => by
    simp [R.read_form_mul hh]).symm

theorem displaced_zero (le : t ≤ n) (g : Γ) :
    R.displaced P t n g (fun _ : 𝒮 => 0) = P.sum (R.mark P t n g) 0 := by
  simp [displaced, mark, P.reading_comp_fst (R.fills le g), P.smul_sum]

theorem mass_mark_le (le : t ≤ n) (g : Γ) : P.mass (R.mark P t n g) ≤ R.weight g * (t * B.unit) := by
  grw [mark, P.mass_smul, P.mass_reading_le (R.fills le g)]

theorem le_mass_mark (le : t ≤ n) (g : Γ) : R.weight g * (t * B.unit - B.carry) ≤ P.mass (R.mark P t n g) := by
  grw [mark, P.mass_smul, P.le_mass_reading (R.fills le g)]

theorem inner_info_mark_nonneg (le : t ≤ n) (g : Γ) {α : Type} (Z : L.Reg n → α) :
    0 ≤ ⟪P.info Z, R.mark P t n g⟫ := by
  rw [mark, EuclideanCone.inner_smul_right]
  exact mul_nonneg (NNReal.coe_nonneg _) (P.inner_info_reading_nonneg (R.fills le g) Z)

theorem mass_displaced_le (le : t ≤ n) (g : Γ) (d : 𝒮 → B.Torus) :
    P.mass (R.displaced P t n g d) ≤ R.weight g * (t * B.unit) := by
  grw [displaced, P.mass_smul, P.mass_reading_le (R.fills_displaced le g d)]

theorem le_mass_displaced (le : t ≤ n) (g : Γ) (d : 𝒮 → B.Torus) :
    R.weight g * (t * B.unit - B.carry) ≤ P.mass (R.displaced P t n g d) := by
  grw [displaced, P.mass_smul, P.le_mass_reading (R.fills_displaced le g d)]

theorem norm_mark_le (le : t ≤ n) (g : Γ) : ‖R.mark P t n g‖ ≤ R.weight g * √(t * B.unit) := by
  grw [mark, EuclideanCone.norm_smul, le_sqrt_of_sq_le (P.norm_reading_sq_le (R.fills le g))]

theorem norm_displaced_le (le : t ≤ n) (g : Γ) (d : 𝒮 → B.Torus) :
    ‖R.displaced P t n g d‖ ≤ R.weight g * √(t * B.unit) := by
  grw [displaced, EuclideanCone.norm_smul, le_sqrt_of_sq_le (P.norm_reading_sq_le (R.fills_displaced le g d))]

theorem height_mark (M : Model) [M.HasReadings] (le : t ≤ n) (g : Γ) :
    M.HeightLE (R.mark M.toPoints t n g) 0 :=
  M.height_mono (M.height_smul (M.heightLE_reading_zero (R.fills le g)) _) (by simp)

theorem height_displaced (M : Model) [M.HasReadings] (le : t ≤ n) (g : Γ) (d : 𝒮 → B.Torus) :
    M.HeightLE (R.displaced M.toPoints t n g d) 0 :=
  M.height_mono (M.height_smul (M.heightLE_reading_zero (R.fills_displaced le g d)) _) (by simp)

theorem isBarycentre_box (S : W.Stage) (t n : ℕ) (hb : 0 < b) (hX : 0 < X) (γ : Γ) :
    S.IsBarycentre (window 1 X) (b * X) (fun _ v => R.mark S.toPoints t n (γ⁻¹ * S.frob v))
      (R.box S t n b X γ) := S.isBarycentre _ _ hb hX

theorem box_mul (S : W.Stage) (le : t ≤ n) (hb : 0 < b) (hX : 0 < X) (γ : Γ) (hh : h ∈ L.coarse) :
    R.box S t n b X (γ * h) = S.relabel (L.act n h⁻¹) (R.box S t n b X γ) :=
  S.centre_eq_relabel hb hX _ fun _ g => by rw [mul_inv_rev, mul_assoc, R.mark_mul _ le (inv_mem hh)]

theorem inner_info_box_nonneg (S : W.Stage) (le : t ≤ n) (hb : 0 < b) (hX : 0 < X) (γ : Γ) {α : Type}
    (Z : L.Reg n → α) : 0 ≤ ⟪S.info Z, R.box S t n b X γ⟫ :=
  (S.integral_nonneg fun _ _ _ => R.inner_info_mark_nonneg _ le _ Z).trans
    ((R.isBarycentre_box S t n hb hX γ).test (S.height_info Z))

variable (W)

theorem abs_integral_weight_sub_le : ∃ C : ℕ, ∀ S : W.Stage, S.level ≤ L.coarse →
    ∀ {Λ w X : ℝ}, 2 ≤ Λ → Λ ^ C ≤ X → 0 ≤ w → ∀ γ : Γ,
    |S.integral (window w X) (fun _ v => R.weight (γ⁻¹ * S.frob v)) - w * R.total| ≤ Λ⁻¹ :=
  W.abs_integral_sub_le L.coarse (f := fun g => R.weight g) fun h hh g => by rw [R.weight_mul h hh]

theorem box_bounds : ∃ C : ℕ, ∀ (S : W.Stage) {t n : ℕ}, t ≤ n → ∀ {b X : ℝ}, 0 < b → 0 < X → ∀ γ,
    ‖R.box S t n b X γ‖ ^ 2 ≤ C * t ∧ S.HeightLE (R.box S t n b X γ) (b * X * (C * t)) := by
  obtain ⟨w, hw⟩ := R.exists_weight_le
  obtain ⟨C, hC⟩ := exists_nat_ge (16 * (w : ℝ) ^ 2 * B.unit)
  refine ⟨C, fun S t n le b X hb hX γ => ?_⟩
  have bary := R.isBarycentre_box S t n hb hX γ
  have norm (g) : ‖R.mark S.toPoints t n g‖ ≤ w * √(t * B.unit) := by
    grw [R.norm_mark_le _ le, show (R.weight g : ℝ) ≤ w from hw g]
  have sq : (Traces.weight (window 1 X) * (w * √(t * B.unit))) ^ 2 ≤ C * t := by
    have := Window.weight_nonneg (window 1 X)
    grw [Window.weight_le_four le_rfl hX, mul_pow, mul_pow, sq_sqrt (by positivity [B.unit_pos]), ← hC]
    linarith
  exact ⟨(pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) (bary.norm_le fun _ _ _ => norm _) 2).trans sq,
    S.height_mono (bary.heightLE fun _ _ _ => norm _) (mul_le_mul_of_nonneg_left
      ((div_le_self (sq_nonneg _) (by norm_num)).trans sq) (by positivity))⟩

theorem abs_mass_box_sub_le : ∃ C : ℕ, ∀ S : W.Stage, S.level ≤ L.coarse → ∀ {t n : ℕ}, t ≤ n →
    ∀ {b X : ℝ}, 0 < b → ((t : ℝ) + 2) ^ C ≤ X → ∀ γ,
    |S.mass (R.box S t n b X γ) - R.total * (t * B.unit)| ≤ C := by
  obtain ⟨c, hc⟩ := R.abs_integral_weight_sub_le W
  obtain ⟨C, hC⟩ := exists_nat_ge (B.unit + (R.total + 1) * B.carry)
  refine ⟨c + C, fun S level t n le b X hb hX γ => ?_⟩
  have t0 := t.cast_nonneg (α := ℝ)
  have u0 := B.unit_pos
  have c0 := B.one_le_carry
  have near := abs_le.1 (hc S level (Λ := t + 2) (by linarith)
    ((pow_le_pow_right₀ (by linarith) (by omega)).trans hX) zero_le_one γ)
  have up := S.integral_mono (s := window 1 X) fun _ _ v => R.mass_mark_le S.toPoints le (γ⁻¹ * S.frob v)
  have low := S.integral_mono (s := window 1 X) fun _ _ v => R.le_mass_mark S.toPoints le (γ⁻¹ * S.frob v)
  rw [S.integral_mul_const, ← (R.isBarycentre_box S t n hb (lt_of_lt_of_le (by positivity) hX) γ).mass_eq] at up low
  have small : ((t : ℝ) + 2)⁻¹ * (t * B.unit) ≤ B.unit := by rw [inv_mul_le_iff₀ (by positivity)]; linarith
  have tu : 0 ≤ t * B.unit := by positivity
  push_cast
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [mul_le_mul_of_nonneg_right near.1 tu, mul_le_mul_of_nonneg_right near.2 tu,
    mul_le_mul_of_nonneg_right (near.2.trans (inv_le_one_of_one_le₀ (by linarith))) (zero_le_one.trans c0),
    mul_nonneg R.total_nonneg (zero_le_one.trans c0), c.cast_nonneg (α := ℝ)]

theorem box_congruent : ∃ C : ℕ, ∀ (S : W.Stage) {t n : ℕ}, t ≤ n → S.level ≤ L.kernel n →
    ∀ {Λ b X δ : ℝ}, n + 2 ≤ Λ → 0 < b → Λ ^ C ≤ X → 0 < δ → δ * (n + 2 + log Λ) ^ C ≤ b * X →
    ∀ {q : ℕ}, q.Prime → q ∉ W.bad → ∀ (j : ℕ) (γ : S.Place q → Γ),
    𝔼 v, (S.atDepth v δ).dis (R.box S t n b X (γ v)) (R.box S t n b (q ^ j * X) (S.frob v ^ j * γ v)) ≤
      Λ⁻¹ := by
  obtain ⟨A, hA⟩ := R.exists_isTame
  obtain ⟨C, hC⟩ := L.congruent_pow W A
  refine ⟨C, fun S t n le level Λ b X δ hΛ => ?_⟩
  have pos : 0 ≤ Λ := le_trans (by positivity) hΛ
  exact hC S level hΛ (fun h hh _ g => by rw [R.mark_mul _ le hh.1, L.act_eq_one hh, S.relabel_one])
    (fun h hh => ⟨_, fun _ => R.mark_mul _ le hh⟩) (fun _ g => hA _ (R.fills le g) (by grw [le, hΛ]) le_rfl g)
    ⟨∅, by simpa, fun u u' _ hu _ _ _ => by simpa using mul_nonneg (by positivity) (sub_nonneg.2 hu)⟩

theorem displaced_congruent : ∃ C : ℕ, ∀ (S : W.Stage) {t n : ℕ}, t ≤ n → S.level ≤ L.kernel n →
    ∀ {𝒮 : Type} [Finite 𝒮] [Nonempty 𝒮] {d : ℝ → Γ → 𝒮 → B.Torus} {Λ : ℝ}, n + 2 ≤ Λ →
    (∀ h ∈ L.coarse, ∀ u g, d u (h * g) = d u g) →
    (∃ J : Finset ℝ, (J.card : ℝ) ≤ Λ ∧ ∀ u u', 0 ≤ u → u ≤ u' → u' < 1 →
      (∀ t ∈ J, t ∉ Set.Icc u u') → ∀ g z, B.len t (d u' g z - d u g z) ≤ Λ * (u' - u)) →
    ∀ {b X δ : ℝ}, 0 < b → Λ ^ C ≤ X → 0 < δ → δ * (n + 2 + log Λ) ^ C ≤ b * X →
    ∀ {q : ℕ}, q.Prime → q ∉ W.bad → ∀ (j : ℕ) (γ : S.Place q → Γ),
    𝔼 v, (S.atDepth v δ).dis (S.centre (fun u g => R.displaced S.toPoints t n g (d u g)) b X (γ v))
      (S.centre (fun u g => R.displaced S.toPoints t n g (d u g)) b (q ^ j * X) (S.frob v ^ j * γ v)) ≤
      Λ⁻¹ := by
  obtain ⟨A, hA⟩ := R.exists_isTame
  obtain ⟨w, hw⟩ := R.exists_weight_le
  obtain ⟨c, hc⟩ := exists_nat_ge ((w : ℝ) ^ 4 * B.holder)
  obtain ⟨C, hC⟩ := L.congruent_pow W (A + c + 1)
  refine ⟨C, fun S t n le level 𝒮 _ _ d Λ hΛ inv ⟨J, card, cont⟩ b X δ => ?_⟩
  have two : 2 ≤ Λ := by linarith [n.cast_nonneg (α := ℝ)]
  refine hC S level (z := fun u g => R.displaced S.toPoints t n g (d u g)) hΛ (fun h hh u g => ?_)
    (fun h hh => ⟨_, fun u g => by rw [inv h hh]; exact R.displaced_mul _ le hh _ _⟩)
    (fun _ g => hA _ (R.fills_displaced le g _) (by grw [le, hΛ]) (by omega) g)
    ⟨J, card, fun u u' h1 h2 h3 h4 g => ?_⟩
  · rw [inv h hh.1, R.displaced_mul _ le hh.1, L.act_eq_one hh]
    exact S.relabel_refl _
  · have u0 := sub_nonneg.2 h2
    have near := S.dist_reading_le (R.fills_displaced le g (d u g)) (R.fills_displaced le g (d u' g))
      fun x => by rw [sub_sub_sub_cancel_left]; exact cont u u' h1 h2 h3 h4 g x.2
    grw [displaced, displaced, dist_smul_smul, show (R.weight g : ℝ) ≤ w from hw g, near, mul_pow,
      B.modulus_pow (by positivity), ← mul_assoc, hc, ← mul_assoc, cast_mul_le_pow two (by omega : c < A + c + 1)]

end Reader

end AdicRep

end FontaineMazurTheory.Boxes
