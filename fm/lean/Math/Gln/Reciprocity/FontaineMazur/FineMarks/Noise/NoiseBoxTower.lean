import Gln.Reciprocity.FontaineMazur.FineMarks.Noise.NoiseAlongMultiples
import Gln.Reciprocity.FontaineMazur.Boxes.Excess.Defs
import Gln.Reciprocity.FontaineMazur.Boxes.Basic

noncomputable section

open Function Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Boxes
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Fine.FibrePointBoxesNoise

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {L : AdicRep Γ B} {t k n N : ℕ}

theorem exists_equiv_fst {Ω V : Type} [AddCommGroup Ω] [Finite Ω] [AddCommGroup V] [Finite V] (P : Points)
    (f : Ω →+ V) (onto : Surjective f) : ∃ (d : ℕ) (e : Ω ≃ V × Fin (d + 1)), ∀ {α : Type} (Z : V → α),
      P.relabel e (P.info fun x => Z (f x)) = P.sum (P.info Z) 0 := by
  obtain ⟨d, e, he⟩ : ∃ (n : ℕ) (e : V × Fin (n + 1) ≃ Ω), ∀ w, f (e w) = w.1 := by
    obtain ⟨n, e, he⟩ := (isUniform_addMonoidHom f).exists_equiv
    exact ⟨n, ((Equiv.subtypeUnivEquiv onto).symm.prodCongr (.refl _)).trans e, fun w => he _⟩
  exact ⟨d, e.symm, fun Z => by simp only [P.relabel_info, e.symm_symm, he, P.info_comp_fst]⟩

theorem smul_coneAdd_add_smul {X : Type} [CatZeroCone X] (x m : X) (a c : ℝ≥0) :
    a • x ∔ (a + c) • m = a • (x ∔ m) ∔ c • m := by rw [smul_coneAdd, coneAdd_smul_coneAdd_smul]

theorem info_shift_self (P : Points) : P.info (B.shift (M := L.M) n n) = P.whole _ :=
  P.info_of_injective (B.shift_injective le_rfl)

variable (W L) in
structure Source where
  vec : L.M
  coord : L.M →ₗ[B.Adic] B.Adic
  one : coord vec = 1
  weight : Γ → ℝ≥0
  weight_mul : ∀ h ∈ L.coarse, ∀ g, weight (h * g) = weight g
  K : ℕ
  weight_le : ∀ g, (weight g : ℝ) ≤ K
  form : L.M →ₗ[B.Adic] B.Adic
  basis : ∃ (r : ℕ) (g : Fin r → Γ), Bijective fun f i => form (L.ρ (g i)⁻¹ f)
  integral : ∀ {p φ}, W.IsFrob p φ → ∃ a, algebraMap _ _ a = form (L.ρ φ vec) ∧ ‖B.emb a‖ ≤ K * p ^ K

namespace Source

variable (R : Source W L) (P : Points)

def mark (t n : ℕ) (g : Γ) : P.Point (L.Reg n) :=
  R.weight g • lineNoiseFibrePoint P t n (L.ρ g R.vec) (R.coord ∘ₗ L.ρ g⁻¹)

theorem coord_vec (g : Γ) : (R.coord ∘ₗ L.ρ g⁻¹) (L.ρ g R.vec) = 1 := by simp [R.one]

theorem mark_mul (le : t ≤ n) {h : Γ} (hh : h ∈ L.coarse) (g : Γ) :
    R.mark P t n (h * g) = P.relabel (L.act n h) (R.mark P t n g) := by
  rw [mark, mark, P.relabel_smul, R.weight_mul h hh,
    relabel_act_lineInfoSubWhole P L le (l' := R.coord ∘ₗ L.ρ (h * g)⁻¹) _ _ (by simp), map_mul]
  rfl

theorem exists_isLadder (S : W.Stage) (le : t ≤ k) (le' : k ≤ n) {error : ℕ → ℝ}
    (large : ∀ p : ℕ, p.Prime → R.K * √(B.holder * B.radius * (R.K * p ^ R.K + 1) / 2 ^ (k - t)) ≤ error p) :
    ∃ 𝒞, S.info (B.shift n k) ∈ 𝒞 ∧
      IsLadder S L.coarse (R.mark S.toPoints t n) error (S.info (B.shift n n)) 𝒞 := by
  obtain ⟨r, g, basis⟩ := R.basis
  let c (i) := R.form ∘ₗ L.ρ (g i)⁻¹
  replace basis : Bijective fun f i => c i f := basis
  let Z (d : Fin r → ℕ) := S.info fun f i => formOver n (d i) (c i) f
  have const (j) : Z (fun _ => j) = S.info (B.shift n j) := by
    have : Injective (AddMonoidHom.pi fun i => B.read j (c i)) := (injective_iff_map_eq_zero _).2 fun w h => by
      induction w using Base.Level.ind with | mk w => ?_
      choose x hx using fun i => (B.frac_eq_zero (x := c i w)).1 (congrFun h i)
      obtain ⟨f, rfl⟩ := basis.2 x
      exact B.mk_eq_zero.2 ⟨f, basis.1 (funext fun i => by simp only [hx, map_smul, smul_eq_mul])⟩
    exact S.info_congr fun x y => this.eq_iff (a := B.shift n j x) (b := B.shift n j y)
  refine ⟨Z '' {d | ∀ i, k ≤ d i ∧ d i ≤ n}, ⟨_, fun _ => ⟨le_rfl, le'⟩, const k⟩, ?_, ?_, ?_⟩ <;>
    rintro _ ⟨d, hd, rfl⟩
  · exact S.height_info _
  · exact (S.norm_info_sq_le _).trans (logRange_le_log_card _)
  intro ne
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 fun e : d = fun _ => n => ne (e ▸ const n)
  have : Nonempty (Fin r) := ⟨i₀⟩
  obtain ⟨i, least⟩ := Finite.exists_min d
  have lt : d i + 1 ≤ n := by have := least i₀; have := hd i₀; omega
  have step {e} := info_coneAdd_digit (e := e) S.toPoints c basis (fun i => (hd i).2) least lt
  refine ⟨_, ⟨update d i (d i + 1), fun i' => by have := hd i'; have := hd i; grind, rfl⟩, ?_, g i, fun h hh =>
    ⟨_, S.height_info _, (step (e := c i ∘ₗ L.ρ h⁻¹) fun f => ?_).1, fun {p φ} frob => ?_⟩⟩
  · linarith [(step (e := c i) (by simp)).2, B.log_two_le_unit, log_two_gt_d9]
  · obtain ⟨f', eq⟩ := L.coarse_fixes _ (inv_mem hh) f
    exact ⟨c i f', by simp [eq]⟩
  obtain ⟨a, value, size⟩ := R.integral frob
  have key := le_inner_digit (e := c i ∘ₗ L.ρ h⁻¹) (a := a) S.toPoints (R.coord_vec (h * g i * φ))
    (le.trans (hd i).1) lt (fun x => let ⟨f, hf⟩ := basis.2 fun _ => x
      ⟨L.ρ h f, by simpa using congrFun hf i⟩) (by simp [c, value])
  rw [mark, EuclideanCone.inner_smul_right]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left key (NNReal.coe_nonneg _))
  rw [mul_neg, neg_le_neg_iff]
  have := B.one_le_holder
  have := B.radius_pos
  refine le_trans ?_ (large p (W.prime_of_isFrob frob))
  gcongr
  exacts [R.weight_le _, one_le_two, (hd i).1]

theorem exists_split (le : t ≤ n) (le' : n ≤ N) {C : ℝ≥0} (large : ∀ g, R.weight g ≤ C) :
    ∃ (d : ℕ) (e : L.Reg N ≃ L.Reg n × Fin (d + 1)),
      (∀ k ≤ n, P.relabel e (P.info (B.shift N k)) = P.sum (P.info (B.shift n k)) 0) ∧ ∀ g,
      P.relabel e (R.mark P t N g ∔ C • P.info (B.shift N n)) =
        P.sum (R.mark P t n g ∔ C • P.info (B.shift n n)) 0 := by
  obtain ⟨d, e, he⟩ := exists_equiv_fst P (B.shift (M := L.M) N n) (B.shift_surjective le')
  have low (k) (h : k ≤ n) : P.relabel e (P.info (B.shift N k)) = P.sum (P.info (B.shift n k)) 0 := by
    simp only [← he, B.shift_shift (.inr ⟨h, le'⟩)]
  refine ⟨d, e, low, fun g => ?_⟩
  obtain ⟨c, rfl⟩ := exists_add_of_le (large g)
  rw [mark, mark, smul_coneAdd_add_smul, smul_coneAdd_add_smul, lineInfoSubWhole_coneAdd_info_shift P (R.coord_vec g) le le',
    lineInfoSubWhole_coneAdd_info_shift P (R.coord_vec g) le le_rfl, P.relabel_coneAdd, P.relabel_smul, P.relabel_smul, he,
    low n le_rfl, P.smul_sum, P.smul_sum, P.sum_coneAdd_sum]
  simp

theorem exists_isTower : ∃ C, ∀ (S : W.Stage) (t N : ℕ), S.level ≤ L.kernel N →
    IsTower S L.coarse C t N (R.mark S.toPoints t) fun k n => S.info (B.shift n k) := by
  obtain ⟨C₀, index⟩ := L.log_index_kernel_le
  obtain ⟨C, hC⟩ := exists_nat_ge (3 ⊔ C₀ ⊔ R.K ⊔ L.rank * B.unit ⊔ R.K ^ 2 * B.unit ⊔
    (1 + R.K) ^ 2 * (B.unit + 1) ⊔ R.K * √(B.holder * B.radius * (R.K + 1)) : ℝ)
  simp only [sup_le_iff, and_assoc] at hC
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hC
  have unit := B.unit_pos
  have pow (n C : ℕ) : (C : ℝ) ≤ (n + 2) ^ C := mod_cast (Nat.lt_pow_self (by omega)).le
  have succ : (C : ℝ) ≤ (C + 1 : ℕ) := by simp
  refine ⟨C + 1, fun S t N level => ?_⟩
  exact {
    pos := C.succ_pos
    level_le := level.trans (L.kernel_le_coarse N)
    log_card := ⟨_, h₄.trans succ, L.log_card_reg⟩
    top := .inl fun n => info_shift_self _
    invariant := fun n le le' => ⟨L.kernel n, inferInstance, level.trans (L.kernel_anti le'),
      (index n).trans (by grw [h₂, succ]), fun h hh g => by
        rw [R.mark_mul _ le hh.1, L.act_eq_one hh, S.relabel_one]⟩
    symmetric := fun n le h hh => ⟨L.act n h, fun k _ => S.relabel_info_eq _ fun x y => by
      have (x : L.Reg n) : B.shift n k (L.act n h x) = L.act k h (B.shift n k x) := (B.atLevel_shift _ _).symm
      rw [this, this, Equiv.apply_eq_iff_eq], R.mark_mul _ le hh⟩
    tame := fun n le g => by
      have mark := S.isMark_infoSubWhole_for_noise (isFrame_lineGauge (R.coord_vec g) le).right
      have norm := norm_lineInfoSubWhole_sq S.toPoints (R.coord_vec g) le
      rw [← lineInfoSubWhole_eq_lineGauge] at mark
      refine ((S.isTame_of_isMark mark).smul _).mono ?_
      have le : (t : ℝ) ≤ n := mod_cast le
      have nonneg := EuclideanCone.norm_nonneg (lineNoiseFibrePoint S.toPoints t n (L.ρ g R.vec) (R.coord ∘ₗ L.ρ g⁻¹))
      generalize ‖lineNoiseFibrePoint S.toPoints t n (L.ρ g R.vec) (R.coord ∘ₗ L.ρ g⁻¹)‖ = x at *
      grw [pow_succ _ C, ← pow n C, ← h₆, R.weight_le, mul_assoc]
      gcongr
      nlinarith [sq_nonneg (x - 1), t.cast_nonneg (α := ℝ)]
    height := fun n _ g => by simpa [mark, lineInfoSubWhole_eq_lineGauge] using S.height_smul (S.noise_heightLE_infoSubWhole _) (R.weight g)
    norm_sq_le := fun n le g => by
      rw [mark, EuclideanCone.norm_smul, mul_pow, norm_lineInfoSubWhole_sq _ (R.coord_vec g) le]
      grw [← succ, ← h₅, R.weight_le]
      nlinarith [sq_nonneg (R.K : ℝ)]
    inner_le := fun k n le le' g => by
      simp only [mark, EuclideanCone.inner_smul_right, inner_info_shift_lineInfoSubWhole _ (R.coord_vec g) le le',
        inner_info_shift_lineInfoSubWhole _ (R.coord_vec g) (le.trans le') le_rfl, le_rfl]
    ladder := fun k n le le' => R.exists_isLadder S le le' fun p hp => by
      have one : (1 : ℝ) ≤ p := mod_cast hp.pos
      have := B.one_le_holder
      have := B.radius_pos
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
      set E := exp (((t : ℝ) - (t + m : ℕ)) / (C + 1 : ℕ)) with hE
      have decay : ((2 : ℝ) ^ m)⁻¹ ≤ E ^ 2 := by
        rw [← log_le_log_iff (by positivity) (by positivity), log_inv, log_pow, log_pow, hE, log_exp,
          mul_div_assoc', le_div_iff₀ (by positivity)]
        push_cast
        nlinarith [m.cast_nonneg (α := ℝ), show 2 ≤ log 2 * (C + 1) by nlinarith [log_two_gt_d9]]
      have size : (R.K * p ^ R.K + 1 : ℝ) ≤ (R.K + 1) * (p ^ (C + 1)) ^ 2 := by
        rw [← pow_mul, add_mul, one_mul]
        have : R.K ≤ C := mod_cast h₃
        gcongr
        exacts [by omega, one_le_pow₀ one]
      calc _ ≤ R.K * (√(B.holder * B.radius * (R.K + 1)) * (p ^ (C + 1) * E)) := by
            gcongr R.K * ?_
            rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (by positivity), Nat.add_sub_cancel_left, div_eq_mul_inv]
            grw [decay, size]
            exact le_of_eq (by ring)
        _ ≤ (n + 2) ^ (C + 1) * (p ^ (C + 1) * E) := by
            rw [← mul_assoc]; gcongr ?_ * _; exact h₇.trans (succ.trans (pow _ _))
        _ = _ := by rw [mul_pow]; ring
    split := fun n le le' => by
      obtain ⟨d, e, low, eq⟩ := R.exists_split S.toPoints le le' (C := (C + 1 : ℕ))
        fun g => NNReal.coe_le_coe.1 ((R.weight_le g).trans (h₃.trans succ))
      exact ⟨_, inferInstance, inferInstance, e, low, fun g => by rw [eq, dist_self]; positivity⟩ }

end Source

end FontaineMazurTheory.Fine.FibrePointBoxesNoise
