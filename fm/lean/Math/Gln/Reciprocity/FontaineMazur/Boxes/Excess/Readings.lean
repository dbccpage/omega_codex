import Gln.Reciprocity.FontaineMazur.Boxes.Basic
import Gln.Reciprocity.FontaineMazur.Boxes.Excess.Defs

noncomputable section

open Real NumberField FontaineMazurTheory.Traces CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Boxes

namespace Excess

variable (P : Points) {O A : Type} [CommRing O] [AddCommGroup A] [Module O A] [Finite A] {C C' : Submodule O A}

theorem isUniform_mkQ (C : Submodule O A) : IsUniform C.mkQ := isUniform_addMonoidHom C.mkQ.toAddMonoidHom

theorem noise_norm_fibrePoint_mkQ_sq (C : Submodule O A) : ‖P.noise C.mkQ‖ ^ 2 = log (Nat.card C) := by
  have := Finite.of_surjective _ C.mkQ_surjective
  rw [P.norm_noise_sq (isUniform_mkQ C), logRange_of_surjective C.mkQ_surjective,
    C.card_eq_card_quotient_mul_card, Nat.cast_mul, log_mul (mod_cast Nat.card_pos.ne') (mod_cast Nat.card_pos.ne')]
  ring

theorem noise_norm_fibrePoint_mkQ_lt (lt : C < C') : ‖P.noise C.mkQ‖ ^ 2 + 1 / 2 ≤ ‖P.noise C'.mkQ‖ ^ 2 := by
  obtain ⟨d, eq⟩ : Nat.card C ∣ Nat.card C' :=
    AddSubgroup.card_dvd_of_le (H := C.toAddSubgroup) (K := C'.toAddSubgroup) lt.le
  have card : Nat.card C < Nat.card C' := (Set.toFinite (C' : Set A)).card_lt_card lt
  have two : (2 : ℝ) ≤ d := by norm_cast; nlinarith
  rw [noise_norm_fibrePoint_mkQ_sq, noise_norm_fibrePoint_mkQ_sq, eq, Nat.cast_mul, log_mul (mod_cast Nat.card_pos.ne') (by linarith)]
  linarith [log_le_log two_pos two, log_two_gt_d9]

theorem exists_gauge (le : C ≤ C') {T : Set A} (h : ∀ y ∈ C', ∃ s ∈ T, y - s ∈ C) :
    ∃ κ : A → A, IsUniform κ ∧ (∀ f, f - κ f ∈ T) ∧ (∀ f, ∀ c ∈ C, κ (f + c) = κ f + c) ∧
      P.noise C.mkQ ∔ P.noise κ = P.noise C'.mkQ := by
  obtain ⟨ν, hν⟩ : ∃ ν : A → A ⧸ C, ∀ f, ν f = C.mkQ f - C.mkQ (C'.mkQ f).out := ⟨_, fun _ => rfl⟩
  have coarser {x y} (e : C.mkQ x = C.mkQ y) : C'.mkQ x = C'.mkQ y :=
    (Submodule.Quotient.eq _).2 (le ((Submodule.Quotient.eq _).1 e))
  have ex : ∀ y ∈ Set.range ν, ∃ s ∈ T, C'.mkQ s = 0 ∧ C.mkQ s = y := by
    rintro _ ⟨f, rfl⟩
    obtain ⟨s, mem, hs⟩ := h (f - (C'.mkQ f).out) ((Submodule.Quotient.eq _).1 (by simp))
    have e : C.mkQ s = C.mkQ (f - (C'.mkQ f).out) := ((Submodule.Quotient.eq _).2 hs).symm
    exact ⟨s, mem, by rw [coarser e]; simp, by rw [e, hν, map_sub]⟩
  choose! sec mem zero eq using ex
  simp only [Set.forall_mem_range] at mem zero eq
  have add (f) {s} (hs : C'.mkQ s = 0) : ν (f + s) = ν f + C.mkQ s := by
    simp only [hν, map_add, hs, add_zero]; abel
  have frame : IsFrame (fun f => f - sec (ν f)) ν := by
    refine ⟨fun x y => ?_, fun x y e e' => by simpa [e'] using e⟩
    have : ν (x + (sec (ν y) - sec (ν x))) = ν y := by
      rw [add _ (by rw [map_sub, zero, zero, sub_self]), map_sub, eq, eq]; abel
    exact ⟨_, by rw [this]; abel, this⟩
  refine ⟨_, frame.left, fun f => by simpa using mem f, fun f c hc => ?_, ?_⟩
  · rw [add f (by simpa using le hc), show C.mkQ c = 0 by simpa, add_zero]; abel
  · have sum := P.noise_info_pair_coneAdd_infoSubWhole frame (isUniform_mkQ C') fun x y e => by
      simpa only [map_sub, zero, sub_zero] using congrArg C'.mkQ e
    rw [P.info_congr (W := C.mkQ) fun x y => by
      simp only [Prod.mk.injEq, hν]
      exact ⟨fun ⟨e, e'⟩ => by rwa [e, sub_left_inj] at e', fun e => by simp only [coarser e, e, and_self]⟩] at sum
    change _ = P.info C'.mkQ ∔ _
    rw [← sum, coneAdd_comm (P.info _), P.coneAdd_neg_assoc, coneAdd_comm]
    rfl

theorem modulus_le (B : Base) {K : ℝ} {t k C : ℕ} (hK : 1 ≤ K) (le : t ≤ k) (hC : 8 ≤ C) :
    B.modulus (K / 2 ^ (k - t)) ≤ B.holder * K * exp (((t : ℝ) - k) / C) := by
  have one := one_le_mul_of_one_le_of_one_le B.one_le_holder hK
  have C8 : (8 : ℝ) ≤ C := mod_cast hC
  refine le_of_pow_le_pow_left₀ (n := 4) (by omega) (by positivity) ?_
  rw [B.modulus_pow (by positivity), mul_pow, ← mul_div_assoc, div_eq_mul_inv, ← exp_nat_mul]
  refine mul_le_mul (le_self_pow₀ one (by omega)) ?_ (by positivity) (by positivity)
  rw [← log_le_iff_le_exp (by positivity), log_inv, log_pow, Nat.cast_sub le, ← mul_div_assoc,
    le_div_iff₀ (by linarith)]
  have : 4 ≤ log 2 * C := by nlinarith [log_two_gt_d9]
  push_cast
  linarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 (Nat.cast_le.2 le))]

theorem exists_digit (B : Base) :
    ∃ r ≥ (1 : ℝ), ∀ x : B.Adic, ∃ a y, ‖B.emb a‖ ≤ r ∧ algebraMap _ _ a + B.gen * y = x := by
  obtain ⟨r, hr⟩ := Finite.exists_le fun z : B.Digits 1 => ‖B.emb (B.integer z)‖
  refine ⟨max 1 r, le_max_left _ _, fun x => ?_⟩
  obtain ⟨y, hy⟩ := (B.mk_eq_zero (n := 1)
    (f := x - algebraMap _ _ (B.integer (n := 1) (Submodule.Quotient.mk x)))).1
    (by rw [Submodule.Quotient.mk_sub, B.mk_integer, sub_self])
  exact ⟨_, y, le_max_of_le_right (hr (Submodule.Quotient.mk x)), add_eq_of_eq_sub' (by simpa using hy)⟩

end Excess

namespace AdicRep

open Excess

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {L : AdicRep Γ B} {t k n N : ℕ}

variable (L) in
theorem relabel_join_low (P : Points) (kn : k ≤ n) (le : n ≤ N) :
    P.relabel (B.join L.M le).symm (L.low P k N) = P.sum (L.low P k n) 0 := by
  rw [low, low, P.noise_relabel_infoSubWhole, ← P.noise_infoSubWhole_of_injective (Z := fun x : L.Reg (N - n) => x) fun _ _ => id,
    ← P.noise_infoSubWhole_prodMap (L.isUniform_pow_smul k n) isUniform_id]
  refine P.noise_infoSubWhole_congr fun x y => ?_
  have same (e : x.2 = y.2) : B.gen ^ k • B.join L.M le x = B.gen ^ k • B.join L.M le y ↔
      B.gen ^ k • x.1 = B.gen ^ k • y.1 := by
    simp only [B.join_apply, e, smul_add, add_left_inj, ← map_smul, (B.levelChange₃_injective le).eq_iff]
  rw [Equiv.symm_symm, Prod.mk.injEq]
  refine ⟨fun e => ?_, fun e => (same e.2).2 e.1⟩
  have : x.2 = y.2 := (B.pow_smul_join_eq_iff le).1 (by
    simpa only [smul_smul, pow_sub_mul_pow _ kn] using congrArg (B.gen ^ (n - k) • ·) e)
  exact ⟨(same this).1 e, this⟩

namespace Reader

variable {R : L.Reader}

variable (R) in
theorem dist_mark_coneAdd_le (P : Points) [P.Descends] (tn : t ≤ n) (le : n ≤ N) {g : Γ} {a : ℝ≥0}
    (ha : R.weight g ≤ a) : dist (P.relabel (B.join L.M le).symm (R.mark P t N g ∔ a • L.low P n N))
      (P.sum (R.mark P t n g ∔ a • L.low P n n) 0) ≤ R.weight g * B.error (n - t) := by
  obtain ⟨c, rfl⟩ := exists_add_of_le ha
  have near := P.dist_reading_add_coneAdd_le (R.fills (le_refl n) g) tn
    fun z : L.Reg (N - n) => B.read N (R.form g) (Submodule.Quotient.mk z.out)
  rw [← P.dist_coneAdd_neg, P.coneAdd_neg_assoc, ← P.sum_neg, P.sum_coneAdd_sum, P.sum_coneAdd_sum] at near
  refine le_trans (le_of_eq ?_) ((dist_coneAdd_right_le _ _ (c • P.sum (P.neg _) 0)).trans
    ((dist_smul_smul (R.weight g) _ _).trans_le (mul_le_mul_of_nonneg_left near (NNReal.coe_nonneg _))))
  congr 1
  · simp only [mark, P.relabel_coneAdd, P.relabel_smul, L.relabel_join_low P le_rfl le, low_self, zero_coneAdd,
      P.whole_coneAdd_neg, smul_coneAdd, coneAdd_smul_coneAdd_smul, P.relabel_reading (R.fills (tn.trans le) g),
      Equiv.symm_symm, B.join_apply, map_add, B.read_levelChange₃ le]
  · simp [mark, P.smul_sum, P.sum_coneAdd_sum, smul_coneAdd, coneAdd_smul_coneAdd_smul]

theorem IsIntegral.exists_exponent (h : R.IsIntegral W) : ∃ A : ℕ, ∀ C : Submodule B.Adic L.M, C ≠ ⊤ →
    ∃ g e, L.ρ g e ∉ C ∧ ∀ {p φ}, W.IsFrob p φ → ∀ γ, ∃ a : 𝓞 B.E,
      algebraMap _ _ a = R.form (γ * φ) (L.ρ γ e) ∧ ‖B.emb a‖ ≤ (p : ℝ) ^ A := by
  obtain ⟨s, sub, eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := B.Adic)
    {f | ∃ g e, R.IsIntegralVector W e ∧ L.ρ g e = f}).1 (IsNoetherian.noetherian _)
  choose g e int he using fun f : s => sub f.2
  choose A hA using int
  obtain ⟨A', le⟩ := Finite.exists_le A
  refine ⟨A', fun C ne => ?_⟩
  obtain ⟨f, mem, not⟩ := Set.not_subset.1 fun le : (s : Set L.M) ⊆ C =>
    ne (top_unique ((h.symm.trans eq).trans_le (Submodule.span_le.2 le)))
  exact ⟨g ⟨f, mem⟩, e ⟨f, mem⟩, by rwa [he], fun fr γ => (hA _ fr γ).imp fun a ha =>
    ⟨ha.1, ha.2.trans (pow_le_pow_right₀ (mod_cast (W.prime_of_isFrob fr).pos) (le _))⟩⟩

theorem IsIntegral.isLadder (h : R.IsIntegral W) : ∃ C₀ : ℕ, ∀ C ≥ C₀, ∀ (S : W.Stage) {t k n : ℕ}, t ≤ k → k ≤ n →
    IsLadder S L.coarse (R.mark S.toPoints t n) (fun p => (p * ((n : ℝ) + 2)) ^ C * exp (((t : ℝ) - k) / C))
      (L.low S.toPoints n n)
      {c | ∃ V : Submodule B.Adic (L.Reg n), (∀ f, B.gen ^ k • f = 0 → f ∈ V) ∧ S.noise V.mkQ = c} := by
  obtain ⟨A, hA⟩ := h.exists_exponent
  obtain ⟨r, r1, digit⟩ := exists_digit B
  obtain ⟨w, hw⟩ := R.exists_weight_le
  obtain ⟨c, hc⟩ := exists_nat_ge (w * (B.holder * r) ^ 2)
  refine ⟨8 + 2 * A + c, fun C hC S t k n tk kn => ⟨?_, ?_, ?_⟩⟩ <;> rintro _ ⟨V, base, rfl⟩
  · exact S.noise_heightLE_infoSubWhole _
  · rw [S.norm_noise_sq (isUniform_mkQ V)]
    exact sub_le_self _ (logRange_nonneg _)
  intro ne
  let U (i : ℕ) : Submodule B.Adic L.M := V.comap (Submodule.mkQ _ ∘ₗ (B.gen ^ i • .id))
  have mem_U {i f} : f ∈ U i ↔ Submodule.Quotient.mk (B.gen ^ i • f) ∈ V := Iff.rfl
  obtain ⟨i, lt, proper, full⟩ : ∃ i < n - k, U i ≠ ⊤ ∧ U (i + 1) = ⊤ := by
    by_contra! no
    have all (i) : i ≤ n - k → U i ≠ ⊤ := by
      induction i with
      | succ i ih => exact fun le => no i le (ih (by omega))
      | zero =>
        refine fun _ top => ne (S.noise_infoSubWhole_congr fun x y => iff_of_true ((Submodule.Quotient.eq _).2 ?_) (by simp))
        obtain ⟨f, eq⟩ := Submodule.Quotient.mk_surjective _ (x - y)
        simpa [eq] using mem_U.1 (Submodule.eq_top_iff'.1 top f)
    exact all _ le_rfl (Submodule.eq_top_iff'.2 fun f => mem_U.2 (base _ (by
      rw [Submodule.Quotient.mk_smul, smul_smul, pow_mul_pow_sub _ kn, B.gen_pow_smul])))
  obtain ⟨g, e, new, integral⟩ := hA _ proper
  have grow := Submodule.lt_sup_iff_notMem.2 (mem_U.not.1 new)
  refine ⟨_, ⟨_, fun f hf => grow.le (base f hf), rfl⟩, noise_norm_fibrePoint_mkQ_lt _ grow, g, fun γ hγ => ?_⟩
  obtain ⟨κ, uniform, short, comm, sum⟩ := exists_gauge S.toPoints grow.le (T := {s | ∃ a, ‖B.emb a‖ ≤ r ∧
      s = Submodule.Quotient.mk (B.gen ^ i • algebraMap _ B.Adic a • L.ρ (γ * g) e)}) fun y hy => by
    obtain ⟨v, hv, _, line, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 line
    obtain ⟨a, y, ha, rfl⟩ := digit x
    obtain ⟨f, hf⟩ := L.coarse_fixes γ hγ (L.ρ g e)
    refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
    convert add_mem hv (mem_U.1 (Submodule.eq_top_iff'.1 full (y • L.ρ g e - algebraMap _ B.Adic a • f))) using 1
    rw [map_mul, Module.End.mul_apply, hf, add_sub_assoc, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]
    congr 2
    module
  refine ⟨_, S.noise_heightLE_infoSubWhole κ, sum, fun {p φ} fr => ?_⟩
  have p1 : (1 : ℝ) ≤ p := mod_cast (W.prime_of_isFrob fr).pos
  obtain ⟨b, value, size⟩ := integral fr (γ * g)
  have blind := S.le_inner_noise_reading (ε := r * (p : ℝ) ^ A / 2 ^ (k - t)) (R.fills (tk.trans kn) (γ * g * φ))
    (ξ' := fun f => B.read n (R.form (γ * g * φ)) (κ f)) (fills_of_translate fun a ha => by
      obtain ⟨f, rfl⟩ := B.exists_read_eq (R.surjective (γ * g * φ)) (B.pow_smul_eq_zero_mono ha tk)
      exact ⟨B.levelChange₃ _ k n f, fun x => by
        rw [comm _ _ (base _ ((B.pow_smul_eq_zero_iff kn).2 ⟨f, rfl⟩)), map_add, B.read_levelChange₃ kn]⟩)
    uniform (fun _ _ e => congrArg _ e) fun f => by
      obtain ⟨a, ha, eq⟩ := short f
      obtain ⟨j, hj⟩ : ∃ j, n = i + j := ⟨n - i, by omega⟩
      rw [← map_sub, eq, B.read_mk, LinearMap.map_smul, LinearMap.map_smul, ← value,
        smul_eq_mul, smul_eq_mul, ← map_mul, hj,
        B.frac_pow_mul, B.frac_algebraMap]
      grw [B.len_le_div (by omega : t ≤ j), B.len_toTorus_le, B.radix_pow_mul_div, map_mul, norm_mul_le, ha, size]
      gcongr
      exacts [one_le_two, by omega]
  have m0 := B.modulus_nonneg (r * (p : ℝ) ^ A / 2 ^ (k - t))
  rw [mark, EuclideanCone.inner_smul_right]
  grw [← blind, mul_neg, neg_le_neg_iff, half_le_self (sq_nonneg _), show (R.weight _ : ℝ) ≤ w from hw _,
    modulus_le B (one_le_mul_of_one_le_of_one_le r1 (one_le_pow₀ p1)) tk (by omega : 8 ≤ C)]
  calc _ = (p : ℝ) ^ (2 * A) * (w * (B.holder * r) ^ 2) * exp (((t : ℝ) - k) / C) ^ 2 := by ring
    _ ≤ _ := by
      grw [hc, cast_le_pow (Λ := n + 2) (by simp) (by omega : c ≤ C), pow_le_pow_right₀ p1 (by omega : 2 * A ≤ C),
        mul_pow, pow_le_of_le_one (exp_nonneg _) (exp_le_one_iff.2
          (div_nonpos_of_nonpos_of_nonneg (by simpa) C.cast_nonneg)) two_ne_zero]

theorem IsIntegral.isTower (h : R.IsIntegral W) : ∃ C : ℕ, ∀ (S : W.Stage) (t : ℕ) {N : ℕ},
    S.level ≤ L.kernel N → IsTower S L.coarse C t N (R.mark S.toPoints t) (L.low S.toPoints) := by
  obtain ⟨C₁, ladder⟩ := h.isLadder
  obtain ⟨C₂, tame⟩ := R.exists_isTame
  obtain ⟨C₃, index⟩ := L.log_index_kernel_le
  obtain ⟨w, hw⟩ := R.exists_weight_le
  obtain ⟨C, hC⟩ := exists_nat_ge (max (C₁ + C₂ + C₃ + w + 8 : ℕ)
    (max (L.rank * B.unit) (max ((w : ℝ) ^ 2 * B.unit) (w * (B.holder * B.radius)))) : ℝ)
  simp only [max_le_iff, Nat.cast_le] at hC
  obtain ⟨large, c1, c2, c3⟩ := hC
  refine ⟨C, fun S t N level => ?_⟩
  exact
  { pos := by omega
    level_le := level.trans (L.kernel_le_coarse N)
    log_card := ⟨_, c1, L.log_card_reg⟩
    top := .inr fun _ => L.low_self _
    invariant n tn nN := ⟨L.kernel n, inferInstance, level.trans (L.kernel_anti nN),
      (index n).trans (by gcongr; omega), fun γ hγ g => by rw [R.mark_mul _ tn hγ.1, L.act_eq_one hγ, S.relabel_one]⟩
    symmetric n tn γ hγ := ⟨_, fun _ _ => L.relabel_low _ γ, R.mark_mul _ tn hγ⟩
    tame n tn g := tame _ (R.fills tn g) (by simpa) (by omega) g
    height n := R.height_mark S.toModel
    norm_sq_le n tn g := by
      have := EuclideanCone.norm_nonneg (R.mark S.toPoints t n g)
      grw [R.norm_mark_le _ tn, show (R.weight g : ℝ) ≤ w from hw g, mul_pow, sq_sqrt (by positivity [B.unit_pos])]
      linarith [mul_le_mul_of_nonneg_right c2 t.cast_nonneg, C.cast_nonneg (α := ℝ)]
    inner_le k n tk kn g := by
      rw [low_inner, low_inner, L.high_of_le _ le_rfl, EuclideanCone.inner_zero_left]
      exact sub_le_sub_right (R.inner_info_mark_nonneg _ (tk.trans kn) g _) _
    ladder k n tk kn := by
      refine ⟨_, ?_, ladder C (by omega) S tk kn⟩
      exact ⟨LinearMap.ker (B.gen ^ k • .id), fun _ => id,
        S.noise_infoSubWhole_congr fun x y => (Submodule.Quotient.eq _).trans LinearMap.sub_mem_ker_iff⟩
    split n tn nN := ⟨_, inferInstance, inferInstance, (B.join L.M nN).symm,
      fun k kn => L.relabel_join_low _ kn nN, fun g =>
      (R.dist_mark_coneAdd_le _ tn nN ((hw g).trans (Nat.cast_le.2 (by omega)))).trans (by
        have := B.error_nonneg (n - t)
        grw [show (R.weight g : ℝ) ≤ w from hw g, Base.error, modulus_le B B.one_le_radius tn (by omega : 8 ≤ C),
          ← mul_assoc, c3])⟩ }

end Reader

end AdicRep

end FontaineMazurTheory.Boxes
