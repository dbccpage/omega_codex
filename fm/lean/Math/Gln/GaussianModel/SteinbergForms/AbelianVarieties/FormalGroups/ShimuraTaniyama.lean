import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.SpecialFibreData

noncomputable section
namespace SteinbergForms.Abelian.Torus.Power
open NumberField Function Matrix Formal
open scoped Classical
set_option linter.unusedSectionVars false

variable {V ι κ M : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ] [Field M] [NumberField M] [IsCMField M]
  {A : Torus V ι} (α : A.Power κ M) {φ : Qbar →+* Qbar} {P : QPlace} {Λ : Submodule ℤ V} {X : Model A Λ P} {σ : M →+* Qbar} {π : M} {r : ℕ}
  {i : ι} {β β' : ℕ → Qbar}

theorem steps_mul (t : turn φ r σ = σ) (k) : α.steps φ σ (r * k) = α.steps φ σ r * k := by induction k <;> simp [mul_add, steps_add, *]; ring

theorem steps_turn (t : turn φ r σ = σ) (j) : α.steps φ (turn φ j σ) r = α.steps φ σ r := by
  have := congrArg (α.steps φ σ) (add_comm r j)
  rw [steps_add, steps_add, t] at this; omega

theorem steps_conj (σ : M →+* Qbar) (r) : α.steps φ σ r + α.steps φ (σ.comp (IsCMField.complexConj M : M →+* M)) r = r := by
  induction r with
  | zero => rfl
  | succ r h =>
    rw [add_comm r, steps_add, steps_add, steps_one, steps_one, turn_comp]
    have := α.conj_mem (turn φ r σ)
    split_ifs <;> first | omega | tauto

theorem prod_norm (x : 𝓞 M) : ∏ i, ‖toC (α.type i x)‖ ^ 2 = |(Algebra.norm ℤ x : ℝ)| ^ Fintype.card κ := by
  let c (σ : M →+* Qbar) := σ.comp (IsCMField.complexConj M : M →+* M)
  have cc : Involutive c := fun σ => by ext; simp [c]
  have n : |(Algebra.norm ℤ x : ℝ)| = ∏ σ : M →+* Qbar, ‖toC (σ x)‖ := by
    rw [← (RingHom.equivRatAlgHom M Qbar).symm.prod_comp]
    simpa [← Algebra.coe_norm_int] using congr(‖toC $(Algebra.norm_eq_prod_embeddings ℚ Qbar (x : M))‖)
  rw [n, ← Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range α.type),
    Fintype.prod_equiv (cc.toPerm.subtypeEquiv (q := (· ∈ Set.range α.type)) fun σ => (α.conj_mem σ).symm) _ (fun σ => ‖toC (σ.1 x)‖) fun σ =>
      by exact ((congrArg norm (IsCMField.complexEmbedding_complexConj M (toC.comp σ.1) x)).trans (Complex.norm_conj _)).symm,
    Fintype.prod_bijective (fun i => (Set.rangeFactorization α.type i, α.col i))
      ⟨fun i j h => α.index_eq_iff.2 (by simpa using h.symm), by rintro ⟨⟨_, i, rfl⟩, k⟩; exact ⟨α.idx i k, by simp [Set.rangeFactorization]⟩⟩
      (fun i => ‖toC (α.type i x)‖ ^ 2) (fun a => ‖toC (a.1.1 x)‖ ^ 2) fun _ => rfl]
  simp only [Fintype.prod_prod_type, Finset.prod_const, Finset.prod_pow, Finset.card_univ, pow_right_comm _ 2]
  rw [sq, mul_pow]; congr!

variable {α}

theorem IsFrobenius.pow (h : α.IsFrobenius X π r) {k} (p : 0 < k) : α.IsFrobenius X (π ^ k) (r * k) := by
  refine ⟨Nat.mul_pos h.pos p, h.integral.pow k, by rw [map_pow, ← mul_pow, h.mul_conj, pow_mul], ?_⟩
  induction k, p using Nat.le_induction with
  | base => simpa using h.exists_germ
  | succ k _ ih =>
    obtain ⟨ψ, a, e⟩ := ih; obtain ⟨χ, b, f⟩ := h.exists_germ
    exact ⟨ψ.comp χ, by simpa [pow_succ] using a.comp b, by rw [Germ.map_comp, e, f, Germ.pow_comp_pow]; congr 1; ring⟩

variable [A.Algebraic] (H : α.Host P) (s : P.Separates M) (f : P.Frobenius 1 φ)

theorem Host.good_two (h : α.IsFrobenius H.X π r) (g : β ∈ α.good φ P σ 0) (m : (fun j => turn φ j σ π * β j) ∈ α.good φ P σ (P.p ^ r + 1)) :
    β ∈ α.good φ P σ 2 := by
  obtain ⟨i⟩ := α.nonempty
  obtain ⟨ψ, l, e⟩ := h.exists_germ
  rw [H.mem_good (α.col i)] at *
  rw [curve_eq_mul (β := β) (μ := fun i _ => α.type i π) (by simp +contextual)] at m
  exact l.mem_two e g (by simpa [diagonal] using! m)

include s f

theorem Host.etale (h : α.IsFrobenius H.X π r) (n : ∀ j, turn φ j σ ∉ Set.range α.type) : 1 ≤ P.v (σ π) := by
  by_contra! l
  obtain ⟨k, pk, x, e⟩ : ∃ k > 0, ∃ x, (P.below σ).asIdeal ^ k = .span {x} :=
    ⟨_, Fintype.card_pos, ((ClassGroup.mk0_eq_one_iff _).1 ((map_pow ClassGroup.mk0 ⟨_, mem_nonZeroDivisors_of_ne_zero (P.below σ).ne_bot⟩ _).trans
      pow_card_eq_one)).1⟩
  obtain ⟨y, d⟩ := Ideal.mem_span_singleton.1 (e ▸ Ideal.pow_mem_pow ((QPlace.mem_below (x := ⟨π, h.integral⟩)).2 l) k)
  replace h : α.IsFrobenius H.X (x * y) (r * k) := (show π ^ k = x * y from congrArg Subtype.val d) ▸ h.pow pk
  generalize r * k = r at h
  have u i : P.v (α.type i x) = 1 := (P.v_emb_le _ x.2).eq_of_not_lt fun l => by
    obtain ⟨j, t⟩ := s.exists_turn f (σ := σ) (τ := α.type i) <| IsDedekindDomain.HeightOneSpectrum.ext <| (P.below σ).isMaximal.eq_of_le
      (P.below _).isPrime.ne_top <| Ideal.IsPrime.le_of_pow_le (n := k) (by simpa [e] using QPlace.mem_below.2 l)
    exact n j ⟨i, t.symm⟩
  have z : (y : M) ≠ 0 := fun z => by simpa [z, P.prime.ne_zero] using h.mul_conj.symm
  let ν : M →* ℝ := ⟨⟨fun x => ∏ i, ‖toC (α.type i x)‖ ^ 2, by simp⟩, by simp [mul_pow, Finset.prod_mul_distrib]⟩
  have nn x : 0 ≤ ν x := Finset.prod_nonneg fun _ _ => sq_nonneg _
  obtain ⟨c, cp, m⟩ := H.frame.exists_conductor
  have b {N} (pN : 0 < N) : ν x ^ N ≤ ν c := by
    obtain ⟨ψ, a⟩ := H.X.exists_extends H.X (α.scalar _) (m (x ^ N))
    obtain ⟨χ, b⟩ := H.X.exists_extends H.X (α.scalar _) (m (y ^ N))
    obtain ⟨F, l, e⟩ := (h.pow pN).exists_germ
    have o {ψ : Germ ι ι P.ring} (u : IsUnit (jacobian ψ)) (χ : Germ ι ι P.ring) : ((ψ.comp χ).map P.res).ideal = (χ.map P.res).ideal := by
      rw [Germ.map_comp, Germ.ideal_comp, Germ.ideal_of_isUnit (ψ := ψ.map P.res) (u.map P.res.mapMatrix), ← Germ.ideal_eq]
    have q : (χ.germ.map P.res).ideal = (Germ.pow (P.p ^ (r * N))).ideal := by
      rw [← e, ← o (H.X.isUnit_mul (cp.mul_left cp)) F, ← o (Model.Lifts.isUnit a.log (by simp [u, P.v_natCast_eq.2 cp]))]
      congr 2; refine (Model.Lifts.comp a.log b.log).unique ?_
      convert (H.X.lifts_mul (c * c)).comp l using 1
      simp; intro; ring
    have := length_le α H.X (by simp [z]; rintro rfl; simp [P.prime.ne_one] at cp) (m (y ^ N)) b.log
    rw [Germ.length, q, ← Germ.length, Germ.length_pow] at this
    have w : ν ((x * y) ^ N) = (P.p ^ (r * N)) ^ Fintype.card ι := Finset.prod_eq_pow_card fun i _ => by
      have := congr(‖toC.comp (α.type i) $((h.pow pN).mul_conj)‖)
      rw [map_mul, IsCMField.complexEmbedding_complexConj, norm_mul, Complex.norm_conj, ← sq] at this
      exact this.trans (by simp)
    have g : 0 < ν x ^ N * ν y ^ N := by rw [← mul_pow, ← map_mul, ← map_pow, w]; have := P.prime.pos; positivity
    replace : ν ((x * y) ^ N) ≤ ν (c * y ^ N) := w.trans_le (by exact_mod_cast this)
    exact le_of_mul_le_mul_right (by simpa [mul_pow] using this) (pos_of_mul_pos_right g (pow_nonneg (nn _) _))
  have one : ν x ≤ 1 := not_lt.1 fun g =>
    let ⟨N, p, l⟩ := ((Filter.eventually_gt_atTop 0).and ((tendsto_pow_atTop_atTop_of_one_lt g).eventually_gt_atTop (ν c))).exists; (b p).not_gt l
  have := α.nonempty.map α.col
  rw [show ν x = _ from α.prod_norm x, pow_le_one_iff_of_nonneg (abs_nonneg _) Fintype.card_ne_zero, ← Int.cast_abs, ← Nat.cast_natAbs,
    ← Ideal.absNorm_span_singleton, ← e, map_pow, Nat.cast_le_one] at one
  exact one.not_gt (Nat.one_lt_pow pk.ne' (HeightOneSpectrum.one_lt_absNorm _))

theorem Host.le_of_good (h : α.IsFrobenius H.X π r) (t : α.Top φ P (α.type i) β) {l n} (v : P.v (α.type i π) ≤ P.v P.p ^ α.steps φ (α.type i) l)
    (g : (fun j => β (j + l)) ∈ α.good φ P (turn φ l (α.type i)) n) : P.p ^ l * n ≤ P.p ^ r := by
  refine not_lt.1 fun k => (H.top_iff s f t.mem).1 t (H.good_two h t.mem (good_anti k ?_))
  simpa [← mul_assoc, P.prime.ne_zero] using good_act f ((good_shift_iff t.mem l).2 g) (x := π / P.p ^ α.steps φ (α.type i) l)
    (by simpa using div_le_one_of_le₀ v zero_le)

variable (α) in
theorem shimura_taniyama [Λ.IsLattice ℚ] {b} (fr : α.Frame Λ P.p b) (h : α.IsFrobenius X π r) (t : ∀ σ : M →+* Qbar, turn φ r σ = σ) (σ : M →+* Qbar) :
    P.v (σ π) = P.v P.p ^ α.steps φ σ r := by
  let H := Host.mk Λ b fr X
  have a (σ : M →+* Qbar) : P.v P.p ^ α.steps φ σ r ≤ P.v (σ π) := by
    by_cases! n : ∀ j, turn φ j σ ∉ Set.range α.type
    · exact (pow_le_one₀ zero_le P.v_lt.le).trans (H.etale s f h n)
    obtain ⟨j, i, e⟩ := n
    rw [← α.steps_turn (t σ) j, ← f.v_turn j σ, ← e]
    by_contra! l
    have p := pow_pos P.v_p_pos (α.steps φ (α.type i) r)
    obtain ⟨k, pk, l⟩ := ((Filter.eventually_gt_atTop 0).and
      ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ((div_lt_one p).2 l)).eventually_le_const p)).exists
    obtain ⟨β, -, o⟩ := H.exists_top s f i
    obtain ⟨x, -, e⟩ := (H.mem_good (α.col i)).1 (good_shift o.mem (r * (k + 1)))
    have := H.le_of_good s f (h.pow pk) o (l := r * (k + 1)) (by
      rwa [map_pow, map_pow, α.steps_mul (t _), pow_mul, pow_succ', ← div_le_iff₀ (pow_pos p k), ← div_pow])
      ((H.mem_good (α.col i)).2 (e ▸ H.X.coeffs_mem x))
    simp [Nat.pow_le_pow_iff_right P.prime.one_lt, h.pos] at this
  refine (a σ).antisymm' (le_of_mul_le_mul_right ((mul_le_mul' le_rfl (a (σ.comp (IsCMField.complexConj M : M →+* M)))).trans ?_) (pow_pos P.v_p_pos _))
  rw [← pow_add, steps_conj]; simpa using congr(P.v (σ $h.mul_conj)).le

include H

theorem Host.top_shift (t : α.Top φ P (α.type i) β) {l k} (e : turn φ l (α.type i) = α.type k) : α.Top φ P (α.type k) fun j => β (j + l) := by
  obtain ⟨π, r, h, o, g⟩ : ∃ π r, α.IsFrobenius H.X π r ∧ (∀ σ : M →+* Qbar, turn φ r σ = σ) ∧ l < r := by
    obtain ⟨π, r, h⟩ := exists_isFrobenius α H.X H.frame
    obtain ⟨q, p, o⟩ := exists_turn M φ
    exact ⟨_, _, (h.pow l.succ_pos).pow p, fun σ => mul_comm q _ ▸ turn_mul (o σ) _, (Nat.le_mul_of_pos_left _ h.pos).trans (Nat.le_mul_of_pos_right _ p)⟩
  have u : α.Top φ P (α.type i) fun j => β (j + r) := (H.top_iff s f (by simpa only [o] using good_shift t.mem r)).2 fun m => by
    simpa [P.prime.pos] using H.le_of_good s f h t (α.shimura_taniyama s f H.frame h o _).le (n := 2) (by rwa [o])
  obtain ⟨d, pd, rfl⟩ : ∃ d > 0, r = d + l := ⟨r - l, by omega⟩
  have back : turn φ d (α.type k) = α.type i := by rw [← e, ← turn_add, o]
  have m : _ ∈ α.good φ P (α.type k) 0 := e ▸ good_shift t.mem l
  obtain ⟨γ, -, w⟩ := H.exists_top s f k
  obtain ⟨c, q, -⟩ := H.exists_ratio s f w m
  refine w.of_le m (q ▸ (le_mul_of_one_le_left' (not_lt.1 fun n => ?_)).trans (map_mul ..).ge)
  have p := P.v.pos_iff.2 (H.top_ne_zero s f u)
  have a := u.le _ (back ▸ good_div (sub_mem m (good_scale w.mem c)) (by simpa [sub_eq_zero] using q) pd)
  have b := u.le _ (back ▸ good_shift w.mem d)
  simp only [zero_add, Pi.sub_apply, map_div₀, div_le_iff₀ P.v_p_pos] at a b p
  simpa using P.v.map_add_lt (a.trans_lt (mul_lt_of_lt_one_right p P.v_lt)) (y := c.1 ^ P.p ^ d * γ d) <| by
    rw [map_mul, map_pow]; exact (mul_le_mul' le_rfl b).trans_lt (mul_lt_of_lt_one_left p (pow_lt_one₀ zero_le n (NeZero.ne _)))

theorem Host.curves {c : (M →+* Qbar) → ℕ → Qbar} (t : ∀ i, α.Top φ P (α.type i) (c (α.type i))) (n : ∀ i, c (α.type i) ∈ numbers ℕ) :
    α.Curves φ P fun σ j => c σ j / P.p ^ α.steps φ σ j := by
  refine ⟨fun i => by simpa using H.top_ne_zero s f (t i), fun i j ⟨k, e⟩ => ?_, fun fr ⟨X⟩ => (Host.mk _ _ fr X).exists_normal s f t n⟩
  have u := H.top_shift s f (t i) e.symm
  obtain ⟨a, q, h⟩ := H.exists_ratio s f (t k) u.mem
  obtain ⟨a, rfl⟩ := not_not.1 (mt (h.2 ∘ P.not_isUnit_iff.1) ((H.top_iff s f u.mem).1 u))
  exact ⟨a, by simpa [← e, P.prime.ne_zero] using q⟩

end SteinbergForms.Abelian.Torus.Power
