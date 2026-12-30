import Gln.GaussianModel.SteinbergForms.Deformation.Shells.MixedCoordinates
import Gln.GaussianModel.SteinbergForms.Deformation.Shells.FormalMapMatrices
import Gln.GaussianModel.SteinbergForms.Deformation.Shells.FormalGroupTubes

noncomputable section

namespace SteinbergForms.Deform

open Abelian SteinbergRankThree.Half Filter MvPowerSeries NumberField
open scoped NNReal Classical

variable [Datum] {c : Col} (S : Setup c)

namespace Shell

variable {S} in
theorem exists_isInt {δ ψ} (a : S.Acts δ ψ) : ∃ χ : Abelian.Germ Ix Ix S.P.ring, χ.map S.P.res = ψ ∧ (χ.map S.toCl).IsInt := by
  obtain ⟨f, h⟩ := (IsLocalRing.residue_surjective (R := S.P.ring)).hasRightInverse
  obtain ⟨𝕜, k⟩ := Coef.exists_subset ((Polynomial.finite_setOfPred_isRoot (FiniteField.X_pow_card_sub_X_ne_zero S.P.Res (q_eq S ▸ (frobenius S).one_lt_q))).image
    fun x => S.toCl (f x - f 0))
  exact ⟨⟨fun i d => f (coeff d (ψ i)) - f 0, fun i => sub_eq_zero.2 (congrArg f (ψ.const i))⟩,
    Germ.ext fun i => ext fun d => (map_sub S.P.res ..).trans (by rw [h, h, sub_zero]), 𝕜, fun i d => ⟨k ⟨coeff d (ψ i), by simp [a.coeff_pow], rfl⟩, S.P.v_le _⟩⟩

theorem toCl_le (χ : Abelian.Germ Ix Ix S.P.ring) (b) : GaussLe 1 1 (χ.map S.toCl b) := gaussLe_one.2 fun _ => S.P.v_le _

theorem map_bounded {σ : Type} {f : MvPowerSeries σ Qbar} (h : S.P.Bounded f) : f.map S.e ∈ bounded σ := h.imp fun _ => gaussLe_one.2

theorem map_quasi {σ : Type} (χ : Abelian.Germ σ Ix S.P.ring) (τ l) :
    ((χ.map S.P.ring.subtype).pull ((power {c}).quasi S.fr ℓ S.θ τ l)).map S.e = (χ.map S.toCl).pull (quasi S τ l) := Germ.map_pull ..

theorem basis_eq (t) : (formal S).basis t = quasi S (nonEtalePrimeEmbedding c t.1.1 (t.1.2 + t.2)) t.2 := (quasi_nonEtalePrimeEmbedding ..).symm

def monomial (a : Fin n) (w : Fin n → M) : Matrix (formal S).Index (formal S).Index Cl :=
  .of fun s t => if s = ((t.1.1, t.1.2 + a), t.2 - a) then chr (base S t.1.1) (t.1.2 + t.2) (w (t.2 - a)) else 0

theorem has_monomial (u : (point {c}).Hom (point {c})) {a w χ} (m : ∀ x d, u.map (d * ofM x) = u.map d * ofM x)
    (e : ∀ l : Fin n, u.map (Cyclic.gen ^ l.1) = Cyclic.gen ^ (l + a).1 * ofM (w l)) (l : S.X.Lifts S.X u.mat χ) :
    (formal S).Has (χ.map S.toCl) (monomial S a w) := fun t => by
  have := map_bounded S ((S.quasi .basic).act u (.of fun k l => if k = l + a then w l else 0) χ (fun x => LinearMap.ext fun d => (m x d).symm)
    (fun l => by simp [e, apply_ite (ofM (B := D))]) l (nonEtalePrimeEmbedding c t.1.1 (t.1.2 + t.2)) t.2)
  simp only [Matrix.of_apply, ← sub_eq_iff_eq_add, apply_ite (nonEtalePrimeEmbedding c _ _), map_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
  rw [map_sub, map_quasi, smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul, e_nonEtalePrimeEmbedding, ← quasi] at this
  simpa only [monomial, Matrix.of_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, basis_eq, add_add_sub_cancel] using this

def Rel (δ : D') (A : Matrix (formal S).Index (formal S).Index Cl) : Prop := ∃ χ : Abelian.Germ Ix Ix S.P.ring, S.Acts δ (χ.map S.P.res) ∧ (formal S).Has (χ.map S.toCl) A

theorem rel_ofM {x} (h : IsIntegral ℤ x) : Rel S (ofM x) (.diagonal fun t => chr (base S t.1.1) (t.1.2 + t.2) x) := by
  obtain ⟨f, a⟩ := S.X.exists_extends S.X (rightHom _ x) (Lat.mul_mem_order h)
  refine ⟨_, S.acts_ofM h a.log, ?_⟩
  convert has_monomial S (rightHom _ x) (a := 0) (w := fun _ => x) (fun y d => by simp [mul_assoc, ← map_mul, mul_comm]) (by simp) a.log
  ext s t; by_cases e : s = t <;> simp [monomial, e]

variable {S} {δ δ' : D'} {A A' : Matrix (formal S).Index (formal S).Index Cl}

theorem has_congr {χ ψ : Abelian.Germ Ix Ix S.P.ring} (e : χ.map S.P.res = ψ.map S.P.res) (h : (formal S).Has (ψ.map S.toCl) A) : (formal S).Has (χ.map S.toCl) A :=
  fun t => by
    have := add_mem (map_bounded S ((S.quasi .basic).congr χ ψ e (nonEtalePrimeEmbedding c t.1.1 (t.1.2 + t.2)) t.2)) (h t)
    rwa [map_sub, map_quasi, map_quasi, ← basis_eq, sub_add_sub_cancel] at this

theorem Rel.unique : Rel S δ A → Rel S δ A' → A = A' := fun ⟨_, a, h⟩ ⟨_, b, k⟩ => h.unique (has_congr (a.unique b) k)

theorem Rel.mul : Rel S δ A → Rel S δ' A' → Rel S (δ * δ') (A * A') := fun ⟨ψ, a, h⟩ ⟨χ, b, k⟩ =>
  ⟨χ.comp ψ, by simpa only [Germ.map_comp] using And.intro (a.mul b) (h.comp k (toCl_le S _))⟩

theorem Rel.add : Rel S δ A → Rel S δ' A' → Rel S (δ + δ') (A + A') := fun ⟨ψ, a, h⟩ ⟨χ, b, k⟩ => by
  refine ⟨S.X.law.sum ψ χ, by simpa [Law.sum] using a.add b, fun t => ?_⟩
  have := pull_bounded (ψ := (ψ.map S.toCl).pair (χ.map S.toCl)) (Sum.rec (toCl_le S ψ) (toCl_le S χ))
    (map_bounded S ((S.quasi .basic).add (nonEtalePrimeEmbedding c t.1.1 (t.1.2 + t.2)) t.2))
  rw [map_sub (MvPowerSeries.map S.e), map_sub (MvPowerSeries.map S.e), map_quasi, Germ.map_pull, Germ.map_pull, ← quasi, ← basis_eq] at this
  convert add_mem this (add_mem (h t) (k t)) using 1
  simp only [map_sub, ← Germ.comp_pull, Germ.map_proj, Germ.inl_comp, Germ.inr_comp, Law.sum, Germ.map_comp, Germ.map_pair, Matrix.add_apply, add_smul,
    Finset.sum_add_distrib]; abel

theorem exists_rel {ψ} (h : S.Acts δ ψ) : ∃ A, Rel S δ A ∧ ∀ p k i j,
    ‖A ((p, k + 1), i) ((p, k + 1), j)‖₊ * ℓ ^ (power {c}).steps S.fr (nonEtalePrimeEmbedding c p (k + i)) 1 =
      ‖A ((p, k), i) ((p, k), j)‖₊ * ℓ ^ (power {c}).steps S.fr (nonEtalePrimeEmbedding c p (k + j)) 1 := by
  obtain ⟨χ, rfl, -⟩ := exists_isInt h
  obtain ⟨a, f, b⟩ := (S.quasi .basic).stable S.e χ (fun _ => .rfl) h.1 ⟨_, S.isFrobenius.pos, h.coeff_pow⟩
  refine ⟨.of fun s t => a (nonEtalePrimeEmbedding c t.1.1 (t.1.2 + t.2)) t.2 (nonEtalePrimeEmbedding c s.1.1 (s.1.2 + s.2)) s.2, ⟨χ, h, fun t => ?_⟩, fun p k i j => NNReal.eq ?_⟩
  · obtain ⟨C, l⟩ := b (nonEtalePrimeEmbedding c t.1.1 (t.1.2 + t.2)) t.2
    refine ⟨C.toNNReal, gaussLe_one.2 fun d => NNReal.le_toNNReal_of_coe_le (le_of_eq_of_le ?_ (l d))⟩
    rw [coe_nnnorm, map_sub, basis_eq, ← map_quasi, map_sum, ← Fintype.sum_prod_type']; congr 2
    refine Fintype.sum_of_injective (fun s => (nonEtalePrimeEmbedding c s.1.1 (s.1.2 + s.2), s.2)) (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ => by simp only [Prod.mk.injEq, nonEtalePrimeEmbedding_inj]; grind) _ _
      (fun ⟨τ, l⟩ n => mul_eq_zero_of_right _ congr(coeff d $(quasi_other S (fun p j e => n ⟨((p, j - l), l), by simpa⟩) l))) fun s => ?_
    rw [basis_eq]; rfl
  have e (i) : nonEtalePrimeEmbedding c p (k + 1 + i) = S.fr.comp (nonEtalePrimeEmbedding c p (k + i)) := by
    rw [← idx_coe (k + i), ← turn_one, turn_nonEtalePrimeEmbedding, idx_add, idx_coe, Nat.cast_one, idx_one, add_right_comm]
  simpa [e] using f (nonEtalePrimeEmbedding c p (k + j)) j (nonEtalePrimeEmbedding c p (k + i)) i

theorem Rel.left (h : Rel S δ A) (d : D) (a) {w : Fin n → M} (i : ∀ l, IsIntegral ℤ (w l)) (e : ∀ l : Fin n, d * Cyclic.gen ^ l.1 = Cyclic.gen ^ (l + a).1 * ofM (w l))
    (s t : (formal S).Index) : A ((s.1.1, s.1.2 + a), s.2 - a) ((t.1.1, t.1.2 + a), t.2 - a) * chr (base S t.1.1) (t.1.2 + t.2) (w (t.2 - a)) =
      chr (base S s.1.1) (s.1.2 + s.2) (w (s.2 - a)) * A s t := by
  have o : ∀ x ∈ Abelian.order, d * x ∈ Abelian.order := Submodule.span_le (p := Abelian.order.comap (.mulLeft ℤ d)) |>.2 <| by
    rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨(k.1 + a, ⟨_, i k.1⟩ * k.2), by rw [LinearMap.mulLeft_apply, ← mul_assoc, e, mul_assoc, ← map_mul]; rfl⟩
  obtain ⟨f, l⟩ := S.X.exists_extends S.X (mulHom {c} d 1 (.inr ⟨1, map_one _⟩)) (by simpa)
  have k := has_monomial S _ (a := a) (w := w) (by simp [mul_assoc]) (by simpa) l.log
  obtain ⟨χ, b, h⟩ := h
  have := (h.comp k (toCl_le S _)).unique (Germ.map_comp S.toCl f.germ χ ▸
    has_congr (ψ := χ.comp f.germ) (by simpa using (b.comm o l.log).symm) (Germ.map_comp S.toCl χ f.germ ▸ k.comp h (toCl_le S _)))
  have x (u : (formal S).Index) : ((s.1.1, s.1.2 + a), s.2 - a) = ((u.1.1, u.1.2 + a), u.2 - a) ↔ s = u := by simp [Prod.ext_iff]
  simpa only [Matrix.mul_apply, monomial, Matrix.of_apply, x, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    using congr($this ((s.1.1, s.1.2 + a), s.2 - a) t)

theorem Rel.eq_zero (h : Rel S δ A) {s t} (n : s.1 ≠ t.1) : A s t = 0 := by
  contrapose! n
  refine Prod.ext_iff.2 ((nonEtalePrimeEmbedding_inj (c := c)).1 (separates S fun x i => ?_))
  have := h.left (ofM x) 0 (fun l => i.map (frob ^ l.1).symm) (fun l => by simp [Cyclic.gen_pow_mul]) s t
  simp only [add_zero, sub_zero, ← chr_chr, chr_apply (chr _ _), AlgEquiv.apply_symm_apply] at this
  rw [e_nonEtalePrimeEmbedding, e_nonEtalePrimeEmbedding, mul_left_cancel₀ n (this.trans (mul_comm ..))]; simp

theorem Rel.balance (h : Rel S δ A) (p) (k : ℤ) : ∃ t, ∀ j : Fin n,
    ‖A ((p, idx k), j) ((p, idx k), j + 1)‖₊ * lev (stair ((formal S).kind p) (k + j + 1) - stair ((formal S).kind p) (k + j)) = t * ‖base S p (wrap D j)‖₊ := by
  obtain ⟨B, b, f⟩ := exists_rel h.choose_spec.1
  obtain rfl := h.unique b
  obtain ⟨N, z, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ M).2 (Algebra.IsAlgebraic.isAlgebraic (algebraMap F M (Cyclic.param D)))).exists_integral_multiple
  have w (k j) : chr (base S p) k (wrap D j) = base S p (wrap D j) := by unfold wrap; split_ifs <;> simp
  have o (j) : ‖base S p (wrap D j)‖₊ ≠ 0 := by unfold wrap; split_ifs <;> simp [Cyclic.param_ne_zero]
  have g (j : Fin n) := h.left (N • Cyclic.gen) 1 (w := (N • wrap D ·)) (fun l => by unfold wrap; split_ifs; exacts [i, isIntegral_one.smul _]) (fun l => by
    rw [smul_mul_assoc, ← pow_succ', map_zsmul, mul_smul_comm, wrap, Fin.val_add_one]; split_ifs with e <;> simp [e, Cyclic.gen_pow])
    ((p, idx k), j + 1) ((p, idx k), j + 1 + 1)
  simp only [add_sub_cancel_right, map_zsmul, w, mul_smul_comm, smul_mul_assoc, zsmul_right_inj z] at g
  let T (j : Fin n) := ‖A ((p, idx k), j) ((p, idx k), j + 1)‖₊ / ℓ ^ (power {c}).steps S.fr (nonEtalePrimeEmbedding c p (idx k + j)) 1 / ‖base S p (wrap D j)‖₊
  have s (j) : T (j + 1) = T j := by
    have x := congr(‖$(g j)‖₊)
    simp only [nnnorm_mul] at x
    simp only [T, div_div]; rw [div_eq_div_iff (by simp [o, NeZero.ne ℓ]) (by simp [o, NeZero.ne ℓ]), ← mul_assoc, ← mul_assoc, ← f p _ j, mul_right_comm _ _ ‖_‖₊,
      mul_right_comm _ (_ ^ _), x, mul_comm ‖A _ _‖₊]
  refine ⟨T 0, fun j => ?_⟩
  have : T j = T 0 := by induction j using Fin.induction with | zero => rfl | succ j e => rw [← Fin.coeSucc_eq_succ, s, e]
  have e := steps_nonEtalePrimeEmbedding S p (k + j) 1
  rw [idx_add, idx_coe, Nat.cast_one] at e
  rw [← this, div_mul_cancel₀ _ (o j), ← Int.cast_sub, ← e, ← nnnorm_ell_zpow]; simp [div_eq_mul_inv]

variable (S)

theorem exists_multiple (δ : D') : ∃ N : ℕ, N ≠ 0 ∧ ∃ (j : ℕ) (ψ : _), S.Acts (S.π ^ j • N • δ) ψ := by
  obtain ⟨N, z, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (Algebra.IsAlgebraic.isAlgebraic (baseReducedNorm δ))).exists_integral_multiple
  refine ⟨N.natAbs, by simpa, (S.exists_acts ⟨1, by simp, ?_⟩).exists⟩
  rw [nsmul_eq_mul, map_mul, ← map_natCast (algebraMap F D'), baseReducedNorm_algebraMap, Nat.cast_one, one_mul, pow_succ, mul_assoc]
  refine ((isIntegral_natCast _).pow _).mul ?_
  rw [← nsmul_eq_mul, ← natCast_zsmul, ← Int.sign_mul_self_eq_natAbs, mul_smul]; exact i.smul _

theorem exists_action : ∃ ρ : D' →+* Matrix (formal S).Index (formal S).Index Cl,
    (∀ {δ A}, Rel S δ A → ρ δ = A) ∧ ∀ δ, ∃ N : ℕ, N ≠ 0 ∧ Rel S (N • δ) (N • ρ δ) := by
  have e (δ : D') : ∃ N : ℕ, N ≠ 0 ∧ ∃ A, Rel S (N • δ) A := by
    obtain ⟨N, z, j, ψ, a⟩ := exists_multiple S δ
    obtain ⟨A, r, -⟩ := exists_rel a
    have := (rel_ofM S ((S.isFrobenius.integral.map (IsCMField.complexConj M)).pow j)).mul r
    rw [Algebra.smul_def (S.π ^ j), ← (ofM (B := D')).commutes, ← mul_assoc, ← map_mul, map_pow (algebraMap F M), ← mul_pow, mul_comm _ (algebraMap F M _),
      S.isFrobenius.mul_conj] at this
    exact ⟨(ℓ ^ S.exp) ^ j * N, by simp [z, NeZero.ne ℓ], _, by simpa [mul_assoc] using this⟩
  obtain ⟨ρ, h⟩ := exists_ringHom (A := D') ⟨⟨⟨{a | Rel S a.1 a.2}, Rel.mul⟩, by simpa using rel_ofM S isIntegral_one⟩, Rel.add, by simpa using rel_ofM S isIntegral_zero⟩
    Rel.unique e
  exact ⟨ρ, h, fun δ => (e δ).imp fun N ⟨z, A, r⟩ => ⟨z, by rwa [← map_nsmul, h r]⟩⟩

theorem exists_radius : ∃ r < 1, ∀ x, S.P.res x = 0 → ‖S.toCl x‖₊ ≤ r := by
  obtain ⟨ϖ, i⟩ := IsDiscreteValuationRing.exists_irreducible S.P.ring
  refine ⟨‖S.toCl ϖ‖₊, S.P.not_isUnit_iff.1 i.not_isUnit, fun x e => ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 (i.maximalIdeal_eq ▸ (IsLocalRing.residue_eq_zero_iff x).1 e)
  rw [map_mul, nnnorm_mul]; exact mul_le_of_le_one_right' (S.P.v_le y)

@[irreducible] def radius : ℝ≥0 := (exists_radius S).choose

theorem radius_spec : radius S < 1 ∧ ∀ x, S.P.res x = 0 → ‖S.toCl x‖₊ ≤ radius S := by rw [radius]; exact (exists_radius S).choose_spec

theorem near_of_res {f g : MvPowerSeries Ix S.P.ring} (e : f.map S.P.res = g.map S.P.res) : GaussLe 1 (radius S) (f.map S.toCl - g.map S.toCl) :=
  gaussLe_one.2 fun d => by rw [← map_sub, coeff_map]; exact (radius_spec S).2 _ (by rw [← coeff_map, map_sub, e, sub_self, map_zero])

def Acts (δ : D') (ψ : Abelian.Germ Ix Ix Cl) : Prop :=
  ψ.IsInt ∧ ∃ χ : Abelian.Germ Ix Ix S.P.ring, S.Acts δ (χ.map S.P.res) ∧ ∀ b, Close (radius S) (ψ b) (χ.map S.toCl b)

theorem exists_acts {ψ} (a : S.Acts δ ψ) : ∃ ψ, Acts S δ ψ := by
  obtain ⟨χ, rfl, i⟩ := exists_isInt a; exact ⟨_, i, χ, a, fun b => .refl (toCl_le S χ b)⟩

theorem iterate_spec (j : ℕ) : (S.φ.map S.toCl).iterate j = (S.φ.iterate j).map S.toCl ∧ (S.φ.iterate j).map S.P.res = .pow (S.q ^ j) ∧
    S.Acts (S.π ^ j • 1) ((S.φ.iterate j).map S.P.res) := by
  induction j with
  | zero => exact ⟨by simp [Germ.iterate], by ext1; simp [Germ.iterate], by simpa [Germ.iterate] using S.acts_one⟩
  | succ j h =>
    simp only [Germ.iterate, Function.iterate_succ_apply', Germ.map_comp, S.φ_res] at h ⊢
    exact ⟨by rw [h.1], by rw [h.2.1]; ext1; simp [pow_succ, pow_mul], by simpa [Algebra.smul_def, pow_succ] using h.2.2.mul S.acts_π⟩

@[irreducible] def action : D' →+* Matrix (formal S).Index (formal S).Index Cl := (exists_action S).choose

theorem action_spec : (∀ {δ A}, Rel S δ A → action S δ = A) ∧ ∀ δ, ∃ N : ℕ, N ≠ 0 ∧ Rel S (N • δ) (N • action S δ) := by
  rw [action]; exact (exists_action S).choose_spec

theorem action_eq_zero (δ) {s t : (formal S).Index} (n : s.1 ≠ t.1) : action S δ s t = 0 := by
  obtain ⟨N, z, r⟩ := (action_spec S).2 δ; simpa only [Matrix.smul_apply, smul_eq_zero_iff_right z] using r.eq_zero n

@[simps] def onRow (s : (formal S).Pr × Fin n) : D' →+* Mat Cl where
  toFun δ := .of fun i j => action S δ (s, i) (s, j)
  map_one' := by ext; simp [Matrix.one_apply]
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  map_mul' δ ε := by
    ext; simp only [map_mul, Matrix.of_apply, Matrix.mul_apply]; rw [Fintype.sum_prod_type]
    exact Fintype.sum_eq_single s fun t n => Finset.sum_eq_zero fun _ _ => by rw [action_eq_zero S ε n, mul_zero]

theorem onRow_ofM (p k x) : onRow S (p, k) (ofM x) = .diagonal (chr (chr (base S p) k) · x) := by
  obtain ⟨N, z, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ M).2 (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  ext a b; have := congr($((action_spec S).1 (rel_ofM S i)) ((p, k), a) ((p, k), b))
  simp only [map_zsmul, Matrix.smul_apply] at this
  rw [onRow_apply, Matrix.of_apply, ← zsmul_right_inj z, this]; simp [Matrix.diagonal_apply, chr_chr]

theorem onRow_pull (δ) : ∃ C, ∀ ψ, Acts S δ ψ → ∀ p k i,
    GaussLe 1 C (ψ.pull ((formal S).L p (k + i) i) - comb (onRow S (p, k) δ) (fun i => (formal S).L p (k + i) i) i) := by
  by_cases! e : ∃ ψ, S.Acts δ ψ
  swap; · exact ⟨0, fun _ ⟨_, _, a, _⟩ => (e _ a).elim⟩
  obtain ⟨A, h, -⟩ := exists_rel e.choose_spec
  obtain rfl := (action_spec S).1 h
  obtain ⟨χ, a, h⟩ := h
  choose B h using h
  obtain ⟨C, b⟩ := Finite.exists_le B
  obtain ⟨K, k⟩ := (formal S).katz (radius_spec S).1
  refine ⟨K ⊔ C, fun ψ ⟨_, χ', a', v⟩ p j i => ?_⟩
  specialize k ψ (χ.map S.toCl) fun b => ⟨(v b).1, toCl_le S χ b, by simpa using (v b).3.add (near_of_res S (f := χ' b) (g := χ b) congr($(a'.unique a) b))⟩
  have := ((k ((p, j), i)).mono le_rfl le_sup_left).add ((h ((p, j), i)).mono le_rfl (le_sup_of_le_right (b _)))
  rw [sub_add_sub_cancel, Fintype.sum_prod_type,
    Fintype.sum_eq_single (p, j) fun s n => Finset.sum_eq_zero fun _ _ => by rw [action_eq_zero S δ n, zero_smul]] at this
  simpa only [comb, onRow_apply, Matrix.of_apply, Formal.basis] using this

@[reducible] def dieudonne : Dieudonne Ix where
  toFrobenius := frobenius S
  base := base S
  base_eq := base_eq S
  separated p j k h := (nonEtalePrimeEmbedding_inj.1 (separates S (σ := nonEtalePrimeEmbedding c p j) (τ := nonEtalePrimeEmbedding c p k) (by simpa only [e_nonEtalePrimeEmbedding]))).2
  elt := S.π
  π_eq _ := rfl
  Acts := Acts S
  acts_int := And.left
  acts_mul := fun ⟨i, ψ, a, h⟩ ⟨j, χ, b, k⟩ => ⟨i.comp j, χ.comp ψ, by simpa using a.mul b, fun d => by
    simpa only [Germ.map_comp, Germ.comp_apply] using Close.comp h (k d)⟩
  acts_iterate j := ⟨(frobenius S).isInt.iterate j, _, (iterate_spec S j).2.2, fun b => by rw [← (iterate_spec S j).1]; exact .refl (((frobenius S).isInt.iterate j).gaussLe le_rfl b)⟩
  acts_near := ⟨_, (radius_spec S).1, fun j ψ ⟨_, χ, a, h⟩ b => by
    simpa [q_eq] using (h b).3.add (near_of_res S (f := χ b) (g := .X b ^ S.q ^ j) (by simpa using congr($((a.unique (iterate_spec S j).2.2).trans (iterate_spec S j).2.1) b)))⟩
  exists_acts δ := by
    obtain ⟨N, z, j, ψ, a⟩ := exists_multiple S δ
    refine ⟨S.π ^ j * N, mul_ne_zero (pow_ne_zero _ fun e => ?_) (mod_cast z), exists_acts S (ψ := ψ) (by rwa [mul_smul, Nat.cast_smul_eq_nsmul])⟩
    simpa [e, NeZero.ne ℓ] using S.isFrobenius.mul_conj.symm
  exists_lift γ := (S.exists_acts (δ := γ.1.1) ⟨1, by simp, by simpa [Γ.baseReducedNorm_eq_one] using isIntegral_one⟩).exists.imp fun _ ⟨_, a⟩ => exists_acts S a
  ρ p k := onRow S (p, k)
  ρ_ofM := onRow_ofM S
  pull := onRow_pull S
  balance p k δ := by
    obtain ⟨N, z, r⟩ := (action_spec S).2 δ
    obtain ⟨t, h⟩ := r.balance p k
    refine ⟨t / ‖(N : Cl)‖₊, fun j => ?_⟩
    rw [div_mul_eq_mul_div, ← h, Matrix.smul_apply, nsmul_eq_mul, nnnorm_mul, mul_assoc, mul_div_cancel_left₀ _ (by simp [z]), onRow_apply, Matrix.of_apply]

end Shell

open Shell in
theorem Setup.nonempty_tubes : Nonempty (Tubes (blockOf c) S.q (S.φ.map S.toCl) (S.X.log.map S.e) S.Lifts) := by
  rw [← block_eq S, ← q_eq]
  refine (dieudonne S).nonempty_tubes (log_independent S) (fun b => ?_) fun γ j ψ ⟨i, χ, a, ϖ, e, h⟩ =>
    ⟨i, χ, a, fun b => ⟨Germ.IsInt.gaussLe i le_rfl b, toCl_le S χ b, gaussLe_one.2 fun d => by simpa using (h b d).trans ((radius_spec S).2 _ e)⟩⟩
  obtain ⟨t, -, e⟩ := Shell.log_eq S b.1 b.2
  rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(b.1, b.1.2 - b.2), rfl, rfl⟩)

end SteinbergForms.Deform
