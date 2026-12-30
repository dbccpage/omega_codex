import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.QuasiLogarithmExpansion

noncomputable section
namespace SteinbergForms.Abelian.Torus.Power
open NumberField MvPowerSeries Formal QPlace Filter Topology
open scoped NNReal Classical
set_option linter.unusedSectionVars false

variable {V ι κ M : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ] [Field M] [NumberField M] [IsCMField M]
  {A : Torus V ι} [A.Algebraic] {α : A.Power κ M} {φ : Qbar →+* Qbar} {P : QPlace} {θ : (M →+* Qbar) → ℕ → Qbar} {Ω : (M →+* Qbar) → Qbar}
  {e : Qbar →+* PadicAlgCl P.p} {Q : MvPowerSeries ι Qbar} {a a' : (M →+* Qbar) → κ → PadicAlgCl P.p} {σ : M →+* Qbar}

variable (α φ σ) in
def Reached : Prop := ∃ i j, turn φ j (α.type i) = σ

theorem reached_comp : α.Reached φ (φ.comp σ) ↔ α.Reached φ σ := by
  obtain ⟨_ | r, p, t⟩ := exists_turn M φ; · omega
  exact exists_congr fun i => ⟨fun ⟨j, h⟩ => ⟨r + j, by rw [turn_add, h, ← turn_succ, t]⟩, fun ⟨j, h⟩ => ⟨j + 1, by rw [turn_succ', h]⟩⟩

variable (α φ θ e Q a) in
def Expands : Prop := ∃ K : ℝ, ∀ d, ‖e (coeff d Q) - ∑ σ, ∑ l, a σ l * e (coeff d (α.quasi φ P.p θ σ l))‖ ≤ K

theorem Expands.of_near (h : α.Expands φ θ e Q a) {Q' c K} (l : ∀ d, ‖e (coeff d Q') - c * e (coeff d Q)‖ ≤ K) : α.Expands φ θ e Q' fun σ l => c * a σ l :=
  let ⟨_, h⟩ := h
  ⟨_, fun d => le_of_eq_of_le (by simp [mul_sub, Finset.mul_sum, mul_assoc]) (norm_add_le_of_le (l d) (norm_mul_le_of_le (le_refl ‖c‖) (h d)))⟩

variable (he : ∀ x, ‖e x‖ ≤ 1 ↔ P.v x ≤ 1)
include he

theorem norm_emb_le {x y} (h : P.v x ≤ P.v y) : ‖e x‖ ≤ ‖e y‖ := by
  obtain rfl | z := eq_or_ne y 0
  · simpa using h
  · simpa [div_le_one (norm_pos_iff.2 ((map_ne_zero e).2 z))] using (he (x / y)).2 (by simpa using div_le_one_of_le₀ h zero_le)

theorem norm_emb_eq {x y} (h : P.v x = P.v y) : ‖e x‖ = ‖e y‖ := (norm_emb_le he h.le).antisymm (norm_emb_le he h.ge)

theorem exists_norm_emb_le (C) : ∃ K : ℝ, ∀ x, P.v x ≤ C → ‖e x‖ ≤ K :=
  let ⟨k, l⟩ := pow_unbounded_of_one_lt C ((one_lt_inv₀ P.v_p_pos).2 P.v_lt)
  ⟨_, fun _ h => norm_emb_le he (y := (P.p : Qbar)⁻¹ ^ k) (by simpa using h.trans l.le)⟩

variable (t : α.Twisted φ P θ Ω) (f : P.Frobenius 1 φ)
include t

theorem Expands.tendsto (h : α.Expands φ θ e Q a) {r} (p : 0 < r) {i} (o : turn φ r (α.type i) = α.type i) (j) :
    Tendsto (fun m => ‖e (coeff (.single i (P.p ^ (j + r * m))) Q)‖ * ‖e P.p‖ ^ α.steps φ (α.type i) (j + r * m)) atTop (𝓝 ‖a (turn φ j (α.type i)) (α.col i)‖) := by
  obtain ⟨K, h⟩ := h
  have l : ‖e P.p‖ < 1 := by rw [map_natCast, ← map_natCast (algebraMap ℚ_[P.p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
  have g : Tendsto (fun m => α.steps φ (α.type i) (j + r * m)) atTop atTop := tendsto_atTop_mono (fun m => by
    obtain _ | r := r; · omega
    rw [steps_add, α.steps_mul o, steps_add, steps_type, id]; nlinarith) tendsto_id
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun m => ?_)
    (by simpa only [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) l).comp g).const_mul K))
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right ((abs_norm_sub_norm_le ..).trans (h (.single i (P.p ^ (j + r * m))))) (pow_nonneg (norm_nonneg _) _))
  conv_rhs => rw [Function.comp, ← abs_of_nonneg (pow_nonneg (norm_nonneg (e P.p)) _), ← abs_mul]
  simp [coeff_quasi, ite_and, apply_ite e, turn_add, turn_mul o, Real.dist_eq, sub_mul, norm_emb_eq he ((t.unit ..).trans P.v.map_one.symm), P.prime.ne_zero, -abs_mul]

include f

theorem Expands.twist (h : α.Expands φ θ e Q a) (h' : α.Expands φ θ e (P.twist φ Q) a') (r : α.Reached φ σ) (l) :
    ‖a' (φ.comp σ) l‖ = ‖a σ l‖ * ‖e P.p‖ ^ α.steps φ σ 1 := by
  obtain ⟨i, j, rfl, rfl⟩ : ∃ i j, turn φ j (α.type i) = σ ∧ α.col i = l := let ⟨i, j, r⟩ := r; ⟨α.idx i l, j, by simpa⟩
  obtain ⟨r, p, o⟩ := exists_turn M φ
  rw [← turn_succ']
  refine tendsto_nhds_unique (h'.tendsto he t p (o _) _) (((h.tendsto he t p (o _) j).mul_const _).congr fun m => ?_)
  rw [add_right_comm, coeff_twist_single, norm_emb_eq he (f.v_eq _), add_comm _ 1, α.steps_add φ 1, turn_add, turn_mul (o _), mul_assoc, ← pow_add]

variable (s : P.Separates M) {H : α.Host P} (n : α.Normal φ H.X H.b (α.twisted φ P θ Ω))
include s n

theorem Twisted.exists_expands (q : Q ∈ H.X.quasiLogarithms) (o : (coeff · Q) ∈ numbers _) : ∃ a, α.Expands φ θ e Q a ∧ ∀ σ l, ¬α.Reached φ σ → a σ l = 0 := by
  obtain ⟨a, K, h⟩ := t.exists_expansion f s n q o (exists_norm_emb_le he)
  obtain ⟨C, q⟩ := q
  obtain ⟨K', l⟩ := exists_norm_emb_le he C
  refine ⟨fun σ l => if α.Reached φ σ then a σ l else 0, ⟨max K K', fun d => ?_⟩, by simp +contextual⟩
  obtain ⟨i, j, rfl⟩ | z := em (∃ i j, Finsupp.single i (P.p ^ j) = d)
  · exact le_max_of_le_left (by simpa [coeff_quasi, ite_and, apply_ite e, show α.Reached φ _ from ⟨i, j, rfl⟩] using h i j)
  · simp [coeff_quasi_eq_zero z, l _ (n.coeff_le q z)]

omit he f s n in
theorem Twisted.numbers (τ k) : (coeff · (α.quasi φ P.p θ τ k)) ∈ numbers _ := t.field.imp fun S h d => by
  obtain ⟨i, j, rfl⟩ | z := em (∃ i j, Finsupp.single i (P.p ^ j) = d)
  exacts [by simpa [coeff_quasi, ite_mem] using fun _ _ => div_mem (h _ j) (pow_mem (natCast_mem _ P.p) _), by simp [coeff_quasi_eq_zero z]]

theorem Twisted.exists_twist (τ k) : ∃ c K, ‖c‖ = ‖e P.p‖ ^ α.steps φ τ 1 ∧
    ∀ d, ‖e (coeff d (P.twist φ (α.quasi φ P.p θ τ k))) - c * e (coeff d (α.quasi φ P.p θ (φ.comp τ) k))‖ ≤ K := by
  by_cases r : α.Reached φ τ; swap
  · exact ⟨_, 0, norm_pow .., by simp [quasi_eq_zero fun i j h => r ⟨i, j, h⟩, quasi_eq_zero fun i j h => r (reached_comp.1 ⟨i, j, h⟩)]⟩
  obtain ⟨a, h, z⟩ := t.exists_expands he f s n (Model.twist_mem_quasiLogarithms (t.mem f n τ k) (t.lacunary τ k) f) <| by
    obtain ⟨S, h⟩ := t.numbers τ k
    refine ⟨S.image φ, fun d => ?_⟩
    by_cases z : coeff d (P.twist φ (α.quasi φ P.p θ τ k)) = 0; · simp [z]
    obtain ⟨d, -, rfl⟩ := exists_of_twist z
    simp only [coeff_twist, Finset.coe_image, ← RingHom.map_field_closure]; exact ⟨_, h d, rfl⟩
  have w σ l : ‖a (φ.comp σ) l‖ = if l = k ∧ σ = τ then ‖e P.p‖ ^ α.steps φ σ 1 else 0 := by
    by_cases u : α.Reached φ σ
    · simpa [apply_ite norm] using Expands.twist he t f (a := fun σ l => if l = k ∧ σ = τ then 1 else 0) ⟨0, by simp [ite_and]⟩ h u l
    · simp [z _ l (mt reached_comp.1 u), show σ ≠ τ by rintro rfl; exact u r]
  obtain ⟨K, h⟩ := h
  refine ⟨a (φ.comp τ) k, K, by simp [w], fun d => le_of_eq_of_le ?_ (h d)⟩
  rw [← (turn_injective (M := M) (φ := φ) 1).bijective_of_finite.sum_comp, ← Fintype.sum_prod_type', Fintype.sum_eq_single (τ, k), turn_one]
  exact fun x z => mul_eq_zero_of_left (norm_eq_zero.1 ((w ..).trans (ite_eq_right fun h => z (Prod.ext h.2 h.1)))) _

theorem Twisted.stable {ψ : Germ ι ι P.ring} (hom : (H.X.law.map P.res).IsHom (H.X.law.map P.res) (ψ.map P.res))
    (fin : ∃ r > 0, ∀ i d, P.res (coeff d (ψ i)) ^ P.p ^ r = P.res (coeff d (ψ i))) : ∃ a : (M →+* Qbar) → κ → (M →+* Qbar) → κ → PadicAlgCl P.p,
    (∀ τ k σ l, ‖a (φ.comp τ) k (φ.comp σ) l‖ * P.p ^ α.steps φ σ 1 = ‖a τ k σ l‖ * P.p ^ α.steps φ τ 1) ∧
      ∀ τ k, α.Expands φ θ e ((ψ.map P.ring.subtype).pull (α.quasi φ P.p θ τ k)) (a τ k) := by
  obtain ⟨χ, d, m⟩ : ∃ χ : Germ ι ι P.ring, (χ.map P.ring.subtype).Defined ∧ ψ.map P.res = χ.map P.res := by
    obtain ⟨r, p, h⟩ := fin
    have : ∀ x : P.Res, ∃ y, P.res y = x ∧ (x = 0 → y = 0) := fun x =>
      if z : x = 0 then ⟨0, by simp [z]⟩ else (IsLocalRing.residue_surjective x).imp fun _ h => ⟨h, (z · |>.elim)⟩
    choose y a b using this
    refine ⟨⟨fun i d => y (P.res (coeff d (ψ i))), fun i => b _ (by simp)⟩, fun i => ⟨(.X ^ P.p ^ r - .X : Polynomial P.Res).roots.toFinset.image (y · |>.1), fun d =>
      Subfield.subset_closure (Finset.mem_image_of_mem _ (a := P.res (coeff d (ψ i))) ?_)⟩, Germ.ext fun i => MvPowerSeries.ext fun d => (a _).symm⟩
    simp [FiniteField.X_pow_card_pow_sub_X_ne_zero P.Res p.ne' P.prime.one_lt, h]
  have near {Q Q' a} (h : α.Expands φ θ e Q a) (b : Q' - Q ∈ P.bounded ι) : α.Expands φ θ e Q' a := by
    obtain ⟨C, b⟩ := b
    obtain ⟨K, l⟩ := exists_norm_emb_le he C
    simpa using h.of_near (c := 1) (Q' := Q') (K := K) fun d => by simpa using l _ (b d)
  choose a h z using fun τ k => t.exists_expands he f s n (Model.pull_mem_quasiLogarithms (ψ := χ) (t.mem f n τ k) (by rwa [← m])) <| by
    simpa using! Germ.Defined.comp (y := .line (α.quasi φ P.p θ τ k) (coeff_quasi_eq_zero (d := 0) (by simp [P.prime.ne_zero]) τ k)) (fun _ => t.numbers τ k) d ()
  replace h τ k := near (Q' := (ψ.map P.ring.subtype).pull (α.quasi φ P.p θ τ k)) (h τ k) (Exists.imp (fun _ q => Model.IsQuasi.congr q ⟨ψ⟩ ⟨χ⟩ m) (t.mem f n τ k))
  refine ⟨a, fun τ k σ l => ?_, h⟩
  by_cases r : α.Reached φ σ; swap; · simp [z _ k _ l r, z _ k _ l (mt reached_comp.1 r)]
  obtain ⟨c, K, v, b⟩ := t.exists_twist he f s n τ k
  have := (h τ k).twist he t f (near ((h (φ.comp τ) k).of_near (c := c) (K := K) fun d => by
    simp only [Germ.coeff_pull, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, map_mul, ← mul_assoc, ← sub_mul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (b 0)) fun x _ =>
      (norm_mul_le_of_le (b x) ((he _).2 (mono_mem_ball ψ x d))).trans_eq (mul_one K)) ((t.lacunary τ k).pull_twist f ψ)) r l
  rw [norm_mul, v, map_natCast, ← map_natCast (algebraMap ℚ_[P.p] _), norm_algebraMap', Padic.norm_p, inv_pow, inv_pow] at this
  have p := NeZero.ne (P.p : ℝ)
  field_simp at this; linarith

end SteinbergForms.Abelian.Torus.Power
