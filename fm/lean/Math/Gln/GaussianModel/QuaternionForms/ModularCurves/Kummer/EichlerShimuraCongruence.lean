import Gln.GaussianModel.QuaternionForms.ModularCurves.Kummer.Rationality
import Gln.GaussianModel.QuaternionForms.ModularCurves.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Automorphisms

noncomputable section
namespace QuaternionForms.Modular
open HahnSeries CongruenceSubgroup Finset IsLocalRing
open scoped MatrixGroups NNReal

open IntermediateField in
private theorem exists_equiv {K : Type} [Field K] [Algebra K ℂ] {z w : ℂ} (t : Transcendental K z) (t' : Transcendental K w) (e : K⟮w⟯ = K⟮z⟯) :
    ∃ i : K⟮z⟯ ≃+* K⟮z⟯, i (AdjoinSimple.gen K z) = w :=
  ⟨((RatFunc.algEquivOfTranscendental z t).symm.trans ((RatFunc.algEquivOfTranscendental w t').trans (equivOfEq e))).toRingEquiv, by simp⟩

open IntermediateField in
theorem algebraic_of_finite {z : ℂ} (h : (Set.range fun σ : ℂ ≃+* ℂ => σ z).Finite) : IsAlgebraic ℚ z := by
  by_contra t
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => z + n) (fun _ _ => by simp) (fun n => ?_) h
  have t' : Transcendental ℚ (z + n) := fun a => t (by simpa using a.sub (isAlgebraic_natCast n))
  have e : ℚ⟮z + n⟯ = ℚ⟮z⟯ := le_antisymm (adjoin_simple_le_iff.2 (add_mem (mem_adjoin_simple_self _ _) (_root_.natCast_mem _ n)))
    (adjoin_simple_le_iff.2 (by simpa using sub_mem (mem_adjoin_simple_self ℚ (z + n)) (_root_.natCast_mem _ n)))
  obtain ⟨i, k⟩ := exists_equiv t t' e
  exact (GaussianFoundations.SlidingFunctions.Relations.exists_extension ℚ⟮z⟯.toSubfield i).imp fun τ h => (h (AdjoinSimple.gen ℚ z)).trans k

theorem coeff_pow_char {k : Type*} [CommRing k] (p : ℕ) [Fact p.Prime] [CharP k p] {G : HahnSeries ℚ k} {α : ℚ} {s : Set ℚ} (f : s.Finite)
    (h : ∀ β ≤ α, β ∉ s → G.coeff β = 0) : (G ^ p).coeff (p • α) = G.coeff α ^ p := by
  have : CharP (HahnSeries ℚ k) p := charP_of_injective_ringHom C_injective p
  induction s, f using Set.Finite.induction_on generalizing G with
  | empty => exact (Lead.pow ⟨fun β l => h β l.le id, rfl⟩ p).eq
  | @insert β s _ _ ih =>
    rw [← sub_add_cancel G (single β (G.coeff β)), add_pow_char, coeff_add, coeff_add, add_pow_char, single_pow,
      ih fun γ l n => by by_cases e : γ = β; exacts [by simp [e], by simp [e, h γ l (by simp [e, n])]]]
    by_cases e : α = β <;> simp [e, (Fact.out : p.Prime).ne_zero]

variable (v : Valuation ℂ ℝ≥0)

def Res (z : ℂ) (x : ResidueField v.valuationSubring) : Prop := ∃ y : v.valuationSubring, y = z ∧ residue _ y = x

def Red (F : Ser) (G : HahnSeries ℚ (ResidueField v.valuationSubring)) : Prop := ∀ α, Res v (F.coeff α) (G.coeff α)

variable {v} {z z' : ℂ} {x x' : ResidueField v.valuationSubring} {F F' : Ser} {G G' : HahnSeries ℚ (ResidueField v.valuationSubring)}

theorem Res.add (h : Res v z x) (k : Res v z' x') : Res v (z + z') (x + x') := by
  obtain ⟨a, rfl, rfl⟩ := h; obtain ⟨b, rfl, rfl⟩ := k; exact ⟨a + b, rfl, rfl⟩

theorem Res.sub (h : Res v z x) (k : Res v z' x') : Res v (z - z') (x - x') := by
  obtain ⟨a, rfl, rfl⟩ := h; obtain ⟨b, rfl, rfl⟩ := k; exact ⟨a - b, rfl, rfl⟩

theorem Res.mul (h : Res v z x) (k : Res v z' x') : Res v (z * z') (x * x') := by
  obtain ⟨a, rfl, rfl⟩ := h; obtain ⟨b, rfl, rfl⟩ := k; exact ⟨a * b, rfl, rfl⟩

theorem Res.pow (h : Res v z x) (n : ℕ) : Res v (z ^ n) (x ^ n) := by obtain ⟨a, rfl, rfl⟩ := h; exact ⟨a ^ n, rfl, rfl⟩

theorem Res.le (h : Res v z x) : v z ≤ 1 := by obtain ⟨a, rfl, rfl⟩ := h; exact a.2

theorem Res.eq_zero (h : Res v z x) : x = 0 ↔ v z < 1 := by
  obtain ⟨a, rfl, rfl⟩ := h; exact (residue_eq_zero_iff _).trans (Valuation.mem_maximalIdeal_iff _ _)

theorem Res.near (h : Res v z x) (l : v (z' - z) < 1) : Res v z' x := by
  have k : Res v (z' - z) _ := ⟨⟨_, l.le⟩, rfl, rfl⟩
  simpa [k.eq_zero.2 l] using k.add h

theorem Red.mul (h : Red v F G) (k : Red v F' G') : Red v (F * F') (G * G') := by
  have lift {F G} (h : Red v F G) : ∃ H, mapCoeff v.valuationSubring.subtype H = F ∧ mapCoeff (residue _) H = G := by
    choose y a b using h
    exact ⟨⟨y, F.isPWO_support.mono fun α n e => n (Subtype.ext ((a α).trans e))⟩, HahnSeries.ext (funext a), HahnSeries.ext (funext b)⟩
  obtain ⟨a, rfl, rfl⟩ := lift h; obtain ⟨b, rfl, rfl⟩ := lift k
  rw [← map_mul, ← map_mul]; exact fun α => ⟨_, rfl, rfl⟩

theorem Red.prod {n : ℕ} {F : Fin n → Ser} (h : ∀ i, Red v (F i) G) (k : Red v F' G') : Red v (F' * ∏ i, F i) (G' * G ^ n) := by
  induction n with
  | zero => simpa
  | succ n ih => rw [Fin.prod_univ_castSucc, pow_succ, ← mul_assoc, ← mul_assoc]; exact (ih fun _ => h _).mul (h _)

variable {N m p : ℕ} [NeZero N] {χ χ₁ χ₂ : Gamma0 N → ℂ} {w w₁ : Fn} {σ : ℂ →+* ℂ} (u : v (6 * (m * N) : ℕ) = 1) (e : χ ^ m = 1)
include u e

theorem Has.eq_of_red (h : Has χ w) (k : Has χ₁ w₁) (e₁ : χ₁ ^ m = 1) (r : Red v (ex w) G) (r₁ : Red v (ex w₁) G) (n : G ≠ 0) : χ = χ₁ := by
  let P : Place := ⟨v, _, u⟩
  have t := sub_mem (h.tame (P := P) e dvd_rfl) (k.tame (P := P) e₁ dvd_rfl)
  obtain ⟨α, a⟩ := P.attained (dvd_mul_right _ _) t 1
  funext γ
  have l := (((P.le_norm (t γ.1⁻¹)).le G.order).trans ((P.norm_exAt_le (dvd_mul_right _ _) t _ 1).trans a.norm_le)).trans_lt
    (by simpa using ((r α).sub (r₁ α)).eq_zero : _ < (1 : ℝ≥0))
  rw [exAt_apply, smul_sub, h.eq, k.eq, map_sub, ex_smul, ex_smul, coeff_sub, coeff_C_mul, coeff_C_mul] at l
  have vm : v m = 1 := P.unit_of_dvd (.mul_left (dvd_mul_right _ _) _)
  have nm : m ≠ 0 := by rintro rfl; simp at vm
  have ev : χ γ ^ m = 1 := congrFun e γ
  have ev₁ : χ₁ γ ^ m = 1 := congrFun e₁ γ
  let x : v.valuationSubring := ⟨χ γ, (val_of_pow v nm ev).le⟩
  let y : v.valuationSubring := ⟨χ₁ γ, (val_of_pow v nm ev₁).le⟩
  have q := mul_right_cancel₀ (mt coeff_order_eq_zero.1 n) (sub_eq_zero.1 (((Res.mul ⟨x, rfl, rfl⟩ (r _)).sub (.mul ⟨y, rfl, rfl⟩ (r₁ _))).eq_zero.2 l))
  by_contra ne
  have z : ∑ i ∈ range m, x ^ i * y ^ (m - 1 - i) = 0 := eq_zero_of_ne_zero_of_mul_right_eq_zero (sub_ne_zero.2 (mt Subtype.ext_iff.1 ne : x ≠ y))
    ((geom_sum₂_mul x y m).trans (sub_eq_zero.2 (Subtype.ext (ev.trans ev₁.symm))))
  replace z := congrArg (residue _) z
  simp only [map_sum, map_mul, map_pow, ← q, geom_sum₂_self, map_zero] at z
  simpa [vm, x, val_of_pow v nm ev] using (Res.eq_zero ⟨(m : v.valuationSubring) * x ^ (m - 1), rfl, rfl⟩).1 z

theorem Has.exists_red (h : Has χ w) : ∃ f G, Has χ f ∧ (∀ α, IsAlgebraic ℚ ((ex f).coeff α)) ∧ Red v (ex f) G ∧ G ≠ 0 := by
  let P : Place := ⟨v, _, u⟩
  obtain ⟨f, h, fin⟩ := h.exists_finite
  have alg (α) : IsAlgebraic ℚ ((ex f).coeff α) := algebraic_of_finite ((fin.image (·.coeff α)).subset (Set.range_subset_iff.2 fun σ => ⟨_, ⟨σ, rfl⟩, rfl⟩))
  obtain ⟨α, a⟩ := P.attained (dvd_mul_right _ _) (h.tame (P := P) e dvd_rfl) 1
  rw [exAt_one] at a
  have n : (ex f).coeff α ≠ 0 := fun z => h.ne (ex_eq_zero.1 (by ext β; simpa [z] using a.le β))
  obtain ⟨g, k, c⟩ : ∃ g, Has χ g ∧ ∀ β, (ex g).coeff β = ((ex f).coeff α)⁻¹ * (ex f).coeff β := ⟨_, h.smul (inv_ne_zero n), fun β => by rw [ex_smul, coeff_C_mul]⟩
  choose G r using fun β => show ∃ x, Res v ((ex g).coeff β) x from
    ⟨_, ⟨_, show v ((ex g).coeff β) ≤ 1 by rw [c, map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (a.le β) zero_le⟩, rfl, rfl⟩
  exact ⟨g, ⟨G, (ex g).isPWO_support.mono fun β n z => n ((r β).eq_zero.2 (by simp [show (ex g).coeff β = 0 from z]))⟩, k,
    fun β => c β ▸ (alg α).inv.mul (alg β), r, ne_zero_of_coeff_ne_zero (g := α) (mt (r α).eq_zero.1 (by simp [c, n]))⟩

theorem Conj.inertia (c : Conj σ χ χ₁) (hσ : ∀ z, IsAlgebraic ℚ z → v z ≤ 1 → v (σ z - z) < 1) : χ = χ₁ := by
  have ⟨_, _, h, _⟩ := c
  obtain ⟨w, G, h, a, r, n⟩ := h.exists_red u e
  obtain ⟨w₁, h₁, k⟩ := c.exists_has h
  exact h.eq_of_red u e h₁ ((c.pow m).eq_one e) r (fun α => k ▸ (r α).near (hσ _ (a α) (r α).le)) n

theorem Conj.frobenius (c : Conj σ χ χ₁) (c₁ : Conj σ χ₁ χ₂) (hp : p.Prime) (vp : v p < 1)
    (hσ : ∀ z, IsAlgebraic ℚ z → v z ≤ 1 → v (σ z - z ^ p) < 1) (s : χ (shift N) = 1) {t : Gamma0 N → Option (Fin p) → Gamma0 N} (ht : IsHecke t) :
    χ ^ p * χ₂ = fun γ => ∏ i, χ₁ (t γ i) := by
  have := Fact.mk hp
  have : CharP (ResidueField v.valuationSubring) p := (CharP.charP_iff_prime_eq_zero hp).2 ((Res.eq_zero (z := p) ⟨p, rfl, rfl⟩).2 vp)
  have p0 := hp.ne_zero
  have ⟨_, _, h, _⟩ := c
  obtain ⟨w, G, h, a, r, n⟩ := h.exists_red u e
  obtain ⟨w₁, h₁, k₁⟩ := c.exists_has h
  obtain ⟨w₂, h₂, k₂⟩ := c₁.exists_has h₁
  have e₁ := (c.pow m).eq_one e
  let φ := mapCoeff (Γ := ℚ) (_root_.frobenius (ResidueField v.valuationSubring) p)
  have r₁ : Red v (ex w₁) (φ G) := fun α => k₁ ▸ ((r α).pow p).near (hσ _ (a α) (r α).le)
  have r₂ : Red v (ex w₂) (φ (φ G)) := fun α => k₂ ▸ ((r₁ α).pow p).near (hσ _ (k₁ ▸ (a α).algHom σ.toRatAlgHom) (r₁ α).le)
  have g : ex w ∈ grid 1 := ex_mem_grid.2 (by rw [pow_one, eq_comm, ← inv_smul_eq_iff]; exact (h.eq (shift N)).trans (by rw [s, one_smul]))
  have z {α} (e : (ex w).coeff α = 0) : G.coeff α = 0 := (r α).eq_zero.2 (by simp [e])
  have d (i) : 0 < (heckeMatrix p i).det := by cases i <;> simp [heckeMatrix, hp.pos]
  refine ((h.pow p).mul h₂).eq_of_red u (by rw [mul_pow, pow_right_comm, e, (c₁.pow m).eq_one e₁]; simp) (w₁ := ∏ i, w₁.pull (heckeMatrix p i))
    ⟨prod_ne_zero_iff.2 fun i _ z => h₁.ne (Fn.ext fun τ => by simpa [Fn.pull] using DFunLike.congr_fun z ((toGL (heckeMatrix p i))⁻¹ • τ)), fun γ => ?_⟩
    (funext fun γ => (prod_pow _ _ _).symm.trans (prod_eq_one fun i _ => congrFun e₁ _)) (G := φ (φ G) * G ^ p)
    (by simpa [mul_comm] using Red.prod (n := p) (fun _ => r) r₂) ?_ (mul_ne_zero (by simpa) (pow_ne_zero _ n))
  · obtain ⟨π, k⟩ := ht γ
    rw [smul_prod', ← Equiv.prod_comp π fun i => w₁.pull (heckeMatrix p i), ← prod_smul]
    exact prod_congr rfl fun i _ => by rw [Fn.smul_pull _ (d i), k, Fn.pull_smul _ (d _), h₁.eq]; rfl
  have pp : (0 : ℚ) < p := by positivity
  have A : G ^ p = scale p pp (φ G) := by
    ext α
    simpa [mul_div_cancel₀ _ pp.ne', φ, frobenius_def] using coeff_pow_char p (grid_finite one_ne_zero g (α / p)) fun β (l : β ≤ α / p) n => z (by simpa [l] using n)
  have B : φ (φ G) = scale (p : ℚ)⁻¹ (inv_pos.2 pp) (φ G) ^ p := by
    ext α
    simpa [mul_div_cancel₀ _ pp.ne', φ, frobenius_def, p0] using (coeff_pow_char p (G := scale (p : ℚ)⁻¹ (inv_pos.2 pp) (φ G))
      ((grid_finite one_ne_zero g α).preimage (mul_left_injective₀ pp.ne').injOn) fun β (l : β ≤ α / p) n => by
        simp [φ, z (α := β * p) (by simpa [(le_div_iff₀ pp).1 l] using n)]).symm
  rw [mul_comm, A, B, map_prod, Fintype.prod_option]
  refine .prod (fun b α => ?_) fun α => ?_ <;> rw [heckeMatrix, Fn.ex_pull _ (by positivity) (by positivity)]
  · suffices ∀ β : ℚ, Res v (cis (β * (b / p)) * (ex w₁).coeff β) ((φ G).coeff β) by simpa using this (α * p)
    intro β
    by_cases c : (ex w).coeff β = 0; · simpa [k₁, c] using r₁ β
    obtain ⟨i, k⟩ := mem_grid.1 g β c
    obtain rfl : β = i := by simpa using k
    have o : cis ((i : ℚ) * (b / p)) ^ p = 1 := by rw [cis_pow]; exact cis_eq_one.2 ⟨i * b, by push_cast; field_simp⟩
    let y : v.valuationSubring := ⟨_, (val_of_pow v p0 o).le⟩
    simpa only [one_mul] using Res.mul (x := 1) ⟨y, rfl, frobenius_inj _ p (by rw [frobenius_def, ← map_pow, show y ^ p = 1 from Subtype.ext o]; simp)⟩ (r₁ i)
  · simpa using r₁ (α / p)

end QuaternionForms.Modular
