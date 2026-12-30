import Gln.GaussianModel.SteinbergForms.AbelianVarieties.InertPrimes.Main
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.AlgebraAction.Polarisations
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.RemainingPrimes

noncomputable section
namespace SteinbergForms.Abelian
open NumberField Filter Scheme Scheme.Hom
open scoped NNReal

variable [Datum] {P : QPlace} {c : Col} {h : P.Over c} {X : Model (point {c}) order P}

local notation "gen" => (Cyclic.gen : D)

theorem QPlace.Over.v_param (h : P.Over c) (τ : M →+* Qbar) : ∃ e : ℤˣ, P.v (τ (algebraMap F M (Cyclic.param D))) = P.v ℓ ^ e.1 := by
  obtain ⟨g, k⟩ := exists_comp_aut ((embeddingQbar c.1).comp (algebraMap F M)) (τ.comp (algebraMap F M))
  obtain ⟨v, m, e, -⟩ := exists_place_of_emb ((algebraMap ℚ_[ℓ] _).comp ((embL 0).comp (g : F →+* F)))
  have e (a) : (P.v (τ (algebraMap F M a)) : ℝ) = _ := Eq.trans (by rw [← RingHom.comp_apply, k, RingHom.comp_apply, h.v_eq]; exact (norm_algebraMap' _ _).symm) (e a)
  obtain p | p := Datum.norm_param v m
  exacts [⟨-1, NNReal.eq (((e _).trans p).trans (by simp [h.v_ell]))⟩, ⟨1, NNReal.eq (((e _).trans p).trans (by simp [h.v_ell]))⟩]

namespace Generator
variable (G : Generator h X)

theorem eventually_integral {x} (int : IntegralAt P.p (baseReducedNorm (G.pres.lin x))) (i : Fin n) (τ : M →+* Qbar) : ∀ᶠ j : ℕ in atTop,
    P.v (τ (G.π ^ j • x i)) ≤ 1 ∧ (i ≠ 0 → P.v (τ (G.π ^ j • x i)) ≤ P.v (τ (algebraMap F M (Cyclic.param D)))) := by
  simp only [Algebra.smul_def, map_mul, map_pow]
  obtain l | one := (P.v_le_of_isIntegral (map_isIntegral_int τ G.weil.integral)).lt_or_eq
  · exact (((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one l).mul_const (P.v (τ (x i)))).eventually_le_const (u := min 1 (P.v (τ (algebraMap F M (Cyclic.param D)))))
      (by simp [pos_iff_ne_zero, Cyclic.param_ne_zero])).mono fun _ h => (le_min_iff.1 h).imp_right fun h _ => h
  simp only [one, one_pow, one_mul, eventually_const]
  obtain z | z := eq_or_ne (x i) 0
  · simp [z]
  have pos : 0 < P.v ℓ := by simp [pos_iff_ne_zero, NeZero.ne]
  obtain ⟨e, p⟩ := h.v_param τ
  obtain ⟨k, v⟩ := QPlace.exists_v_zpow h.p_eq τ z
  have b : P.v (τ (algebraMap F M (G.root / Cyclic.param D))) = P.v ℓ ^ (-e).1 := by
    simp [(pow_eq_one_iff_left (Nat.pos_of_mul_pos_left G.weil.pos).ne').1 ((G.v_π τ).symm.trans one), p]
  obtain ⟨q, co, int⟩ := int
  have := (QPlace.v_term_le h.p_eq G.pres G.bijective τ b x i).trans (c := 1)
    (by simpa [P.v_natCast_eq.2 co] using P.v_le_of_isIntegral (map_isIntegral_int (τ.comp (algebraMap F M)) int))
  rw [← zpow_zero (P.v ℓ)] at this ⊢
  simp only [v, b, p, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ pos.ne', zpow_le_zpow_iff_right_of_lt_one₀ pos (QPlace.v_ell h.p_eq), ← Fin.pos_iff_ne_zero, Fin.lt_def] at this ⊢
  have lt : (i : ℤ) < n := mod_cast i.2
  have := i.1.cast_nonneg (α := ℤ)
  obtain rfl | rfl := Int.units_eq_one_or e <;> simp only [Units.val_neg, Units.val_one] at *
  · exact ⟨by nlinarith, fun z => show 0 < k by nlinarith [show (0 : ℤ) < i from mod_cast z]⟩
  · have : -1 < k := by nlinarith
    omega

theorem exists_term (i : Fin n) {x : M} (l : ∀ τ : M →+* Qbar, P.v (τ x) ≤ 1 ∧ (i ≠ 0 → P.v (τ x) ≤ P.v (τ (algebraMap F M (Cyclic.param D))))) :
    ∃ (k : ℕ) (φ : X.fibre.Hom X.fibre), k.Coprime P.p ∧ Multiplies (k • G.rep (ofM x * G.pres.j ^ i.1)) φ.addr := by
  obtain ⟨k, co, a, b⟩ : ∃ k : ℕ, k.Coprime P.p ∧ IsIntegral ℤ (k • x) ∧ (i ≠ 0 → IsIntegral ℤ (k • x / algebraMap F M (Cyclic.param D))) := by
    obtain ⟨k, co, a⟩ := P.integralAt_of_le fun τ => (l τ).1
    obtain z | z := eq_or_ne i 0
    · exact ⟨k, co, by simpa [z]⟩
    obtain ⟨j, d, b⟩ := P.integralAt_of_le (x := x / algebraMap F M (Cyclic.param D)) fun τ => by simpa using div_le_one_of_le₀ ((l τ).2 z) zero_le
    exact ⟨k * j, co.mul_left d, by convert a.nsmul j using 1; ring, fun _ => by convert b.nsmul k using 1; ring⟩
  obtain ⟨φ, is⟩ := X.exists_is X (mulHom {c} (gen ^ i.1)⁻¹ (ofM (k • x)) (.inr ⟨_, rfl⟩)) <| ofParts.surjective.forall.2 fun y m => by
    generalize k • x = x at a b
    rw [ofParts_apply, map_sum]
    refine sum_mem fun j _ => ?_
    rw [mulHom_map, ← mul_assoc, ((Commute.all ..).map ofM).right_comm]
    refine mul_mem_order ?_ (mem_order.1 m j)
    have mem (j : Fin n) {x} (i : IsIntegral ℤ x) : gen ^ j.1 * ofM x ∈ order := Submodule.subset_span (Set.mem_range.2 ⟨(j, (⟨x, i⟩ : 𝓞 M)), rfl⟩)
    obtain le | lt := le_or_gt i.1 j
    · convert mem ⟨j - i, by omega⟩ a
      rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ gen_ne_zero), ← pow_add, Nat.add_sub_cancel' le]
    · convert mem ⟨j + n - i, by omega⟩ (b fun e => by simp [e] at lt) using 1
      rw [mul_assoc, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ gen_ne_zero), ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega), pow_add, Cyclic.gen_pow,
        ← (ofM : M →ₐ[F] D).commutes, mul_assoc, ← map_mul, mul_div_cancel₀ _ (by simp [Cyclic.param_ne_zero])]
  have pow (k : ℕ) : Realises h.omits (G.hom ^ k) (Alg.of _ (gen ^ k) * · * G.rep (G.pres.j ^ k)) := by
    induction k with
    | zero => simp [Realises]
    | succ k ih =>
      intro a; rw [pow_succ' G.hom, Hom.mul_def, comp_addr, AddMonoidHom.comp_apply, ih, G.realises, pow_succ' gen, pow_succ]; simp only [map_mul, mul_assoc]
  refine ⟨k, (G.hom ^ i.1).comp φ, co, h.omits.multiplies_iff.2 fun a => ?_⟩
  rw [comp_addr, AddMonoidHom.comp_apply, is, ← h.omits.point_of, pow]
  simp only [mulHom_map, ← map_mul (Alg.of Scal), mul_assoc _ a, mul_inv_cancel_left₀ (pow_ne_zero i.1 gen_ne_zero)]
  simp only [map_mul, map_nsmul, rep_ofM, mul_assoc, smul_mul_assoc]

def special : Special c P where
  __ := G
  exp := n * G.exp
  integral := G.weil.integral.tower_bot_of_field
  mul_conj := G.weil.mul_conj
  frobenius Y s := (G.weil.transfer Y).imp fun _ w => Model.Weil.isFrobenius (β := power {c}) w fun a m => s.mem_iff.2 <| Tame.mem_iff.2 <|
    (Tame.mem_iff.1 (s.2 a m)).imp fun k h => ⟨h.1, (smul_mul_assoc k a _).subst (mul_mem_order h.2 w.integral)⟩
  positive := G.positive
  exists_hom {δ} int := by
    obtain ⟨x, rfl⟩ := G.bijective.2 δ
    filter_upwards [eventually_all.2 fun i => eventually_all.2 (G.eventually_integral int i)] with j l Λ Λ' _ _ a b car Y Z
    obtain ⟨k, φ, co, m⟩ : ∃ (k : ℕ) (φ : X.fibre.Hom X.fibre), k.Coprime P.p ∧ Multiplies (k • G.rep (G.π ^ j • G.pres.lin x)) φ.addr := by
      rw [← map_smul, G.pres.lin_apply, G.pres_ι, map_sum]
      refine Finset.sum_induction_nonempty _ (fun t => ∃ (k : ℕ) (φ : X.fibre.Hom X.fibre), k.Coprime P.p ∧ Multiplies (k • t) φ.addr)
        (fun _ _ ⟨k, φ, c, u⟩ ⟨l, ψ, d, v⟩ => ⟨k * l, l • φ + k • ψ, c.mul_left d, ?_⟩) Finset.univ_nonempty fun i _ => G.exists_term i (l i)
      rw [nsmul_add, mul_nsmul, mul_nsmul', add_addr, nsmul_addr, nsmul_addr]; exact (u.nsmul h.omits l).add h.omits (v.nsmul h.omits k)
    exact m.exists_level h.omits co Y Z a b car

end Generator

theorem exists_special (c : Col) : ∃ K, ∀ P : QPlace, K ⊆ P.K → (∀ σ : Qbar →+* Qbar, ∀ x ∈ P.K, σ x ∈ P.K) → P.Over c → Nonempty (Special c P) := by
  classical
  choose K models using fun s => (point s).exists_model order
  refine ⟨Finset.univ.biUnion K, fun P l norm h => ?_⟩
  have m (s) := models s P (Finset.biUnion_subset.1 l s (Finset.mem_univ _)) order leAt_refl leAt_refl
  exact (nonempty_generator h norm m (m _).some).map (·.special)

end SteinbergForms.Abelian
