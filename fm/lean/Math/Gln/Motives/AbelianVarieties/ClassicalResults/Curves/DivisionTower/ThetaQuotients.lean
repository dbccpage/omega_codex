import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.GaloisCoordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.FreeTranslations
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Converse

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian Matrix Polynomial Real

namespace ExistsTheta

theorem mem_of_eigen {k F H : Type} [Field k] [CommRing F] [Algebra k F] [Fintype H] (S B : Subalgebra k F)
    (τ : H → F →ₐ[k] F) (o : H) (trace_mem : ∀ f ∈ B, ∑ h, τ h f ∈ S)
    (eigen : ∀ h, h ≠ o → ∃ (χ : H → k) (ι : Type) (_ : Fintype ι) (u s : ι → F), χ o ≠ χ h ∧ (∀ i, u i ∈ B) ∧
      (∀ i, s i ∈ S) ∧ ∑ i, s i * u i = 1 ∧ ∀ i h', τ h' (u i) = χ h' • u i) : ∀ f ∈ B, τ o f ∈ S := by
  classical
  have key (t : Finset H) : ∃ w : H → k, w o ≠ 0 ∧ (∀ h ∈ t, h ≠ o → w h = 0) ∧ ∀ f ∈ B, ∑ h, w h • τ h f ∈ S := by
    induction t using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, one_ne_zero, by simp, by simpa using trace_mem⟩
    | insert h t _ ih =>
      obtain ⟨w, wo, wz, wS⟩ := ih
      by_cases ho : h = o
      · refine ⟨w, wo, fun h' m n => ?_, wS⟩
        rcases Finset.mem_insert.1 m with rfl | m
        exacts [absurd ho n, wz h' m n]
      obtain ⟨χ, ι, _, u, s, ne, hu, hs, one, eig⟩ := eigen h ho
      refine ⟨fun h' => w h' * (χ h' - χ h), mul_ne_zero wo (sub_ne_zero.2 ne), fun h' m n => ?_, fun f hf => ?_⟩
      · rcases Finset.mem_insert.1 m with rfl | m
        · simp
        · simp [wz h' m n]
      · have a : ∑ i, s i * ∑ h', w h' • τ h' (u i * f) = ∑ h', (w h' * χ h') • τ h' f := by
          rw [← one_mul (∑ h', (w h' * χ h') • τ h' f), ← one, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_assoc, Finset.mul_sum _ _ (u i)]
          congr 1
          refine Finset.sum_congr rfl fun h' _ => ?_
          rw [map_mul, eig, smul_mul_assoc, smul_smul, mul_smul_comm]
        have b : ∑ h', (w h' * (χ h' - χ h)) • τ h' f = ∑ h', (w h' * χ h') • τ h' f - χ h • ∑ h', w h' • τ h' f := by
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun h' _ => ?_
          rw [smul_smul, ← sub_smul, mul_sub, mul_comm (χ h)]
        rw [b, ← a]
        exact sub_mem (sum_mem fun i _ => mul_mem (hs i) (wS _ (mul_mem (hu i) hf))) (S.smul_mem (wS f hf) _)
  obtain ⟨w, wo, wz, wS⟩ := key Finset.univ
  intro f hf
  have := S.smul_mem (wS f hf) (w o)⁻¹
  rwa [Finset.sum_eq_single o (fun h m n => by rw [wz h m n, zero_smul]) (by simp), inv_smul_smul₀ wo] at this

theorem exists_sum_eq_one {k R ι : Type} [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    [Fintype ι] (u : ι → R) (h : ∀ χ : R →ₐ[k] k, ∃ i, χ (u i) ≠ 0) : ∃ c : ι → R, ∑ i, c i * u i = 1 := by
  by_contra n
  have ne : Ideal.span (Set.range u) ≠ ⊤ := fun e =>
    n (Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 e))
  obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal _ ne
  let := Ideal.Quotient.field m
  have : Module.Finite k (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ m)
  obtain ⟨i, hi⟩ := h ((IsAlgClosed.lift : (R ⧸ m) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m))
  apply hi
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 (le (Ideal.subset_span ⟨i, rfl⟩)),
    map_zero]

variable {ℓ : ℕ} [Fact ℓ.Prime] {g r : ℕ}

section
variable {period : (HomologyBasisIndex g → ℝ) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin g)} {N k l : ℕ} {φ φ' : EuclideanSpace ℂ (Fin g) → ℂ}

theorem isTheta_const (c : ℂ) : IsTheta period N 0 fun _ => c := ⟨differentiable_const _, fun _ _ => by simp⟩

theorem isTheta_mul (h : IsTheta period N k φ) (h' : IsTheta period N l φ') :
    IsTheta period N (k + l) fun z => φ z * φ' z :=
  ⟨h.differentiable.mul h'.differentiable, fun a z => by
    have e := h.shift a z
    have e' := h'.shift a z
    intro w
    rw [e, e', Nat.cast_add, add_mul, Complex.exp_add]; ring⟩

theorem isTheta_add (h : IsTheta period N k φ) (h' : IsTheta period N k φ') :
    IsTheta period N k fun z => φ z + φ' z :=
  ⟨h.differentiable.add h'.differentiable, fun a z => by
    have e := h.shift a z
    have e' := h'.shift a z
    intro w
    rw [e, e', mul_add _ (φ z)]⟩

theorem isTheta_pow (h : IsTheta period N 1 φ) (k : ℕ) : IsTheta period N k fun z => φ z ^ k := by
  induction k with
  | zero => simpa using isTheta_const 1
  | succ k ih => simpa only [pow_succ] using isTheta_mul ih h

theorem isTheta_level (h : IsTheta period 1 k φ) (N : ℕ) : IsTheta period N k φ :=
  ⟨h.differentiable, fun a z => by simpa using h.shift (fun i => N * a i) z⟩

end

variable {C : Tower ℓ g r} {d : ℕ} {δ e period betti} (T : Analytic' C δ e period betti)

def ev : C.A →+* (T.curve → ℂ) := RingHom.pi fun z => T.point z

def translate (a : HomologyBasisIndex g → ℤ) : (T.curve → ℂ) →ₐ[ℂ] (T.curve → ℂ) :=
  AlgHom.pi fun z => Pi.evalAlgHom ℂ (fun _ : T.curve => ℂ) ⟨_, (T.point_add a z z.2).1⟩

theorem translate_ev (a : HomologyBasisIndex g → ℤ) (f : C.A) : translate T a (ev T f) = ev T (C.deck (betti *ᵥ fun i => a i) f) :=
  funext fun z => (T.point_add a z z.2).2 f

def quotients (nz : T.NoZero) (N : ℕ) : Subalgebra ℂ (T.curve → ℂ) where
  carrier := {F | ∃ k φ, IsTheta period N k φ ∧ ∀ z : T.curve, F z = φ z / T.θ none z ^ k}
  mul_mem' := by
    rintro _ _ ⟨k, φ, h, e⟩ ⟨l, φ', h', e'⟩
    exact ⟨_, _, isTheta_mul h h', fun z => by rw [Pi.mul_apply, e, e', pow_add, div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨k, φ, h, e⟩ ⟨l, φ', h', e'⟩
    have p := isTheta_pow (isTheta_level (T.isTheta none) N)
    refine ⟨_, _, isTheta_add (isTheta_mul h (p l)) (isTheta_mul (p k) h'), fun z => ?_⟩
    have := T.θ_ne nz z z.2
    rw [Pi.add_apply, e, e', pow_add, div_add_div _ _ (pow_ne_zero _ this) (pow_ne_zero _ this)]
  algebraMap_mem' c := ⟨_, _, isTheta_const c, fun z => by simp⟩

def base : Subalgebra ℂ (T.curve → ℂ) := Algebra.adjoin ℂ (Set.range fun i => ev T (C.y i))

def cover (j : ℕ) : Subalgebra ℂ (T.curve → ℂ) :=
  Algebra.adjoin ℂ ((C.level j).toSubmonoid.map (ev T) : Submonoid _)

theorem base_le (nz : T.NoZero) (N : ℕ) : base T ≤ quotients T nz N := Algebra.adjoin_le <| by
  rintro _ ⟨i, rfl⟩
  refine ⟨1, _, isTheta_level (T.isTheta (some i)) N, fun z => ?_⟩
  rw [pow_one, eq_div_iff (T.θ_ne nz z z.2)]
  exact T.point_y i z z.2

theorem ev_const (c : Qbar) : ev T (algebraMap Qbar C.A c) = algebraMap ℂ _ (e c) :=
  funext fun z => T.point_const c z z.2

theorem ev_mem_base (G : Generic' C d δ) {f : C.A} (hf : f ∈ C.level 0) : ev T f ∈ base T := by
  rw [G.level_zero] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x h => obtain ⟨i, rfl⟩ := h; exact Algebra.subset_adjoin ⟨i, rfl⟩
  | algebraMap c => rw [ev_const]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b

theorem ev_mem_cover {j : ℕ} {f : C.A} (hf : f ∈ C.level j) : ev T f ∈ cover T j := Algebra.subset_adjoin ⟨f, hf, rfl⟩

theorem exists_sum_eq_one_base (G : Generic' C d δ) {ι : Type} [Fintype ι] (u : ι → T.curve → ℂ) (hu : ∀ i, u i ∈ base T)
    (h : ∀ z, ∃ i, u i z ≠ 0) : ∃ c : ι → T.curve → ℂ, (∀ i, c i ∈ base T) ∧ ∑ i, c i * u i = 1 := by
  have : Algebra.FiniteType ℂ (base T) := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  obtain ⟨c, hc⟩ := exists_sum_eq_one (k := ℂ) (fun i => (⟨u i, hu i⟩ : base T)) fun χ => by
    let ρ : C.level 0 →+* base T := ((ev T).comp (C.level 0).val.toRingHom).codRestrict (base T) fun f => ev_mem_base T G f.2
    obtain ⟨z, hz, ez⟩ := T.exists_point (χ.toRingHom.comp ρ) fun c => by
      have : ρ (algebraMap Qbar _ c) = algebraMap ℂ _ (e c) := Subtype.ext (ev_const T c)
      rw [RingHom.comp_apply, this]
      exact χ.commutes _
    have : χ = (Pi.evalAlgHom ℂ (fun _ : T.curve => ℂ) ⟨z, hz⟩).comp (base T).val := by
      refine AlgHom.adjoin_ext ?_
      rintro _ ⟨i, rfl⟩
      exact ez ⟨_, G.y_mem i⟩
    obtain ⟨i, hi⟩ := h ⟨z, hz⟩
    exact ⟨i, by rw [this]; exact hi⟩
  exact ⟨fun i => c i, fun i => (c i).2, by simpa using congrArg (base T).val hc⟩

open Galois in
theorem sum_translate_mem (G : Generic' C d δ) {j : ℕ} {a : (HomologyBasisIndex g → ZMod (ℓ ^ j)) → HomologyBasisIndex g → ℤ}
    (ha : ∀ h, ∃ c, lift j h = (betti *ᵥ fun i => a h i) + ℓ ^ j • c) {F} (hF : F ∈ cover T j) :
    ∑ h, translate T (a h) F ∈ base T := by
  rw [cover, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at hF
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    have : ∑ h, translate T (a h) (ev T f) = ev T (Galois.trace C j f) := by
      rw [Galois.trace, map_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      obtain ⟨c, hc⟩ := ha h
      rw [translate_ev, hc, ← G.deck_deck, Tower.mem_level.1 hf]
    rw [this]
    exact ev_mem_base T G (trace_mem G hf)
  | zero => simp
  | add x y _ _ p q => simpa only [map_add, Finset.sum_add_distrib] using add_mem p q
  | smul c x _ p => simpa only [map_smul, ← Finset.smul_sum] using (base T).smul_mem p c

end ExistsTheta

open ExistsTheta Galois in
theorem lExistsTheta (ℓ g r : ℕ) [Fact ℓ.Prime] : LExistsTheta ℓ g r := by
  intro tl C d δ e period betti T G₀ ⟨ψ, det, hψ⟩ unit nz j f hf
  have G := Converse.generic G₀
  have N0 : ℓ ^ j ≠ 0 := NeZero.ne _
  have N0' : ((ℓ ^ j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N0
  have (h : HomologyBasisIndex g → ZMod (ℓ ^ j)) : ∃ a : HomologyBasisIndex g → ℤ, (∃ c, lift j h = (betti *ᵥ fun i => a i) + ℓ ^ j • c) ∧ (h = 0 → a = 0) := by
    by_cases h0 : h = 0
    · refine ⟨0, ⟨0, ?_⟩, fun _ => rfl⟩
      rw [h0, lift_zero, smul_zero, add_zero]
      exact (mulVec_zero _).symm.trans (congrArg _ (funext fun _ => by simp))
    · obtain ⟨a, hc⟩ := exists_int_of_isUnit unit j (lift j h)
      exact ⟨a, hc, fun z => absurd z h0⟩
  choose a ha a0 using this
  have main := mem_of_eigen (quotients T nz (ℓ ^ j)) (cover T j) (fun h => translate T (a h)) 0
    (fun F hF => base_le T nz _ (sum_translate_mem T G ha hF)) ?_ _ (ev_mem_cover T hf)
  · obtain ⟨c, hc⟩ := ha 0
    rw [translate_ev, ← Tower.mem_level.1 hf c, G.deck_deck, ← hc, lift_zero, G.deck_zero] at main
    obtain ⟨k, φ, th, h⟩ := main
    exact ⟨k, φ, th, fun z hz => h ⟨z, hz⟩⟩
  intro h h0
  obtain ⟨b, hb⟩ : ∃ b : HomologyBasisIndex g → ℤ, ¬ ((ℓ ^ j : ℕ) : ℤ) ∣ a h ⬝ᵥ ψ *ᵥ b := by
    by_contra! dvd
    have (i : HomologyBasisIndex g) : ((ℓ ^ j : ℕ) : ℤ) ∣ a h i := by
      have := dvd (ψ.adjugate *ᵥ Pi.single i 1)
      rwa [mulVec_mulVec, mul_adjugate, det, one_smul, one_mulVec, dotProduct_single, mul_one] at this
    choose b hb using this
    obtain ⟨c, hc⟩ := ha h
    have : lift j h = ℓ ^ j • ((betti *ᵥ fun i => b i) + c) := by
      rw [hc, smul_add, ← mulVec_smul]
      congr 2
      funext i
      simp [hb]
    exact h0 (by rw [← red_lift j h, this, red_smul])
  let χ (h' : HomologyBasisIndex g → ZMod (ℓ ^ j)) : ℂ := Complex.exp (2 * π * Complex.I * (a h' ⬝ᵥ ψ *ᵥ b : ℤ) / (ℓ ^ j : ℕ))
  let p := period fun i => b i / (6 * (ℓ ^ j : ℕ))
  let u (i) (z : T.curve) : ℂ := Complex.exp (-(6 * π * inner ℂ p z.1)) * T.θ i (z + p) / T.θ none z
  have th (i) := tl period ψ hψ (ℓ ^ j) b _ _ N0 (T.isTheta i) (T.isTheta none)
  have eig (i h') : translate T (a h') (u i) = χ h' • u i := funext fun z => (th i).2 (a h') z
  have uS (i) : u i ∈ quotients T nz (ℓ ^ j) := ⟨1, _, (th i).1, fun z => by rw [pow_one]⟩
  have uB (i) : u i ∈ cover T j := by
    obtain ⟨n, c, v, -, hv⟩ := T.algebraic (th i).1
    have : u i = ∑ k, c k • ev T (v k) := funext fun z => by
      rw [Finset.sum_apply]; exact hv z z.2
    rw [this]
    exact sum_mem fun k _ => Subalgebra.smul_mem _ (ev_mem_cover T (v k).2) _
  have χN (h') : χ h' ^ ℓ ^ j = 1 := by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ N0', mul_comm, Complex.exp_int_mul_two_pi_mul_I]
  have u0 (i) : u i ^ ℓ ^ j ∈ base T := by
    have := (base T).smul_mem (sum_translate_mem T G ha (pow_mem (uB i) (ℓ ^ j)))
      (Fintype.card (HomologyBasisIndex g → ZMod (ℓ ^ j)) : ℂ)⁻¹
    simp only [map_pow, eig, _root_.smul_pow, χN, one_smul, Finset.sum_const, Finset.card_univ] at this
    rwa [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)] at this
  obtain ⟨c, hc, one⟩ := exists_sum_eq_one_base T G _ u0 fun z => by
    obtain ⟨i, hi⟩ := nz (z + p)
    exact ⟨i, pow_ne_zero _ (div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hi) (T.θ_ne nz z z.2))⟩
  refine ⟨χ, _, inferInstance, u, fun i => c i * u i ^ (ℓ ^ j - 1), fun s => hb ?_, uB,
    fun i => mul_mem (base_le T nz _ (hc i)) (pow_mem (uS i) _), ?_, eig⟩
  · have : χ 0 = 1 := by simp [χ, a0 0 rfl]
    rw [this, eq_comm, Complex.exp_eq_one_iff] at s
    obtain ⟨k, hk⟩ := s
    refine ⟨k, ?_⟩
    rw [div_eq_iff N0'] at hk
    have : ((a h ⬝ᵥ ψ *ᵥ b : ℤ) : ℂ) = (ℓ ^ j : ℕ) * k :=
      mul_left_cancel₀ Complex.two_pi_I_ne_zero (by rw [hk]; ring)
    exact_mod_cast this
  · rw [← one]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, pow_sub_one_mul N0]

end AbelianMotives.ClassicalResults₂.Curves
