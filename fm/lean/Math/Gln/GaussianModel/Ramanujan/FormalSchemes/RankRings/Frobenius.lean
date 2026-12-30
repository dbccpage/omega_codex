import Gln.GaussianModel.Ramanujan.FormalSchemes.RankRings.ScalarExtension

namespace RamanujanBound.Formal
open Module Function TensorProduct Filter

universe u
variable {R : Type*} [Ring R] {F G k : Type u} [Field F] [Field G] [Field k]

namespace Rank

variable (R) in
noncomputable def up (φ : F →+* G) : R ⊗[ℤ] F →ₐ[ℤ] R ⊗[ℤ] G := Algebra.TensorProduct.map (.id ℤ R) φ.toIntAlgHom

@[simp] theorem up_tmul (φ : F →+* G) (r : R) (c : F) : up R φ (r ⊗ₜ c) = r ⊗ₜ φ c := rfl
theorem up_up (φ : F →+* G) (ψ : G →+* k) (a : R ⊗[ℤ] F) : up R ψ (up R φ a) = up R (ψ.comp φ) a := by induction a <;> simp_all
theorem up_smul (φ : F →+* G) (r : R) (a : R ⊗[ℤ] F) : up R φ (r • a) = r • up R φ a := by induction a <;> simp_all [smul_tmul']
theorem up_injective (φ : F →+* G) : Injective (up R φ) := let := φ.toAlgebra; extend_injective (f := Algebra.linearMap F G) φ.injective
theorem central (c : F) (a : R ⊗[ℤ] F) : a * (1 ⊗ₜ c) = (1 ⊗ₜ c) * a := by induction a <;> simp_all [add_mul, mul_add, mul_comm]
theorem smul_eq (r : R) (a : R ⊗[ℤ] F) : r • a = (r ⊗ₜ 1) * a := by induction a <;> simp_all [mul_add, smul_tmul']

variable [Finite F] [Finite G]

scoped instance instFinitePresentationTensorProductInt : FinitePresentation R (R ⊗[ℤ] F) := by
  have := finitePresentation_of_finite ℤ F
  obtain ⟨n, m, f, g, s, e⟩ := FinitePresentation.exists_fin' ℤ F
  have e : Exact (g.baseChange R) (f.baseChange R) := lTensor_exact R e s
  exact finitePresentation_of_free_of_surjective (f.baseChange R) (f.lTensor_surjective R s) (e.linearMap_ker_eq ▸ Submodule.fg_range _)

open Algebra.FormallyUnramified in
theorem regular [IsRankRing R] (a : R ⊗[ℤ] F) : ∃ b, a * b * a = a := by
  have : Algebra.FormallyUnramified ℤ F := by
    have := Fact.mk (CharP.prime_ringChar F)
    let := ZMod.algebra F (ringChar F)
    have := of_surjective (Algebra.ofId ℤ (ZMod (ringChar F))) ZMod.intCast_surjective
    have := of_isSeparable (ZMod (ringChar F)) F
    exact .comp ℤ (ZMod (ringChar F)) F
  have := projective_of_finitePresentation R (R ⊗[ℤ] F)
  obtain ⟨g, e⟩ := exists_linear_inner_inverse (N := R ⊗[ℤ] F) (LinearMap.mulRight R a)
  have e (x) : g (x * a) * a = x * a := e x
  obtain ⟨T, hT⟩ : ∃ T : R ⊗[ℤ] F → F ⊗[ℤ] F →+ R ⊗[ℤ] F, ∀ x u v, T x (u ⊗ₜ v) = (1 ⊗ₜ u) * g ((1 ⊗ₜ v) * x) :=
    ⟨fun x => (LinearMap.mul' ℤ _ ∘ₗ TensorProduct.map (mk ℤ R F 1)
      (g.toAddMonoidHom.comp ((AddMonoidHom.mulRight x).comp (mk ℤ R F 1).toAddMonoidHom)).toIntLinearMap).toAddMonoidHom, fun _ _ _ => rfl⟩
  have h₁ (x y t) : T (x + y) t = T x t + T y t := by induction t <;> simp [*, mul_add, add_add_add_comm]
  have h₂ (r c t) : T (r ⊗ₜ c) t = (r ⊗ₜ 1) * T 1 ((1 ⊗ₜ c) * t) := by
    have (w : F) : g (r ⊗ₜ w) = (r ⊗ₜ 1) * g (1 ⊗ₜ w) := by rw [← smul_eq, ← map_smul, smul_tmul', smul_eq_mul, mul_one]
    induction t with
    | add _ _ u v => simp [mul_add, u, v]
    | tmul u v => simp [hT, this, ← mul_assoc, mul_comm]
  have h₃ (c t) : T 1 ((c ⊗ₜ 1) * t) = (1 ⊗ₜ c) * T 1 t := by induction t <;> simp [*, mul_add, ← mul_assoc]
  have h₄ (t) : T a t * a = (1 ⊗ₜ Algebra.TensorProduct.lmul' ℤ t) * a := by
    induction t with
    | add _ _ u v => simp [add_mul, tmul_add, u, v]
    | tmul u v => rw [hT, mul_assoc, e]; simp [← mul_assoc]
  have h (x) : x * T 1 (elem ℤ F) = T x (elem ℤ F) := by
    induction x with
    | add _ _ u v => rw [h₁, add_mul, u, v]
    | tmul r c => rw [h₂, one_tmul_mul_elem, h₃]; simp [← mul_assoc]
  exact ⟨T 1 (elem ℤ F), by rw [h, h₄, lmul_elem]; exact one_mul a⟩

section
variable [RankRing R]

noncomputable def size (a : R ⊗[ℤ] F) : ℝ := (dim R (LinearMap.mulRight R a).range).toReal / Real.log (Nat.card F)

theorem isRank_size : IsRank (size : R ⊗[ℤ] F → ℝ) := by
  have r := isRank_range (LinearMap.mulRight R (A := R ⊗[ℤ] F)) (fun _ _ _ => mul_add ..) (fun _ _ _ => mul_assoc ..)
    fun a h => by simpa using LinearMap.congr_fun h 1
  have l : 0 < Real.log (Nat.card F) := Real.log_pos (mod_cast Finite.one_lt_card)
  exact ⟨fun n => div_pos (r.pos n) l, fun a b => div_le_div_of_nonneg_right (r.mul_le_left a b) l.le,
    fun a b => div_le_div_of_nonneg_right (r.mul_le_right a b) l.le, fun a b c d => (congrArg (· / _) (r.add a b c d)).trans (add_div ..)⟩

theorem size_up (φ : F →+* G) (a : R ⊗[ℤ] F) : size (up R φ a) = size a := by
  let := φ.toAlgebra
  let b := finBasis F G
  let e := (extendBasis R b).equivFun.symm
  have he (c) : e c = ∑ i, up R φ (c i) * (1 ⊗ₜ b i) := by simp only [e, Basis.equivFun_symm_apply, extendBasis_apply, smul_eq_map_mul]; rfl
  have m (c : _ → R ⊗[ℤ] F) : e (c · * a) = e c * up R φ a := by simp only [he, Finset.sum_mul, map_mul, central _ (up R φ a), mul_assoc]
  let f : (Fin (finrank F G) → (LinearMap.mulRight R a).range) →ₗ[R] R ⊗[ℤ] G :=
    ⟨⟨fun c => e (c ·), fun _ _ => map_add e _ _⟩, fun r c => by simp [he, up_smul, Finset.smul_sum, smul_mul_assoc]⟩
  have r : f.range = (LinearMap.mulRight R (up R φ a)).range := by
    refine le_antisymm ?_ ?_ <;> rintro _ ⟨c, rfl⟩
    · choose d h using fun i => (c i).2
      exact ⟨e d, (m d).symm.trans (congrArg e (funext h))⟩
    · obtain ⟨c, rfl⟩ := e.surjective c
      exact ⟨fun i => ⟨_, c i, rfl⟩, m c⟩
  have i : Injective f := fun c d h => funext fun i => Subtype.ext (congrFun (e.injective h) i)
  rw [size, ← r, ← dim_congr (.ofInjective f i), natCard_eq_pow_finrank (K := F) (V := G)]
  simpa [size] using mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (finrank_pos (R := F) (M := G)).ne' : (finrank F G : ℝ) ≠ 0)
end

variable {p : ℕ} [CharP k p] [Fact p.Prime]

variable (k p) in
def stage (n : ℕ) : Subfield k := (iterateFrobenius k p n.factorial).eqLocusField (.id k)

theorem mem_stage {n : ℕ} {c : k} : c ∈ stage k p n ↔ c ^ p ^ n.factorial = c := Iff.rfl

open Polynomial in
instance (n : ℕ) : Finite (stage k p n) :=
  (finite_setOfPred_isRoot (FiniteField.X_pow_card_pow_sub_X_ne_zero k n.factorial_ne_zero (Fact.out : p.Prime).one_lt)).subset
    fun c h => by simp [mem_stage.1 h]

variable [IsLocallyFinite k p]

theorem eventually_mem (c : k) : ∀ᶠ n in atTop, c ∈ stage k p n := by
  obtain ⟨m, pos, h⟩ := IsLocallyFinite.out (p := p) c
  have : IsPeriodicPt (frobenius k p) m c := (iterate_frobenius ..).trans h
  exact (eventually_ge_atTop m).mono fun n l => mem_stage.2 ((iterate_frobenius ..).symm.trans (this.trans_dvd (Nat.dvd_factorial pos l)))

theorem eventually_up (a : R ⊗[ℤ] k) : ∀ᶠ n in atTop, ∃ b, up R (stage k p n).subtype b = a := by
  induction a with
  | add _ _ u v => exact (u.and v).mono fun _ ⟨⟨b, x⟩, c, y⟩ => ⟨b + c, by rw [map_add, x, y]⟩
  | tmul r c => exact (eventually_mem c).mono fun _ h => ⟨r ⊗ₜ ⟨c, h⟩, rfl⟩

include p in
variable (R k) in
theorem exists_size [RankRing R] : ∃ s : R ⊗[ℤ] k → ℝ, ∀ (F : Type u) [Field F] [Finite F] (φ : F →+* k) (a), s (up R φ a) = size a := by
  choose n b h using fun a : R ⊗[ℤ] k => (eventually_up a).exists
  refine ⟨fun a => size (b a), fun F _ _ φ a => ?_⟩
  suffices ∀ (G : Type u) [Field G] [Finite G] (ψ : G →+* k) (c), up R ψ c = up R φ a → size c = size a from this _ _ _ (h _)
  intro G _ _ ψ c e
  obtain ⟨m, x, y⟩ := ((eventually_all.2 fun c => eventually_mem (φ c)).and (eventually_all.2 fun c => eventually_mem (ψ c))).exists
  rw [← size_up (φ.codRestrict _ x), ← size_up (ψ.codRestrict _ y)]
  exact congrArg size (up_injective (stage k p m).subtype (by rw [up_up, up_up]; exact e))

theorem exists_rankRing [RankRing R] : ∃ _ : RankRing (R ⊗[ℤ] k), ∀ a, rk (frob p R k a) = rk a := by
  obtain ⟨s, h⟩ := exists_size R k
  have two (a b : R ⊗[ℤ] k) : ∃ (F : Type u) (_ : Field F) (_ : Finite F) (φ : F →+* k), (∃ x, up R φ x = a) ∧ ∃ y, up R φ y = b :=
    let ⟨n, h⟩ := ((eventually_up a).and (eventually_up b)).exists; ⟨_, _, inferInstance, _, h⟩
  refine ⟨⟨s, ⟨fun {a} => ?_, fun a b => ?_, fun a b => ?_, fun {a b} => ?_⟩, fun a => ?_⟩, fun a => ?_⟩
  all_goals first | obtain ⟨F, _, _, φ, ⟨a, rfl⟩, b, rfl⟩ := two a b | obtain ⟨F, _, _, φ, ⟨a, rfl⟩, -⟩ := two a a
  · exact fun n => h F φ a ▸ isRank_size.pos fun e => n (by simp [e])
  · simpa only [← map_mul, h] using isRank_size.mul_le_left a b
  · simpa only [← map_mul, h] using isRank_size.mul_le_right a b
  · simpa only [← map_mul, ← map_add, h, (up_injective φ).eq_iff, map_eq_zero_iff _ (up_injective φ)] using isRank_size.add (e := a) (f := b)
  · exact let ⟨b, e⟩ := regular a; ⟨up R φ b, by simp only [← map_mul, e]⟩
  · exact show s (up R (frobenius k p) _) = s _ by rw [up_up, h, h]

end Rank
open Rank

variable {p : ℕ} [CharP k p] [Fact p.Prime]

theorem iterate_frob_tmul (n : ℕ) (r : R) (c : k) : (frob p R k)^[n] (r ⊗ₜ c) = r ⊗ₜ (c ^ p ^ n) := by
  induction n generalizing c <;> simp [*, pow_succ', pow_mul]

variable [IsLocallyFinite k p]

theorem eventually_iterate_frob (a : R ⊗[ℤ] k) : ∀ᶠ n : ℕ in atTop, (frob p R k)^[n.factorial] a = a := by
  induction a with
  | add _ _ u v => exact (u.and v).mono fun _ ⟨x, y⟩ => by rw [iterate_map_add, x, y]
  | tmul r c => exact (eventually_mem c).mono fun _ h => by rw [iterate_frob_tmul, mem_stage.1 h]

theorem exists_iterate_frob (a : R ⊗[ℤ] k) : ∃ n > 0, (frob p R k)^[n] a = a :=
  let ⟨n, h⟩ := (eventually_iterate_frob a).exists; ⟨_, n.factorial_pos, h⟩

theorem frob_bijective : Bijective (frob p R k) :=
  ⟨up_injective (frobenius k p), fun a => periodicPts_subset_range (exists_iterate_frob a)⟩

noncomputable instance extendRankRing [RankRing R] : RankRing (R ⊗[ℤ] k) := exists_rankRing.choose

instance [IsRankRing R] : IsRankRing (R ⊗[ℤ] k) := letI := IsRankRing.toRankRing R; inferInstance

@[simp] theorem rk_frob [RankRing R] (a : R ⊗[ℤ] k) : rk (frob p R k a) = rk a := exists_rankRing.choose_spec a

end RamanujanBound.Formal
