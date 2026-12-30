import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.FrobeniusFixedBasis

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open ShtukaTheory.Abelian Matrix Polynomial Finset
open AppellHumbert₂ (E Period lat)
open SiegelFamily (Frame Frames Pts)

namespace RigidAux

variable {g n d : ℕ}

theorem same_trans {P Q R : Fin (n + 1) → ℂ} (h : Same P Q) (h' : Same Q R) : Same P R := by
  obtain ⟨hp, c, hc⟩ := h
  obtain ⟨-, e, he⟩ := h'
  exact ⟨hp, c * e, by rw [hc, he, smul_smul]⟩

theorem same_symm {P Q : Fin (n + 1) → ℂ} (h : Same P Q) : Same Q P := by
  obtain ⟨hp, c, hc⟩ := h
  rw [hc, smul_ne_zero_iff] at hp
  exact ⟨hp.2, c⁻¹, by rw [hc, inv_smul_smul₀ hp.1]⟩

theorem same_mulVec {γ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {P Q R : Fin (n + 1) → ℂ} (h : Same P (γ *ᵥ Q)) (h' : Same Q R) :
    Same P (γ *ᵥ R) := by
  obtain ⟨hp, c, hc⟩ := h
  obtain ⟨-, e, he⟩ := h'
  exact ⟨hp, c * e, by rw [hc, he, mulVec_smul, smul_smul]⟩

theorem same_smul {γ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {P Q : Fin (n + 1) → ℂ} (h : Same P (γ *ᵥ Q)) {c : ℂ} (hc : c ≠ 0) :
    Same P ((c • γ) *ᵥ Q) := by
  obtain ⟨hp, e, he⟩ := h
  exact ⟨hp, e * c⁻¹, by rw [he, smul_mulVec, mul_smul, inv_smul_smul₀ hc]⟩

variable (F : Frame g n d)

theorem same_lat (a : HomologyBasisIndex g → ℤ) (z : E g) : Same (F.θ (z + lat F.Ω a)) (F.θ z) :=
  ⟨F.ne _, _, funext fun i => (F.theta i).shift a z⟩

theorem exists_isHeis (hd : 0 < d) {U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hU : U ^ d = 1) {r : E g}
    (h : ∀ w, Same (F.θ (w + r)) (U *ᵥ F.θ w)) : ∃ b, IsHeis F b U := by
  have h1 (m : ℕ) : Same (F.θ (m • r)) (U ^ m *ᵥ F.θ 0) := by
    induction m with
    | zero => exact ⟨F.ne _, 1, by simp⟩
    | succ m ih =>
      rw [succ_nsmul, pow_succ', ← mulVec_mulVec]
      exact same_mulVec (h _) ih
  have h2 := h1 d
  rw [hU, one_mulVec, ← F.Ω.apply_symm_apply (d • r), ← map_zero F.Ω] at h2
  choose b hb using F.inj _ _ h2
  have h3 : r = rat F.Ω fun i => b i / d := by
    rw [rat, ← F.Ω.symm_apply_eq]
    funext i
    have h4 := hb i
    have h5 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
    rw [map_nsmul, Pi.zero_apply, sub_zero, Pi.smul_apply, nsmul_eq_mul] at h4
    push_cast
    rw [← h4, mul_div_cancel_left₀ _ h5]
  exact ⟨b, hU, h3 ▸ h⟩

theorem isHeis_conj (hd : 0 < d) (τ : ℂ ≃+* ℂ) {t : E g → E g} (h₁ : ∀ w, Same (τ ∘ F.θ w) (F.θ (t w)))
    (h₂ : ∀ v w, ∃ a, t (v + w) = t v + t w + lat F.Ω a) (h₃ : ∀ w', ∃ w a, t w = w' + lat F.Ω a)
    {a : HomologyBasisIndex g → ℤ} {U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (h : IsHeis F a U) : ∃ b, IsHeis F b (U.map τ) := by
  obtain ⟨hU, h⟩ := h
  generalize (rat F.Ω fun i => a i / d) = r at h
  refine exists_isHeis F hd (r := t r) ?_ fun w' => ?_
  · have := congrArg (τ : ℂ →+* ℂ).mapMatrix hU
    rwa [map_pow, map_one] at this
  · obtain ⟨w, b, hb⟩ := h₃ w'
    obtain ⟨c, hc⟩ := h₂ w r
    have e1 : Same (F.θ (t (w + r))) (F.θ (w' + t r)) := by
      rw [hc, hb, add_right_comm w']
      exact same_trans (same_lat F _ _) (same_lat F _ _)
    have e2 : Same (τ ∘ F.θ (w + r)) (U.map τ *ᵥ (τ ∘ F.θ w)) := by
      obtain ⟨-, s, hs⟩ := h w
      refine ⟨(h₁ _).1, τ s, funext fun i => ?_⟩
      simp [hs, mulVec, dotProduct]
    have e3 : Same (τ ∘ F.θ w) (F.θ w') := same_trans (h₁ w) (hb ▸ same_lat F b w')
    exact same_trans (same_symm (same_trans (h₁ _) e1)) (same_mulVec e2 e3)

variable {F} {O : Type} [CommRing O] {h : O →+* ℂ}

theorem pow_eq_one (hh : Function.Injective h) {a : HomologyBasisIndex g → ℤ} {U : Matrix (Fin (n + 1)) (Fin (n + 1)) O}
    (hU : IsHeis F a (U.map h)) : U ^ d = 1 := by
  apply Matrix.map_injective hh
  change h.mapMatrix _ = h.mapMatrix _
  rw [map_pow, map_one]
  exact hU.1

theorem pow_pred_mul (hd : 0 < d) (hh : Function.Injective h) {a : HomologyBasisIndex g → ℤ} {U : Matrix (Fin (n + 1)) (Fin (n + 1)) O}
    (hU : IsHeis F a (U.map h)) : U ^ (d - 1) * U = 1 := by
  rw [← pow_succ, Nat.sub_add_cancel hd, pow_eq_one hh hU]

theorem map_smul_eq (c : O) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) O) : (c • U).map h = h c • U.map h := by
  ext i j
  simp

theorem isHeis_smul (hd : 0 < d) {a : HomologyBasisIndex g → ℤ} {U : Matrix (Fin (n + 1)) (Fin (n + 1)) O} (hU : IsHeis F a (U.map h)) {ζ : O}
    (hζ : ζ ^ d = 1) : IsHeis F a ((ζ • U).map h) := by
  have h1 : h ζ ^ d = 1 := by rw [← map_pow, hζ, map_one]
  rw [map_smul_eq]
  refine ⟨by rw [_root_.smul_pow, h1, hU.1, one_smul], fun w => same_smul (hU.2 w) fun h0 => ?_⟩
  rw [h0, zero_pow hd.ne'] at h1
  exact zero_ne_one h1

theorem orth (hT : LTrace) (hd : 0 < d) (hn : n + 1 = d ^ g) (hh : Function.Injective h) {a a' : HomologyBasisIndex g → ℤ}
    {U U' : Matrix (Fin (n + 1)) (Fin (n + 1)) O} (hU : IsHeis F a (U.map h)) (hU' : IsHeis F a' (U'.map h)) :
    ((∃ s, a - a' = d • s) → ∃ ζ : O, ζ ^ d = 1 ∧ U' = ζ • U) ∧ ((¬ ∃ s, a - a' = d • s) → (U ^ (d - 1) * U').trace = 0) := by
  obtain ⟨h1, h2⟩ := (hT g n d F hd hn).2 a a' _ _ hU hU'
  have hm : (U ^ (d - 1) * U').map h = U.map h ^ (d - 1) * U'.map h := by
    change h.mapMatrix _ = _
    rw [map_mul, map_pow]
    rfl
  refine ⟨fun hs => ?_, fun hs => hh ?_⟩
  · obtain ⟨ζ, hζ, h3⟩ := h1 hs
    have h4 : h ((U ^ (d - 1) * U') 0 0) = ζ := by
      rw [h3, Matrix.mul_smul, ← pow_succ, Nat.sub_add_cancel hd, hU.1] at hm
      simpa using congrFun (congrFun hm 0) 0
    refine ⟨(U ^ (d - 1) * U') 0 0, hh (by rw [map_pow, h4, hζ, map_one]), Matrix.map_injective hh ?_⟩
    change U'.map h = Matrix.map _ h
    rw [map_smul_eq, h4, h3]
  · rw [map_zero, ← h2 hs, ← hm]
    exact map_sum h _ _

variable {k : Type} [Field k] (ρ : O →+* k)

theorem trace_ne_zero (hn : n + 1 = d ^ g) (hk : (d : k) ≠ 0) : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k).trace ≠ 0 := by
  rw [trace_one, Fintype.card_fin, hn, Nat.cast_pow]
  exact pow_ne_zero _ hk

theorem map_trace (A : Matrix (Fin (n + 1)) (Fin (n + 1)) O) : (ρ.mapMatrix A).trace = ρ A.trace := by
  simp [Matrix.trace]

theorem eq_of_reduction [IsDomain O] (hT : LTrace) (hd : 0 < d) (hn : n + 1 = d ^ g) (hh : Function.Injective h) (hk : (d : k) ≠ 0)
    {a a' : HomologyBasisIndex g → ℤ} {U U' : Matrix (Fin (n + 1)) (Fin (n + 1)) O} (hU : IsHeis F a (U.map h)) (hU' : IsHeis F a' (U'.map h))
    (he : ρ.mapMatrix U = ρ.mapMatrix U') : U = U' := by
  obtain ⟨h1, h2⟩ := orth hT hd hn hh hU hU'
  have h3 : ρ.mapMatrix (U ^ (d - 1) * U') = 1 := by rw [map_mul, ← he, ← map_mul, pow_pred_mul hd hh hU, map_one]
  by_cases hs : ∃ s, a - a' = d • s
  · obtain ⟨ζ, hζ, h4⟩ := h1 hs
    have h5 : ρ ζ = 1 := by
      rw [h4, Matrix.mul_smul, pow_pred_mul hd hh hU] at h3
      simpa using congrFun (congrFun h3 0) 0
    have h6 := geom_sum_mul ζ d
    rw [hζ, sub_self, mul_eq_zero, sub_eq_zero] at h6
    rcases h6 with h6 | h6
    · have := congrArg ρ h6
      simp only [map_sum, map_pow, h5, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, map_zero] at this
      exact absurd this hk
    · rw [h4, h6, one_smul]
  · refine absurd ?_ (trace_ne_zero hn hk)
    rw [← h3, map_trace, h2 hs, map_zero]

theorem exists_basis {N : ℕ} {A : Type} [Fintype A] (hA : Fintype.card A = N * N) (V W : A → Matrix (Fin N) (Fin N) k)
    (h₁ : ∀ a, (W a * V a).trace ≠ 0) (h₂ : ∀ a b, b ≠ a → (W a * V b).trace = 0) {P : Fin N → k} {i₀ : Fin N} (hP : P i₀ = 1) :
    ∃ c : Fin N → A, (Matrix.of fun i j => (V (c j) *ᵥ P) i).det ≠ 0 := by
  have hV : LinearIndependent k V := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have h3 := congrArg (fun B => (W a * B).trace) hc
    simp only [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, Matrix.mul_zero, trace_zero, smul_eq_mul] at h3
    rw [sum_eq_single a (fun b _ hb => by rw [h₂ a b hb, mul_zero]) (fun h => absurd (mem_univ a) h)] at h3
    exact (mul_eq_zero.1 h3).resolve_right (h₁ a)
  have h4 := hV.span_eq_top_of_card_eq_finrank' (by simp [hA, Module.finrank_matrix])
  have h5 : Submodule.span k (Set.range fun a => V a *ᵥ P) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have h6 : vecMulVec y (Pi.single i₀ 1) ∈ Submodule.span k (Set.range V) := h4 ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 h6
    refine (Submodule.mem_span_range_iff_exists_fun k).2 ⟨c, ?_⟩
    have h7 := congrArg (· *ᵥ P) hc
    simp only [sum_mulVec, smul_mulVec] at h7
    rw [h7]
    funext i
    simp [mulVec, dotProduct, vecMulVec_apply, Pi.single_apply, hP]
  obtain ⟨κ, c, -, h8, h9⟩ := exists_linearIndependent' k fun a => V a *ᵥ P
  let e := (Pi.basisFun k (Fin N)).indexEquiv (Module.Basis.mk h9 (h8.trans h5).ge)
  refine ⟨c ∘ e, IsUnit.ne_zero ?_⟩
  rw [← isUnit_iff_isUnit_det, ← linearIndependent_cols_iff_isUnit]
  exact h9.comp e e.injective

theorem eq_of_sub {a b : HomologyBasisIndex g → Fin d} (hs : ∃ s : HomologyBasisIndex g → ℤ, ((fun i => ((a i : ℕ) : ℤ)) - fun i => ((b i : ℕ) : ℤ)) = d • s) :
    b = a := by
  obtain ⟨s, hs⟩ := hs
  funext i
  have h1 : ((a i : ℕ) : ℤ) - (b i : ℕ) = d * s i := by simpa using congrFun hs i
  have h2 := Int.eq_zero_of_abs_lt_dvd ⟨_, h1⟩ (by have := (a i).2; have := (b i).2; rw [abs_lt]; omega)
  exact Fin.ext (by omega)

theorem exists_sub (hd : 0 < d) (b : HomologyBasisIndex g → ℤ) : ∃ a : HomologyBasisIndex g → Fin d, ∃ s : HomologyBasisIndex g → ℤ, (fun i => ((a i : ℕ) : ℤ)) - b = d • s := by
  have h0 : (0 : ℤ) < d := by exact_mod_cast hd
  refine ⟨fun i => ⟨(b i % d).toNat, ?_⟩, fun i => -(b i / d), funext fun i => ?_⟩
  · have := Int.emod_lt_of_pos (b i) h0
    omega
  · have h1 := Int.toNat_of_nonneg (Int.emod_nonneg (b i) h0.ne')
    have h2 := Int.emod_add_mul_ediv (b i) d
    simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, h1]
    linarith

theorem exists_scale (hT : LTrace) (hd : 0 < d) (hn : n + 1 = d ^ g) {O : ValuationSubring Qbar} {h : O →+* ℂ}
    {a : HomologyBasisIndex g → ℤ} {U : Matrix (Fin (n + 1)) (Fin (n + 1)) O} (hU : IsUnit U)
    (hw : ∀ w, Same (F.θ (w + rat F.Ω fun i => a i / d)) (U.map h *ᵥ F.θ w)) :
    ∃ V : Matrix (Fin (n + 1)) (Fin (n + 1)) O, IsHeis F a (V.map h) := by
  obtain ⟨c, hc⟩ := (hT g n d F hd hn).1 a _ hw
  obtain ⟨B, hB⟩ := (hU.pow d).exists_right_inv
  have h1 : c * h (B 0 0) = 1 := by
    have := congrArg h.mapMatrix hB
    rw [map_mul, map_pow, map_one, RingHom.mapMatrix_apply, hc, Matrix.smul_mul, Matrix.one_mul] at this
    simpa using congrFun (congrFun this 0) 0
  obtain ⟨l, hl⟩ := (BasisAux.splits O (monic_X_pow_sub_C (B 0 0) hd.ne')).exists_eval_eq_zero (by
    rw [degree_X_pow_sub_C hd]
    exact_mod_cast hd.ne')
  have h2 : l ^ d = B 0 0 := by simpa [sub_eq_zero] using hl
  have h3 : h l ^ d * c = 1 := by rw [← map_pow, h2, mul_comm, h1]
  refine ⟨l • U, ?_⟩
  rw [map_smul_eq]
  refine ⟨by rw [_root_.smul_pow, hc, smul_smul, h3, one_smul], fun w => same_smul (hw w) fun h0 => ?_⟩
  rw [h0, zero_pow hd.ne', zero_mul] at h3
  exact zero_ne_one h3

theorem root_le {v : AbsoluteValue Qbar ℝ} {ζ : Qbar} (hζ : Root ζ) : v ζ ≤ 1 := by
  rcases hζ with rfl | ⟨r, hr, h⟩
  · simp
  · rw [← pow_le_one_iff_of_nonneg (v.nonneg ζ) hr.ne', ← map_pow, h, map_one]

theorem root_map (e : Qbar →+* ℂ) {ζ : Qbar} (hζ : Root ζ) : Root (e ζ) := by
  rcases hζ with rfl | ⟨r, hr, h⟩
  · exact Or.inl (map_zero e)
  · exact Or.inr ⟨r, hr, by rw [← map_pow, h, map_one]⟩

end RigidAux

open BasisAux RigidAux in
theorem lRigid (hT : LTrace) (hC : ComplexAutomorphismExtension) : LRigid := by
  classical
  intro ℓ _ g d X Φ hA hL
  obtain ⟨M, hM⟩ := lBasis (X.n + 1) (d * Fintype.card (HomologyBasisIndex g → Fin d))
  refine ⟨M, fun p v x e z P hat ⟨i₀, hi₀⟩ hP hfix => ?_⟩
  have hd : 0 < d := lt_of_lt_of_le two_pos Φ.two
  have hn := Φ.card
  obtain ⟨O, k, _, _, _, ρ, hO, hρ, hs⟩ := exists_reduction hat.prime
  have hk : (d : k) ≠ 0 := fun h => hat.coprime (((CharP.cast_eq_zero_iff k p d).1 h).mul_left 2)
  have hh : Function.Injective (e.comp O.subtype) := e.injective.comp O.subtype_injective
  have hV (a : HomologyBasisIndex g → Fin d) : ∃ V : Matrix (Fin (X.n + 1)) (Fin (X.n + 1)) O,
      IsHeis (Φ.fr z) (fun i => ((a i : ℕ) : ℤ)) (V.map (e.comp O.subtype)) := by
    obtain ⟨U, hU, hw⟩ := hL O x e z (fun i => ((a i : ℕ) : ℤ)) hat.eq fun i => (hO _).2 (hat.integral i)
    exact exists_scale hT hd hn hU hw
  choose V hV using hV
  lift P to Fin (X.n + 1) → O using fun i => (hO _).2 (hP i)
  let S : Finset (Fin (X.n + 1) → Qbar) :=
    ((nthRoots d (1 : O)).toFinset ×ˢ (univ : Finset (HomologyBasisIndex g → Fin d))).image fun m i => ((m.1 • V m.2) *ᵥ P) i
  have hS (Q) : Q ∈ S ↔ ∃ (a : HomologyBasisIndex g → ℤ) (U : Matrix (Fin (X.n + 1)) (Fin (X.n + 1)) O),
      IsHeis (Φ.fr z) a (U.map (e.comp O.subtype)) ∧ Q = fun i => ((U *ᵥ P) i : Qbar) := by
    rw [mem_image]
    constructor
    · rintro ⟨m, hm, rfl⟩
      rw [mem_product, Multiset.mem_toFinset, mem_nthRoots hd] at hm
      exact ⟨_, _, isHeis_smul hd (hV m.2) hm.1, rfl⟩
    · rintro ⟨b, U, hU, rfl⟩
      obtain ⟨a, ha⟩ := exists_sub hd b
      obtain ⟨ζ, hζ, rfl⟩ := (orth hT hd hn hh (hV a) hU).1 ha
      refine ⟨(ζ, a), ?_, rfl⟩
      rw [mem_product, Multiset.mem_toFinset, mem_nthRoots hd]
      exact ⟨hζ, mem_univ _⟩
  have hcard : S.card ≤ d * Fintype.card (HomologyBasisIndex g → Fin d) := by
    refine card_image_le.trans ?_
    rw [card_product, card_univ]
    exact Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans (card_nthRoots _ _))
  have hint : ∀ Q ∈ S, ∀ i, v (Q i) ≤ 1 := by
    intro Q hQ i
    obtain ⟨a, U, -, rfl⟩ := (hS Q).1 hQ
    exact (hO _).1 ((U *ᵥ P) i).2
  have hσ (σ) (hσ : IsFrob v p σ) (a) (U : Matrix (Fin (X.n + 1)) (Fin (X.n + 1)) O)
      (hU : IsHeis (Φ.fr z) a (U.map (e.comp O.subtype))) : ∃ (b : HomologyBasisIndex g → ℤ) (U' : Matrix (Fin (X.n + 1)) (Fin (X.n + 1)) O),
      IsHeis (Φ.fr z) b (U'.map (e.comp O.subtype)) ∧ (σ ∘ fun i => ((U *ᵥ P) i : Qbar)) = (fun i => ((U' *ᵥ P) i : Qbar)) ∧
        ∀ i j, ρ (U' i j) = ρ (U i j) ^ p := by
    obtain ⟨s, hs1, hs2⟩ := hs σ hσ
    obtain ⟨τ, hτ⟩ := hC.1 e (e.comp (σ : Qbar →+* Qbar))
    have hz : z.1 = τ ∘ z.1 := by
      rw [hat.eq]
      funext i
      exact ((hτ (x i)).trans (congrArg e (congrFun (hat.fixed σ hσ) i))).symm
    obtain ⟨t, h1, h2, h3, -⟩ := hA.1 τ z z hz
    obtain ⟨b, hb⟩ := isHeis_conj _ hd τ h1 h2 h3 hU
    have h4 : (U.map (e.comp O.subtype)).map τ = (U.map s).map (e.comp O.subtype) :=
      Matrix.ext fun i j => (hτ _).trans (congrArg e (hs1 _).symm)
    have h5 : s ∘ P = P := funext fun i => Subtype.ext ((hs1 _).trans (congrFun (hfix σ hσ) i))
    refine ⟨b, U.map s, h4 ▸ hb, funext fun i => ?_, fun i j => hs2 _⟩
    refine (hs1 _).symm.trans (congrArg Subtype.val ?_)
    rw [RingHom.map_mulVec, h5]
  obtain ⟨c, hc⟩ := exists_basis (N := X.n + 1) (A := HomologyBasisIndex g → Fin d) (by simp [hn, pow_add]) (fun a => ρ.mapMatrix (V a))
    (fun a => ρ.mapMatrix (V a ^ (d - 1)))
    (fun a => by
      rw [← map_mul, pow_pred_mul hd hh (hV a), map_one]
      exact trace_ne_zero hn hk)
    (fun a b hab => by
      rw [← map_mul, map_trace, (orth hT hd hn hh (hV a) (hV b)).2 fun h => hab (eq_of_sub h), map_zero])
    (P := ρ ∘ P) (i₀ := i₀) (by rw [Function.comp_apply, show P i₀ = 1 from Subtype.ext hi₀, map_one])
  obtain ⟨Γ, h1, h2, h3⟩ := hM p v S (O.subtype.mapMatrix (Matrix.of fun i j => (V (c j) *ᵥ P) i)) hat.prime hcard hint
    (fun σ σ' h h' Q hQ => by
      obtain ⟨a, U, hU, rfl⟩ := (hS Q).1 hQ
      obtain ⟨b, U₁, e1, e2, e3⟩ := hσ σ h a U hU
      obtain ⟨b', U₂, f1, f2, f3⟩ := hσ σ' h' a U hU
      refine ⟨(hS _).2 ⟨b, U₁, e1, e2⟩, ?_⟩
      rw [e2, f2, eq_of_reduction ρ hT hd hn hh hk e1 f1 (Matrix.ext fun i j => (e3 i j).trans (f3 i j).symm)])
    (fun j => (hS _).2 ⟨_, _, hV (c j), rfl⟩)
    (by
      rw [← RingHom.map_det]
      refine (hρ _).1 ?_
      rw [RingHom.map_det]
      refine fun h => hc (Eq.trans (congrArg Matrix.det (Matrix.ext fun i j => ?_)) h)
      exact (RingHom.map_mulVec ρ (V (c j)) P i).symm)
  refine ⟨Γ, fun i j => ?_, h1, h2, fun j => ?_⟩
  · obtain ⟨ζ, Q, h4, h5⟩ := h3 j
    have h6 : Γ i j = ∑ m, ζ m * Q m i := by simpa [Finset.sum_apply] using congrFun h5 i
    rw [← hO, h6]
    exact sum_mem fun m _ => mul_mem ((hO _).2 (root_le (h4 m).1)) ((hO _).2 (hint _ (h4 m).2 i))
  · obtain ⟨ζ, Q, h4, h5⟩ := h3 j
    choose a U hU hQ using fun m => (hS _).1 (h4 m).2
    refine ⟨fun m => e (ζ m), a, fun m => (U m).map (e.comp O.subtype), fun m => ⟨root_map e (h4 m).1, hU m⟩, funext fun i => ?_⟩
    have h6 : Γ i j = ∑ m, ζ m * Q m i := by simpa [Finset.sum_apply] using congrFun h5 i
    rw [transpose_apply, Matrix.map_apply, h6, map_sum, Finset.sum_apply]
    refine sum_congr rfl fun m _ => ?_
    rw [map_mul, hQ m, Pi.smul_apply, smul_eq_mul]
    exact congrArg _ (RingHom.map_mulVec (e.comp O.subtype) (U m) P i)

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
