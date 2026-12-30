import Gln.Reciprocity.FontaineMazur.Local.Infinity.Sign.VanishingTrace
import Gln.Reciprocity.FontaineMazur.Local.Infinity.RepresentationFamily
import Gln.Reciprocity.FontaineMazur.Local.Lattice.Shape.RationalRepresentation
import Gln.Reciprocity.FontaineMazur.Local.Monodromy.Induction
import Gln.Reciprocity.FontaineMazur.Character.Means

open MeasureTheory NumberField Filter FontaineMazurTheory.Character

namespace FontaineMazurTheory.Local

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {Λ : DepthSpace}
  {G : Ground Λ} [Registers G] {T : Tower K Ω G} {ℓ : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ →+* ℂ} {bad : Finset ℕ} {w r : ℕ}
  {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {U : K → Matrix (Fin r) (Fin r) ℂ}

namespace Infinity.Sign

open Real FontaineMazurTheory.Fine FontaineMazurTheory.Local.Lattice

variable {e : Ω →+* ℂ} {c : Gal(Ω/ℚ)}

theorem exists_precision {u : ℝ} (pos : 0 < u) : ∃ (M : ℕ → ℕ) (_ : ∀ k, NeZero (M k)), (levels.Moderate fun k => ZMod (M k)) ∧
    (BoundedPrimes fun k => ZMod (M k)) ∧ (∀ k : ℕ, 2 * log (M k) ≤ k * u) ∧ levels.Small fun k => |2 * log (M k) - k * u| := by
  let m (k : ℕ) := ⌊k * u / (2 * log 2)⌋₊
  have eq k : log (2 ^ m k : ℕ) = m k * log 2 := by simp
  have le (k : ℕ) : m k * (2 * log 2) ≤ k * u := (le_div_iff₀ (by positivity)).1 (Nat.floor_le (by positivity))
  have lt (k : ℕ) : k * u < (m k + 1) * (2 * log 2) := (div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one _)
  refine ⟨fun k => 2 ^ m k, fun _ => inferInstance, ⟨fun _ => inferInstance, levels.bounded_of_le (u / 2) fun k => ?_⟩,
    .of_dvd (A := fun _ => Bool) inferInstance fun k => ⟨m k, by simp⟩, fun k => by linarith [eq k, le k],
    (levels.small_const (2 * log 2)).mono fun k => abs_le.2 ⟨by linarith [eq k, lt k], by linarith [eq k, le k, lt k]⟩⟩
  change _ ≤ u / 2 * (k : ℝ)
  rw [Nat.card_zmod]; linarith [eq k, le k]

theorem exists_isSigned [NeZero r] {B : AdicBase ℓ} {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic} (h : IsIntegralForm B bad w R)
    (hU : T.Realises σ ⊤ w (fun g => B.toCl (R g).trace) U) (conductor : T.LogConductor) {ι} (emb : B.embedding ι = σ.comp B.j)
    {M : ℕ → ℕ} [∀ k, NeZero (M k)] [levels.Moderate fun k => ZMod (M k)] [BoundedPrimes fun k => ZMod (M k)]
    (fit : ∀ k : ℕ, 2 * log (M k) ≤ k * B.unit) (hc : ComplexEmbedding.IsConj e c) :
    ∃ m : ℤ, B.toCl (R c).trace = m ∧ ∃ F : Family T M ⊤, IsSigned F (w / 2) B.unit (r * m) fun a => r * (U a).trace := by
  have factors d (hd : d ∈ Groups.conjugations Ω) (ε : ℤˣ) : ∃ (n : ℕ) (P : Matrix (Fin r) (Fin n) B.Adic) (Q : Matrix (Fin n) (Fin r) B.Adic),
      1 + ε.val • R d = P * Q ∧ r + ε.val * B.toCl (R c).trace = n + n := by
    have sq : R d * R d = 1 := by
      obtain ⟨_, k⟩ := hd
      rw [← map_mul, show d * d = 1 from AlgEquiv.ext (ComplexEmbedding.isConj_apply_apply k), map_one]
    obtain ⟨n, P, Q, eq, tr⟩ := exists_factors (X := 1 + ε.val • R d) <| by
      simp only [add_mul, mul_add, smul_mul_smul_comm, sq, Int.units_coe_mul_self, one_smul, one_mul, mul_one]; abel
    obtain ⟨γ, rfl⟩ := (Groups.conjugations_eq hc).le hd
    rw [Matrix.trace_add, Matrix.trace_smul, map_mul, Matrix.trace_mul_comm, ← map_mul, mul_inv_cancel_left] at tr
    exact ⟨n, P, Q, eq, by simpa using congrArg B.toCl tr⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, B.toCl (R c).trace = m :=
    have ⟨n, _, _, _, tr⟩ := factors c ⟨e, hc⟩ 1
    ⟨n + n - r, by simp [← tr]⟩
  obtain ⟨far⟩ := h.nonempty_far_real hU conductor emb
  have one : U 1 = 1 := (h.realRep hU).real_one
  have mul a b : U (a * b) = U a * U b := hU.map_mul trivial trivial
  have star a : (U a).conjTranspose = U a⁻¹ := left_inv_eq_right_inv (hU.unitary (a := a) trivial).1 (by rw [← mul, mul_inv_cancel, one])
  refine ⟨m, hm, .ofFar far fit (show 0 ≤ (w / 2 : ℝ) by positivity) le_rfl, fun E z adic real => ?_,
    ⟨fun a => .blockDiagonal fun _ => U a, ⟨?_, by simp [star], fun _ => by simp [mul]⟩, 
      fun g => Matrix.blockDiagonal_smul (exp (w / 2 * g.u) : ℂ) fun _ : Fin r => U g.sheet,
      fun a _ => (Matrix.trace_blockDiagonal fun _ : Fin r => U a).trans (by simp)⟩, fun d hd ε k => ?_⟩
  · refine E.map_injective (f := fun k => (AddMonoidHom.fst _ _).prod
      ((Family.ofFar far fit (show 0 ≤ (w / 2 : ℝ) by positivity) le_rfl).coords k))
      (fun k a b e => Prod.ext (Prod.ext_iff.1 e).1 (Matrix.ext fun i j => congrFun (Prod.ext_iff.1 e).2 (i, j))) ?_
    rw [map_zero, E.prod_map, E.pair_eq_zero]
    exact ⟨adic, (coords_eq_zero _ E z).2 (funext real)⟩
  · rw [one, ← Pi.one_def, Matrix.blockDiagonal_one]
    exact fun i j => ⟨fun e => e ▸ Matrix.one_apply_eq _, Matrix.one_apply_ne⟩
  obtain ⟨n, P, Q, eq, tr⟩ := factors d hd ε
  have tr : (r + ε.val * m : ℝ) = n + n := by rw [hm] at tr; exact_mod_cast tr
  let f : B.Adic →+* Res B.toBase k := Ideal.Quotient.mk _
  have le : Nat.card (Set.range fun a : Matrix (Fin r) (Fin r) (Res B.toBase k) => a + ε.val • (f.mapMatrix (R d) * a)) ≤
      Nat.card (Fin n → Fin r → Res B.toBase k) :=
    (Nat.card_mono (Set.toFinite _) (Set.range_subset_iff.2 fun a => by
      refine ⟨Q.map f * a, ?_⟩
      beta_reduce
      rw [← Matrix.mul_assoc, ← Matrix.map_mul, ← eq, ← f.mapMatrix_apply, map_add, map_one, map_zsmul, add_mul, one_mul, smul_mul_assoc])).trans
      (Finite.card_range_le fun b : Matrix (Fin n) (Fin r) (Res B.toBase k) => P.map f * b)
  refine (mul_le_mul_of_nonneg_left (Scale.log_natCast_mono le) zero_le_two).trans_eq ?_
  simp only [Nat.card_fun, Nat.card_prod, Nat.card_fin, Nat.cast_pow, Nat.cast_mul, log_pow, log_card_res]
  linear_combination -(r * (k * B.unit)) * tr

theorem eventually_form (ar : IsArithmetic bad ⊤ w τ) (irr : IsIrreducibleTrace ⊤ τ) (rank : τ 1 = r) :
    NeZero r ∧ ∀ᶠ B in largeBases ℓ, ∃ R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic, IsIntegralForm B bad w R ∧ τ = fun g => B.toCl (R g).trace := by
  obtain ⟨n, pos, ρ, span, rfl⟩ : ∃ n > 0, ∃ ρ : Gal(Ω/ℚ) →* Matrix (Fin n) (Fin n) (PadicAlgCl ℓ),
      Submodule.span (PadicAlgCl ℓ) (Set.range ρ) = ⊤ ∧ τ = fun g => (ρ g).trace :=
    have ⟨n, pos, ρ, span, eq⟩ := irr.exists_rep
    ⟨n, pos, ρ.comp (Subgroup.topEquiv (G := Gal(Ω/ℚ))).symm.toMonoidHom, by rwa [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, EquivLike.range_comp],
      funext fun g => by exact eq ⟨g, trivial⟩⟩
  obtain rfl : n = r := by simpa using rank
  obtain ⟨P, h⟩ := exists_isIntegralForm ρ (Monodromy.continuous_of_trace span ar.continuous) span ar
  exact ⟨⟨pos.ne'⟩, h.mono fun B ⟨R, form, eq⟩ => ⟨R, form, funext fun g => by rw [AddMonoidHom.map_trace B.toCl, eq, Matrix.trace_units_conj]⟩⟩

theorem inverseCyclotomic_conjugation (hc : ComplexEmbedding.IsConj e c) : inverseCyclotomic Ω ℓ c = -1 := by
  have : cyclotomicCharacter Ω ℓ (MulSemiringAction.toRingAut Gal(Ω/ℚ) Ω c) = -1 := Units.ext <| PadicInt.ext_of_toZModPow.1 fun n => by
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (ℓ ^ n)
    have one : MulSemiringAction.toRingAut Gal(Ω/ℚ) Ω c ζ * ζ = 1 := e.injective <| by
      change e (c ζ * ζ) = _
      rw [map_mul, hc.eq, Complex.star_def, Complex.conj_mul', (hζ.map_of_injective e.injective).norm'_eq_one (NeZero.ne _)]; simp
    rw [cyclotomicCharacter.spec ℓ _ ζ hζ.pow_eq_one, ← pow_succ, hζ.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff, Nat.cast_succ,
      ZMod.natCast_zmod_val] at one
    rw [eq_neg_of_add_eq_zero_left one]; simp
  change algebraMap ℤ_[ℓ] _ (cyclotomicCharacter Ω ℓ (MulSemiringAction.toRingAut Gal(Ω/ℚ) Ω c))⁻¹.val = _
  rw [this]; simp

variable (σ) in
theorem exists_tate (mem : ℓ ∈ T.bad) (hc : ComplexEmbedding.IsConj e c) (b : ℕ) : ∃ χ : Gal(Ω/ℚ) → PadicAlgCl ℓ, χ c = (-1) ^ b ∧
    IsArithmetic {ℓ} ⊤ (2 * b) χ ∧ IsIrreducibleTrace ⊤ χ ∧ T.Realises σ ⊤ (2 * b) χ (r := 1) fun _ => 1 := by
  have tate := isTate_inverseCyclotomic Ω ℓ
  refine ⟨⇑(inverseCyclotomic Ω ℓ) ^ b, by simp [inverseCyclotomic_conjugation hc], ?_, ?_,
    by simp, by simp, by simp, by simp, ⟨0, by simp⟩, fun v hp good κ i => ?_⟩
  · induction b with
    | zero => rw [pow_zero]; exact isArithmetic_trivial (by simp)
    | succ b ih => rw [pow_succ]; exact ih.mul tate.isArithmetic
  · exact isIrreducibleTrace_of_irreducible one_pos ((Matrix.scalar (Fin 1)).toMonoidHom.comp ((inverseCyclotomic Ω ℓ ^ b).comp (Subgroup.subtype ⊤)))
      (fun W _ => (is_simple_module_of_finrank_eq_one (K := PadicAlgCl ℓ) (by simp)).eq_bot_or_eq_top W)
      (by simp [Matrix.diagonal_pow]) (by simp [Matrix.diagonal_pow])
  have : inverseCyclotomic Ω ℓ (T.gal (κ⁻¹ * T.sheet v ^ i * κ)) = T.prime v ^ i := by
    rw [map_mul, map_mul, mul_comm, ← map_mul, ← map_mul, mul_inv_cancel_left, map_pow, map_pow,
      tate.apply ⟨hp, fun m => good (Finset.mem_singleton.1 m ▸ mem), T.isFrobenius v hp⟩]
  rw [Pi.pow_apply, this, mul_left_comm, pow_mul, ← Complex.ofReal_pow, sq_sqrt (Nat.cast_nonneg _), ← pow_mul]
  simp [hp.ne_zero]

theorem trace_eq (mem : ℓ ∈ T.bad) (hU : T.Realises σ ⊤ w τ U) (conductor : T.LogConductor) (ar : IsArithmetic bad ⊤ w τ)
    (irr : IsIrreducibleTrace ⊤ τ) {t : ℤ} (parity : Odd w → t = 0) (places : ∃ᵐ v, T.IsRealPlace v ∧ ∀ φ ∈ coset v, (U φ.sheet).trace = t)
    (hc : ComplexEmbedding.IsConj e c) : τ c = (-1) ^ (w / 2) * t := by
  obtain ⟨χ, value, ar', irr', hU'⟩ := exists_tate σ mem hc (w / 2)
  obtain ⟨_, large⟩ := eventually_form ar irr hU.rank_eq
  obtain ⟨B, ⟨ι, emb⟩, ⟨R, form, rfl⟩, R', form', rfl⟩ :=
    ((frequently_embedding σ).and_eventually (large.and (eventually_form ar' irr' hU'.rank_eq).2)).exists
  obtain ⟨M, _, _, _, fit, full⟩ := exists_precision B.unit_pos
  obtain ⟨m, hm, F, signed⟩ := exists_isSigned form hU conductor emb fit hc
  obtain ⟨m', hm', F', signed'⟩ := exists_isSigned form' hU' conductor emb fit hc
  obtain ⟨F, signed⟩ : ∃ F : Family T M ⊤, IsSigned F (w / 2) B.unit (r * (m - m' * t)) fun a => r * ((U a).trace - t) := by
    rcases w.even_or_odd with even | odd
    · rw [Nat.two_mul_div_two_of_even even] at signed'
      convert signed.exists_add_zsmul signed' (-(r * t)) using 3
      · simp; ring
      · ext; simp; ring
    · exact ⟨F, by simpa [parity odd] using signed⟩
  have zero := signed.eq_zero conductor B.unit_pos full (places.mono fun v h => ⟨h.1, fun φ m => by simp [h.2 φ m]⟩)
  rw [mul_eq_zero_iff_left (NeZero.ne _), sub_eq_zero] at zero
  simp only [← value, hm, hm']
  exact_mod_cast zero

end Infinity.Sign

theorem Tower.Realises.trace_conjugation (hU : T.Realises σ ⊤ w τ U) (conductor : T.LogConductor) (ar : IsArithmetic bad ⊤ w τ)
    (irr : IsIrreducibleTrace ⊤ τ) {t : ℤ} (parity : Odd w → t = 0)
    (places : ∃ᵐ v, T.IsRealPlace v ∧ ∀ φ ∈ localSet (T.kernel v), T.gal φ.sheet ≠ 1 → (U φ.sheet).trace = t)
    {e : Ω →+* ℂ} {c : Gal(Ω/ℚ)} (hc : ComplexEmbedding.IsConj e c) : σ (τ c) = Complex.I ^ w * t := by
  let T' : Tower K Ω G := { T with
    bad := insert ℓ T.bad
    jointCover N :=
      have ⟨K', g, s, law, f, V, Q, cover, sub, ker⟩ := T.jointCover N
      ⟨K', g, s, law, f, V, Q, cover, sub.trans (Finset.union_subset_union_left (Finset.subset_insert ..)), ker⟩ }
  rw [Infinity.Sign.trace_eq (T := T') (σ := σ) (U := U) (Finset.mem_insert_self ..)
    { hU with trace_eq v hp good := hU.trace_eq v hp (mt Finset.mem_insert_of_mem good) } conductor ar irr parity
    (places.mono fun v ⟨real, h⟩ => ⟨{ real with }, fun φ m => h φ m.1 m.2⟩) hc]
  obtain ⟨b, rfl | odd⟩ := w.even_or_odd'
  · simp [pow_mul]
  · simp [parity ⟨b, odd⟩]

end FontaineMazurTheory.Local
