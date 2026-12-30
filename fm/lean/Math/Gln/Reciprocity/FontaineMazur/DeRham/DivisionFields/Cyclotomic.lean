import Gln.Reciprocity.FontaineMazur.DeRham.SmallLoss.Main
import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Main
import Gln.Reciprocity.FontaineMazur.DeRham.DivisionFields.Discriminants
import Gln.Reciprocity.FontaineMazur.DeRham.TatePeriod.Main
import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Submodularity

noncomputable section

open Real NumberField IsCyclotomicExtension.Rat FontaineMazurTheory.Transfer FontaineMazurTheory.Traces.Galois

namespace FontaineMazurTheory.DeRham.Cyclotomic

section

variable (k : ℕ) [NeZero k] (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {k} ℚ F] {p : ℕ}

theorem discr_dvd : (NumberField.discr F).natAbs ∣ k ^ k.totient := by
  rw [natAbs_discr k F]
  exact Nat.div_dvd_of_dvd (Nat.prod_primeFactors_pow_totient_ediv_dvd (NeZero.pos k))

theorem dvd_of_mem_ramified (h : p ∈ Primes.ramified F) : p.Prime ∧ p ∣ k :=
  have prime := Nat.prime_of_mem_primeFactors h
  ⟨prime, prime.dvd_of_dvd_pow ((Nat.dvd_of_mem_primeFactors h).trans (discr_dvd k F))⟩

theorem not_mem_ramified (cop : p.Coprime k) : p ∉ Primes.ramified F := fun h =>
  have ⟨prime, dvd⟩ := dvd_of_mem_ramified k F h
  (Nat.Prime.coprime_iff_not_dvd prime).1 cop dvd

theorem logRootDiscr_le : logRootDiscr F ≤ Real.log k := by
  have pos : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos k)
  rw [logRootDiscr, IsCyclotomicExtension.Rat.finrank k F, div_le_iff₀' pos, ← Real.log_pow]
  refine log_le_log (abs_pos.2 (by exact_mod_cast discr_ne_zero F)) ?_
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast Nat.le_of_dvd (pow_pos (NeZero.pos k) _) (discr_dvd k F)

theorem eq_of_law_pos (cop : p.Coprime k) {g : Gal(F/ℚ)} (h : 0 < Primes.law F p g) :
    galEquivZMod k F g = (ZMod.unitOfCoprime p cop)⁻¹ := by
  obtain ⟨𝔭, char, acts⟩ := Primes.law_pos_iff.1 h
  have hζ := (IsCyclotomicExtension.zeta_spec k ℚ F).toInteger_isPrimitiveRoot
  have mem : (p : 𝓞 F) ∈ 𝔭.asIdeal := by rw [IsDedekindDomain.HeightOneSpectrum.natCast_mem_iff, char]
  have dvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 mem)
  rw [Ideal.absNorm_span_natCast] at dvd
  have : NeZero 𝔭.asIdeal := ⟨𝔭.ne_bot⟩
  have h₀ := hζ.idealQuotient_mk (I := 𝔭.asIdeal) (by simpa using 𝔭.isPrime.ne_top) ((cop.pow_left _).coprime_dvd_left dvd)
  have e := Ideal.Quotient.eq.2 (acts (IsCyclotomicExtension.zeta_spec k ℚ F).toInteger)
  rw [galEquivZMod_smul_of_pow_eq k _ _ hζ.pow_eq_one, map_pow, map_pow, (h₀.isOfFinOrder (NeZero.ne _)).pow_inj_mod,
    ← h₀.eq_orderOf, ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val, map_inv] at e
  exact inv_eq_iff_eq_inv.1 (Units.ext e)

theorem places_eq_zero {Λ : DepthSpace} {P : PrimeDepths Λ} (V : PlaceDepths P (Primes.ramified F) (Primes.law F))
    (prime : p.Prime) (cop : p.Coprime k) {g : Gal(F/ℚ)} (ne : galEquivZMod k F g ≠ (ZMod.unitOfCoprime p cop)⁻¹) : V p g = 0 := by
  by_contra h
  have := size_pos ((V.nonneg p g).lt_of_ne' h)
  rw [V.size_eq prime (not_mem_ramified k F cop)] at this
  exact ne (eq_of_law_pos k F cop (pos_of_mul_pos_right this (log_natCast_nonneg p)))

end

theorem discrExponent_le {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] {ℓ : ℕ} {γ : ℝ} (prime : ℓ.Prime)
    (le : logRootDiscr F ≤ γ) : discrExponent F ℓ ≤ 2 * γ := by
  have half : 1 / 2 ≤ Real.log ℓ := by
    linarith [log_two_gt_d9, log_le_log two_pos (by exact_mod_cast prime.two_le : (2 : ℝ) ≤ ℓ)]
  linarith [discrExponent_mul_log_le F prime, mul_le_mul_of_nonneg_left half (discrExponent_nonneg F ℓ)]

theorem exists_fibres_and_loss : ∃ C C' : ℕ, ∀ {Λ : DepthSpace} {G : Ground Λ} [Registers G] {V : FontaineMazurTheory.Places Λ} {ℓ : ℕ}
    {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] {σ : F →+* _} (D : FieldLoss G ℓ V σ) {γ : ℝ}, ℓ.Prime → 2 ≤ γ →
    (∀ p ∈ Primes.ramified F, (p : ℝ) ≤ γ) → logRootDiscr F ≤ γ →
    Fibres.HasFibres (V.field σ).galois G.toBundle C γ ∧ Tate.LosesNothing (V.field σ).galois D.L C' γ := by
  obtain ⟨C, fibres⟩ := exists_hasFibres_of_galois
  obtain ⟨C', nothing⟩ := NoLoss.exists_losesNothing
  refine ⟨C, C', ?_⟩
  intro Λ G _ V ℓ F _ _ _ σ D γ prime two ramified le
  have curve : G.HasCurve (V.field σ).galois.toPlaces D.Q := (D.curves 1 one_pos).imp fun _ h => h.1
  have small := discrExponent_le prime le
  exact ⟨fibres curve two ramified le, nothing curve prime
    (fun d hd => ⟨_, _, G.tensor, (D.curves d hd).imp fun _ h => ⟨h.1, h.2.1⟩⟩) D.L.isEnergy two ramified le
    ⟨discrExponent_nonneg F ℓ, by linarith⟩ (by linarith)⟩

def AreLosses {Λ : DepthSpace} {G : Ground Λ} [Registers G] (V : FontaineMazurTheory.Places Λ) (ℓ : ℕ)
    (loss : ∀ k : ℕ, ((ZMod k)ˣ → RealFiltration G.Sub) → ℝ) : Prop :=
  ∀ (k : ℕ) [NeZero k], ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F) (_ : IsCyclotomicExtension {k} ℚ F)
    (σ : F →+* _) (D : FieldLoss G ℓ V σ), loss k = fun y => D.L fun γ => y (galEquivZMod k F γ)

theorem AreLosses.exists_hasTate {Λ : DepthSpace} {G : Ground Λ} [Registers G] {V : FontaineMazurTheory.Places Λ} {ℓ : ℕ} [prime : Fact ℓ.Prime]
    {loss} (h : AreLosses (G := G) V ℓ loss) (ι : Type) [Fintype ι] (w : ℕ) : ∃ C, Tate.HasTate V.primes ℓ loss ι w C := by
  obtain ⟨C, C', both⟩ := exists_fibres_and_loss
  refine (Tate.eventually_hasTate (C := C + C' + 20) (fun k pos => ?_) ι w).exists
  have : NeZero k := ⟨pos.ne'⟩
  obtain ⟨F, _, _, _, _, σ, D, eq⟩ := h k
  have le {γ} (b : Tate.Bounds k γ) : logRootDiscr F ≤ γ := by linarith [logRootDiscr_le k F, b.log_le, log_natCast_nonneg k]
  have facts {γ} (b : Tate.Bounds k γ) :=
    both D prime.out b.two_le (fun p hp => (dvd_of_mem_ramified k F hp).elim (b.prime_le p)) (le b)
  refine ⟨Gal(F/ℚ), inferInstance, inferInstance, _, _, (V.field σ).galois, (galEquivZMod k F).toMonoidHom, D.L,
    ⟨fun p hp cop => ⟨not_mem_ramified k F cop, (galEquivZMod k F).symm (ZMod.unitOfCoprime p cop)⁻¹,
      by rw [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, inv_inv, ZMod.coe_unitOfCoprime],
      fun g ne => places_eq_zero k F _ hp cop fun e => ne ((MulEquiv.eq_symm_apply _).2 e)⟩,
    fun b => Tate.hasFibres_of_const_le (facts b).1 (by omega) b.two_le, fun _ _ b => (facts b).2.of_const_le (by omega), ?_⟩, eq⟩
  intro _ γ b y y' a ε ha bounded near
  have ε0 : 0 ≤ ε := dist_nonneg.trans (near 1)
  refine sub_le_iff_le_add'.1 ((le_abs_self _).trans ((D.L.abs_sub_le ha bounded near).trans ?_))
  gcongr ?_ * _ * _
  have := b.two_le
  push_cast
  linarith [discrExponent_le prime.out (le b), (by positivity : 0 ≤ ((C : ℝ) + C') * γ)]

structure GaloisField where
  F : Type
  [field : Field F]
  [numberField : NumberField F]
  [isGalois : IsGalois ℚ F]

attribute [local instance] GaloisField.field GaloisField.numberField GaloisField.isGalois

theorem exists_field (k : ℕ) [NeZero k] : ∃ K : GaloisField, IsCyclotomicExtension {k} ℚ K.F := by
  have h : IsCyclotomicExtension {k} ℚ (CyclotomicField k ℚ) := by
    convert CyclotomicField.isCyclotomicExtension k ℚ <;> first | rfl | exact Subsingleton.elim _ _
  have := h.isGalois
  exact ⟨⟨CyclotomicField k ℚ⟩, h⟩

theorem exists_ground {ℓ : ℕ} (prime : ℓ.Prime) (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, IsGalois ℚ (F n)] :
    ∃ (Λ : DepthSpace) (G : Ground Λ) (V : FontaineMazurTheory.Places Λ) (_ : Registers G) (models : _)
      (_ : ∀ n, Σ σ : F n →+* _, FieldLoss G ℓ V σ) (loss : _), HasAllLines G V models ∧ AreLosses (G := G) V ℓ loss := by
  choose K hK using fun k : ℕ => exists_field (k + 1)
  let fields : ℕ ⊕ ℕ → GaloisField := Sum.elim (fun n => ⟨F n⟩) K
  obtain ⟨Λ, G, V, _, models, lines, losses⟩ := exists_lossGround prime (fun i => (fields i).F)
    fun i => (IsAlgClosed.lift (R := ℚ) (S := (fields i).F) (M := AlgebraicClosure ℚ)).toRingHom
  have D (k) : Σ σ : (K k).F →+* _, FieldLoss G ℓ V σ := ⟨_, (losses (.inr k)).some⟩
  refine ⟨Λ, G, V, _, models, fun n => ⟨_, (losses (.inl n)).some⟩,
    fun | 0 => 0 | k + 1 => fun y => (D k).2.L fun γ => y (galEquivZMod (k + 1) (K k).F γ), lines, ?_⟩
  rintro (_ | k) ne
  exacts [(ne.1 rfl).elim, ⟨(K k).F, _, _, _, hK k, _, (D k).2, rfl⟩]

end FontaineMazurTheory.DeRham.Cyclotomic
