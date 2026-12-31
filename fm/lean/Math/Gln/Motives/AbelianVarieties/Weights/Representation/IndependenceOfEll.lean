import Gln.Motives.AbelianVarieties.Weights.Representation.Semisimple
import Gln.Motives.AbelianVarieties.Weights.Representation.NewtonIdentities
import Gln.Motives.AbelianVarieties.Weights.NumberField.Main
import Gln.Motives.AbelianVarieties.Weights.Defs.PrimeSum
import Gln.Motives.AbelianVarieties.Weights.Purity.Defs
import Gln.Motives.AbelianVarieties.Weights.Examples.Basic

noncomputable section
namespace Weights.Rep
open Weights.Statement Weights.Field Filter Polynomial Module
open Motives.Galois (Coeff)

variable {ℓ ℓ' : ℕ} [Fact ℓ.Prime] [Fact ℓ'.Prime]

section Alike
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem χPow_add (m n : ℤ) (σ : Gal(L/K)) : χPow ℓ (m + n) σ = χPow ℓ m σ * χPow ℓ n σ :=
  zpow_add₀ ((_root_.map_ne_zero _).2 ((Group.isUnit σ).map (χ₁ ℓ)).ne_zero) m n

theorem χPow_zero (σ : Gal(L/K)) : χPow ℓ 0 σ = 1 := zpow_zero _

theorem χPow_pow (n : ℤ) (σ : Gal(L/K)) (j : ℕ) : χPow ℓ n (σ ^ j) = χPow ℓ (n * j) σ := by
  rw [← coe_χHom, map_pow, coe_χHom, χPow, χPow, zpow_mul, zpow_natCast]

def SameCoeffs (f : Gal(L/K) → PadicAlgCl ℓ) (f' : Gal(L/K) → PadicAlgCl ℓ') : Prop :=
  ∀ (P : MvPolynomial ℤ ℚ) (n : ℤ), ∃ r : ℚ,
    Coeff (χHom ℓ n) (fun σ => MvPolynomial.aeval (fun j : ℤ => f (σ ^ j)) P) r ∧
    Coeff (χHom ℓ' n) (fun σ => MvPolynomial.aeval (fun j : ℤ => f' (σ ^ j)) P) r

theorem SameCoeffs.alike {V V' : Type} [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [FiniteDimensional (PadicAlgCl ℓ) V]
    [AddCommGroup V'] [Module (PadicAlgCl ℓ') V'] [FiniteDimensional (PadicAlgCl ℓ') V']
    {ρ : Representation (PadicAlgCl ℓ) Gal(L/K) V} {ρ' : Representation (PadicAlgCl ℓ') Gal(L/K) V'}
    (h : SameCoeffs ρ.character ρ'.character) : Alike ρ ρ' := by
  refine (and_iff_left_of_imp fun H irr _ => ?_).2 fun U U' _ _ _ _ _ _ τ τ' P n c c' => ?_
  · have := H _ _ (ρ.linHom ρ) (ρ'.linHom ρ') (.X (-1) * .X 1) 0
      (fun σ => (ρ.char_linHom ρ σ).trans (by simp [Representation.character]))
      (fun σ => (ρ'.char_linHom ρ' σ).trans (by simp [Representation.character]))
    rw [show χPow ℓ 0 = ⇑(1 : Gal(L/K) →* PadicAlgCl ℓ) from funext χPow_zero,
      show χPow ℓ' 0 = ⇑(1 : Gal(L/K) →* PadicAlgCl ℓ') from funext χPow_zero] at this
    rwa [irreducible_iff, ← this, ← irreducible_iff]
  · obtain ⟨r, h1, h2⟩ := h P n
    have e : τ.character = fun σ => MvPolynomial.aeval (fun j : ℤ => ρ.character (σ ^ j)) P := funext c
    have e' : τ'.character = fun σ => MvPolynomial.aeval (fun j : ℤ => ρ'.character (σ ^ j)) P := funext c'
    rw [← e] at h1
    rw [← e'] at h2
    have a := coeff_unique (isClassFun_character τ) (coeff_character τ (χHom ℓ n)) h1
    have b := coeff_unique (isClassFun_character τ') (coeff_character τ' (χHom ℓ' n)) h2
    rw [← Rat.cast_natCast, Rat.cast_inj, coe_χHom] at a b
    rwa [← b, Nat.cast_inj] at a
end Alike

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] {w w' d d' : ℕ} {a a' : Place K → M}
  {ι : M →+* PadicAlgCl ℓ} {ι' : M →+* PadicAlgCl ℓ'} {Q : Place K → M[X]} {S : Finset (Place K)}

def Realises (ι : M →+* PadicAlgCl ℓ) (w : ℕ) (a : Place K → M) (f : NumberFieldGaloisGroup K → PadicAlgCl ℓ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (PadicAlgCl ℓ) V) (_ : FiniteDimensional (PadicAlgCl ℓ) V)
    (R : (M →+* PadicAlgCl ℓ) → Representation (PadicAlgCl ℓ) (NumberFieldGaloisGroup K) V), HasTraces w a R ∧ (R ι).character = f ∧
    ∀ᶠ v in cofinite, ∀ σ, IsFrobeniusAt v σ → ∀ z ∈ eigs (R ι σ), ∀ j : PadicAlgCl ℓ →+* ℂ,
      ‖j z‖ = √(ResidueFieldSize v) ^ w

theorem realises_one : Realises (K := K) ι 0 1 1 := by
  refine ⟨_, inferInstance, inferInstance, inferInstance, _, hasTraces_trivial, ?_, .of_forall fun v σ _ z hz j => ?_⟩
  · ext σ
    exact (Representation.char_one (.trivial (PadicAlgCl ℓ) (NumberFieldGaloisGroup K) (PadicAlgCl ℓ))).trans (by simp)
  · change z ∈ eigs (1 : End (PadicAlgCl ℓ) (PadicAlgCl ℓ)) at hz
    rw [← pow_zero 1, eigs_pow] at hz
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hz
    simp

theorem Realises.mul {f g : NumberFieldGaloisGroup K → PadicAlgCl ℓ} (h : Realises ι w a f) (h' : Realises ι w' a' g) :
    Realises ι (w + w') (a * a') (f * g) := by
  obtain ⟨V, _, _, _, R, t, rfl, s⟩ := h
  obtain ⟨V', _, _, _, R', t', rfl, s'⟩ := h'
  refine ⟨TensorProduct (PadicAlgCl ℓ) V V', inferInstance, inferInstance, inferInstance, fun ι => (R ι).tprod (R' ι),
    t.tprod t', Representation.char_tensor _ _, ?_⟩
  filter_upwards [s, s'] with v s s' σ hσ z hz j
  rw [eigs_tprod] at hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  rw [Multiset.mem_product] at hx
  rw [map_mul, norm_mul, s σ hσ _ hx.1, s' σ hσ _ hx.2, pow_add]

omit [NumberField K] in
theorem isGaloisRepK_extPow {V : Type} [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [FiniteDimensional (PadicAlgCl ℓ) V]
    {ρ : Representation (PadicAlgCl ℓ) (NumberFieldGaloisGroup K) V} (h : IsNumberFieldGaloisRepresentation ρ) (n : ℕ) : IsNumberFieldGaloisRepresentation (extPow ρ n) :=
  ⟨fun v l => coeff_extPow_mem (A := continuousSubalgebra) (fun l v => h.continuous v l) n l v,
    h.unramified.mono fun _ h σ hσ => (congrArg (exteriorPower.map n) (h σ hσ)).trans exteriorPower.map_id⟩

theorem realises_extPow {ρ : Reps ℓ K M d} (h : IsSystem Q ρ) (hw : HasWeight Q S w) {i : ℕ} (hi : i ≤ d) :
    Realises ι (i * w) (fun v => (-1) ^ i * (Q v).coeff (d - i)) (extPow (ρ ι) i).character := by
  refine ⟨_, inferInstance, inferInstance, inferInstance, fun ι => extPow (ρ ι) i,
    hasTraces_coeff h hw hi (fun ι => isGaloisRepK_extPow (h.galois ι) i) fun ι σ => ?_, rfl, ?_⟩
  · have := character_extPow_eq_coeff (ρ ι) (n := i) (by simpa) σ
    rwa [finrank_fin_fun] at this
  filter_upwards [h.charpoly ι, S.eventually_cofinite_notMem] with v hv hS σ hσ z hz j
  rw [eigs_extPow] at hz
  obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hz
  obtain ⟨le, rfl⟩ := Multiset.mem_powersetCard.1 hs
  have one : ∀ x ∈ s, ‖j x‖ = √(ResidueFieldSize v) ^ w := fun x hx => by
    rw [hw v hS (j.comp ι) (j x), Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), one_div_mul_eq_div]
    rw [rootsIn, ← Polynomial.map_map, ← hv σ hσ, (IsAlgClosed.splits _).roots_map]
    exact Multiset.mem_map_of_mem _ (Multiset.mem_of_le le hx)
  clear hi hz hs le
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.forall_mem_cons] at one
    rw [Multiset.prod_cons, map_mul, norm_mul, one.1, ih one.2, Multiset.card_cons]
    ring

def HasMean (w : ℕ) (a : Place K → M) (m : ℕ) : Prop :=
  ∀ e : M →+* ℂ, ∃ C : ℕ, (fun x : ℝ => (∑ᶠ (v : Place K) (_ : ResidueFieldSize v ≤ x),
    e (a v) * (Real.log (ResidueFieldSize v) / (ResidueFieldSize v : ℝ) ^ (w / 2 : ℝ) : ℝ)) - m * x) =O[atTop] fun x : ℝ => √x * Real.log x ^ C

open Asymptotics in
theorem HasMean.unique {m m' : ℕ} (h : HasMean w a m) (h' : HasMean w a m') : m = m' := by
  obtain ⟨e⟩ : Nonempty (M →+* ℂ) := inferInstance
  obtain ⟨C, h⟩ := h e
  obtain ⟨C', h'⟩ := h' e
  have o (C : ℕ) : (fun x : ℝ => √x * Real.log x ^ C) =o[atTop] fun x => x :=
    ((isBigO_refl (fun x : ℝ => √x) _).mul_isLittleO (isLittleO_log_rpow_rpow_atTop C one_half_pos)).congr'
      (.of_forall fun x => by simp) ((eventually_ge_atTop 0).mono fun x hx => by
        simp only [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hx])
  have := (h'.trans_isLittleO (o C')).sub (h.trans_isLittleO (o C))
  simp only [sub_sub_sub_cancel_left, ← sub_mul] at this
  by_contra ne
  rw [isLittleO_const_mul_left_iff (sub_ne_zero.2 (mod_cast ne)), Complex.isLittleO_ofReal_left] at this
  exact isLittleO_irrefl (eventually_ne_atTop 0).frequently this

theorem Realises.coeff (H : TraceSumTheorem ℓ) {f : NumberFieldGaloisGroup K → PadicAlgCl ℓ} (h : Realises ι w a f) (t n : ℤ) :
    IsClassFun (χPow ℓ t * f) ∧
      ∃ m, HasMean w a m ∧ Coeff (χHom ℓ (t + n)) (χPow ℓ t * f) (if 2 * n = w then m else 0 : ℕ) := by
  obtain ⟨V, _, _, _, R, tr, rfl, s⟩ := h
  obtain ⟨m, hm, mean⟩ := H K M w a (fun _ => V) R tr.galois tr.trace tr.small
  refine ⟨fun σ τ => ?_, m, mean, ?_⟩
  · simp only [Pi.mul_apply, ← coe_χHom, map_mul, isClassFun_character (R ι) σ τ, mul_comm (χHom ℓ t σ)]
  have e : multiplicityOf (R ι) (χHom ℓ n) = if 2 * n = w then m else 0 := by
    split_ifs with c
    · rw [hm ι, ite_eq_left (Nat.even_iff.2 (by omega)), coe_χHom, show ((w / 2 : ℕ) : ℤ) = n by omega]
    refine Nat.eq_zero_of_not_pos fun pos => c ?_
    obtain ⟨v, s, hv⟩ := (s.and (tendsto_below.eventually_ne_atTop ℓ)).exists
    obtain ⟨σ, hσ⟩ := exists_isFrobeniusAt v
    have := s σ hσ _ ((mem_roots (R ι σ).charpoly_monic.ne_zero).2 (isRoot_of_multiplicityOf_pos pos σ))
      (Examples.exists_j ℓ).some
    rw [coe_χHom, χPow, χ_frobeniusAt hv hσ, map_zpow₀, map_natCast, map_natCast, norm_zpow, Complex.norm_natCast] at this
    have big : 1 < √(ResidueFieldSize v) := Real.lt_sqrt_of_sq_lt (mod_cast two_le_norm_place v)
    refine zpow_right_injective₀ (one_pos.trans big) big.ne' ?_
    simp only [zpow_mul, zpow_ofNat, Real.sq_sqrt (Nat.cast_nonneg _), this, zpow_natCast]
  have := coeff_twist (χHom ℓ t) (coeff_character (R ι) (χHom ℓ n))
  rwa [e, show χHom ℓ t * χHom ℓ n = (χHom ℓ (t + n) : NumberFieldGaloisGroup K →* _) from
    MonoidHom.ext fun σ => (χPow_add t n σ).symm] at this

variable (K ι ι') in
def pairs : Submonoid ((NumberFieldGaloisGroup K → PadicAlgCl ℓ) × (NumberFieldGaloisGroup K → PadicAlgCl ℓ')) where
  carrier := {x | ∃ w a t f f', Realises ι w a f ∧ Realises ι' w a f' ∧ x = (χPow ℓ t * f, χPow ℓ' t * f')}
  one_mem' := ⟨0, 1, 0, 1, 1, realises_one, realises_one, by ext σ <;> simp [χPow_zero]⟩
  mul_mem' := by
    rintro _ _ ⟨_, _, t, _, _, f, f', rfl⟩ ⟨_, _, t', _, _, g, g', rfl⟩
    exact ⟨_, _, t + t', _, _, f.mul g, f'.mul g', by ext σ <;> simp [χPow_add] <;> ring⟩

theorem coeff_of_mem (H : TraceSumTheorem ℓ) (H' : TraceSumTheorem ℓ') {x} (h : x ∈ Algebra.adjoin ℚ (pairs K ι ι').carrier)
    (n : ℤ) : IsClassFun x.1 ∧ IsClassFun x.2 ∧ ∃ r : ℚ, Coeff (χHom ℓ n) x.1 r ∧ Coeff (χHom ℓ' n) x.2 r := by
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, a, t, f, f', h, h', rfl⟩ := (Submonoid.closure_eq (pairs K ι ι')).le hx
    obtain ⟨c, m, mean, co⟩ := h.coeff H t (n - t)
    obtain ⟨c', m', mean', co'⟩ := h'.coeff H' t (n - t)
    obtain rfl := mean.unique mean'
    rw [add_sub_cancel, ← Rat.cast_natCast] at co co'
    exact ⟨c, c', _, co, co'⟩
  | zero =>
    have z {k : Type} [Field k] (ψ : NumberFieldGaloisGroup K →* k) : Coeff ψ (fun _ => 0) ((0 : ℚ) : k) := by
      simpa using coeff_sum (ψ := ψ) (∅ : Finset ℕ) 0 (f := 0) (a := 0)
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, 0, z _, z _⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, c', r, h, h'⟩ := hx
    obtain ⟨e, e', s, g, g'⟩ := hy
    refine ⟨fun σ τ => congr($(c σ τ) + $(e σ τ)), fun σ τ => congr($(c' σ τ) + $(e' σ τ)), r + s, ?_⟩
    rw [Rat.cast_add, Rat.cast_add]
    exact ⟨h.add g c, h'.add g' c'⟩
  | smul q x _ hx =>
    obtain ⟨c, c', r, h, h'⟩ := hx
    rw [show q • x = (fun σ => q * x.1 σ, fun σ => q * x.2 σ) by ext σ <;> simp [Rat.smul_def]]
    refine ⟨fun σ τ => congr(q * $(c σ τ)), fun σ τ => congr(q * $(c' σ τ)), q * r, ?_⟩
    rw [Rat.cast_mul, Rat.cast_mul]
    exact ⟨coeff_smul _ h, coeff_smul _ h'⟩

variable {ρ : Reps ℓ K M d} {ρ' : Reps ℓ' K M d'}

variable (ι ι') in
theorem pow_mem_pairs (h : IsSystem Q ρ) (h' : IsSystem Q ρ') (hw : HasWeight Q S w) (j : ℕ) :
    (fun σ => (ρ ι).character (σ ^ j), fun σ => (ρ' ι').character (σ ^ j)) ∈ Algebra.adjoin ℚ (pairs K ι ι').carrier := by
  obtain rfl : d = d' := ((eventually_monic h).and (eventually_monic h')).exists.elim fun v h => h.1.2.symm.trans h.2.2
  set A := Algebra.adjoin ℚ (pairs K ι ι').carrier
  have ext (i) : ((extPow (ρ ι) i).character, (extPow (ρ' ι') i).character) ∈ A := by
    by_cases! hi : i ≤ d
    · exact Algebra.subset_adjoin ⟨_, _, 0, _, _, realises_extPow h hw hi, realises_extPow h' hw hi,
        by ext σ <;> simp only [Pi.mul_apply, χPow_zero, one_mul]⟩
    convert A.zero_mem using 1
    ext σ <;> simp only [character_extPow] <;>
      rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simpa [card_eigs])] <;> simp
  induction j using Nat.strong_induction_on with | _ j ih
  obtain rfl | pos := j.eq_zero_or_pos
  · convert A.natCast_mem d using 1
    ext σ <;> simp
  have neg (n) := A.pow_mem (A.neg_mem A.one_mem) n
  convert A.sub_mem (A.mul_mem (A.mul_mem (neg (j + 1)) (A.natCast_mem j)) (ext j))
    (A.sum_mem (t := {a ∈ Finset.HasAntidiagonal.antidiagonal j | a.1 ∈ Set.Ioo 0 j}) fun a ha =>
      A.mul_mem (A.mul_mem (neg a.1) (ext a.1)) (ih a.2 (by simp at ha; omega))) using 1
  ext σ
  · exact (newton_pow _ σ pos).trans (by simp [Prod.fst_sum])
  · exact (newton_pow _ σ pos).trans (by simp [Prod.snd_sum])

omit [NumberField K] in
theorem character_neg {τ τ' : Representation (PadicAlgCl ℓ) (NumberFieldGaloisGroup K) (Fin d → PadicAlgCl ℓ)}
    (h : ∀ σ, (τ' σ).toMatrix' = χPow ℓ w σ • (τ σ⁻¹).toMatrix'.transpose) (j : ℕ) (σ) :
    τ.character (σ ^ (-j : ℤ)) = χPow ℓ (-(w * j)) σ * 1 * τ'.character (σ ^ j) := by
  have t (f : End (PadicAlgCl ℓ) (Fin d → PadicAlgCl ℓ)) : LinearMap.trace _ _ f = f.toMatrix'.trace :=
    LinearMap.trace_eq_matrix_trace _ (Pi.basisFun _ _) f
  rw [Representation.character, Representation.character, t, t, h, Matrix.trace_smul, Matrix.trace_transpose, χPow_pow,
    mul_one, smul_eq_mul, ← mul_assoc, ← χPow_add, neg_add_cancel, χPow_zero, one_mul, zpow_neg, zpow_natCast]

variable (ι ι') in
theorem zpow_mem_pairs (h : IsSystem Q ρ) (h' : IsSystem Q ρ') (hw : HasWeight Q S w) (j : ℤ) :
    (fun σ => (ρ ι).character (σ ^ j), fun σ => (ρ' ι').character (σ ^ j)) ∈ Algebra.adjoin ℚ (pairs K ι ι').carrier := by
  obtain ⟨j, rfl | rfl⟩ := j.eq_nat_or_neg
  · simpa only [zpow_natCast] using pow_mem_pairs ι ι' h h' hw j
  obtain ⟨R, τ, T, s, sw, c, m⟩ := exists_conj h hw
  obtain ⟨R', τ', T', s', -, c', m'⟩ := exists_conj h' hw
  obtain ⟨e⟩ : Nonempty (M →+* ℂ) := inferInstance
  have s'' : IsSystem R τ' := ⟨s'.galois, fun ι => by
    filter_upwards [s'.charpoly ι, T.eventually_cofinite_notMem, T'.eventually_cofinite_notMem] with v hv n n'
    rwa [map_injective e e.injective ((c v n e).trans (c' v n' e).symm)], s.small⟩
  convert Subalgebra.mul_mem _ (Algebra.subset_adjoin (s := (pairs K ι ι').carrier)
    ⟨_, _, -(w * j), _, _, realises_one, realises_one, rfl⟩) (pow_mem_pairs ι ι' s s'' sw j) using 1
  exact Prod.ext (funext (character_neg (m ι) j)) (funext (character_neg (m' ι') j))

variable (ι ι') in
theorem sameCoeffs (H : TraceSumTheorem ℓ) (H' : TraceSumTheorem ℓ') (D : Purity.WeightDecomposition ℓ)
    (D' : Purity.WeightDecomposition ℓ') (h : IsSystem Q ρ) (h' : IsSystem Q ρ') :
    SameCoeffs (ρ ι).character (ρ' ι').character := by
  obtain ⟨dim, τ, s, hw, e⟩ := D K M d Q ρ h
  obtain ⟨dim', τ', s', -, e'⟩ := D' K M d' Q ρ' h'
  obtain ⟨N, ⟨-, -, -, -, e⟩, -, -, -, -, e'⟩ := (e.and e').exists
  set A := Algebra.adjoin ℚ (pairs K ι ι').carrier
  have m (j : ℤ) : (fun σ => (ρ ι).character (σ ^ j), fun σ => (ρ' ι').character (σ ^ j)) ∈ A := by
    convert A.sum_mem fun w (_ : w ∈ Finset.range N) => zpow_mem_pairs ι ι' (s w) (s' w) (hw w) j using 1
    ext σ
    · exact (e ι _).trans (by simp only [Prod.fst_sum, Finset.sum_apply, Representation.character])
    · exact (e' ι' _).trans (by simp only [Prod.snd_sum, Finset.sum_apply, Representation.character])
  intro P n
  refine (coeff_of_mem H H' (ι := ι) (ι' := ι') (x := (_, _)) ?_ n).2.2
  induction P using MvPolynomial.induction_on with
  | C q => convert A.algebraMap_mem q using 1; ext σ <;> simp
  | add P R hP hR => convert A.add_mem hP hR using 1; ext σ <;> simp
  | mul_X P j hP => convert A.mul_mem hP (m j) using 1; ext σ <;> simp

theorem weightTheoremWithTraces_of_traceSumTheorem (H : TraceSumTheorem ℓ) (H' : TraceSumTheorem ℓ') (D : Purity.WeightDecomposition ℓ)
    (D' : Purity.WeightDecomposition ℓ') : IndependenceOfEllNumberField ℓ ℓ' :=
  fun _ _ _ _ _ _ _ _ _ _ h h' ι ι' => (sameCoeffs ι ι' H H' D D' h h').alike

end Weights.Rep
