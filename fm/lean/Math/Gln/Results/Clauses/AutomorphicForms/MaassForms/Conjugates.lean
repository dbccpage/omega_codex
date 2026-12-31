import Gln.Results.Clauses.AutomorphicForms.MaassForms.ComplementsStatement
import Gln.Results.Clauses.AutomorphicForms.MaassForms.Inflation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Statement
import Gln.Reciprocity.AllWeights.AutomorphicForms.GaloisConjugates.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Topology Polynomial Matrix
open scoped ComplexConjugate IntermediateField

noncomputable section
namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic
open GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Classical2
open FiniteCoverTheory.Statement (heckePolynomial)

namespace NewformConjugates

theorem mem_of_fixed (E : IntermediateField ℚ ℂ) [Countable E] {x : ℂ} (h : ∀ γ : ℂ ≃+* ℂ, (∀ y ∈ E, γ y = y) → γ x = x) : x ∈ E := by
  have : Countable E⟮x⟯ := Cardinal.mk_le_aleph0_iff.1 <| (IntermediateField.cardinalMk_adjoin_le E {x}).trans <| by simp
  have key (φ : E⟮x⟯ →ₐ[E] ℂ) : φ (IntermediateField.AdjoinSimple.gen E x) = x := by
    obtain ⟨γ, e⟩ := ReciprocityAllWeights.GaloisConjugates.extension E⟮x⟯ (algebraMap _ ℂ) φ
    exact (e (IntermediateField.AdjoinSimple.gen E x)).symm.trans (h γ fun y hy => (e (algebraMap E _ ⟨y, hy⟩)).trans (φ.commutes _))
  by_cases int : IsIntegral E x
  · have one : (minpoly E x).natDegree ≤ 1 := by
      have := IntermediateField.adjoin.finiteDimensional int
      rw [← IntermediateField.adjoin.finrank int, ← AlgHom.card E E⟮x⟯ ℂ]
      exact Fintype.card_le_one_iff.2 fun a b => (IntermediateField.adjoin.powerBasis int).algHom_ext ((key a).trans (key b).symm)
    obtain ⟨y, rfl⟩ := minpoly.natDegree_eq_one_iff.1 (one.antisymm (minpoly.natDegree_pos int))
    exact y.2
  · have t : Transcendental E x := mt isAlgebraic_iff_isIntegral.1 int
    have t' : Transcendental E (x + 1) := fun a => int (by simpa using (isAlgebraic_iff_isIntegral.1 a).sub isIntegral_one)
    have := key ((IntermediateField.val _).comp ((RatFunc.algEquivOfTranscendental x t).symm.trans (RatFunc.algEquivOfTranscendental _ t')).toAlgHom)
    simp at this

theorem adjoin_le {S T : Set ℂ} (c : T.Countable) (h : ∀ γ : ℂ ≃+* ℂ, (∀ y ∈ T, γ y = y) → ∀ x ∈ S, γ x = x) :
    IntermediateField.adjoin ℚ S ≤ IntermediateField.adjoin ℚ T := by
  have := c.to_subtype
  have : Countable (IntermediateField.adjoin ℚ T) := Cardinal.mk_le_aleph0_iff.1 <| (IntermediateField.cardinalMk_adjoin_le ℚ T).trans <| by simp
  exact IntermediateField.adjoin_le_iff.2 fun x hx => mem_of_fixed _ fun γ e => h γ (fun y hy => e y (IntermediateField.subset_adjoin _ _ hy)) x hx

variable (σ : ℂ ≃+* ℂ)

theorem charpoly_semilinear {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (j : V ≃+ W) (hj : ∀ (c : ℂ) x, j (c • x) = σ c • j x) (f : V →ₗ[ℂ] V) (g : W →ₗ[ℂ] W) (h : ∀ x, g (j x) = j (f x)) :
    g.charpoly = f.charpoly.map σ.toRingHom := by
  let b := Module.finBasis ℂ V
  let e : W ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
    { toFun y i := σ (b.equivFun (j.symm y) i)
      invFun c := j (b.equivFun.symm fun i => σ.symm (c i))
      map_add' x y := funext fun i => by simp
      map_smul' c y := funext fun i => by
        obtain ⟨c, rfl⟩ := σ.surjective c
        obtain ⟨y, rfl⟩ := j.surjective y
        rw [← hj]
        simp
      left_inv y := by
        simp only [RingEquiv.symm_apply_apply]
        exact (congrArg j (b.equivFun.symm_apply_apply _)).trans (j.apply_symm_apply y)
      right_inv c := funext fun i => by
        simp only [AddEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] }
  let b' := Module.Basis.ofEquivFun e
  have r (x i) : b'.repr (j x) i = σ (b.repr x i) := by
    rw [Module.Basis.ofEquivFun_repr_apply]
    exact congrArg (fun y => σ (b.equivFun y i)) (j.symm_apply_apply x)
  have v (k) : b' k = j (b k) := b'.ext_elem fun i => by
    rw [r, b.repr_self, b'.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  rw [← f.charpoly_toMatrix b, ← g.charpoly_toMatrix b', ← Matrix.charpoly_map]
  congr 1
  ext i k
  rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, v, h, r]
  rfl

theorem mulVec_map {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) : A.map σ *ᵥ (σ ∘ x) = σ ∘ (A *ᵥ x) :=
  funext fun i => (σ.toRingHom.map_mulVec A x i).symm

theorem comp_symm {d : ℕ} (x : Fin d → ℂ) : σ ∘ (σ.symm ∘ x) = x := funext fun _ => σ.apply_symm_apply _

theorem simple_map {Γ : Type} {d : ℕ} {ρ : Γ → Matrix (Fin d) (Fin d) ℂ} (h : Simple ρ) : Simple fun g => (ρ g).map σ := by
  refine ⟨h.1, fun V hV => ?_⟩
  let U : Submodule ℂ (Fin d → ℂ) :=
    { carrier := {x | σ ∘ x ∈ V}
      add_mem' := fun {x y} a b => by
        change σ ∘ (x + y) ∈ V
        rw [show σ ∘ (x + y) = σ ∘ x + σ ∘ y from funext fun i => map_add σ _ _]
        exact V.add_mem a b
      zero_mem' := by
        change σ ∘ (0 : Fin d → ℂ) ∈ V
        rw [show σ ∘ (0 : Fin d → ℂ) = 0 from funext fun i => map_zero σ]
        exact V.zero_mem
      smul_mem' c x a := by
        change σ ∘ (c • x) ∈ V
        rw [show σ ∘ (c • x) = σ c • σ ∘ x from funext fun i => map_mul σ _ _]
        exact V.smul_mem _ a }
  have m (y) : σ.symm ∘ y ∈ U ↔ y ∈ V := by
    change σ ∘ (σ.symm ∘ y) ∈ V ↔ _
    rw [comp_symm]
  refine (h.2 U fun g x a => ?_).imp (fun e : U = ⊥ => eq_bot_iff.2 fun y hy => ?_) fun e : U = ⊤ => eq_top_iff.2 fun y _ => (m y).1 (e.ge trivial)
  · change σ ∘ (ρ g *ᵥ x) ∈ V
    rw [← mulVec_map]
    exact hV g _ a
  · have z : σ.symm ∘ y = 0 := (Submodule.mem_bot ℂ).1 (e.le ((m y).2 hy))
    exact (Submodule.mem_bot ℂ).2 (funext fun i => σ.symm.map_eq_zero_iff.1 (congrFun z i))

section
variable {d : ℕ} {E : Type} [Field E] [NumberField E] (R : Gal(E/ℚ) →* GL (Fin d) ℂ)

def twist : Gal(E/ℚ) →* GL (Fin d) ℂ := (GeneralLinearGroup.map σ.toRingHom).comp R

theorem twist_val (s) : (twist σ R s).val = (R s).val.map σ := rfl

theorem twist_character (s) : (twist σ R s).val.trace = σ (R s).val.trace := (AddMonoidHom.map_trace σ _).symm

theorem mem_fixed (P : Ideal (𝓞 E)) (i : ℕ) (x) : x ∈ fixed R P i ↔ ∀ s ∈ ramification P i, (R s).val *ᵥ x = x := by
  simp [fixed, Submodule.mem_iInf, sub_eq_zero]

theorem mem_twist (P : Ideal (𝓞 E)) (i : ℕ) (x) : σ ∘ x ∈ fixed (twist σ R) P i ↔ x ∈ fixed R P i := by
  simp only [mem_fixed, twist_val, mulVec_map, σ.injective.comp_left.eq_iff]

def onFixed (P : Ideal (𝓞 E)) (i : ℕ) : fixed R P i ≃+ fixed (twist σ R) P i where
  toFun x := ⟨σ ∘ x.1, (mem_twist σ R P i _).2 x.2⟩
  invFun y := ⟨σ.symm ∘ y.1, (mem_twist σ R P i _).1 (by rw [comp_symm]; exact y.2)⟩
  left_inv _ := Subtype.ext (funext fun _ => σ.symm_apply_apply _)
  right_inv _ := Subtype.ext (comp_symm σ _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add σ _ _)

theorem onFixed_smul (P : Ideal (𝓞 E)) (i : ℕ) (c : ℂ) (x) : onFixed σ R P i (c • x) = σ c • onFixed σ R P i x :=
  Subtype.ext (funext fun _ => map_mul σ _ _)

variable {R}

theorem isArtin_twist {β a} (h : IsArtin R β a) : IsArtin (twist σ R) (fun p => (β p).map σ) a := fun p P hp hP mem => by
  have dim (i) : Module.finrank ℂ (fixed (twist σ R) P i) = Module.finrank ℂ (fixed R P i) :=
    congrArg Cardinal.toNat (rank_eq_of_equiv_equiv σ (onFixed σ R P i) σ.bijective (onFixed_smul σ R P i)).symm
  refine ⟨Eq.trans (by simp only [exponent, dim]) (h p P hp hP mem).1, fun s hs => ?_⟩
  obtain ⟨keeps, e⟩ := (h p P hp hP mem).2 s hs
  refine ⟨fun w hw => ?_, ?_⟩
  · rw [← comp_symm σ w] at hw ⊢
    rw [toLin'_apply, twist_val, mulVec_map, mem_twist]
    exact keeps _ ((mem_twist σ R P 0 _).1 hw)
  · rw [charpoly_semilinear σ (onFixed σ R P 0) (onFixed_smul σ R P 0) ((R s).val.toLin'.restrict keeps) _
      fun x => Subtype.ext (mulVec_map σ (R s).val x.1), ReciprocityAllWeights.GaloisConjugates.roots_map, e]

variable (E) in
theorem exists_prime {p : ℕ} (hp : p.Prime) : ∃ P : Ideal (𝓞 E), P.IsPrime ∧ (p : 𝓞 E) ∈ P := by
  have := Fact.mk hp
  obtain ⟨P, hP, e⟩ := (Ideal.span {(p : ℤ)}).exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 E)
    (((RingHom.injective_iff_ker_eq_bot _).1 (algebraMap ℤ (𝓞 E)).injective_int).trans_le bot_le)
  have : (p : ℤ) ∈ P.comap (algebraMap ℤ (𝓞 E)) := e.ge (Ideal.mem_span_singleton_self _)
  exact ⟨P, hP, by simpa [Ideal.mem_comap] using this⟩

theorem isArtin_unique [IsGalois ℚ E] {β a β' a'} (h : IsArtin R β a) (h' : IsArtin R β' a') {p : ℕ} (hp : p.Prime) : β p = β' p ∧ a p = a' p := by
  obtain ⟨P, hP, mem⟩ := exists_prime E hp
  obtain ⟨s, hs⟩ := Inflation.exists_frobenius hp P mem
  obtain ⟨_, e⟩ := (h p P hp hP mem).2 s hs
  obtain ⟨_, e'⟩ := (h' p P hp hP mem).2 s hs
  exact ⟨e.symm.trans e', (h p P hp hP mem).1.symm.trans (h' p P hp hP mem).1⟩
end

theorem exists_two (t d : ℂ) : ∃ x y : ℂ, x + y = t ∧ x * y = d ∧ two t d = {x, y} ∧ monic {x, y} = X ^ 2 - C t * X + C d := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_eq_mul_self (t ^ 2 - 4 * d)
  have key (x y : ℂ) : monic {x, y} = X ^ 2 - C (x + y) * X + C (x * y) := by
    simp only [monic, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, map_add, map_mul]
    ring
  have s : (t + w) / 2 + (t - w) / 2 = t := by ring
  have m : (t + w) / 2 * ((t - w) / 2) = d := by linear_combination hw / 4
  have k := key ((t + w) / 2) ((t - w) / 2)
  rw [s, m] at k
  exact ⟨_, _, s, m, by rw [two, ← k, monic, roots_multiset_prod_X_sub_C], k⟩

variable {N : ℕ} (χ : DirichletCharacter ℂ N) (b : ℕ → ℂ)

theorem roots_sum (p : ℕ) : (roots χ b p).sum = b p := by
  obtain ⟨x, y, s, -, e, -⟩ := exists_two (b p) (χ p)
  rw [Classical2.roots, e, ← s]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy, Multiset.filter_singleton]

theorem roots_unramified {p : ℕ} (hp : p.Prime) (h : ¬p ∣ N) :
    (roots χ b p).card = 2 ∧ (roots χ b p).prod = χ p ∧ monic (roots χ b p) = X ^ 2 - C (b p) * X + C (χ p) := by
  obtain ⟨x, y, -, m, e, k⟩ := exists_two (b p) (χ p)
  have ne : x * y ≠ 0 := m ▸ (((ZMod.isUnit_prime_iff_not_dvd hp).2 h).map χ).ne_zero
  have : roots χ b p = {x, y} := by
    rw [Classical2.roots, e, Multiset.filter_eq_self]
    simpa using ne
  rw [this]
  exact ⟨rfl, by simpa using m, k⟩

theorem roots_twist (p : ℕ) : roots (χ.ringHomComp σ.toRingHom) (σ ∘ b) p = (roots χ b p).map σ := by
  have : two (σ (b p)) (σ (χ p)) = (two (b p) (χ p)).map σ := by
    rw [two, two, ← ReciprocityAllWeights.GaloisConjugates.roots_map]
    simp
  refine (congrArg _ this).trans ?_
  rw [Classical2.roots, Multiset.filter_map]
  congr 1
  exact Multiset.filter_congr fun z _ => σ.map_ne_zero_iff

variable {χ b}

theorem character_ext {ψ : DirichletCharacter ℂ N} (pos : 0 < N) (h : ∀ p : ℕ, p.Prime → ¬p ∣ N → χ p = ψ p) : χ = ψ := by
  have : NeZero N := ⟨pos.ne'⟩
  have all (n : ℕ) : n ≠ 0 → χ n = ψ n := by
    induction n using induction_on_primes with
    | zero => exact fun z => (z rfl).elim
    | one => simp
    | prime_mul p a hp ih =>
      intro z
      rw [Nat.cast_mul, map_mul, map_mul, ih (right_ne_zero_of_mul z)]
      by_cases dv : p ∣ N
      · have nu : ¬IsUnit (p : ZMod N) := fun u => (ZMod.isUnit_prime_iff_not_dvd hp).1 u dv
        rw [χ.map_nonunit nu, ψ.map_nonunit nu]
      · rw [h p hp dv]
  refine MulChar.ext' fun x => ?_
  have := all (x.val + N) (by omega)
  simpa using this

theorem sequence_ext {a : ℕ → ℂ} (zero : a 0 = b 0) (one : a 1 = b 1) (prime : ∀ p : ℕ, p.Prime → a p = b p)
    (ha : ∀ m n, a m * a n = ∑ d ∈ (m.gcd n).divisors, χ d * a (m * n / d ^ 2))
    (hb : ∀ m n, b m * b n = ∑ d ∈ (m.gcd n).divisors, χ d * b (m * n / d ^ 2)) : a = b := funext fun n => by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases n1 : n = 1
    · rw [n1, one]
    by_cases n0 : n = 0
    · rw [n0, zero]
    obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd n1
    have m0 : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul n0)
    have mem : 1 ∈ (p.gcd m).divisors := Nat.one_mem_divisors.2 (Nat.gcd_pos_of_pos_left _ hp.pos).ne'
    have e := ha p m
    rw [prime p hp, ih m (lt_mul_of_one_lt_left m0 hp.one_lt), hb, ← Finset.add_sum_erase _ _ mem, ← Finset.add_sum_erase _ _ mem,
      Finset.sum_congr rfl fun (d : ℕ) hd => congrArg (χ d * ·) (ih (p * m / d ^ 2) (Nat.div_lt_self (Nat.pos_of_ne_zero n0) (Nat.one_lt_pow two_ne_zero (by
        have := Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hd)
        have := Finset.ne_of_mem_erase hd
        omega)))), add_left_inj] at e
    simpa using e.symm

theorem belongs_twist {e : ℕ} {E : Type} [Field E] [NumberField E] {R : Gal(E/ℚ) →* GL (Fin 2) ℂ} (h : Belongs (.maass 0) χ b R e) :
    Belongs (.maass 0) (χ.ringHomComp σ.toRingHom) (σ ∘ b) (twist σ R) e := by
  refine ⟨funext (roots_twist σ χ b) ▸ isArtin_twist σ h.1, .inr ⟨rfl, fun τ c hc => ?_⟩⟩
  rw [twist_character, (h.2.resolve_left fun k => nomatch k.1).2 τ c hc, map_mul, map_pow, map_neg, map_one, map_ofNat]

theorem zero {κ f e η} (h : Normal κ χ f b e η) : b 0 = 0 := by
  obtain ⟨c, -, e⟩ := h.coeff.2
  simp [e]

theorem conjugate (A : Result) (F : Newforms) {f e η} (h : Normal (.maass 0) χ f b e η) :
    ∃ f' η', Normal (.maass 0) (χ.ringHomComp σ.toRingHom) f' (σ ∘ b) e η' := by
  obtain ⟨E, _, _, _, R, -, simple, bel⟩ := F.toArtin _ _ χ f b e η h (.inr rfl)
  obtain ⟨κ, M, ψ, g, a, e', η', nor, bel', -⟩ := F.ofArtin E (twist σ R) (simple_map σ simple)
  obtain ⟨art, con⟩ := belongs_twist σ bel
  have con := (con.resolve_left fun k => nomatch k.1).2
  have u (p : ℕ) (hp : p.Prime) := isArtin_unique bel'.1 art hp
  obtain rfl : M = N := Nat.eq_of_factorization_eq nor.pos.ne' h.pos.ne' fun p => by
    by_cases hp : p.Prime
    · exact_mod_cast (u p hp).2
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  obtain rfl : ψ = χ.ringHomComp σ.toRingHom := character_ext h.pos fun p hp dv => by
    rw [← (roots_unramified ψ a hp dv).2.1, (u p hp).1, (roots_unramified _ _ hp dv).2.1]
  obtain ⟨c, hc⟩ := s_inflation.1
  obtain ⟨⟨r, inf⟩, all⟩ := s_inflation.2 2 E R
  obtain ⟨τ, s, hs, -⟩ := (all r inf).2.2 c hc
  obtain ⟨rfl, con'⟩ := bel'.2.resolve_left fun k => by simpa using (k.2 τ s hs).symm.trans (con τ s hs)
  obtain rfl : e' = e := by
    have k := (con' τ s hs).symm.trans (con τ s hs)
    have := h.parity.1
    have := nor.parity.1
    interval_cases e <;> interval_cases e' <;> first | rfl | (norm_num at k)
  obtain rfl : a = σ ∘ b := by
    refine sequence_ext (by simp [zero h, zero nor]) (by simp [h.coeff.1, nor.coeff.1]) (fun p hp => ?_) (A.coefficients _ _ _ _ _ _ _ nor).product fun m n => ?_
    · rw [← roots_sum _ a, (u p hp).1, roots_sum]
    · simpa using congrArg σ ((A.coefficients _ _ _ _ _ _ _ h).product m n)
  exact ⟨g, η', nor⟩

theorem hecke_eq (v : RamanujanSelberg.Pl ℚ) : heckePolynomial χ b 0 v = X ^ 2 - C (b (nm v)) * X + C (χ (nm v)) :=
  congrArg (fun z => X ^ 2 - C (b (nm v)) * X + C z) (mul_one _)

theorem character_eq (A : Result) {f e η} (h : Normal (.maass 0) χ f b e η) : ∃ t : GaloisGroup ℚ → ℂ, ∀ r, BelongsTo χ b e r → ∀ g, (r g).val.trace = t g := by
  obtain ⟨M, ψ, g, a, e', η', src⟩ := A.oldforms _ _ χ f b h.toIsEigenform
  obtain ⟨r₀, art⟩ := src.artin rfl
  refine ⟨fun g => (r₀ g).val.trace, ?_⟩
  rintro r ⟨E, _, _, _, R, inf, bel⟩ s
  have fin : ∀ᶠ v : RamanujanSelberg.Pl ℚ in cofinite, ¬nm v ∣ N := (Newform.nm_injective₂ (RingEquiv.refl ℚ)).tendsto_cofinite.eventually
    ((Set.finite_Iic N).subset fun n hn => Nat.le_of_dvd h.pos (not_not.1 hn))
  obtain ⟨B, hB⟩ := (art.unique r).1 (fin.mono fun v dv => by
    have u := roots_unramified χ b (Newform.nm_prime_and_mem_asIdeal (RingEquiv.refl ℚ) v).1 dv
    rw [hecke_eq, ← u.2.2]
    exact ((s_inflation.2 2 E R).2 r inf).2.1 _ _ bel.1 v u.1)
  rw [hB]
  exact Matrix.trace_units_conj B _

end NewformConjugates

open NewformConjugates in
theorem conjugates (A : Result) (F : Newforms) : Conjugates := fun N χ f b e η h => by
  refine ⟨fun σ => conjugate σ A F h, fun r hr => ?_⟩
  obtain ⟨t, ht⟩ := character_eq A h
  have tr := ht r hr
  obtain ⟨E, _, _, _, R, ⟨ι, inf⟩, bel⟩ := hr
  obtain ⟨π, on, c, near⟩ := Inflation.exists_res ι (Subsingleton.elim _ _)
  have val (g) : r g = R (π g) := inf g _ (c g)
  have co := A.coefficients _ _ _ _ _ _ _ h
  refine le_antisymm (adjoin_le ?_ fun σ fix => ?_) (adjoin_le (Set.countable_range b) fun σ fix => ?_)
  · exact (Set.countable_range fun s => (R s).val.trace).mono (Set.range_subset_iff.2 fun g => by rw [val]; exact Set.mem_range_self (π g))
  · have fix (s) : σ (R s).val.trace = (R s).val.trace := by
      obtain ⟨g, rfl⟩ := on s
      exact fix _ ⟨g, by simp only [val]⟩
    have good (p : ℕ) (hp : p.Prime) (dv : ¬p ∣ N) : σ (b p) = b p ∧ σ (χ p) = χ p := by
      obtain ⟨P, hP, mem⟩ := exists_prime E hp
      obtain ⟨s, hs⟩ := Inflation.exists_frobenius hp P mem
      have u := roots_unramified χ b hp dv
      have k : (R s).val.charpoly.roots = roots χ b p := by
        rw [(Inflation.unramified bel.1 hp u.1 P mem s).2 hs, monic, roots_multiset_prod_X_sub_C]
      have k₁ : (R s).val.trace = b p := by rw [trace_eq_sum_roots_charpoly, k, roots_sum]
      have k₂ : χ p = ((R s).val.trace ^ 2 - (R (s * s)).val.trace) / 2 := by
        rw [← u.2.1, ← k, ← det_eq_prod_roots_charpoly, map_mul, Units.val_mul, det_fin_two, trace_fin_two, trace_fin_two]
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        ring
      exact ⟨k₁ ▸ fix s, by rw [k₂, map_div₀, map_sub, map_pow, fix, fix, map_ofNat]⟩
    obtain ⟨f', η', nor⟩ := conjugate σ A F h
    rw [show χ.ringHomComp σ.toRingHom = χ from character_ext h.pos fun p hp dv => (good p hp dv).2] at nor
    obtain ⟨-, rfl⟩ := F.atkinLehner.unique h nor ((eventually_gt_atTop N).mono fun p lt hp =>
      ⟨(good p hp fun dv => (Nat.le_of_dvd h.pos dv).not_gt lt).1, rfl⟩)
    rintro _ ⟨n, rfl⟩
    exact smul_left_injective ℂ h.ne (((A.coefficients _ _ _ _ _ _ _ nor).eigenvalue n).symm.trans (co.eigenvalue n))
  · have fix (n) : σ (b n) = b n := fix _ ⟨n, rfl⟩
    have bel' := belongs_twist σ bel
    rw [show χ.ringHomComp σ.toRingHom = χ from character_ext h.pos fun p hp _ => ?_, show σ ∘ b = b from funext fix] at bel'
    · have near' : ((twist σ R).comp π : GaloisGroup ℚ → GL (Fin 2) ℂ) =ᶠ[𝓝 1] fun _ => 1 := near.mono fun g e => (congrArg (twist σ R) e).trans (map_one _)
      have := ht ⟨(twist σ R).comp π, continuous_of_continuousAt_one _ (continuousAt_const.congr near'.symm)⟩ ⟨E, _, _, inferInstance, twist σ R,
        ⟨ι, fun g s e => congrArg (twist σ R) (AlgEquiv.ext fun x => ι.injective ((c g x).trans (e x).symm))⟩, bel'⟩
      rintro _ ⟨g, rfl⟩
      refine Eq.trans ?_ ((this g).trans (tr g).symm)
      simp only [val]
      exact (twist_character σ R (π g)).symm
    · have k := co.product p p
      rw [Nat.gcd_self, hp.sum_divisors, ← sq p, Nat.div_self (pow_pos hp.pos 2), h.coeff.1] at k
      have k' : χ p = b p * b p - b (p ^ 2) := by rw [k]; simp
      change σ (χ p) = χ p
      rw [k', map_sub, map_mul, fix, fix]

theorem s_conjugates (A : Result) (_R : GeneralLinearForms.MainStatements₂.Result) (F : GeneralLinearForms.MainStatements₂.AllFieldsComplements) : Conjugates := conjugates A F.free.classical.newforms

end MainClauses.ArithmeticGeometry.MaassFormsAdelic
