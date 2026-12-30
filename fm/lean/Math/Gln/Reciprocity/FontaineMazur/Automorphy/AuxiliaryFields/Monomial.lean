import Gln.Reciprocity.FontaineMazur.Automorphy.AuxiliaryFields.Restriction

open NumberField Filter Topology Matrix

namespace FontaineMazurTheory.Automorphy.Fields

open Character Traces.Galois

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {q : ℕ} [NeZero q]

variable (Ω q) in
private theorem exists_plane : ∃ Ψ : Gal(Ω/ℚ) →* Multiplicative (ZMod q) × Multiplicative (ZMod q),
    Function.Surjective Ψ ∧ IsOpen (Ψ.ker : Set Gal(Ω/ℚ)) := by
  have quot (B : ℕ) : ∃ l > B, l.Prime ∧ ∃ f : (ZMod l)ˣ →* Multiplicative (ZMod q), Function.Surjective f := by
    obtain ⟨l, hl, big, mod⟩ := Nat.exists_prime_gt_modEq_one B (NeZero.ne q)
    have := Fact.mk hl
    have dvd : q ∣ Nat.card (ZMod l)ˣ := by rw [Nat.card_units, Nat.card_zmod]; exact mod.symm.dvd'
    have e := (zmodCyclicMulEquiv (G := (ZMod l)ˣ) inferInstance).symm
    exact ⟨l, big, hl, (ZMod.castHom dvd (ZMod q)).toAddMonoidHom.toMultiplicative.comp e.toMonoidHom,
      (ZMod.castHom_surjective dvd).comp e.surjective⟩
  obtain ⟨l, -, hl, f, hf⟩ := quot 0
  obtain ⟨m, lt, hm, g, hg⟩ := quot l
  have : NeZero (l * m) := ⟨mul_ne_zero hl.ne_zero hm.ne_zero⟩
  obtain ⟨F, _, _, _⟩ : ∃ (F : Type) (_ : Field F) (_ : NumberField F), IsCyclotomicExtension {l * m} ℚ F :=
    ⟨CyclotomicField (l * m) ℚ, inferInstance, inferInstance, CyclotomicField.isCyclotomicExtension _ _⟩
  have := IsCyclotomicExtension.isGalois {l * m} ℚ F
  obtain ⟨_⟩ : Nonempty (Algebra F Ω) := ⟨(IsAlgClosed.lift : F →ₐ[ℚ] Ω).toRingHom.toAlgebra⟩
  have e := (IsCyclotomicExtension.Rat.galEquivZMod (l * m) F).trans
    ((Units.mapEquiv (ZMod.chineseRemainder ((Nat.coprime_primes hl hm).2 lt.ne)).toMulEquiv).trans .prodUnits)
  exact ⟨((f.prodMap g).comp e.toMonoidHom).comp (restrict Ω F), ((hf.prodMap hg).comp e.surjective).comp (AlgEquiv.restrictNormalHom_surjective Ω),
    Subgroup.isOpen_mono (Subgroup.ker_le_comap (restrict Ω F) ((f.prodMap g).comp e.toMonoidHom).ker) (isOpen_ker_restrict Ω F)⟩

variable (Ω) in
theorem exists_cyclic_cover (hq : q.Prime) : ∃ (l : ℕ) (ψ : Fin l → Gal(Ω/ℚ) →* Multiplicative (Fin q)),
    (∀ i, Function.Surjective (ψ i) ∧ IsOpen ((ψ i).ker : Set Gal(Ω/ℚ))) ∧ ∀ g, ∃ i, ψ i g = 1 := by
  obtain ⟨Ψ, onto, isOpen⟩ := exists_plane Ω q
  have := Fact.mk hq
  have line (x : Multiplicative (ZMod q) × Multiplicative (ZMod q)) : ∃ f : _ →* Multiplicative (ZMod q), f x = 1 ∧ Function.Surjective f := by
    rcases eq_or_ne x.1 1 with h | h
    · exact ⟨.fst _ _, h, Prod.fst_surjective⟩
    obtain ⟨n, hn⟩ := mem_powers_of_prime_card (p := q) (g' := x.2) (by simp) h
    exact ⟨.snd _ _ / .fst _ _ ^ n, div_eq_one.2 hn.symm, fun y => ⟨(1, y), by simp⟩⟩
  choose f one surj using line
  obtain ⟨l, ⟨e⟩⟩ := Finite.exists_equiv_fin (Multiplicative (ZMod q) × Multiplicative (ZMod q))
  have c := (ZMod.finEquiv q).symm.toAddEquiv.toMultiplicative
  exact ⟨l, fun i => (c.toMonoidHom.comp (f (e.symm i))).comp Ψ, fun i => ⟨(c.surjective.comp (surj _)).comp onto,
    Subgroup.isOpen_mono (fun g h => by simp [MonoidHom.mem_ker.1 h]) isOpen⟩, fun g => ⟨e (Ψ g), by simp [one]⟩⟩

variable {ψ : Gal(Ω/ℚ) →* Multiplicative (Fin q)}

private theorem exists_roots (odd : Odd q) (onto : Function.Surjective ψ) (isOpen : IsOpen (ψ.ker : Set Gal(Ω/ℚ))) :
    ∃ (y : Fin q → Ω) (c : Gal(Ω/ℚ)) (a : Fin q), (∀ i, y i ≠ 0) ∧ (∀ g i, g (y i) ^ 2 = y ((ψ g).toAdd + i) ^ 2) ∧ ψ c = 1 ∧
      ∀ i, c (y i) = (if i = a then -1 else 1 : ℤˣ) * y i := by
  obtain ⟨x, hx⟩ : ∃ x : Ω, ∀ g g' : Gal(Ω/ℚ), g x = g' x ↔ ψ g = ψ g' := by
    obtain ⟨F, _, _, _, _, e⟩ := exists_ker_restrict_eq ψ.ker isOpen
    let b := Field.powerBasisOfFiniteOfSeparable ℚ F
    refine ⟨algebraMap F Ω b.gen, fun g g' => ?_⟩
    rw [ψ.eq_iff, ← e, ← MonoidHom.eq_iff, ← g.restrictNormal_commutes F, ← g'.restrictNormal_commutes F, (algebraMap F Ω).injective.eq_iff]
    exact ⟨fun h => AlgEquiv.coe_toAlgHom_injective (b.algHom_ext h), fun h => AlgEquiv.congr_fun h _⟩
  obtain ⟨θ, inj, act⟩ : ∃ θ : Fin q → Ω, θ.Injective ∧ ∀ (g : Gal(Ω/ℚ)) i, g (θ i) = θ ((ψ g).toAdd + i) := by
    choose γ hγ using onto
    exact ⟨fun i => γ (.ofAdd i) x, fun i j e => by simpa [hx, hγ] using e, fun g i => (hx (g * _) _).2 (by simp [hγ])⟩
  obtain ⟨e⟩ : Nonempty (Ω →+* ℂ) := ⟨(IsAlgClosed.lift : Ω →ₐ[ℚ] ℂ)⟩
  obtain ⟨c, hc⟩ : ∃ c : Gal(Ω/ℚ), ∀ z, e (c z) = starRingEnd ℂ (e z) :=
    let ⟨c, h⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) e (ComplexEmbedding.conjugate e) (Subsingleton.elim ..)
    ⟨c.symm, RingHom.congr_fun h⟩
  have one : ψ c = 1 := (pow_eq_one_iff_of_coprime odd.coprime_two_left).1
    ⟨by rw [← map_pow, show c ^ 2 = 1 from AlgEquiv.ext fun z => e.injective (by simp [sq, hc]), map_one],
      by simpa using pow_card_eq_one (x := ψ c)⟩
  choose r hr using fun i => (Complex.conj_eq_iff_real (z := e (θ i))).1 (by simp [← hc, act, one])
  obtain ⟨a, least⟩ := Finite.exists_min r
  obtain ⟨b, below, hb⟩ := (eventually_all.2 fun i : {i // i ≠ a} =>
    eventually_lt_nhds ((least i).lt_of_ne' fun k => i.2 (inj (e.injective (by rw [hr, hr, k]))))).exists_gt
  obtain ⟨t, t₁, t₂⟩ := exists_rat_btwn below
  choose y hy using fun i => IsAlgClosed.exists_pow_nat_eq (θ i - t) two_pos
  have square (g : Gal(Ω/ℚ)) (i) : g (y i) ^ 2 = y ((ψ g).toAdd + i) ^ 2 := by rw [← map_pow, hy, hy, map_sub, act, map_ratCast]
  have val (i) : (e (y i)).re ^ 2 - (e (y i)).im ^ 2 = r i - t := by simpa [sq, hr] using congrArg (fun z => (e z).re) (hy i)
  have neg : c (y a) ≠ y a := fun k => by
    have := Complex.conj_eq_iff_im.1 ((hc _).symm.trans (congrArg e k))
    nlinarith [val a, sq_nonneg (e (y a)).re]
  have pos (i) (hi : i ≠ a) : c (y i) ≠ -y i := fun k => by
    have : (e (y i)).re = 0 := by simpa [hc, self_eq_neg] using congrArg (fun z => (e z).re) k
    nlinarith [val i, sq_nonneg (e (y i)).im, hb ⟨i, hi⟩]
  refine ⟨y, c, a, fun i k => pos i (fun e => neg (by simp [← e, k])) (by simp [k]), square, one, fun i => ?_⟩
  have : c (y i) = y i ∨ c (y i) = -y i := sq_eq_sq_iff_eq_or_eq_neg.1 (by simpa [one] using square c i)
  by_cases hi : i = a
  · simpa [hi, neg] using this
  · simpa [hi, pos] using this

variable {G : Type} [Group G]

def IsSigned (ψ : G →* Multiplicative (Fin q)) (ρ : G →* Matrix (Fin q) (Fin q) ℂ) : Prop :=
  ∀ g, ∃ ε : Fin q → ℤˣ, ∀ j i, ρ g j i = if j = (ψ g).toAdd + i then ((ε i : ℤ) : ℂ) else 0

def signChange (a : Fin q) : Matrix (Fin q) (Fin q) ℂ := diagonal fun i => if i = a then -1 else 1

theorem exists_signed (odd : Odd q) (onto : Function.Surjective ψ) (isOpen : IsOpen (ψ.ker : Set Gal(Ω/ℚ))) :
    ∃ ρ, IsSigned ψ ρ ∧ (∀ᶠ g in 𝓝 1, ρ g = 1) ∧ ∃ c a, ρ c = signChange a := by
  obtain ⟨y, c, a, ne, square, one, conj⟩ := exists_roots odd onto isOpen
  have sign (g : Gal(Ω/ℚ)) (i) : ∃ ε : ℤˣ, g (y i) = ε * y ((ψ g).toAdd + i) :=
    (sq_eq_sq_iff_eq_or_eq_neg.1 (square g i)).elim (fun h => ⟨1, by simpa⟩) fun h => ⟨-1, by simpa⟩
  choose ε hε using sign
  have unique {g : Gal(Ω/ℚ)} {i} (u : ℤˣ) (h : g (y i) = u * y ((ψ g).toAdd + i)) : ε g i = u :=
    Units.ext (Int.cast_injective (mul_right_cancel₀ (ne _) ((hε g i).symm.trans h)))
  let ρ (g : Gal(Ω/ℚ)) : Matrix (Fin q) (Fin q) ℂ := of fun j i => if j = (ψ g).toAdd + i then ((ε g i : ℤ) : ℂ) else 0
  have near : ∀ᶠ g in 𝓝 1, ρ g = 1 := by
    filter_upwards [isOpen.mem_nhds (one_mem _), eventually_all.2 fun i =>
      (stabilizer_isOpen_of_isIntegral (K := ℚ) (y i)).eventually_mem (one_mem _)] with g (h : ψ g = 1) (fix : ∀ i, g (y i) = y i)
    ext j i
    simp [ρ, h, one_apply, unique (g := g) (i := i) 1 (by simp [h, fix])]
  refine ⟨⟨⟨ρ, near.self_of_nhds⟩, fun g g' => ?_⟩, fun g => ⟨ε g, fun _ _ => rfl⟩, near, c, a, ?_⟩ <;> ext j i
  · simp [ρ, mul_apply, add_assoc, unique (g := g * g') (i := i) (ε g ((ψ g').toAdd + i) * ε g' i) (by
      rw [AlgEquiv.mul_apply, hε, map_mul, hε]; simp [add_assoc]; ring)]
  · change ite _ _ _ = _
    rw [unique _ ((conj i).trans (by rw [one, toAdd_one, zero_add]))]
    by_cases h : j = i <;> by_cases h' : i = a <;> simp_all only [signChange, diagonal_apply, toAdd_one, zero_add] <;> simp

namespace IsSigned

variable {ψ : G →* Multiplicative (Fin q)} {ρ : G →* Matrix (Fin q) (Fin q) ℂ} (h : IsSigned ψ ρ) {g : G}
include h

theorem exists_diagonal (one : ψ g = 1) : ∃ ε : Fin q → ℤˣ, ρ g = diagonal fun i => ((ε i : ℤ) : ℂ) :=
  (h g).imp fun ε e => by ext j i; by_cases k : j = i <;> simp [e, one, k]

theorem trace_ne_zero (odd : Odd q) (one : ψ g = 1) : (ρ g).trace ≠ 0 := by
  obtain ⟨ε, e⟩ := h.exists_diagonal one
  have two : ∀ u : ℤˣ, ((u : ℤ) : ZMod 2) = 1 := by decide
  rw [e, trace_diagonal, ← Int.cast_sum, Int.cast_ne_zero]
  exact ne_of_apply_ne (Int.cast (R := ZMod 2)) (by simp [two, odd.natCast_zmod_two])

theorem norm_root {z : ℂ} (hz : z ∈ (ρ g).charpoly.roots) : ‖z‖ = 1 := by
  obtain ⟨ε, e⟩ := h.exists_diagonal (g := g ^ q) (by simpa using pow_card_eq_one (x := ψ g))
  have := spectrum.pow_mem_pow _ q (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hz))
  rw [← map_pow, e, spectrum_diagonal] at this
  obtain ⟨i, hi⟩ := this
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg z) (NeZero.ne q), ← norm_pow, ← hi]
  rcases Int.units_eq_one_or (ε i) with k | k <;> simp [k]

theorem irreducible (three : 3 ≤ q) {c : G} {a : Fin q} (hc : ρ c = signChange a) {H : Subgroup G} (onto : ∀ x, ∃ g ∈ H, ψ g = x)
    (comm : ∀ g g', g * c * g⁻¹ * (g' * c * g'⁻¹)⁻¹ ∈ H) {W : Submodule ℂ (Fin q → ℂ)} (stable : ∀ g ∈ H, ∀ w ∈ W, ρ g *ᵥ w ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  have conj (b) : ∃ g, ρ (g * c * g⁻¹) = signChange b := by
    obtain ⟨g, -, e⟩ := onto (.ofAdd (b - a))
    obtain ⟨ε, hε⟩ := h g
    refine ⟨g, ((Group.isUnit g).map ρ).mul_right_cancel ?_⟩
    rw [← map_mul, inv_mul_cancel_right, map_mul, hc]
    ext j i
    rw [signChange, signChange, mul_diagonal, diagonal_mul, hε, e, toAdd_ofAdd]
    by_cases k : j = b - (a - i) <;> simp [k, sub_add, sub_eq_zero, eq_comm (a := a)]
  have pair (i j) {w} (hw : w ∈ W) : w - signChange i *ᵥ signChange j *ᵥ w ∈ W := by
    obtain ⟨g, e⟩ := conj i
    obtain ⟨g', e'⟩ := conj j
    have inv : ρ (g' * c * g'⁻¹)⁻¹ = signChange j := left_inv_eq_right_inv (a := signChange j) (by rw [← e', ← map_mul, inv_mul_cancel, map_one]) (by
      rw [signChange, diagonal_mul_diagonal, ← diagonal_one]; congr; ext; split_ifs <;> simp)
    rw [mulVec_mulVec, ← e, ← inv, ← map_mul]
    exact sub_mem hw (stable _ (comm g g') w hw)
  refine or_iff_not_imp_left.2 fun ne => ?_
  obtain ⟨w, hw, ne⟩ := W.ne_bot_iff.1 ne
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.1 ne
  obtain ⟨j, ji, -⟩ := Fin.exists_ne_and_ne_of_two_lt i i three
  obtain ⟨k, ki, kj⟩ := Fin.exists_ne_and_ne_of_two_lt i j three
  have first : Pi.single i 1 ∈ W := by
    refine (W.smul_mem_iff (s := 4 * w i) (by simpa)).1 (Eq.subst (funext fun x => ?_) (pair i j (pair i k hw)))
    simp only [Pi.sub_apply, signChange, mulVec_diagonal, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    clear * - ji ki kj; grind
  refine (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun ℂ _)).2 fun b => ?_
  obtain ⟨g, mem, e⟩ := onto (.ofAdd (b - i))
  obtain ⟨ε, hε⟩ := h g
  refine (W.smul_mem_iff (s := ((ε i : ℤ) : ℂ)) (by simp)).1 (Eq.subst (funext fun x => ?_) (stable g mem _ first))
  simp [hε, e, Pi.single_apply]

end IsSigned

end FontaineMazurTheory.Automorphy.Fields
