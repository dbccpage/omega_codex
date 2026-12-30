import Gln.Reciprocity.LocalLanglands.WeilGroups.FrobeniusElements

open NumberField Filter RamanujanSelberg
open scoped ComplexConjugate Topology Pointwise

noncomputable section
namespace LocalLanglandsTheory
namespace WeilAux
variable (D : Datum)

theorem mem_prime (p : Nat.Primes) (x : D.Z) (a : 𝓞 Qb) : a ∈ D.prime p x ↔ D.gal x • a ∈ D.P p := Iff.rfl

theorem prime_eq (p : Nat.Primes) (x : D.Z) : D.prime p x = (D.gal x)⁻¹ • D.P p := by
  ext a
  rw [mem_prime, Ideal.mem_inv_pointwise_smul_iff]

theorem prime_max (p : Nat.Primes) (x : D.Z) : (D.prime p x).IsMaximal ∧ ((p : ℕ) : 𝓞 Qb) ∈ D.prime p x := by
  have := (D.max p).1
  refine ⟨Ideal.comap_isMaximal_of_surjective _ fun a => ⟨(D.gal x)⁻¹ • a, smul_inv_smul _ _⟩, ?_⟩
  rw [Datum.prime, Ideal.mem_comap, map_natCast]
  exact (D.max p).2

theorem prime_onto (P : Ideal (𝓞 Qb)) (hP : P.IsMaximal) : ∃ p x, D.prime p x = P := by
  obtain ⟨p, hp, h⟩ := exists_prime P
  have := (D.max ⟨p, hp⟩).1
  obtain ⟨σ, hσ⟩ := conj_of_prime (D.P ⟨p, hp⟩) P hp (D.max ⟨p, hp⟩).2 h
  obtain ⟨x, hx⟩ := D.onto σ⁻¹
  exact ⟨⟨p, hp⟩, x, (prime_eq D _ x).trans (by rw [hx, inv_inv]; exact hσ.symm)⟩

theorem w_one (p : Nat.Primes) : D.w p 1 = 1 := by
  have := D.w_mul p 1 1 0 0 deg_one deg_one
  rw [mul_one] at this
  exact left_eq_mul.1 this

theorem loc_mul (p : Nat.Primes) (x : D.Z) (σ τ : GQ) (c c' : SU2) (h : D.MemWeilGroup p x σ) (h' : D.MemWeilGroup p x τ) :
    D.loc p x (σ * τ) (c * c') = D.loc p x σ c * D.loc p x τ c' := by
  obtain ⟨m, h⟩ := h
  obtain ⟨n, h'⟩ := h'
  have e : D.gal x * (σ * τ) * (D.gal x)⁻¹ = (D.gal x * σ * (D.gal x)⁻¹) * (D.gal x * τ * (D.gal x)⁻¹) := by group
  have hc := D.comm p _ _ c (deg_conj _ h')
  rw [Datum.loc, Datum.loc, Datum.loc, e, D.w_mul p _ _ _ _ (deg_conj _ h) (deg_conj _ h'), map_mul]
  generalize D.w p (D.gal x * τ * (D.gal x)⁻¹) = b at *
  generalize D.w p (D.gal x * σ * (D.gal x)⁻¹) = a
  calc x⁻¹ * (a * b * (D.s p c * D.s p c')) * x = x⁻¹ * (a * (b * D.s p c) * D.s p c') * x := by simp only [mul_assoc]
    _ = _ := by rw [hc]; group

theorem loc_gal (p : Nat.Primes) (x : D.Z) (σ : GQ) (c : SU2) (h : D.MemWeilGroup p x σ) : D.gal (D.loc p x σ c) = σ := by
  obtain ⟨m, h⟩ := h
  rw [Datum.loc, map_mul, map_mul, map_mul, map_inv, D.w_gal p _ _ (deg_conj _ h), D.s_gal]
  group

theorem isOpen_fix (A : Set Qb) (hA : A.Finite) : IsOpen {g | ∀ a ∈ A, D.gal g a = a} := by
  have : {g | ∀ a ∈ A, D.gal g a = a} = ⋂ a ∈ A, {g | D.gal g a = a} := by ext; simp
  rw [this]
  exact hA.isOpen_biInter fun a _ => D.isOpen a

theorem isOpen_H (K : Type) [Field K] [NumberField K] (ε : K →+* Qb) : IsOpen {g | D.H ε g} := by
  let b := Module.finBasis ℚ K
  convert isOpen_fix D (Set.range fun i => ε (b i)) (Set.finite_range _) using 2 with g
  ext g
  refine ⟨fun h => ?_, fun h a => ?_⟩
  · rintro _ ⟨i, rfl⟩; exact h _
  · have : ((D.gal g : Qb →+* Qb).comp ε).toRatAlgHom.toLinearMap = ε.toRatAlgHom.toLinearMap :=
      b.ext fun i => h _ ⟨i, rfl⟩
    exact LinearMap.congr_fun this a

theorem gal_cont : Continuous D.gal := by
  refine continuous_of_continuousAt_one D.gal fun U hU => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨E, hE, hU⟩ := hU
  have : NumberField E := {}
  refine mem_map.2 (mem_of_superset ((isOpen_H D E (algebraMap E Qb)).mem_nhds fun a => by simp) fun g hg => hU ?_)
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha => hg ⟨a, ha⟩

theorem inW_of_weil (K : Type) [Field K] [NumberField K] (ε : K →+* Qb) (v : Pl K) (p : Nat.Primes) (x : D.Z) (σ : GQ) (m : ℤ)
    (h : D.Weil ε v p x σ m) : D.MemWeilGroup p x σ := by
  obtain ⟨f, hf⟩ := absNorm_eq v p.2 ((h.1 _).2 (by rw [map_natCast]; exact (prime_max D p x).2))
  exact ⟨f * m, deg_of_pow (hf ▸ h.2.2)⟩

theorem weil_ex (K : Type) [Field K] [NumberField K] (ε : K →+* Qb) (v : Pl K) (m : ℤ) : ∃ p x σ, D.Weil ε v p x σ m := by
  let := ε.toAlgebra
  have := galoisK K
  have := v.isMaximal
  have : Finite (𝓞 K ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  obtain ⟨P, hP, hv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Qb) v.asIdeal
  obtain ⟨σ, hσ⟩ := exists_frob K Qb v.asIdeal P
  obtain ⟨p, x, rfl⟩ := prime_onto D P hP
  let τ : GQ := σ.restrictScalars ℚ
  have h1 : Deg (D.prime p x) (Ideal.absNorm v.asIdeal) τ 1 := ⟨1, 0, by simp, fun y => by
    rw [pow_zero, pow_one, pow_one, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact hσ y⟩
  refine ⟨p, x, τ ^ m, fun a => ?_, fun a => ?_, deg_zpow h1 m⟩
  · rw [hv.over]; rfl
  · have : τ ∈ MulAction.stabilizer GQ (ε a) := σ.commutes a
    exact Subgroup.zpow_mem _ this m

theorem smooth (K : Type) [Field K] [NumberField K] (ε : K →+* Qb) (n : ℕ) (ρ : D.Z → Mat n) (p : Nat.Primes) (x : D.Z) (hρ : D.IsRep ε ρ) :
    ∃ N : IntermediateField ℚ Qb, FiniteDimensional ℚ N ∧
      ∀ σ, Deg (D.prime p x) p σ 0 → σ ∈ N.fixingSubgroup → ρ (D.loc p x σ 1) = 1 := by
  obtain ⟨U, hU, hs⟩ := no_small n
  have hH : {g | D.H ε g} ∈ 𝓝 (1 : D.Z) := (isOpen_H D K ε).mem_nhds fun a => by simp
  have h1 : ρ ⁻¹' U ∈ 𝓝 (1 : D.Z) := hρ.cont.continuousAt hH (by rw [hρ.one]; exact hU)
  have h2 : (fun g => x⁻¹ * g * x) ⁻¹' (ρ ⁻¹' U ∩ {g | D.H ε g}) ∈ 𝓝 (1 : D.Z) :=
    (by fun_prop : Continuous fun g : D.Z => x⁻¹ * g * x).continuousAt.preimage_mem_nhds (by simpa using ⟨h1, hH⟩)
  obtain ⟨A, hA⟩ := D.w_cont p _ h2
  have := galoisQ
  have : Finite ((fun a => (D.gal x)⁻¹ a) '' (A : Set Qb)) := (A.finite_toSet.image _).to_subtype
  refine ⟨IntermediateField.adjoin ℚ ((fun a => (D.gal x)⁻¹ a) '' (A : Set Qb)),
    IntermediateField.finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral a, fun σ hσ hN => ?_⟩
  have key : ∀ k : ℕ, ρ (D.loc p x (σ ^ k) 1) ∈ U ∧ D.H ε (D.loc p x (σ ^ k) 1) := by
    intro k
    have := hA _ (deg_conj _ (deg_pow hσ k)) fun a ha => by
      have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (Subgroup.pow_mem _ hN k) _
        (IntermediateField.subset_adjoin ℚ _ ⟨a, ha, rfl⟩)
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, this, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    rw [Datum.loc, map_one, mul_one]
    exact this
  have hp : ∀ k : ℕ, ρ (D.loc p x (σ ^ k) 1) = ρ (D.loc p x σ 1) ^ k := by
    intro k
    induction k with
    | zero => simp [Datum.loc, w_one, hρ.one]
    | succ k ih =>
      have e := loc_mul D p x (σ ^ k) σ 1 1 ⟨0, deg_pow hσ k⟩ ⟨0, hσ⟩
      rw [mul_one] at e
      rw [pow_succ, e, hρ.mul _ _ (key k).2 (by simpa using (key 1).2), ih, pow_succ]
  exact hs _ fun k => hp _ ▸ (key _).1

theorem emb_onto (e : Qb →+* ℂ) : ∃ x, e = D.e.comp (D.gal x : Qb →+* Qb) := by
  have := galoisQ
  obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) D.e e (Subsingleton.elim _ _)
  obtain ⟨x, hx⟩ := D.onto σ.symm
  exact ⟨x, by rw [hx, hσ]⟩

theorem inv_apply_eq (g : GQ) (a b : Qb) : g⁻¹ a = b ↔ a = g b := g.symm_apply_eq

end WeilAux

open WeilAux in
theorem s_weil : St_weil := fun D =>
  { max := prime_max D
    onto := prime_onto D
    move := fun p x y => by rw [prime_eq, prime_eq, map_mul, mul_inv_rev, mul_smul]
    conjugation₂ := fun p x y σ c => by
      have e : D.gal (x * y) * ((D.gal y)⁻¹ * σ * D.gal y) * (D.gal (x * y))⁻¹ = D.gal x * σ * (D.gal x)⁻¹ := by
        rw [map_mul]; group
      rw [Datum.loc, Datum.loc, e]; group
    one := fun p x => by simp [Datum.loc, w_one]
    mul := loc_mul D
    gal := loc_gal D
    cont := fun p x σ => (continuous_const.mul (continuous_const.mul (D.s_cont p))).mul continuous_const
    inW := fun K _ _ ε v p x σ m h => ⟨inW_of_weil D K ε v p x σ m h, fun c a => by
      rw [loc_gal D p x σ c (inW_of_weil D K ε v p x σ m h)]; exact h.2.1 a⟩
    ex := weil_ex D
    isOpen := isOpen_H D
    galCont := gal_cont D
    smooth := smooth D
    embOnto := emb_onto D
    real := fun K _ _ ε x => by
      rw [ComplexEmbedding.isReal_iff, RingHom.ext_iff]
      refine forall_congr' fun a => ?_
      rw [map_mul, map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply, inv_apply_eq, ← D.e.injective.eq_iff, D.j_gal]
      rfl
    embEq := fun K _ _ ε x y => by
      rw [RingHom.ext_iff]
      refine forall_congr' fun a => ?_
      rw [map_mul, map_inv, AlgEquiv.mul_apply, inv_apply_eq, ← D.e.injective.eq_iff, eq_comm]
      rfl
    embAll := fun K _ _ ε τ => by
      let := ε.toAlgebra
      have := galoisK K
      obtain ⟨x, hx⟩ := emb_onto D (ComplexEmbedding.lift Qb τ)
      exact ⟨x, by rw [Datum.emb, ← hx]; exact ComplexEmbedding.lift_comp_algebraMap Qb τ⟩ }

end LocalLanglandsTheory
