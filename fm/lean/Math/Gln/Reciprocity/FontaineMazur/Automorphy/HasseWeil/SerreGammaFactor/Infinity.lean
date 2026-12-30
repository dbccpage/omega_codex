import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.SerreGammaFactor.Defs
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.CompletedLFunction
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Main
import Gln.Reciprocity.FontaineMazur.Character.Main

open NumberField Matrix Filter

namespace FontaineMazurTheory.Automorphy.Serre

open Character Character.Euler Traces.Galois Local Local.Parameters

structure IsHodge (w : ℕ) (R : Multiset (RealType × ℂ)) (hodge : Multiset ℕ) (plus minus : ℕ) : Prop where
  le : ∀ a ∈ hodge, a ≤ w
  symm : hodge.map (w - ·) = hodge
  angles : R.bind (·.1.angles) = hodge.map fun a : ℕ => (2 * a - w : ℤ)
  middle : plus + minus = hodge.countP (2 * · = w)
  sign : (R.map (·.1.sign)).sum = plus - minus
  shifts : ∀ z ∈ R.bind fun a => a.1.gamma.map (· + a.2), 0 ≤ z.re
  gamma : ∀ s, HasseWeil.gammaFactor (R.bind fun a => a.1.gamma.map (· + a.2)) s = serreGamma w hodge plus minus s

section

variable {w plus plus' minus minus' : ℕ} {R R' : Multiset (RealType × ℂ)} {hodge hodge' : Multiset ℕ}

theorem IsHodge.zero : IsHodge w 0 0 0 0 := by constructor <;> simp [HasseWeil.gammaFactor, serreGamma]

theorem IsHodge.add (h : IsHodge w R hodge plus minus) (h' : IsHodge w R' hodge' plus' minus') :
    IsHodge w (R + R') (hodge + hodge') (plus + plus') (minus + minus') where
  le a mem := (Multiset.mem_add.1 mem).elim (h.le a) (h'.le a)
  symm := by rw [Multiset.map_add, h.symm, h'.symm]
  angles := by rw [Multiset.add_bind, Multiset.map_add, h.angles, h'.angles]
  middle := by rw [Multiset.countP_add, ← h.middle, ← h'.middle]; ring
  sign := by rw [Multiset.map_add, Multiset.sum_add, h.sign, h'.sign]; push_cast; ring
  shifts z := by rw [Multiset.add_bind, Multiset.mem_add]; exact (·.elim (h.shifts z) (h'.shifts z))
  gamma s := by
    rw [Multiset.add_bind, HasseWeil.gammaFactor, Multiset.map_add, Multiset.prod_add]
    refine (congrArg₂ (· * ·) (h.gamma s) (h'.gamma s)).trans ?_
    simp only [serreGamma, Multiset.filter_add, Multiset.map_add, Multiset.prod_add]; ring

private theorem exists_of_block (A : RealType) (angle : ∀ k ∈ A.angles, ∃ a b : ℕ, a + b = w ∧ k = a - b) :
    ∃ hodge plus minus, IsHodge w {(A, 0)} hodge plus minus := by
  rcases A with odd | k
  · obtain ⟨a, b, rfl, e⟩ := angle 0 (by simp [RealType.angles])
    obtain rfl : a = b := by omega
    refine ⟨{a}, (!odd).toNat, odd.toNat, ?_⟩
    cases odd <;> constructor <;> simp [RealType.angles, RealType.sign, RealType.gamma, HasseWeil.gammaFactor, serreGamma, two_mul,
      Multiset.countP_eq_card_filter, Multiset.filter_singleton]
  obtain ⟨a, b, rfl, e⟩ := angle k (by simp [RealType.angles])
  obtain rfl : a = b + k := by omega
  rcases k.eq_zero_or_pos with rfl | pos
  · refine ⟨{b, b}, 1, 1, ?_⟩
    constructor <;> simp [RealType.angles, RealType.sign, RealType.gamma, HasseWeil.gammaFactor, serreGamma, two_mul,
      Multiset.countP_eq_card_filter, Multiset.filter_singleton]
  refine ⟨{b + k, b}, 0, 0, by simp, by simpa using Multiset.pair_comm b (b + k), ?_, ?_, by simp [RealType.sign], ?_, fun s => ?_⟩
  · exact (Multiset.singleton_bind ..).trans (congrArg₂ (fun x y : ℤ => ({x, y} : Multiset ℤ)) (by push_cast; ring) (by push_cast; ring))
  · exact (Multiset.countP_eq_zero.2 (by simp; omega)).symm
  · simp [RealType.gamma]; constructor <;> positivity
  · rw [serreGamma, Multiset.insert_eq_cons, Multiset.filter_cons_of_neg _ (by omega), Multiset.filter_singleton, if_pos (by omega),
      Multiset.map_singleton, show s + ((b + k + b : ℕ) : ℂ) / 2 - b = s + k / 2 by push_cast; ring]
    simp [RealType.gamma, HasseWeil.gammaFactor, ← Complex.Gammaℝ_mul_Gammaℝ_add_one, add_assoc]

theorem exists_isHodge (shift : ∀ a ∈ R, a.2 = 0) (angle : ∀ k ∈ R.bind (·.1.angles), ∃ a b : ℕ, a + b = w ∧ k = a - b) :
    ∃ hodge plus minus, IsHodge w R hodge plus minus := by
  refine Multiset.induction_on' (p := fun R => ∃ hodge plus minus, IsHodge w R hodge plus minus) R ⟨0, 0, 0, .zero⟩ ?_
  rintro ⟨A, t⟩ S mem - ⟨_, _, _, rest⟩
  obtain rfl : t = 0 := shift _ mem
  obtain ⟨_, _, _, first⟩ := exists_of_block A fun k hk => angle k (Multiset.mem_bind.2 ⟨_, mem, hk⟩)
  exact ⟨_, _, _, Multiset.singleton_add _ S ▸ first.add rest⟩

end

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ r w m : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ}
  {𝔔 : ∀ p, PrimeAbove Ω p} {𝒮 : Set (Parameter 𝔔)} {σ : PadicAlgCl ℓ →+* ℂ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {e : Ω →+* ℂ} {c : Gal(Ω/ℚ)}

theorem exists_apply_eq (e e' : Ω →+* ℂ) : ∃ γ : Gal(Ω/ℚ), ∀ x, e (γ x) = e' x :=
  let ⟨γ, h⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) e e' (Subsingleton.elim ..)
  ⟨γ.symm, RingHom.congr_fun h⟩

variable (Ω) in
theorem exists_isConj : ∃ (e : Ω →+* ℂ) (c : Gal(Ω/ℚ)), ComplexEmbedding.IsConj e c :=
  have e := (IsAlgClosed.lift : Ω →ₐ[ℚ] ℂ).toRingHom
  ⟨e, (exists_apply_eq e (ComplexEmbedding.conjugate e)).imp fun _ h => RingHom.ext fun x => (h x).symm⟩

theorem ind_conjugation [Algebra F Ω] (central : IsTrace (inclusion Ω F).range τ) (hc : ComplexEmbedding.IsConj e c)
    {d : (F →+* ℝ) → Gal(Ω/F)} (hd : ∀ φ, IsConjugationOver φ (d φ)) : ind (inclusion Ω F).range τ c = ∑ φ, τ (inclusion Ω F (d φ)) := by
  have := Subgroup.quotient_finite_of_isOpen (inclusion Ω F).range (isOpenEmbedding_inclusion Ω F).isOpen_range
  have := Fintype.ofFinite (Gal(Ω/ℚ) ⧸ (inclusion Ω F).range)
  choose f real acts using hd
  choose γ hγ using fun φ => exists_apply_eq e (f φ)
  have mem (x y : Gal(Ω/ℚ)) : x⁻¹ * y ∈ (inclusion Ω F).range ↔ ∀ a, e (y (algebraMap F Ω a)) = e (x (algebraMap F Ω a)) := by
    rw [mem_range_inclusion_iff]
    exact forall_congr' fun a => x.symm_apply_eq.trans e.injective.eq_iff.symm
  rw [ind, finsum_eq_sum_of_fintype]
  refine (Fintype.sum_of_injective (fun φ => (γ φ : _ ⧸ (inclusion Ω F).range)) (fun φ ψ eq => RingHom.ext fun a => ?_) _ _
    (fun x out => central.zero _ fun fixed => out ?_) fun φ => ?_).symm
  · simpa only [hγ, real, Complex.ofReal_inj] using ((mem _ _).1 (QuotientGroup.eq.1 eq) a).symm
  · rw [mul_assoc, mem] at fixed
    have isReal : ComplexEmbedding.IsReal (e.comp (x.out.toRingHom.comp (algebraMap F Ω))) :=
      RingHom.ext fun a => (hc.eq _).symm.trans (fixed a)
    exact ⟨isReal.embedding, (QuotientGroup.eq.2 ((mem _ _).2 fun a => by rw [hγ, real, isReal.coe_embedding_apply]; rfl)).trans x.out_eq⟩
  · obtain ⟨h, eq⟩ := QuotientGroup.mk_out_eq_mul (inclusion Ω F).range (γ φ)
    have moved : γ φ * inclusion Ω F (d φ) = c * γ φ := AlgEquiv.ext fun y => e.injective (by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hc.eq, hγ, hγ]; exact acts φ y)
    rw [eq, ← central.conj h h.2, eq_inv_mul_of_mul_eq moved]
    exact congrArg τ (by group)

private theorem exists_series {α : Type} [PartialOrder α] [OrderTop α] [WellFoundedLT α] [WellFoundedGT α] {good : α → Prop} (top : good ⊤) (A : α) :
    ∃ (n : ℕ) (W : ℕ → α), W 0 = A ∧ W n = ⊤ ∧ ∀ i < n, Minimal (fun U => W i < U ∧ good U) (W (i + 1)) := by
  induction A using WellFoundedGT.induction with | _ A ih =>
  rcases eq_top_or_lt_top A with rfl | lt
  · exact ⟨0, ⊤, rfl, rfl, nofun⟩
  obtain ⟨B, min⟩ := exists_minimal_of_wellFoundedLT (fun U => A < U ∧ good U) ⟨⊤, lt, top⟩
  obtain ⟨n, W, rfl, last, step⟩ := ih B min.1.1
  exact ⟨n + 1, (Nat.casesOn · A W), rfl, last, Nat.forall_lt_succ_left.2 ⟨min, step⟩⟩

variable [IsAlgClosed Ω]

theorem hasAverage_of_multiplicity [Algebra F Ω] {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} (e : Ω ≃ₐ[F] AlgebraicClosure F)
    (arithmetic : IsArithmetic bad (inclusion Ω F).range w (extendedTrace (ρ.comp e.autCongr.toMonoidHom))) (h : HasTateMultiplicity ρ w m)
    {k : ℕ} (even : w = 2 * k) :
    HasAverage (fun g => ind (inclusion Ω F).range (extendedTrace (ρ.comp e.autCongr.toMonoidHom)) g * (inverseCyclotomic Ω ℓ ^ k) g⁻¹) m := by
  obtain ⟨n, W, bot, top, step⟩ := exists_series (good := fun U : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ) =>
    ∀ σ, ∀ v ∈ U, (ρ σ).val *ᵥ v ∈ U) (fun _ _ _ => trivial) ⊥
  have := arithmetic.finiteIndex
  have count := hasAverage_of_series (ρ := Linear.onColumns ((Units.coeHom _).comp (ρ.comp e.autCongr.toMonoidHom)))
    ((inverseCyclotomic Ω ℓ ^ k).comp (inclusion Ω F)) bot top (by simp only [e.autCongr.surjective.forall] at step; exact step)
  have tate (g : Gal(Ω/F)) := inverseCyclotomic_pow_eq (ℓ := ℓ) e.toRingHom (g := inclusion Ω F g)
    (g' := (e.autCongr g).toRingEquiv) (fun x => congrArg (e <| g ·) (e.symm_apply_apply x)) k
  rw [h.2 k n W even bot top step]
  simp only [e.autCongr.surjective.forall, ← tate]
  refine arithmetic.isTrace.hasAverage_ind_mul _ ?_
  simp only [extendedTrace_inclusion, Linear.character_onColumns] at count ⊢
  exact count

theorem exists_belongs_isHodge [Inputs.EllipticCurves] (h : IsComplete σ 𝒮) (ar : IsArithmetic bad ⊤ w τ) (hc : ComplexEmbedding.IsConj e c) :
    ∃ P hodge plus minus, Belongs σ 𝒮 w τ P ∧ IsHodge w P.real hodge plus minus ∧ σ (τ c) = Complex.I ^ w * (plus - minus) ∧
      ∀ k, w = 2 * k → ∃ m ≤ plus, HasAverage (fun g => τ g * (inverseCyclotomic Ω ℓ ^ k) g⁻¹) m := by
  obtain ⟨n, χ, part, rfl⟩ := ar.isTrace.exists_eq_sum
  choose P mem traces using fun i => h.exists_mem (ar.of_isSummand (part i).2) (part i).1
  have each (i) : ∃ hodge plus minus, IsHodge w (P i).real hodge plus minus ∧ σ (χ i c) = Complex.I ^ w * (plus - minus) ∧
      ∀ k, w = 2 * k → ∃ m ≤ plus, HasAverage (fun g => χ i g * (inverseCyclotomic Ω ℓ ^ k) g⁻¹) m := by
    obtain ⟨r, ρ, irr, eq⟩ := exists_isIrreducibleArithmetic (ar.of_isSummand (part i).2) (part i).1
    have alg := h.isAlgebraic (fun _ _ members => h.logConductor members) irr (mem i) (by have := traces i; rwa [← eq] at this)
    obtain ⟨hodge, plus, minus, blocks⟩ := exists_isHodge alg.shift_eq alg.angles
    have sign := blocks.sign ▸ alg.sign e c hc
    rw [← eq]
    refine ⟨hodge, plus, minus, blocks, sign, fun k even => ?_⟩
    have : NeZero r := ⟨irr.pos.ne'⟩
    have mean := Linear.IsSimple.hasAverage (ρ := Linear.onColumns ((Units.coeHom _).comp ρ)) (inverseCyclotomic Ω ℓ ^ k) irr.irreducible
    simp only [Linear.character_onColumns] at mean
    split_ifs at mean with scalar
    · have value : (ρ c).val = (inverseCyclotomic Ω ℓ ^ k) c • 1 := Matrix.mulVec_injective (funext fun v => (scalar c v).trans (by simp [smul_mulVec]))
      have : (r : ℂ) = plus - minus := by simpa [value, Infinity.Sign.inverseCyclotomic_conjugation hc, even, pow_mul] using sign
      have : r + minus = plus := mod_cast eq_sub_iff_add_eq.1 this
      exact ⟨1, by have := irr.pos; omega, by rw [Nat.cast_one]; exact mean⟩
    · exact ⟨0, plus.zero_le, by rw [Nat.cast_zero]; exact mean⟩
  choose hodge plus minus blocks sign pole using each
  refine ⟨∑ i, P i, ∑ i, hodge i, ∑ i, plus i, ∑ i, minus i, ⟨sum_mem fun i _ => AddSubmonoid.subset_closure (mem i),
    (eventually_all.2 traces).mono fun _ => Parameter.hasTraces_sum _⟩, ?_, by simp [sign, ← Finset.mul_sum], fun k even => ?_⟩
  · induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => exact .zero
    | cons i S _ ih => simp only [Finset.sum_cons]; exact (blocks i).add ih
  · choose m le mean using (pole · k even)
    exact ⟨∑ i, m i, Finset.sum_le_sum fun i _ => le i, by simpa only [Finset.sum_fn, Finset.sum_mul, Nat.cast_sum] using HasAverage.sum mean .univ⟩

end FontaineMazurTheory.Automorphy.Serre
