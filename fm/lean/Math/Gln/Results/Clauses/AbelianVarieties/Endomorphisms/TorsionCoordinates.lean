import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms.TorsionCoordinates
open Matrix Module

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

lemma exists_pow_integral {n : ℕ} (x : Fin n → ℚ_[ℓ]) : ∃ k : ℕ, ∀ i, ‖((ℓ ^ k) • x) i‖ ≤ 1 := by
  have h1 : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.out.one_lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖x‖ h1
  refine ⟨k, fun i => ?_⟩
  have hp : (0 : ℝ) < (ℓ : ℝ) ^ k := by positivity
  rw [Pi.smul_apply, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ hp, mul_one]
  exact (norm_le_pi_norm x i).trans hk.le

section torsion
variable {A : Type} [AddCommGroup A] {n : ℕ}

omit hℓ in
lemma card_ker (h : ∀ m : ℕ, Nat.card {y : A // (ℓ ^ m) • y = 0} = (ℓ ^ m) ^ n) (m : ℕ) :
    Nat.card (nsmulAddMonoidHom (ℓ ^ m) : A →+ A).ker = (ℓ ^ m) ^ n := h m

lemma exists_div (h : ∀ m : ℕ, Nat.card {y : A // (ℓ ^ m) • y = 0} = (ℓ ^ m) ^ n) (m : ℕ) (y : A) (hy : (ℓ ^ m) • y = 0) :
    ∃ z : A, ℓ • z = y := by
  let K : ℕ → AddSubgroup A := fun m => (nsmulAddMonoidHom (ℓ ^ m) : A →+ A).ker
  have hK : ∀ m, Nat.card (K m) = (ℓ ^ m) ^ n := card_ker h
  have hpos : ∀ m, 0 < (ℓ ^ m) ^ n := fun m => pow_pos (pow_pos hℓ.out.pos _) _
  have hfin : ∀ m, Finite (K m) := fun m => Nat.finite_of_card_ne_zero (by rw [hK]; exact (hpos m).ne')
  let φ : K (m + 1) →+ K m := ((nsmulAddMonoidHom ℓ : A →+ A).comp (K (m + 1)).subtype).codRestrict (K m) fun z => by
    have := z.2
    change (ℓ ^ (m + 1)) • (z : A) = 0 at this
    change (ℓ ^ m) • ℓ • (z : A) = 0
    rwa [← mul_smul, ← pow_succ]
  have hker : Nat.card φ.ker ≤ (ℓ ^ 1) ^ n := by
    rw [← hK 1]
    refine Nat.card_le_card_of_injective (fun z : φ.ker => (⟨z.1.1, ?_⟩ : K 1)) ?_
    · have : ℓ • (z.1.1 : A) = 0 := congrArg Subtype.val (show φ z.1 = 0 from z.2)
      change (ℓ ^ 1) • (z.1.1 : A) = 0
      rwa [pow_one]
    · intro a b hab
      exact Subtype.ext (Subtype.ext (Subtype.mk.inj hab))
  have hmul : Nat.card φ.ker * Nat.card φ.range = (ℓ ^ 1) ^ n * (ℓ ^ m) ^ n := by
    rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index, hK, ← mul_pow, ← pow_add, add_comm]
  have htop : φ.range = ⊤ := by
    refine AddSubgroup.eq_top_of_le_card _ ?_
    rw [hK]
    refine Nat.le_of_mul_le_mul_left ?_ (hpos 1)
    rw [← hmul]
    exact Nat.mul_le_mul_right _ hker
  obtain ⟨z, hz⟩ : (⟨y, hy⟩ : K m) ∈ φ.range := htop ▸ AddSubgroup.mem_top _
  exact ⟨z, congrArg Subtype.val hz⟩

variable (ℓ A) in
def primary : AddSubgroup A where
  carrier := {y | ∃ m : ℕ, (ℓ ^ m) • y = 0}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro a b ⟨r, hr⟩ ⟨s, hs⟩
    refine ⟨r + s, ?_⟩
    rw [smul_add, pow_add, mul_smul, mul_smul, hs, smul_comm, hr, smul_zero, smul_zero, add_zero]
  neg_mem' := by
    rintro a ⟨r, hr⟩
    exact ⟨r, by rw [smul_neg, hr, neg_zero]⟩

lemma primary_divisible (h : ∀ m : ℕ, Nat.card {y : A // (ℓ ^ m) • y = 0} = (ℓ ^ m) ^ n) (k : ℕ) (hk : k ≠ 0) :
    Function.Surjective fun a : primary ℓ A => k • a := by
  induction k using induction_on_primes with
  | zero => exact absurd rfl hk
  | one => exact fun a => ⟨a, one_smul _ _⟩
  | prime_mul q k hq ih =>
    have hq' : Function.Surjective fun a : primary ℓ A => q • a := by
      rintro ⟨y, m, hy⟩
      by_cases e : q = ℓ
      · obtain ⟨z, hz⟩ := exists_div h m y hy
        exact ⟨⟨z, m + 1, by rw [pow_succ, mul_smul, hz, hy]⟩, Subtype.ext (by simpa [e] using hz)⟩
      · have hc : IsCoprime (q : ℤ) ((ℓ ^ m : ℕ) : ℤ) :=
          Nat.isCoprime_iff_coprime.2 (((Nat.coprime_primes hq hℓ.out).2 e).pow_right m)
        obtain ⟨a, b, hab⟩ := hc
        refine ⟨a • ⟨y, m, hy⟩, Subtype.ext ?_⟩
        change q • a • y = y
        have : (a * q + b * ((ℓ ^ m : ℕ) : ℤ)) • y = y := by rw [hab, one_smul]
        rwa [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, hy, smul_zero, add_zero, smul_comm] at this
    intro a
    obtain ⟨b, hb⟩ := hq' a
    obtain ⟨c, hc⟩ := ih (right_ne_zero_of_mul hk) b
    refine ⟨c, ?_⟩
    change (q * k) • c = a
    rw [mul_smul]
    exact (congrArg (q • ·) hc).trans hb

lemma exists_equiv (K : Type) [AddCommGroup K] [Module (ZMod ℓ) K] (hK : Nat.card K = ℓ ^ n) : Nonempty ((Fin n → ZMod ℓ) ≃+ K) := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; exact (pow_pos hℓ.out.pos _).ne')
  have : Module.Finite (ZMod ℓ) K := Module.Finite.of_finite
  have hr : finrank (ZMod ℓ) K = n := by
    have := Module.natCard_eq_pow_finrank (K := ZMod ℓ) (V := K)
    rw [hK, Nat.card_zmod] at this
    exact (Nat.pow_right_injective hℓ.out.two_le this).symm
  exact ⟨(LinearEquiv.ofFinrankEq (R := ZMod ℓ) (Fin n → ZMod ℓ) K (by simp [hr])).toAddEquiv⟩

lemma exists_base (h : Nat.card {y : A // (ℓ ^ 1) • y = 0} = (ℓ ^ 1) ^ n) :
    ∃ e : (Fin n → ZMod ℓ) →+ A, Function.Injective e ∧ ∀ y, y ∈ Set.range e ↔ ℓ • y = 0 := by
  rw [pow_one] at h
  let K : AddSubgroup A := (nsmulAddMonoidHom ℓ : A →+ A).ker
  obtain ⟨e⟩ := @exists_equiv ℓ _ n K _ (AddCommGroup.zmodModule fun x => Subtype.ext x.2) h
  refine ⟨K.subtype.comp e.toAddMonoidHom, Subtype.val_injective.comp e.injective, fun y => ⟨?_, fun hy => ?_⟩⟩
  · rintro ⟨x, rfl⟩
    exact (e x).2
  · exact ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩

lemma exists_coord (h : ∀ m : ℕ, Nat.card {y : A // (ℓ ^ m) • y = 0} = (ℓ ^ m) ^ n) :
    ∃ p : (Fin n → ℚ_[ℓ]) →+ A, (∀ x, p x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) ∧ ∀ y, y ∈ Set.range p ↔ ∃ m : ℕ, (ℓ ^ m) • y = 0 := by
  obtain ⟨e, he, hr⟩ := exists_base (h 1)
  have hℓ0 : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 hℓ.out.ne_zero
  let : DivisibleBy (primary ℓ A) ℕ := divisibleByOfSMulRightSurj _ _ fun {k} hk => primary_divisible h k hk
  let : DivisibleBy (primary ℓ A) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  let i : (Fin n → ℤ_[ℓ]) →+ (Fin n → ℚ_[ℓ]) :=
    { toFun := fun z a => (ℓ : ℚ_[ℓ])⁻¹ * z a
      map_zero' := by ext a; simp
      map_add' := fun z w => by ext a; simp [mul_add] }
  have hi : Function.Injective i := fun z w hzw => funext fun a =>
    Subtype.ext (mul_left_cancel₀ (inv_ne_zero hℓ0) (congrFun hzw a))
  let r : (Fin n → ℤ_[ℓ]) →+ (Fin n → ZMod ℓ) :=
    { toFun := fun z a => PadicInt.toZMod (z a)
      map_zero' := by ext a; simp
      map_add' := fun z w => by ext a; simp }
  let f : (Fin n → ℤ_[ℓ]) →+ primary ℓ A := (e.comp r).codRestrict _ fun z => ⟨1, by rw [pow_one]; exact (hr _).1 ⟨_, rfl⟩⟩
  obtain ⟨q, hq⟩ := (Module.Baer.of_divisible (primary ℓ A)).extension_property_addMonoidHom i hi f
  let p : (Fin n → ℚ_[ℓ]) →+ A := (primary ℓ A).subtype.comp q
  have hp : ∀ z, p (i z) = e (r z) := fun z => congrArg Subtype.val (DFunLike.congr_fun hq z)
  have h1 : ∀ x : Fin n → ℚ_[ℓ], (∀ a, ‖(ℓ • x) a‖ ≤ 1) → (p x = 0 ↔ ∀ a, ‖x a‖ ≤ 1) := fun x hx => by
    let z : Fin n → ℤ_[ℓ] := fun a => ⟨(ℓ • x) a, hx a⟩
    have hz : i z = x := funext fun a => by
      change (ℓ : ℚ_[ℓ])⁻¹ * (ℓ • x a) = x a
      rw [nsmul_eq_mul, inv_mul_cancel_left₀ hℓ0]
    rw [← hz, hp, map_eq_zero_iff e he, funext_iff]
    refine forall_congr' fun a => ?_
    change PadicInt.toZMod (z a) = 0 ↔ ‖(ℓ : ℚ_[ℓ])⁻¹ * z a‖ ≤ 1
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      rw [hc, PadicInt.coe_mul, PadicInt.coe_natCast, inv_mul_cancel_left₀ hℓ0]
      exact c.2
    · intro hc
      refine ⟨⟨_, hc⟩, Subtype.ext ?_⟩
      change (z a : ℚ_[ℓ]) = ((ℓ : ℤ_[ℓ]) : ℚ_[ℓ]) * ((ℓ : ℚ_[ℓ])⁻¹ * z a)
      rw [PadicInt.coe_natCast, mul_inv_cancel_left₀ hℓ0]
  have h0 : ∀ x : Fin n → ℚ_[ℓ], (∀ a, ‖x a‖ ≤ 1) → p x = 0 := fun x hx =>
    (h1 x fun a => by
      rw [Pi.smul_apply, nsmul_eq_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) Padic.norm_p_lt_one.le).trans (hx a)).2 hx
  have hk : ∀ (k : ℕ) (x : Fin n → ℚ_[ℓ]), (∀ a, ‖((ℓ ^ k) • x) a‖ ≤ 1) → p x = 0 → ∀ a, ‖x a‖ ≤ 1 := by
    intro k
    induction k with
    | zero => intro x hx _; simpa using hx
    | succ k ih =>
      intro x hx hpx
      refine (h1 x (ih (ℓ • x) ?_ ?_)).1 hpx
      · rwa [← mul_smul, ← pow_succ]
      · rw [map_nsmul, hpx, smul_zero]
  have hs : ∀ (m : ℕ) (y : A), (ℓ ^ m) • y = 0 → y ∈ Set.range p := by
    intro m
    induction m with
    | zero => intro y hy; exact ⟨0, by rw [map_zero, ← hy, pow_zero, one_smul]⟩
    | succ m ih =>
      intro y hy
      obtain ⟨x, hx⟩ := ih (ℓ • y) (by rwa [← mul_smul, ← pow_succ])
      have hx' : ℓ • ((ℓ : ℚ_[ℓ])⁻¹ • x) = x := by
        rw [← Nat.cast_smul_eq_nsmul ℚ_[ℓ], smul_inv_smul₀ hℓ0]
      obtain ⟨c, hc⟩ := (hr (y - p ((ℓ : ℚ_[ℓ])⁻¹ • x))).2 (by rw [smul_sub, ← map_nsmul, hx', hx, sub_self])
      choose z hz using fun a => ZMod.ringHom_surjective (PadicInt.toZMod (p := ℓ)) (c a)
      have : r z = c := funext hz
      exact ⟨i z + (ℓ : ℚ_[ℓ])⁻¹ • x, by rw [map_add, hp, this, hc, sub_add_cancel]⟩
  refine ⟨p, fun x => ⟨?_, h0 x⟩, fun y => ⟨?_, fun ⟨m, hm⟩ => hs m y hm⟩⟩
  · obtain ⟨k, hx⟩ := exists_pow_integral x
    exact hk k x hx
  · rintro ⟨x, rfl⟩
    exact (q x).2
end torsion

lemma card_quotient {a : ℤ_[ℓ]} (ha : a ≠ 0) : Nat.card (ℤ_[ℓ] ⧸ Ideal.span {a}) = ℓ ^ a.valuation := by
  have : Ideal.span {a} = RingHom.ker (PadicInt.toZModPow (p := ℓ) a.valuation) := by
    rw [PadicInt.ker_toZModPow]
    conv_lhs => rw [PadicInt.unitCoeff_spec ha]
    exact Ideal.span_singleton_mul_left_unit (Units.isUnit _) _
  rw [this, Nat.card_congr (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective _)).toEquiv, Nat.card_zmod]

lemma norm_card_quotient {a : ℤ_[ℓ]} (ha : a ≠ 0) : ‖(Nat.card (ℤ_[ℓ] ⧸ Ideal.span {a}) : ℤ_[ℓ])‖ = ‖a‖ := by
  rw [card_quotient ha, Nat.cast_pow]
  conv_rhs => rw [PadicInt.unitCoeff_spec ha, norm_mul, PadicInt.norm_units, one_mul]

lemma norm_card_coker {n : ℕ} (f : (Fin n → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] (Fin n → ℤ_[ℓ])) (hf : Function.Injective f) :
    ‖(Nat.card ((Fin n → ℤ_[ℓ]) ⧸ LinearMap.range f) : ℤ_[ℓ])‖ = ‖LinearMap.det f‖ := by
  let N := LinearMap.range f
  let e : (Fin n → ℤ_[ℓ]) ≃ₗ[ℤ_[ℓ]] N := LinearEquiv.ofInjective f hf
  let b := Pi.basisFun ℤ_[ℓ] (Fin n)
  have h : finrank ℤ_[ℓ] N = finrank ℤ_[ℓ] (Fin n → ℤ_[ℓ]) := e.symm.finrank_eq
  let a := Submodule.smithNormalFormCoeffs b h
  let b' := Submodule.smithNormalFormTopBasis b h
  let ab := Submodule.smithNormalFormBotBasis b h
  let e' : (Fin n → ℤ_[ℓ]) ≃ₗ[ℤ_[ℓ]] N := b'.equiv ab (Equiv.refl _)
  have ha : ∀ i, (N.subtype ∘ₗ e'.toLinearMap) (b' i) = a i • b' i := fun i => by
    change ((b'.equiv ab (Equiv.refl _) (b' i) : N) : Fin n → ℤ_[ℓ]) = _
    rw [b'.equiv_apply, Equiv.refl_apply]
    exact Submodule.smithNormalFormBotBasis_def b h i
  have hd : LinearMap.det (N.subtype ∘ₗ e'.toLinearMap) = ∏ i, a i := by
    rw [← LinearMap.det_toMatrix b', ← Matrix.det_diagonal]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, ha, map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
    by_cases hij : i = j
    · rw [hij, Matrix.diagonal_apply_eq, Finsupp.single_eq_same]
    · rw [Matrix.diagonal_apply_ne _ hij, Finsupp.single_eq_of_ne hij]
  obtain ⟨u, hu⟩ := LinearMap.associated_det_comp_equiv N.subtype e' e
  have hf' : N.subtype ∘ₗ e.toLinearMap = f := LinearMap.ext fun _ => rfl
  rw [hd, hf'] at hu
  rw [← hu, norm_mul, PadicInt.norm_units, mul_one, Nat.card_congr (Submodule.quotientEquivPiSpan N b h).toEquiv, Nat.card_pi,
    Nat.cast_prod, norm_prod, norm_prod]
  exact Finset.prod_congr rfl fun i _ => norm_card_quotient (Submodule.smithNormalFormCoeffs_ne_zero b h i)

lemma norm_card {n : ℕ} {M : Type} [Group M] (S : Coord ℓ n M) (F : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (hF : ∀ i j, ‖F i j‖ ≤ 1) (hd : F.det ≠ 0) :
    ‖(Nat.card {y : M // ∃ x, S.p (.ofAdd x) = y ∧ ∀ i, ‖(F *ᵥ x) i‖ ≤ 1} : ℚ_[ℓ])‖ = ‖F.det‖ := by
  let F₀ : Matrix (Fin n) (Fin n) ℤ_[ℓ] := fun i j => ⟨F i j, hF i j⟩
  have hF₀ : F₀.map PadicInt.Coe.ringHom = F := rfl
  have hdet : ((F₀.det : ℤ_[ℓ]) : ℚ_[ℓ]) = F.det := by
    rw [← hF₀]
    exact RingHom.map_det PadicInt.Coe.ringHom F₀
  have hu : IsUnit F.det := hd.isUnit
  have hcoe : ∀ w : Fin n → ℤ_[ℓ], (fun i => ((F₀ *ᵥ w) i : ℚ_[ℓ])) = F *ᵥ fun i => (w i : ℚ_[ℓ]) := fun w =>
    funext fun i => RingHom.map_mulVec PadicInt.Coe.ringHom F₀ w i
  have hl : ∀ x, F⁻¹ *ᵥ (F *ᵥ x) = x := fun x => by rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  have hr : ∀ x, F *ᵥ (F⁻¹ *ᵥ x) = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  let ψ : (Fin n → ℤ_[ℓ]) →+ Additive M :=
    { toFun := fun z => .ofMul (S.p (.ofAdd (F⁻¹ *ᵥ fun i => (z i : ℚ_[ℓ]))))
      map_zero' := by
        have : (fun i => (((0 : Fin n → ℤ_[ℓ]) i : ℤ_[ℓ]) : ℚ_[ℓ])) = 0 := rfl
        rw [this, mulVec_zero, ofAdd_zero, map_one, ofMul_one]
      map_add' := fun z w => by
        have : (fun i => (((z + w) i : ℤ_[ℓ]) : ℚ_[ℓ])) = (fun i => (z i : ℚ_[ℓ])) + fun i => (w i : ℚ_[ℓ]) := rfl
        rw [this, mulVec_add, ofAdd_add, map_mul, ofMul_mul] }
  have hker : ψ.ker = (LinearMap.range (Matrix.toLin' F₀)).toAddSubgroup := by
    ext z
    change S.p (.ofAdd (F⁻¹ *ᵥ fun i => (z i : ℚ_[ℓ]))) = 1 ↔ ∃ w, F₀ *ᵥ w = z
    rw [S.ker]
    constructor
    · intro h
      refine ⟨fun i => ⟨_, h i⟩, funext fun i => Subtype.ext ?_⟩
      exact (congrFun (hcoe fun i => ⟨_, h i⟩) i).trans (congrFun (hr fun i => (z i : ℚ_[ℓ])) i)
    · rintro ⟨w, rfl⟩ i
      rw [hcoe, hl]
      exact (w i).2
  have hcard : Nat.card {y : M // ∃ x, S.p (.ofAdd x) = y ∧ ∀ i, ‖(F *ᵥ x) i‖ ≤ 1} = Nat.card ψ.range := by
    refine Nat.card_congr (Equiv.subtypeEquiv Additive.ofMul fun y => ⟨?_, ?_⟩)
    · rintro ⟨x, rfl, hx⟩
      exact ⟨fun i => ⟨_, hx i⟩, congrArg (fun v => Additive.ofMul (S.p (.ofAdd v))) (hl x)⟩
    · rintro ⟨z, hz⟩
      refine ⟨_, hz, fun i => ?_⟩
      rw [hr]
      exact (z i).2
  have hinj : Function.Injective (Matrix.toLin' F₀) := fun z w hzw => by
    have h : F₀ *ᵥ z = F₀ *ᵥ w := hzw
    have := (hcoe z).symm.trans (h ▸ hcoe w)
    have := (hl _).symm.trans ((congrArg (F⁻¹ *ᵥ ·) this).trans (hl _))
    exact funext fun i => Subtype.ext (congrFun this i)
  have := norm_card_coker _ hinj
  rw [LinearMap.det_toLin', PadicInt.norm_def, PadicInt.norm_def, hdet, PadicInt.coe_natCast] at this
  rw [hcard, ← AddSubgroup.index_ker, hker]
  exact this

lemma not_finite {n : ℕ} {M : Type} [Group M] (S : Coord ℓ n M) (F : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (hd : F.det = 0) :
    ¬ Finite {y : M // ∃ x, S.p (.ofAdd x) = y ∧ ∀ i, ‖(F *ᵥ x) i‖ ≤ 1} := by
  intro hfin
  obtain ⟨v, hv, hFv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  let φ : Multiplicative ℚ_[ℓ] →* M := S.p.comp (AddMonoidHom.toMultiplicative (LinearMap.toSpanSingleton ℚ_[ℓ] _ v).toAddMonoidHom)
  have hφ : ∀ t : ℚ_[ℓ], φ (.ofAdd t) = S.p (.ofAdd (t • v)) := fun _ => rfl
  have : Finite φ.range := Finite.of_injective
    (fun y : φ.range => (⟨y.1, by
      obtain ⟨t, ht⟩ := y.2
      exact ⟨t.toAdd • v, ht, fun j => by rw [mulVec_smul, hFv, smul_zero]; simp⟩⟩ :
        {y : M // ∃ x, S.p (.ofAdd x) = y ∧ ∀ i, ‖(F *ᵥ x) i‖ ≤ 1}))
    fun a b hab => Subtype.ext (Subtype.mk.inj hab)
  have hc : (Nat.card φ.range : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hone : ∀ t : ℚ_[ℓ], φ (.ofAdd t) = 1 := fun t => by
    have h1 : (⟨φ (.ofAdd (t / Nat.card φ.range)), _, rfl⟩ : φ.range) ^ Nat.card φ.range = 1 := pow_card_eq_one'
    have h2 : φ (.ofAdd (t / Nat.card φ.range)) ^ Nat.card φ.range = 1 := congrArg Subtype.val h1
    rwa [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hc] at h2
  have h := (S.ker _).1 ((hφ _).symm.trans (hone ((ℓ : ℚ_[ℓ])⁻¹ * (v i)⁻¹))) i
  rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_right₀ hi, norm_inv, Padic.norm_p, inv_inv] at h
  exact absurd h (not_le.2 (by exact_mod_cast hℓ.out.one_lt))

end MainClauses.AbelianCuspForms.TorsionCoordinates

namespace MainClauses.AbelianCuspForms

theorem coord_exists : St_coord_exists := by
  intro ℓ _ n M _ hc h
  let : CommGroup M := { (inferInstance : Group M) with mul_comm := hc }
  obtain ⟨p, hk, hr⟩ := TorsionCoordinates.exists_coord (A := Additive M) (ℓ := ℓ) (n := n) h
  exact ⟨⟨AddMonoidHom.toMultiplicativeLeft p, hk, hr⟩⟩

theorem kernel_size : St_kernel_size := by
  intro ℓ _ n M _ S F hF
  refine ⟨⟨fun h hd => TorsionCoordinates.not_finite S F hd h, fun hd => Nat.finite_of_card_ne_zero fun h0 => ?_⟩, TorsionCoordinates.norm_card S F hF⟩
  have := TorsionCoordinates.norm_card S F hF hd
  rw [h0, Nat.cast_zero, norm_zero] at this
  exact hd (norm_eq_zero.1 this.symm)

end MainClauses.AbelianCuspForms
