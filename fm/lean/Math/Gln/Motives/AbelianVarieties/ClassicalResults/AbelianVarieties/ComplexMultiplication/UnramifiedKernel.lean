import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.ReductionSymplectic
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.SameReduction
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.TorsionSpecialisation
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.LieAlgebra

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication.HEtaleAux
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Matrix IsLocalRing
open ShtukaTheory.Abelian (Same HaveSameReduction HomologyBasisIndex Qbar intMat)
open MainClauses.AbelianCuspForms (AbelianScheme LieData specAlongRingHom)
open MainClauses.AbelianCuspForms.PointSpecialisation (pointsAlong)
open VersalFamily (AV Fibre Unif Univ Data sp toAbelianScheme E PP IsCoords LCoords)
open VersalFamily.TateModuleReductionWeilPairing (sp_comp ext_of_injective pt_injective)

attribute [local instance] MvPolynomial.gradedAlgebra

theorem eq_of_no_derivation {O A : Type} [CommRing O] [IsLocalRing O] [CommRing A] [Algebra O A] [Algebra.FiniteType O A] (α β : A →ₐ[O] O)
    (hr : ∀ a, residue O (α a) = residue O (β a)) (h : ∀ (S : Type) [CommRing S] [Algebra O S] (φ : A →ₐ[O] DualNumber S),
      (∀ a, (φ a).fst = algebraMap O S (β a)) → ∀ a, (φ a).snd = 0) : α = β := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := O) (A := A)
  let I : Ideal O := Ideal.span ((fun a => α a - β a) '' (s : Set A))
  have hI : ∀ a, α a - β a ∈ I := fun a => by
    have : (Ideal.Quotient.mkₐ O I).comp α = (Ideal.Quotient.mkₐ O I).comp β :=
      AlgHom.ext_of_adjoin_eq_top hs fun x hx => Ideal.Quotient.eq.2 (Ideal.subset_span ⟨x, hx, rfl⟩)
    exact Ideal.Quotient.eq.1 (AlgHom.congr_fun this a)
  let q := algebraMap O (O ⧸ I * I)
  let φ : A →ₐ[O] DualNumber (O ⧸ I * I) :=
    { toFun a := TrivSqZeroExt.inl (q (β a)) + TrivSqZeroExt.inr (q (α a) - q (β a))
      map_one' := by ext <;> simp
      map_mul' x y := by
        have : (q (α x) - q (β x)) * (q (α y) - q (β y)) = 0 := by
          rw [← map_sub, ← map_sub, ← map_mul]
          exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_mul (hI x) (hI y))
        refine TrivSqZeroExt.ext (by simp) ?_
        rw [DualNumber.snd_mul]
        simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, map_mul]
        linear_combination this
      map_zero' := by ext <;> simp
      map_add' x y := by
        refine TrivSqZeroExt.ext (by simp) ?_
        simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, map_add]
        ring
      commutes' c := by
        simp only [AlgHom.commutes, sub_self, TrivSqZeroExt.inr_zero, add_zero]
        rfl }
  have h0 : I = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I I (Submodule.fg_span (s.finite_toSet.image _))
    (Ideal.span_le.2 (by
      rintro _ ⟨a, -, rfl⟩
      have t : (0 : O ⧸ I * I) + (q (α a) - q (β a)) = 0 := h _ φ (fun a => add_zero _) a
      rw [zero_add, ← map_sub] at t
      exact Ideal.Quotient.eq_zero_iff_mem.1 t))
    (le_trans (Ideal.span_le.2 (by
      rintro _ ⟨a, -, rfl⟩
      exact (residue_eq_zero_iff _).1 (by rw [map_sub, hr, sub_self]))) (maximalIdeal_le_jacobson _))
  exact AlgHom.ext fun a => sub_eq_zero.1 (by simpa [h0] using hI a)

theorem exists_algHom {O A : Type} [CommRing O] [IsLocalRing O] [CommRing A] [Algebra O A] {K : Over (Spec (.of O))} (j : specAlongRingHom (algebraMap O A) ⟶ K)
    [IsOpenImmersion j.left] (x : specAlongRingHom (RingHom.id O) ⟶ K) (hx : x.left (closedPoint O) ∈ Set.range j.left) :
    ∃ ε : A →ₐ[O] O, sp ε.toRingHom ≫ j.left = x.left := by
  have hr : Set.range x.left ⊆ Set.range j.left := by
    have h : x.left ⁻¹ᵁ j.left.opensRange = ⊤ := (closed_point_mem_iff (R := O)).1 hx
    rintro _ ⟨p, rfl⟩
    have : p ∈ x.left ⁻¹ᵁ j.left.opensRange := by rw [h]; trivial
    exact this
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (R := .of A) (S := .of O) (IsOpenImmersion.lift j.left x.left hr)
  have h₁ : Spec.map φ ≫ j.left = x.left := by rw [hφ]; exact IsOpenImmersion.lift_fac _ _ _
  have h₂ : CommRingCat.ofHom (algebraMap O A) ≫ φ = CommRingCat.ofHom (RingHom.id O) := by
    apply Spec.map_injective
    have hj : j.left ≫ K.hom = Spec.map (CommRingCat.ofHom (algebraMap O A)) := Over.w j
    rw [Spec.map_comp, ← hj]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ K.hom) h₁)).trans (Over.w x)
  exact ⟨⟨φ.hom, fun r => congr(($h₂).hom r)⟩, h₁⟩

theorem specMap_injective₁₅ {R S : Type} [CommRing R] [CommRing S] {φ ψ : R →+* S} (h : sp φ = sp ψ) : φ = ψ :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem eq_one_of_surjective {O : Type} [CommRing O] [IsLocalRing O] (𝒜 : AbelianScheme O) {Ω : Type} [AddCommGroup Ω] [Module O Ω]
    (𝔇 : LieData 𝒜.X Ω) (Ψ : 𝒜.X ⟶ 𝒜.X) [IsMonHom Ψ] (d : Ω →ₗ[O] Ω) (hd : 𝔇.Induces Ψ d) (hs : Function.Surjective d)
    (x : specAlongRingHom (RingHom.id O) ⟶ 𝒜.X) (hx : x ≫ Ψ = 1)
    (hr : sp (residue O) ≫ x.left = sp (residue O) ≫ (1 : specAlongRingHom (RingHom.id O) ⟶ 𝒜.X).left) : x = 1 := by
  obtain ⟨K, κ, hκ, hc, x', o, rfl, ho⟩ : ∃ (K : Over (Spec (.of O))) (κ : K ⟶ 𝒜.X), κ ≫ Ψ = 1 ∧ IsClosedImmersion κ.left ∧
      ∃ x' o : specAlongRingHom (RingHom.id O) ⟶ K, x' ≫ κ = x ∧ o ≫ κ = 1 :=
    ⟨_, equalizer.ι Ψ 1, (equalizer.condition Ψ 1).trans (MonObj.comp_one _), inferInstance,
      equalizer.lift x (hx.trans (MonObj.comp_one _).symm), equalizer.lift 1 ((MonObj.one_comp _).trans (MonObj.comp_one _).symm),
      equalizer.lift_ι _ _, equalizer.lift_ι _ _⟩
  have hr' : sp (residue O) ≫ x'.left = sp (residue O) ≫ o.left := by
    rw [← ho] at hr
    rw [← cancel_mono κ.left]
    exact (Category.assoc _ _ _).trans (hr.trans (Category.assoc _ _ _).symm)
  have hp : x'.left (closedPoint O) = o.left (closedPoint O) := by
    have t : sp (residue O) (closedPoint (ResidueField O)) = closedPoint O := comap_closedPoint (residue O)
    rw [← t]
    exact congr($hr' (closedPoint (ResidueField O)))
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := K.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (o.left (closedPoint O))) isOpen_univ
  replace hV : IsAffineOpen V := hV
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (hV.fromSpec ≫ K.hom)
  let : Algebra O Γ(K.left, V) := φ.hom.toAlgebra
  have : LocallyOfFiniteType K.hom := by rw [← Over.w κ]; infer_instance
  have : Algebra.FiniteType O Γ(K.left, V) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).1 (by rw [hφ]; infer_instance)
  let j : specAlongRingHom (algebraMap O Γ(K.left, V)) ⟶ K := Over.homMk hV.fromSpec hφ.symm
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion hV.fromSpec)
  have hm : o.left (closedPoint O) ∈ Set.range j.left := by
    change _ ∈ Set.range hV.fromSpec
    rw [hV.range_fromSpec]; exact hxV
  obtain ⟨α, hα⟩ := exists_algHom j x' (hp ▸ hm)
  obtain ⟨β, hβ⟩ := exists_algHom j o hm
  have e : α = β := eq_of_no_derivation α β (fun a => by
      rw [← hα, ← hβ] at hr'
      have t := (cancel_mono j.left).1 ((Category.assoc _ _ _).trans (hr'.trans (Category.assoc _ _ _).symm))
      exact RingHom.congr_fun (specMap_injective₁₅ ((sp_comp _ _).symm.trans (t.trans (sp_comp _ _)))) a) fun S _ _ ψ hψ a => by
    have one : ∀ (T : Type) [CommRing T] [Algebra O T] (w : specAlongRingHom (algebraMap O T) ⟶ specAlongRingHom (algebraMap O Γ(K.left, V))),
        w ≫ j ≫ κ = 1 ↔ w.left = sp ((algebraMap O T).comp β.toRingHom) := fun T _ _ w => by
      have t := congrArg (·.left) (MonObj.comp_one (M := 𝒜.X) (MainClauses.AbelianCuspForms.PointSpecialisation.specHom (RingHom.id O) (algebraMap O T) (algebraMap O T) rfl))
      have t' : (1 : specAlongRingHom (algebraMap O T) ⟶ 𝒜.X).left = sp ((algebraMap O T).comp β.toRingHom) ≫ j.left ≫ κ.left := by
        rw [← ho] at t
        refine t.symm.trans ?_
        change sp (algebraMap O T) ≫ o.left ≫ κ.left = _
        rw [← hβ, ← sp_comp]
        simp only [Category.assoc]
      exact ⟨fun h => (cancel_mono (j.left ≫ κ.left)).1 ((congrArg (·.left) h).trans t'),
        fun h => Over.OverMorphism.ext ((congrArg (· ≫ j.left ≫ κ.left) h).trans t'.symm)⟩
    let w := MainClauses.AbelianCuspForms.PointSpecialisation.specHom (algebraMap O Γ(K.left, V)) ψ.toRingHom _ ψ.comp_algebraMap
    obtain ⟨l, hl⟩ := (MainClauses.AbelianCuspForms.GroupSchemeLieAlgebra.mem_range 𝔇 (w ≫ j ≫ κ)).2 (by
      rw [← Category.assoc, one]
      exact (sp_comp _ _).trans (congrArg sp (RingHom.ext hψ)))
    have hld : l ∘ₗ d = 0 := 𝔇.inj S (by
      rw [hd S l, hl, Category.assoc, Category.assoc, hκ, MainClauses.AbelianCuspForms.GroupSchemeLieAlgebra.i_zero, MonObj.comp_one, MonObj.comp_one])
    obtain rfl : l = 0 := LinearMap.ext fun v => by
      obtain ⟨v, rfl⟩ := hs v
      exact LinearMap.congr_fun hld v
    rw [MainClauses.AbelianCuspForms.GroupSchemeLieAlgebra.i_zero] at hl
    exact congrArg TrivSqZeroExt.snd (RingHom.congr_fun (specMap_injective₁₅ ((one _ w).1 hl.symm)) a)
  rw [← ho, show x' = o from Over.OverMorphism.ext (by rw [← hα, ← hβ, e])]

theorem exists_along {R O k : Type} [CommRing R] [CommRing O] [Field k] {𝒳 : AbelianScheme R} (φ : R →+* O) (h : O →+* k) {ψ : R →+* k}
    (F : Fibre 𝒳 ψ) (hψ : h.comp φ = ψ) : ∃ r : (specAlongRingHom φ ⟶ 𝒳.X) →* F.B.Pt, ∀ y, F.pt (r y) = sp h ≫ y.left := by
  obtain ⟨e, he⟩ := VersalFamily.LSpecialAux.points F
  refine ⟨e.symm.toMonoidHom.comp (pointsAlong 𝒳.X φ h ψ hψ), fun y => ?_⟩
  rw [← he]
  exact congrArg (fun z : specAlongRingHom _ ⟶ 𝒳.X => z.left) (e.apply_symm_apply (pointsAlong 𝒳.X φ h ψ hψ y))

theorem along_injective {R O k : Type} [CommRing R] [CommRing O] [IsDomain O] [Field k] {𝒳 : AbelianScheme R} {φ : R →+* O} {h : O →+* k}
    {ψ : R →+* k} {F : Fibre 𝒳 ψ} (hh : Function.Injective h) {r : (specAlongRingHom φ ⟶ 𝒳.X) →* F.B.Pt} (hr : ∀ y, F.pt (r y) = sp h ≫ y.left) :
    Function.Injective r := fun y y' e =>
  Over.OverMorphism.ext (ext_of_injective 𝒳 h hh _ _ ((hr y).symm.trans ((congrArg F.pt e).trans (hr y'))))

def rat {B : AV ℂ} {g : ℕ} (u : Unif B g) (a : HomologyBasisIndex g → ℚ) : B.Pt := u.e (.ofAdd (u.period fun i => a i))

theorem rat_add {B : AV ℂ} {g : ℕ} (u : Unif B g) (a b : HomologyBasisIndex g → ℚ) : rat u (a + b) = rat u a * rat u b := by
  rw [rat, rat, rat, ← map_mul, ← ofAdd_add, ← map_add]
  congr 3
  ext i
  simp

theorem rat_eq_one {B : AV ℂ} {g : ℕ} (u : Unif B g) (a : HomologyBasisIndex g → ℚ) : rat u a = 1 ↔ cls a = 0 := by
  rw [rat, u.ker, funext_iff]
  refine forall_congr' fun i => ?_
  rw [cls, Pi.zero_apply, AddCircle.coe_eq_zero_iff]
  refine exists_congr fun k => ?_
  rw [zsmul_eq_mul, _root_.mul_one, eq_comm, ← Rat.cast_intCast, Rat.cast_inj]

theorem rat_torsion {B : AV ℂ} {g : ℕ} (u : Unif B g) (a : HomologyBasisIndex g → ℚ) : ∃ n : ℕ, n ≠ 0 ∧ rat u a ^ n = 1 := by
  refine ⟨∏ i, (a i).den, Finset.prod_ne_zero_iff.2 fun i _ => (a i).den_ne_zero, ?_⟩
  rw [rat, ← map_pow, ← ofAdd_nsmul, ← map_nsmul, u.ker]
  intro i
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)
  refine ⟨c * (a i).num, ?_⟩
  have t : ((a i).den : ℝ) * (a i : ℝ) = (a i).num := by exact_mod_cast Rat.den_mul_eq_num (a i)
  rw [hc, Pi.smul_apply, nsmul_eq_mul]
  push_cast
  rw [← t]; ring

theorem act_cls {g : ℕ} (c : Mx g ℤ) (a : HomologyBasisIndex g → ℚ) : act c (cls a) = cls (intMat ℚ c *ᵥ a) := by
  funext i
  change ∑ k, c i k • QuotientAddGroup.mk' _ (a k) = QuotientAddGroup.mk' _ (∑ k, (c i k : ℚ) * a k)
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← zsmul_eq_mul, map_zsmul]

theorem rat_comp {B B' : AV ℂ} {g : ℕ} (u : Unif B g) (u' : Unif B' g) (c : Mx g ℤ) (L : E g → E g) (Φ : B.X ⟶ B'.X)
    (hL : ∀ a, L (u.period a) = u'.period (intMat ℝ c *ᵥ a)) (hΦ : ∀ w, u'.e (.ofAdd (L w)) = u.e (.ofAdd w) ≫ Φ) (a : HomologyBasisIndex g → ℚ) :
    rat u a ≫ Φ = rat u' (intMat ℚ c *ᵥ a) := by
  rw [rat, rat, ← hΦ, hL]
  congr 3
  ext i
  simp [mulVec, dotProduct]

theorem exists_lift {R : Type} [CommRing R] {𝒳 : AbelianScheme R} {g : ℕ} (O : ValuationSubring Qbar) (φ : R →+* O) {χ : R →+* Qbar}
    (hχ : O.subtype.comp φ = χ) (e : Qbar →+* ℂ) (G : Fibre 𝒳 χ) (F : Fibre 𝒳 (e.comp χ)) (hG : SmoothOfRelativeDimension g G.B.X.hom)
    (hF : SmoothOfRelativeDimension g F.B.X.hom) (u : Unif F.B g) :
    ∃ y : Multiplicative (HomologyBasisIndex g → ℚ) →* (specAlongRingHom φ ⟶ 𝒳.X), ∀ a, F.pt (rat u a) = sp (e.comp O.subtype) ≫ (y (.ofAdd a)).left := by
  obtain ⟨r, hr⟩ := exists_along φ (e.comp O.subtype) F (by rw [← hχ]; rfl)
  have hi := along_injective (h := e.comp O.subtype) (fun _ _ t => Subtype.ext (e.injective t)) hr
  obtain ⟨p, -⟩ := VersalFamily.LSpecialAux.points G
  let t : G.B.Pt ≃* (specAlongRingHom φ ⟶ 𝒳.X) := p.trans (MulEquiv.ofBijective _ (VersalFamily.LSpecialAux.bijective (k := Qbar) 𝒳.X φ χ hχ)).symm
  have key : ∀ a, ∃ y, r y = rat u a := fun a => by
    obtain ⟨n, hn, ha⟩ := rat_torsion u a
    obtain ⟨z, -, hz⟩ := MainClauses.AbelianCuspForms.GoodReductionLemmas.torsion_surjective (VersalFamily.LSpecialAux.comm G.B) (r.comp t.toMonoidHom) n (n ^ (2 * g))
      (pow_ne_zero _ hn) (fun y _ h => t.map_eq_one_iff.1 (hi (h.trans r.map_one.symm)))
      (MainClauses.AbelianCuspForms.count _ _ _ G.B g n hG (Nat.cast_ne_zero.2 hn)) (MainClauses.AbelianCuspForms.count _ _ _ F.B g n hF (Nat.cast_ne_zero.2 hn)) _ ha
    exact ⟨_, hz⟩
  choose y hy using key
  exact ⟨MonoidHom.mk' (fun a => y a.toAdd) fun a b => hi (by rw [r.map_mul, hy, hy, hy, toAdd_mul, rat_add]), fun a => by
    rw [← hy]; exact hr _⟩

theorem same_iff (hC : LCoords) {R k k' : Type} [CommRing R] [Field k] [Field k'] {n : ℕ} (e : k →+* k') (y : Spec (.of k) ⟶ PP R n)
    {θ : Fin (n + 1) → k'} (hθ : IsCoords (sp e ≫ y) θ) (P : Fin (n + 1) → k) : Same (e ∘ P) θ ↔ IsCoords y P := by
  constructor
  · rintro ⟨h0, c, hc⟩
    obtain ⟨Q, hQ⟩ := (hC R k n).1 y inferInstance
    obtain ⟨b, rfl⟩ := ((hC R k' n).2.2.2 _ _ _ _ hθ ((hC R k n).2.1 k' e y Q hQ) rfl).1 rfl
    obtain ⟨i, ψ, hy, hu, hr⟩ := hQ
    have hP : ∀ j, e (P j) = c * (b * e (Q j)) := fun j => congrFun hc j
    have hc0 : c ≠ 0 := fun t => h0 (by rw [hc, t, zero_smul])
    refine ⟨i, ψ, hy, Ne.isUnit fun t => ?_, fun j => e.injective ?_⟩
    · exact mul_ne_zero hc0 (mul_ne_zero b.ne_zero (hu.map e).ne_zero) (by rw [← hP, t, map_zero])
    · rw [map_mul, hP, hP, ← hr j, map_mul]; ring
  · intro hP
    obtain ⟨b, hb⟩ := ((hC R k' n).2.2.2 _ _ _ _ ((hC R k n).2.1 k' e y P hP) hθ rfl).1 rfl
    obtain ⟨i, -, -, hu, -⟩ := hP
    exact ⟨fun t => (hu.map e).ne_zero (congrFun t i), b, hb⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {g d : ℕ} {U : Univ g d} {ζ : ℕ → Qbar} {ε : ℤ} (D : Data ℓ U ζ ε)

theorem point_spec (ψ : U.R →+* ℂ) (a : HomologyBasisIndex g → ℚ) (s : Spec (.of ℂ) ⟶ U.𝒜.A) (hs : (D.fc ψ).pt (rat (D.unif ψ) a) = s) :
    IsCoords (s ≫ U.𝒜.frame.toProj) (point D.family (U.co ψ) a) := by
  subst hs
  have t := D.theta_spec ψ (D.period (U.co ψ) fun i => a i)
  nth_rewrite 1 [D.period_spec] at t
  exact t

theorem vanishes_iff (hC : LCoords) (v : AbsoluteValue Qbar ℝ) (O : ValuationSubring Qbar) (hO : ∀ a, a ∈ O ↔ v a ≤ 1)
    (hm : ∀ a : O, a ∈ maximalIdeal O ↔ v a < 1) (χ : U.R →+* Qbar) (e : Qbar →+* ℂ) (a : HomologyBasisIndex g → ℚ) (s t : Spec (.of O) ⟶ U.𝒜.A)
    (hb : s ≫ U.𝒜.f = t ≫ U.𝒜.f) (hs : (D.fc (e.comp χ)).pt (rat (D.unif _) a) = sp (e.comp O.subtype) ≫ s)
    (ht : (D.fc (e.comp χ)).pt (rat (D.unif _) 0) = sp (e.comp O.subtype) ≫ t) :
    Vanishes D.family e v (U.co χ) a ↔ sp (residue O) ≫ s = sp (residue O) ≫ t := by
  have := U.𝒜.frame_isClosedImmersion
  have h₁ := point_spec D _ a _ hs
  have h₂ := point_spec D _ 0 _ ht
  rw [← sp_comp, Category.assoc, Category.assoc] at h₁ h₂
  have key := fun P Q hP hQ => VersalFamily.PointsMeetAtPrime.meet_proj hC v O hO hm (s ≫ U.𝒜.frame.toProj) (t ≫ U.𝒜.frame.toProj) P Q hP hQ (by
    simp only [Category.assoc]
    rw [U.𝒜.frame.toProj_π, hb])
  rw [← cancel_mono U.𝒜.frame.toProj, Category.assoc, Category.assoc]
  constructor
  · rintro ⟨P, Q, hP, hQ, h⟩
    exact (key P Q ((same_iff hC e _ h₁ P).1 hP) ((same_iff hC e _ h₂ Q).1 hQ)).1 h
  · intro h
    obtain ⟨P, hP⟩ := (hC _ Qbar _).1 (sp O.subtype ≫ s ≫ U.𝒜.frame.toProj) inferInstance
    obtain ⟨Q, hQ⟩ := (hC _ Qbar _).1 (sp O.subtype ≫ t ≫ U.𝒜.frame.toProj) inferInstance
    exact ⟨P, Q, (same_iff hC e _ h₁ P).2 hP, (same_iff hC e _ h₂ Q).2 hQ, (key P Q hP hQ).2 h⟩

end AbelianMotives.ClassicalResults₂.ComplexMultiplication.HEtaleAux
