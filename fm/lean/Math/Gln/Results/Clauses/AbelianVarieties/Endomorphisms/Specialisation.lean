import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain

namespace PointSpecialisation
section place
variable {K : Type} [Field K] [NumberField K]

theorem exists_nat_mem (v : Place K) (𝔓 : Ideal (𝓞 (AlgebraicClosure K))) (h : 𝔓.LiesOver v.asIdeal) :
    ∃ n : ℕ, n ≠ 0 ∧ (n : 𝓞 (AlgebraicClosure K)) ∈ 𝔓 := by
  refine ⟨Ideal.absNorm v.asIdeal, fun e => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e), ?_⟩
  have h1 := Ideal.absNorm_mem v.asIdeal
  rw [h.over, Ideal.under, Ideal.mem_comap, map_natCast] at h1
  rwa [← Ideal.under_def, ← h.over] at h1

theorem frac_or_frac (𝔓 : Ideal (𝓞 (AlgebraicClosure K))) [h𝔓 : 𝔓.IsPrime] (n : ℕ) (hn : n ≠ 0) (hm : (n : 𝓞 (AlgebraicClosure K)) ∈ 𝔓) (x : AlgebraicClosure K) :
    ∃ a s : 𝓞 (AlgebraicClosure K), s ∉ 𝔓 ∧ (x * s = a ∨ x * a = s) := by
  let M := IntermediateField.adjoin K {x}
  have : FiniteDimensional K M := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : NumberField M := NumberField.of_module_finite K M
  let j : 𝓞 M →+* 𝓞 (AlgebraicClosure K) := RingOfIntegers.mapRingHom (algebraMap M (AlgebraicClosure K))
  have hb : 𝔓.comap j ≠ ⊥ := fun e => by
    have : (n : 𝓞 M) ∈ 𝔓.comap j := by rwa [Ideal.mem_comap, map_natCast]
    rw [e, Ideal.mem_bot] at this
    exact hn (Nat.cast_eq_zero.1 this)
  let w : HeightOneSpectrum (𝓞 M) := ⟨𝔓.comap j, inferInstance, hb⟩
  obtain ⟨a, s, h⟩ := w.exists_primeCompl_mul_eq_or_mul_eq (K := M) ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  refine ⟨j a, j s, s.2, h.imp (fun h => ?_) fun h => ?_⟩
  · exact (map_mul (algebraMap M (AlgebraicClosure K)) _ _).symm.trans (congrArg (algebraMap M (AlgebraicClosure K)) h)
  · exact (map_mul (algebraMap M (AlgebraicClosure K)) _ _).symm.trans (congrArg (algebraMap M (AlgebraicClosure K)) h)

def localAt (𝔓 : Ideal (𝓞 (AlgebraicClosure K))) [h𝔓 : 𝔓.IsPrime] (n : ℕ) (hn : n ≠ 0) (hm : (n : 𝓞 (AlgebraicClosure K)) ∈ 𝔓) : ValuationSubring (AlgebraicClosure K) where
  carrier := {x | ∃ a s : 𝓞 (AlgebraicClosure K), s ∉ 𝔓 ∧ x * s = a}
  mul_mem' := by
    rintro x y ⟨a, s, hs, e⟩ ⟨b, t, ht, e'⟩
    refine ⟨a * b, s * t, fun h => (h𝔓.mem_or_mem h).elim hs ht, ?_⟩
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul] at *
    rw [← e, ← e']; ring
  one_mem' := ⟨1, 1, (Ideal.ne_top_iff_one _).1 h𝔓.ne_top, by simp⟩
  add_mem' := by
    rintro x y ⟨a, s, hs, e⟩ ⟨b, t, ht, e'⟩
    refine ⟨a * t + b * s, s * t, fun h => (h𝔓.mem_or_mem h).elim hs ht, ?_⟩
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_add] at *
    rw [← e, ← e']; ring
  zero_mem' := ⟨0, 1, (Ideal.ne_top_iff_one _).1 h𝔓.ne_top, by simp⟩
  neg_mem' := by
    rintro x ⟨a, s, hs, e⟩
    refine ⟨-a, s, hs, ?_⟩
    simp only [RingOfIntegers.coe_eq_algebraMap, map_neg] at *
    rw [← e]; ring
  mem_or_inv_mem' x := by
    obtain ⟨a, s, hs, h | h⟩ := frac_or_frac 𝔓 n hn hm x
    · exact .inl ⟨a, s, hs, h⟩
    · have hx : x ≠ 0 := by
        rintro rfl
        have : s = 0 := RingOfIntegers.coe_injective (by simpa using h.symm)
        exact hs (this ▸ 𝔓.zero_mem)
      refine .inr ⟨a, s, hs, ?_⟩
      rw [← h, inv_mul_cancel_left₀ hx]
end place
end PointSpecialisation

theorem place_above : St_place_above := by
  intro K _ _ v 𝔓 h𝔓 hv
  obtain ⟨n, hn, hm⟩ := PointSpecialisation.exists_nat_mem v 𝔓 hv
  let V := PointSpecialisation.localAt 𝔓 n hn hm
  have hV : ∀ x, x ∈ V ↔ ∃ a s : 𝓞 (AlgebraicClosure K), s ∉ 𝔓 ∧ x * s = a := fun _ => Iff.rfl
  have h1 : (1 : 𝓞 (AlgebraicClosure K)) ∉ 𝔓 := (Ideal.ne_top_iff_one _).1 h𝔓.ne_top
  have hover : ∀ a : 𝓞 K, algebraMap (𝓞 K) (𝓞 (AlgebraicClosure K)) a ∈ 𝔓 ↔ a ∈ v.asIdeal := fun a => by
    rw [hv.over]; rfl
  have hfrac : ∀ x : ringAt v, ∃ a s : 𝓞 K, s ∉ v.asIdeal ∧ (x : K) * s = a ∧
      algebraMap K (AlgebraicClosure K) x * (algebraMap (𝓞 K) (𝓞 (AlgebraicClosure K)) s) = (algebraMap (𝓞 K) (𝓞 (AlgebraicClosure K)) a) := fun x => by
    obtain ⟨a, s, h⟩ := v.exists_primeCompl_mul_eq_of_integer (K := K) x x.2
    exact ⟨a, s, s.2, h, (map_mul (algebraMap K (AlgebraicClosure K)) _ _).symm.trans (congrArg (algebraMap K (AlgebraicClosure K)) h)⟩
  let f : ringAt v →+* V := ((algebraMap K (AlgebraicClosure K)).comp (ringAt v).subtype).codRestrict V fun x => by
    obtain ⟨a, s, hs, -, h⟩ := hfrac x
    exact ⟨_, _, fun e => hs ((hover s).1 e), h⟩
  have hval : ∀ a : 𝓞 (AlgebraicClosure K), V.valuation a < 1 ↔ a ∈ 𝔓 := fun a => by
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
    by_cases ha : a = 0
    · simp [ha]
    have ha' : (a : AlgebraicClosure K) ≠ 0 := fun e => ha (RingOfIntegers.coe_injective (by simpa using e))
    refine ⟨fun h => by_contra fun hn => h.elim ha' fun h => h ⟨1, a, hn, by simp [ha']⟩, fun h => .inr ?_⟩
    rintro ⟨b, s, hs, e⟩
    have : s = a * b := RingOfIntegers.coe_injective (by
      rw [map_mul]
      change (s : AlgebraicClosure K) = a * b
      rw [← e, mul_inv_cancel_left₀ ha'])
    exact hs (this ▸ 𝔓.mul_mem_right _ h)
  refine ⟨V, f, ⟨fun x hx => ?_⟩, fun _ => rfl, hV, hval⟩
  obtain ⟨a, s, hs, e, h⟩ := hfrac x
  have hone : ∀ b : 𝓞 (AlgebraicClosure K), b ∉ 𝔓 → V.valuation b = 1 := fun b hb =>
    le_antisymm ((V.valuation_le_one_iff _).2 ⟨b, 1, h1, by simp⟩) (not_lt.1 fun e => hb ((hval b).1 e))
  have h2 : V.valuation (algebraMap K (AlgebraicClosure K) x) = 1 := (V.valuation_eq_one_iff (f x)).1 hx
  have h3 := congrArg V.valuation h
  rw [map_mul, h2, hone _ fun e => hs ((hover s).1 e), _root_.one_mul] at h3
  have ha : a ∉ v.asIdeal := fun e => ((hval _).2 ((hover a).2 e)).ne h3.symm
  have hK : ∀ b : 𝓞 K, b ∉ v.asIdeal → v.valuation K (b : K) = 1 := fun b hb =>
    (v.valuation_of_algebraMap (K := K) b).trans ((v.intValuation_eq_one_iff_mem_primeCompl b).2 hb)
  have h4 := congrArg (v.valuation K) e
  rw [map_mul, hK s hs, hK a ha, _root_.mul_one] at h4
  exact (Valuation.valuationSubring.integers (v.valuation K)).isUnit_of_one' h4

namespace PointSpecialisation
section points
variable {R S U : Type} [CommRing R] [CommRing S] [CommRing U]

def specHom (f : R →+* S) (h : S →+* U) (g : R →+* U) (hg : h.comp f = g) : specAlongRingHom g ⟶ specAlongRingHom f :=
  Over.homMk (Spec.map (CommRingCat.ofHom h)) (by
    subst hg
    exact (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom h)).symm)

def pointsAlong (X : Over (Spec (.of R))) [GrpObj X] (f : R →+* S) (h : S →+* U) (g : R →+* U) (hg : h.comp f = g) : (specAlongRingHom f ⟶ X) →* (specAlongRingHom g ⟶ X) :=
  MonoidHom.mk' (fun x => specHom f h g hg ≫ x) fun x y => MonObj.comp_mul _ x y

theorem pointsAlong_bijective {L : Type} [Field L] (V : ValuationSubring L) (X : Over (Spec (.of R))) [GrpObj X] [hX : IsProper X.hom] (f : R →+* V) (g : R →+* L)
    (hg : V.subtype.comp f = g) : Function.Bijective (pointsAlong X f V.subtype g hg) := by
  rw [IsProper.eq_valuativeCriterion] at hX
  have key : ∀ y : specAlongRingHom g ⟶ X, ∃! x, pointsAlong X f V.subtype g hg x = y := fun y => by
    obtain ⟨u⟩ := hX.1.1.1 { R := V, K := L, i₁ := y.left, i₂ := (specAlongRingHom f).hom, commSq := ⟨(Over.w y).trans (Over.w (specHom f V.subtype g hg)).symm⟩ }
    refine ⟨Over.homMk u.default.l u.default.fac_right, Over.OverMorphism.ext u.default.fac_left, fun x hx => Over.OverMorphism.ext ?_⟩
    exact congrArg CommSq.LiftStruct.l (u.uniq ⟨x.left, congrArg (fun z : specAlongRingHom g ⟶ X => z.left) hx, Over.w x⟩)
  exact (Function.bijective_iff_existsUnique _).2 key
end points

section residue
variable {L : Type} [Field L] (𝔓 : Ideal (𝓞 L)) (V : ValuationSubring L)

theorem exists_residue {R : Type} [CommRing R] [IsLocalRing R] (f : R →+* V) [IsLocalHom f] (k : Type) [Field k] [IsAlgClosed k] [Algebra (IsLocalRing.ResidueField R) k]
    (h1 : (1 : 𝓞 L) ∉ 𝔓) (hV : ∀ x, x ∈ V ↔ ∃ a s : 𝓞 L, s ∉ 𝔓 ∧ x * s = a) (hval : ∀ a : 𝓞 L, V.valuation a < 1 ↔ a ∈ 𝔓) :
    ∃ h : V →+* k, h.comp f = (algebraMap _ k).comp (IsLocalRing.residue R) ∧ ∀ (a : 𝓞 L) (x : V), (x : L) = a → (h x = 0 ↔ a ∈ 𝔓) := by
  let _ : Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V) := (IsLocalRing.ResidueField.map f).toAlgebra
  have hz : ∀ (a : 𝓞 L) (x : V), (x : L) = a → (IsLocalRing.residue V x = 0 ↔ a ∈ 𝔓) := fun a x e => by
    rw [IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff, e, hval]
  let i : 𝓞 L →+* V := (algebraMap (𝓞 L) L).codRestrict V fun a => (hV _).2 ⟨a, 1, h1, by simp⟩
  have hi : ∀ a : 𝓞 L, IsAlgebraic (IsLocalRing.ResidueField R) (IsLocalRing.residue V (i a)) := fun a => by
    obtain ⟨p, hp, h0⟩ := RingOfIntegers.isIntegral a
    refine IsIntegral.isAlgebraic ⟨p.map (Int.castRingHom _), hp.map _, ?_⟩
    have := congrArg ((IsLocalRing.residue V).comp i) h0
    rw [Polynomial.hom_eval₂, map_zero] at this
    rw [Polynomial.eval₂_map, RingHom.ext_int (RingHom.comp _ _) (((IsLocalRing.residue V).comp i).comp (algebraMap ℤ (𝓞 L)))]
    exact this
  have : Algebra.IsAlgebraic (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V) := ⟨fun z => by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨a, s, hs, e⟩ := (hV x).1 x.2
    have e' : x * i s = i a := Subtype.ext e
    have h0 : IsLocalRing.residue V (i s) ≠ 0 := fun h => hs ((hz s _ rfl).1 h)
    have : IsLocalRing.residue V x = IsLocalRing.residue V (i a) * (IsLocalRing.residue V (i s))⁻¹ := by
      rw [← e', map_mul, mul_inv_cancel_right₀ h0]
    rw [this]
    exact (hi a).mul (hi s).inv⟩
  let j : IsLocalRing.ResidueField V →ₐ[IsLocalRing.ResidueField R] k := IsAlgClosed.lift
  refine ⟨(j : IsLocalRing.ResidueField V →+* k).comp (IsLocalRing.residue V), RingHom.ext fun r => j.commutes (IsLocalRing.residue R r), fun a x e => ?_⟩
  rw [← hz a x e]
  exact map_eq_zero (j : IsLocalRing.ResidueField V →+* k)

theorem exists_restrict {K : Type} [Field K] [Algebra K L] [h𝔓 : 𝔓.IsPrime] {k : Type} [Field k] (hV : ∀ x, x ∈ V ↔ ∃ a s : 𝓞 L, s ∉ 𝔓 ∧ x * s = a) (h : V →+* k)
    (hh : ∀ (a : 𝓞 L) (x : V), (x : L) = a → (h x = 0 ↔ a ∈ 𝔓)) (σ : L ≃ₐ[K] L) (q : ℕ) (hσ : ∀ x : 𝓞 L, σ • x - x ^ q ∈ 𝔓) :
    ∃ s : V →+* V, (∀ x, (s x : L) = σ x) ∧ ∀ x, h (s x) = h x ^ q := by
  have h1 : (1 : 𝓞 L) ∉ 𝔓 := (Ideal.ne_top_iff_one _).1 h𝔓.ne_top
  have hn : ∀ s : 𝓞 L, s ∉ 𝔓 → σ • s ∉ 𝔓 := fun s hs e => hs (h𝔓.mem_of_pow_mem q (by simpa using 𝔓.sub_mem e (hσ s)))
  have hm : ∀ (x : L) (a s : 𝓞 L), x * s = a → σ x * (σ • s : 𝓞 L) = (σ • a : 𝓞 L) := fun x a s e => (map_mul σ x s).symm.trans (congrArg σ e)
  let t : V →+* V := ((σ : L →+* L).comp V.subtype).codRestrict V fun x => by
    obtain ⟨a, s, hs, e⟩ := (hV x).1 x.2
    exact (hV _).2 ⟨_, _, hn s hs, hm _ _ _ e⟩
  let i : 𝓞 L →+* V := (algebraMap (𝓞 L) L).codRestrict V fun a => (hV _).2 ⟨a, 1, h1, by simp⟩
  have hi : ∀ a : 𝓞 L, h (t (i a)) = h (i a) ^ q := fun a => by
    have := (hh _ (i (σ • a - a ^ q)) rfl).2 (hσ a)
    rw [map_sub, map_sub, map_pow, map_pow, sub_eq_zero] at this
    exact this
  refine ⟨t, fun _ => rfl, fun x => ?_⟩
  obtain ⟨a, s, hs, e⟩ := (hV x).1 x.2
  have e' : x * i s = i a := Subtype.ext e
  have h0 : h (i s) ≠ 0 := fun e => hs ((hh s _ rfl).1 e)
  refine mul_right_cancel₀ (pow_ne_zero q h0) ?_
  rw [← mul_pow, ← map_mul, e', ← hi, ← hi, ← map_mul, ← map_mul, e']
end residue
end PointSpecialisation

open PointSpecialisation in
theorem specialise (h₁ : St_place_above) (h₂ : St_torsion_rigid) (h₃ : St_base_hom) : St_specialise := by
  intro K _ _ A v 𝒜 pr k _ _ _ _ 𝔓 hb hc h𝔓 hv
  obtain ⟨V, f, hf, hfx, hV, hval⟩ := h₁ K v 𝔓 h𝔓 hv
  obtain ⟨h, hhf, hh⟩ := exists_residue 𝔓 V f k ((Ideal.ne_top_iff_one _).1 h𝔓.ne_top) hV hval
  have hg : V.subtype.comp f = (algebraMap K (AlgebraicClosure K)).comp (ringAt v).subtype := RingHom.ext hfx
  obtain ⟨e, he⟩ := (h₃ _ _ _ 𝒜.X 𝒜.X A.X A.X pr pr hb hb).1 _ (algebraMap K (AlgebraicClosure K))
  have hbij := pointsAlong_bijective V 𝒜.X f _ hg
  let E : A.BarPt ≃* (specAlongRingHom f ⟶ 𝒜.X) := e.trans (MulEquiv.ofBijective _ hbij).symm
  have hE : ∀ (y : A.BarPt) (x : specAlongRingHom f ⟶ 𝒜.X), E y = x ↔ Spec.map (CommRingCat.ofHom V.subtype) ≫ x.left = y.left ≫ pr := fun y x => by
    rw [← he y]
    refine ((MulEquiv.ofBijective _ hbij).symm_apply_eq).trans ⟨fun h => ?_, fun h => Over.OverMorphism.ext h.symm⟩
    exact (congrArg (fun z : specAlongRingHom _ ⟶ 𝒜.X => z.left) h).symm
  refine ⟨(pointsAlong 𝒜.X f h _ hhf).comp E.toMonoidHom, fun φ Φ hφ y => ?_, fun n y hn hy hr => ?_, fun σ q τ _ hσ hτ y y' hy => ?_⟩
  · have : E (y ≫ φ) = E y ≫ Φ := (hE _ _).2 (by
      rw [Over.comp_left, Over.comp_left, ← Category.assoc, (hE y _).1 rfl, Category.assoc, Category.assoc, hφ])
    change specHom f h _ hhf ≫ E (y ≫ φ) = (specHom f h _ hhf ≫ E y) ≫ Φ
    rw [this, Category.assoc]
  · have hu : IsUnit (n : ringAt v) := (Valuation.valuationSubring.integers (v.valuation K)).isUnit_of_one' (by
      have := (v.valuation_of_algebraMap (K := K) (n : 𝓞 K)).trans ((v.intValuation_eq_one_iff_mem_primeCompl _).2 hn)
      simpa using this)
    have hr' : pointsAlong 𝒜.X f h _ hhf (E y) = 1 := hr
    have hr'' : pointsAlong 𝒜.X f h _ rfl (E y) = 1 := by
      revert hr'
      generalize (algebraMap _ k).comp (IsLocalRing.residue (ringAt v)) = g at hhf
      subst hhf
      exact id
    exact E.map_eq_one_iff.1 (h₂ _ V k f h 𝒜 n hc hu (E y) (by rw [← map_pow, hy, map_one]) (congrArg (fun z : specAlongRingHom _ ⟶ 𝒜.X => z.left) hr''))
  · obtain ⟨s, hs, hsq⟩ := exists_restrict 𝔓 V hV h hh σ q hσ
    have hsf : s.comp f = f := RingHom.ext fun r => Subtype.ext (by rw [RingHom.comp_apply, hs, hfx, σ.commutes])
    have c1 : V.subtype.comp s = (σ : AlgebraicClosure K →+* AlgebraicClosure K).comp V.subtype := RingHom.ext hs
    have c2 : h.comp s = τ.comp h := RingHom.ext fun x => (hsq x).trans (hτ _).symm
    have : E y' = specHom f s f hsf ≫ E y := (hE _ _).2 (by
      change Spec.map (CommRingCat.ofHom V.subtype) ≫ Spec.map (CommRingCat.ofHom s) ≫ (E y).left = y'.left ≫ pr
      rw [hy, Category.assoc, ← (hE y _).1 rfl, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, c1])
    change Spec.map (CommRingCat.ofHom h) ≫ (E y').left = Spec.map (CommRingCat.ofHom τ) ≫ Spec.map (CommRingCat.ofHom h) ≫ (E y).left
    rw [this]
    change Spec.map (CommRingCat.ofHom h) ≫ Spec.map (CommRingCat.ofHom s) ≫ (E y).left = _
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, c2]

end MainClauses.AbelianCuspForms
