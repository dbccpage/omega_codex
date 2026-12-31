import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.FibreRepresentation
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.LocalSystems
import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.Existence
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.Specialisation

noncomputable section

open DeRhamLocal Matrix

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

local notation "𝕂" => PadicAlgCl p

variable {A : Type} [CommRing A] (𝓕 : Family p A)

theorem exists_specialisation (a : A →+* Tate p) (x : TateIntegralClosure₂ p →ₐ[ℂ_[p]] ℂ_[p]) {b : A →+* ℂ_[p]} (hb : ∀ z, b z = x (algebraMap _ _ (a z))) :
    ∃ e : 𝓕.T ((algebraMap _ (TateFractionAlgebraicClosure p)).comp a) ≃ₗ[ℤ_[p]] 𝓕.T b, ∀ h : Deck p, (∀ f, x (h • f) = galoisPadicComplex h.1.2 (x f)) →
      𝓕.Matches e (h.1.1 : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p) (galoisPadicComplex h.1.2) := by
  obtain ⟨V, v, rk, mem, val, ker⟩ := exists_valuationSubring x
  replace rk : IsRankOne V := rk
  have clo : ∀ f : TateIntegralClosure₂ p, algebraMap _ (TateFractionAlgebraicClosure p) f ∈ V := fun f =>
    (mem _).2 ⟨f, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, one_mul]⟩
  let j : TateIntegralClosure₂ p →+* V := (algebraMap _ (TateFractionAlgebraicClosure p)).codRestrict V clo
  have vj : ∀ f, v (j f) = x f := fun f => val f _ rfl
  let aV : A →+* V := j.comp ((algebraMap _ (TateIntegralClosure₂ p)).comp a)
  have ha : (algebraMap V (TateFractionAlgebraicClosure p)).comp aV = (algebraMap _ (TateFractionAlgebraicClosure p)).comp a := RingHom.ext fun _ => rfl
  have hv : v.comp aV = b := RingHom.ext fun z => (vj _).trans (hb z).symm
  let s : IsLocalRing.ResidueField V →+* ℂ_[p] := Ideal.Quotient.lift _ v fun z hz => by rwa [← ker] at hz
  have sb : Function.Bijective s :=
    ⟨s.injective, fun c => ⟨IsLocalRing.residue V (j (algebraMap ℂ_[p] _ c)), (vj _).trans (x.commutes c)⟩⟩
  let r := RingEquiv.ofBijective s sb
  have hπ : Function.Bijective (𝓕.map v hv) := by
    have h1 : (IsLocalRing.residue V).comp aV = (IsLocalRing.residue V).comp aV := rfl
    have h2 : s.comp ((IsLocalRing.residue V).comp aV) = b := RingHom.ext fun z => (vj _).trans (hb z).symm
    have h3 : s.comp (IsLocalRing.residue V) = v := RingHom.ext fun _ => rfl
    have h4 := (Special.bijective_of_inverse 𝓕 (i := r.symm.toRingHom) (RingHom.ext fun z => r.symm_apply_apply z)
      (RingHom.ext fun z => r.apply_symm_apply z) h2).comp (𝓕.special rk h1)
    have h5 : 𝓕.map s h2 ∘ 𝓕.map (IsLocalRing.residue V) h1 = 𝓕.map v hv := funext (Special.map_map 𝓕 h3 h1 h2 hv)
    rwa [h5] at h4
  let g := LinearEquiv.ofBijective _ (𝓕.generic rk ha)
  refine ⟨g.symm.trans (LinearEquiv.ofBijective _ hπ), fun h fix H => ?_⟩
  have keep : ∀ z : V, h.1.1 z ∈ V := fun z => by
    obtain ⟨f, t, ne, e⟩ := (mem z).1 z.2
    refine (mem _).2 ⟨h • f, h • t, ?_, ?_⟩
    · rw [fix]
      exact (map_ne_zero _).2 ne
    · rw [Deck.algebraMap_smul, Deck.algebraMap_smul, ← map_mul, e]
  let γ : V →+* V := ((h.1.1 : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p).comp (algebraMap V (TateFractionAlgebraicClosure p))).codRestrict V keep
  have γj : ∀ f, γ (j f) = j (h • f) := fun _ => rfl
  have hγ : γ.comp aV = aV := RingHom.ext fun z => Subtype.ext (RingHom.congr_fun H z)
  have sq1 : (h.1.1 : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p).comp (algebraMap V (TateFractionAlgebraicClosure p)) = (algebraMap V (TateFractionAlgebraicClosure p)).comp γ := RingHom.ext fun _ => rfl
  have sq2 : v.comp γ = (galoisPadicComplex h.1.2).comp v := by
    refine RingHom.ext fun z => ?_
    obtain ⟨f, t, ne, e⟩ := (mem z).1 z.2
    have e₁ : j t * z = j f := Subtype.ext e
    have e₂ := congrArg (fun w => galoisPadicComplex h.1.2 (v w)) e₁
    have e₃ := congrArg (fun w => v (γ w)) e₁
    simp only [map_mul, γj, vj, fix] at e₂ e₃
    exact mul_left_cancel₀ ((map_ne_zero (galoisPadicComplex h.1.2)).2 ne) (e₃.trans e₂.symm)
  have h₀ : (galoisPadicComplex h.1.2).comp b = b := by rw [← hv, ← RingHom.comp_assoc, ← sq2, RingHom.comp_assoc, hγ]
  refine ⟨h₀, fun t => ?_⟩
  obtain ⟨u, rfl⟩ := g.surjective t
  have h1 : 𝓕.map (h.1.1 : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p) H (g u) = g (𝓕.map γ hγ u) := Special.map_square 𝓕 sq1 ha H hγ ha u
  rw [h1, LinearEquiv.trans_apply, LinearEquiv.trans_apply, g.symm_apply_apply, g.symm_apply_apply]
  exact Special.map_square 𝓕 sq2 hγ hv hv h₀ u

namespace Fibre

theorem exists_over (x : Tate p →ₐ[ℂ_[p]] ℂ_[p]) : ∃ X : TateIntegralClosure₂ p →ₐ[ℂ_[p]] ℂ_[p], ∀ r, X (algebraMap _ _ r) = x r := by
  let i := IsScalarTower.toAlgHom ℂ_[p] (Tate p) (TateIntegralClosure₂ p)
  have inj : Function.Injective i := (injective_iff_map_eq_zero i).2 fun r hr => by
    have e : ‖i r‖ = ‖r‖ := TateIntegralClosure₂.norm_algebraMap r
    rw [hr, norm_zero] at e
    exact norm_eq_zero.1 e.symm
  obtain ⟨X, hX⟩ := Deck.exists_extension i.range (fun r => ⟨r, rfl⟩) (x.comp (AlgEquiv.ofInjective i inj).symm.toAlgHom)
  exact ⟨X, fun r => (hX (AlgEquiv.ofInjective i inj r)).trans (congrArg x ((AlgEquiv.ofInjective i inj).symm_apply_apply r))⟩

theorem exists_matches (a : A →+* Tate p) (x : TateIntegralClosure₂ p →ₐ[ℂ_[p]] ℂ_[p]) {b : A →+* 𝕂}
    (hb : ∀ z, algebraMap 𝕂 ℂ_[p] (b z) = x (algebraMap _ _ (a z))) :
    ∃ e : 𝓕.T ((algebraMap _ (TateFractionAlgebraicClosure p)).comp a) ≃ₗ[ℤ_[p]] 𝓕.T b, ∀ h : Deck p, (∀ f, x (h • f) = galoisPadicComplex h.1.2 (x f)) →
      𝓕.Matches e (h.1.1 : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p) (h.1.2 : 𝕂 →+* 𝕂) := by
  obtain ⟨e, he⟩ := exists_specialisation 𝓕 a x (b := (algebraMap 𝕂 ℂ_[p]).comp b) hb
  obtain ⟨e', he'⟩ := Induction.exists_closed 𝓕 (rfl : (algebraMap 𝕂 ℂ_[p]).comp b = (algebraMap 𝕂 ℂ_[p]).comp b)
  exact ⟨e.trans e'.symm, fun h fix => Induction.matches_trans 𝓕 (he h fix)
    (he' _ _ (RingHom.ext fun z => (Loc.padicComplexGalois_algebraMap h.1.2 z).symm)).2⟩

variable {d : ℕ}

theorem exists_matrices {B : Type} [CommRing B] {a : A →+* B} {c : 𝓕.T a →ₗ[ℤ_[p]] Fin d → ℚ_[p]} (hc : IsBaseChange ℚ_[p] c) :
    ∃ R : (B →+* B) → Matrix (Fin d) (Fin d) ℚ_[p], ∀ γ (H : γ.comp a = a) t, c (𝓕.map γ H t) = R γ *ᵥ c t := by
  have key : ∀ γ : B →+* B, ∃ P : Matrix (Fin d) (Fin d) ℚ_[p], ∀ (H : γ.comp a = a) t, c (𝓕.map γ H t) = P *ᵥ c t := fun γ => by
    by_cases H : γ.comp a = a
    · obtain ⟨P, hP, -⟩ := existsUnique_matrix hc (c.comp (𝓕.map γ H))
      exact ⟨P, fun _ => hP⟩
    · exact ⟨1, fun H' => absurd H' H⟩
  choose R hR using key
  exact ⟨R, hR⟩

theorem norm_sub_one_le {M : Type} [AddCommGroup M] [Module ℤ_[p] M] {c : M →ₗ[ℤ_[p]] Fin d → ℚ_[p]}
    (int : ∀ v, v ∈ LinearMap.range c ↔ ‖v‖ ≤ 1) {f : M → M} {P : Matrix (Fin d) (Fin d) ℚ_[p]} (hP : ∀ t, c (f t) = P *ᵥ c t)
    {m : ℕ} (hf : ∀ t, ∃ s, f t - t = (p : ℤ_[p]) ^ m • s) (i j : Fin d) : ‖(P - 1) i j‖ ≤ 𝐪 ^ m := by
  obtain ⟨t, ht⟩ := (int (Pi.single j 1)).2 (by rw [Pi.norm_single, norm_one])
  obtain ⟨s, hs⟩ := hf t
  have e : (P - 1) *ᵥ Pi.single j 1 = (p : ℤ_[p]) ^ m • c s := by
    rw [← ht, sub_mulVec, one_mulVec, ← hP, ← map_sub, hs, map_smul]
  rw [mulVec_single_one] at e
  have e' : (P - 1) i j = (((p : ℤ_[p]) ^ m : ℤ_[p]) : ℚ_[p]) * c s i := congrFun e i
  have le : ‖c s i‖ ≤ 1 := (norm_le_pi_norm _ i).trans ((int _).1 ⟨s, rfl⟩)
  rw [e', norm_mul, PadicInt.coe_pow, PadicInt.coe_natCast, norm_pow, Padic.norm_p]
  exact mul_le_of_le_one_right (by positivity) le

theorem comp_eq {a : A →+* Tate p} {h : Deck p} (fix : ∀ z, h.1.2 • a z = a z) :
    (h.1.1 : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p).comp ((algebraMap _ (TateFractionAlgebraicClosure p)).comp a) = (algebraMap _ (TateFractionAlgebraicClosure p)).comp a :=
  RingHom.ext fun z => (h.2 (a z)).trans (congrArg _ (fix z))

theorem isSystem {𝒞 : Cover p (TateIntegralClosure₂ p) (Deck p)} (gal : ∀ h, 𝒞.gal h = h.1.2) {Γ : Subgroup (PadicAbsoluteGaloisGroup₃ p)} {a : A →+* Tate p}
    (fix : ∀ g ∈ Γ, ∀ z, g • a z = a z) {n : ℕ}
    (level : ∀ (σ : Gal(TateFractionAlgebraicClosure p/Frac p)) (h : (σ : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p).comp ((algebraMap _ (TateFractionAlgebraicClosure p)).comp a) = (algebraMap _ (TateFractionAlgebraicClosure p)).comp a) t,
      ∃ s, 𝓕.map (σ : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p) h t - t = (p : ℤ_[p]) ^ n • s)
    {c : 𝓕.T ((algebraMap _ (TateFractionAlgebraicClosure p)).comp a) →ₗ[ℤ_[p]] Fin d → ℚ_[p]} (hc : IsBaseChange ℚ_[p] c)
    (int : ∀ v, v ∈ LinearMap.range c ↔ ‖v‖ ≤ 1) {R : (TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p) → Matrix (Fin d) (Fin d) ℚ_[p]}
    (hR : ∀ γ H t, c (𝓕.map γ H t) = R γ *ᵥ c t) : 𝒞.IsSystem Γ n fun h => R (h.1.1 : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p) := by
  have geo : ∀ h : Deck p, 𝒞.gal h = 1 → ∃ σ : Gal(TateFractionAlgebraicClosure p/Frac p), (h.1.1 : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p) = (σ : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p) ∧
      (σ : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p).comp ((algebraMap _ (TateFractionAlgebraicClosure p)).comp a) = (algebraMap _ (TateFractionAlgebraicClosure p)).comp a := fun h one => by
    rw [gal] at one
    obtain ⟨σ, hσ⟩ := Deck.exists_gal one
    have e : (h.1.1 : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p) = (σ : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p) := RingHom.ext hσ
    exact ⟨σ, e, e ▸ comp_eq fun z => by rw [one, one_smul]⟩
  refine ⟨?_, fun h h' m m' => ?_, fun h x one mv => ?_, fun η pos => ?_, fun h one => ?_⟩
  · have e : ((1 : Deck p).1.1 : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p) = RingHom.id _ := RingHom.ext fun _ => rfl
    refine Rep.matrix_ext hc fun t => ?_
    beta_reduce
    rw [e, ← hR _ (RingHom.id_comp _), 𝓕.map_id, one_mulVec, LinearMap.id_apply]
  · rw [gal] at m m'
    have e : (h.1.1 : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p).comp (h'.1.1 : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p) = ((h * h').1.1 : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p) := RingHom.ext fun _ => rfl
    have H := comp_eq (fix _ m)
    have H' := comp_eq (fix _ m')
    have H'' := comp_eq (h := h * h') (fix _ (Γ.mul_mem m m'))
    refine Rep.matrix_ext hc fun t => ?_
    beta_reduce
    rw [← mulVec_mulVec, ← hR _ H', ← hR _ H, ← hR _ H'', Special.map_map 𝓕 e H' H H'']
  · obtain ⟨e, he⟩ := exists_specialisation 𝓕 a x (b := x.toRingHom.comp ((algebraMap _ (TateIntegralClosure₂ p)).comp a)) fun _ => rfl
    have one' : h.1.2 = 1 := (gal h).symm.trans one
    have H := comp_eq (a := a) (h := h) fun z => by rw [one', one_smul]
    obtain ⟨H₀, ht⟩ := he h (fun f => gal h ▸ mv f) H
    have id : galoisPadicComplex h.1.2 = RingHom.id _ := RingHom.ext fun z => by rw [one']; exact Loc.padicComplexGalois_one z
    refine Rep.matrix_ext hc fun t => ?_
    have et : 𝓕.map _ H t = t := e.injective (by
      rw [ht, Special.map_congr 𝓕 id H₀ (RingHom.id_comp _), 𝓕.map_id, LinearMap.id_apply])
    beta_reduce
    rw [← hR _ H, et, one_mulVec]
  · classical
    have lt : 𝐪 < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one pos lt
    obtain ⟨S, hS⟩ := 𝓕.smooth (L := Frac p) ((algebraMap _ (TateFractionAlgebraicClosure p)).comp a)
      (fun z => ⟨algebraMap _ _ (a z), (IsScalarTower.algebraMap_apply (Tate p) (Frac p) (TateFractionAlgebraicClosure p) (a z)).symm⟩) m
    choose r f ne hf using TateIntegralClosure₂.exists_denominator (p := p)
    refine ⟨S.image f, fun h one hZ i j => ?_⟩
    obtain ⟨σ, e, H⟩ := geo h one
    have hσ : ∀ s ∈ S, σ s = s := fun s hs => by
      have e₁ : σ (algebraMap _ (TateFractionAlgebraicClosure p) (f s)) = algebraMap _ (TateFractionAlgebraicClosure p) (f s) :=
        (RingHom.congr_fun e _).symm.trans (congrArg (algebraMap _ (TateFractionAlgebraicClosure p)) (hZ _ (Finset.mem_image_of_mem f hs)))
      rw [← hf s, map_mul, IsScalarTower.algebraMap_apply (Tate p) (Frac p) (TateFractionAlgebraicClosure p), σ.commutes] at e₁
      exact mul_left_cancel₀ ((map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (ne s))) e₁
    beta_reduce
    rw [e]
    exact (norm_sub_one_le int (hR _ H) (hS σ hσ H) i j).trans hm.le
  · obtain ⟨σ, e, H⟩ := geo h one
    beta_reduce
    rw [e]
    exact norm_sub_one_le int (hR _ H) (level σ H)

theorem exists_isFibre {Γ : Subgroup (PadicAbsoluteGaloisGroup₃ p)} {a : A →+* Tate p} (fix : ∀ g ∈ Γ, ∀ z, g • a z = a z)
    {c : 𝓕.T ((algebraMap _ (TateFractionAlgebraicClosure p)).comp a) →ₗ[ℤ_[p]] Fin d → ℚ_[p]} (hc : IsBaseChange ℚ_[p] c)
    {R : (TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p) → Matrix (Fin d) (Fin d) ℚ_[p]} (hR : ∀ γ H t, c (𝓕.map γ H t) = R γ *ᵥ c t)
    {x : TateIntegralClosure₂ p →ₐ[ℂ_[p]] ℂ_[p]} {w : ℚ_[p]} (hw : x (algebraMap _ _ (Tate.T p)) = algebraMap ℚ_[p] ℂ_[p] w) {b : A →+* 𝕂}
    (hb : ∀ z, algebraMap 𝕂 ℂ_[p] (b z) = x (algebraMap _ _ (a z))) :
    ∃ h : Γ → Deck p, (∀ g, (h g).1.2 = g) ∧ (∀ g f, x (h g • f) = galoisPadicComplex (h g).1.2 (x f)) ∧
      IsFibre 𝓕 Γ b fun g => R ((h g).1.1 : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p) := by
  have key : ∀ g : Γ, ∃ h : Deck p, h.1.2 = g ∧ ∀ f, x (h • f) = galoisPadicComplex (g : PadicAbsoluteGaloisGroup₃ p) (x f) := fun g =>
    Deck.exists_conj (g : PadicAbsoluteGaloisGroup₃ p) (by
      rw [hw, IsScalarTower.algebraMap_apply ℚ_[p] 𝕂 ℂ_[p], Loc.padicComplexGalois_algebraMap, AlgEquiv.commutes])
  choose h ovr mv using key
  have mv' : ∀ g f, x (h g • f) = galoisPadicComplex (h g).1.2 (x f) := fun g f => by rw [ovr, mv]
  obtain ⟨e, he⟩ := exists_matches 𝓕 a x hb
  have rep : IsRep 𝓕 ((algebraMap _ (TateFractionAlgebraicClosure p)).comp a) (fun g => ((h g).1.1 : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p)) fun g => R ((h g).1.1 : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p) :=
    ⟨c, hc, fun g => ⟨comp_eq fun z => by rw [ovr]; exact fix _ g.2 z, hR _ _⟩⟩
  refine ⟨h, ovr, mv', rep.of_matches e fun g => ?_⟩
  have m := he (h g) (mv' g)
  rw [ovr] at m
  exact m

end Fibre

theorem exists_near : ∃ n : ℕ, ∀ (Γ : Subgroup (PadicAbsoluteGaloisGroup₃ p)) [Γ.FiniteIndex] (a : A →+* Tate p), (∀ g ∈ Γ, ∀ z, g • a z = a z) →
    (∀ (σ : Gal(TateFractionAlgebraicClosure p/Frac p)) (h : (σ : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p).comp ((algebraMap _ (TateFractionAlgebraicClosure p)).comp a) = (algebraMap _ (TateFractionAlgebraicClosure p)).comp a) t,
      ∃ s, 𝓕.map (σ : TateFractionAlgebraicClosure p →+* TateFractionAlgebraicClosure p) h t - t = (p : ℤ_[p]) ^ n • s) →
    ∀ (x : Tate p →ₐ[ℂ_[p]] ℂ_[p]) (a₁ : A →+* 𝕂), x (Tate.T p) = 1 → (∀ z, algebraMap 𝕂 ℂ_[p] (a₁ z) = x (a z)) →
    ∀ (d : ℕ) (ρ : Γ → Matrix (Fin d) (Fin d) ℚ_[p]), IsFibre 𝓕 Γ a₁ ρ → ∃ δ > 0,
      ∀ (c : ℚ_[p]) (y : Tate p →ₐ[ℂ_[p]] ℂ_[p]) (b : A →+* 𝕂), ‖c - 1‖ ≤ δ → y (Tate.T p) = algebraMap ℚ_[p] ℂ_[p] c →
        (∀ z, algebraMap 𝕂 ℂ_[p] (b z) = y (a z)) → ∃ ρ', IsFibre 𝓕 Γ b ρ' ∧ Sim (fun g : Γ => (g : PadicAbsoluteGaloisGroup₃ p)) ρ ρ' := by
  obtain ⟨𝒞, gal, hT⟩ := exists_cover p
  obtain ⟨n, hn⟩ := 𝒞.exists_sim
  refine ⟨n, fun Γ _ a fix level x a₁ hx ha₁ d ρ hρ => ?_⟩
  obtain ⟨X, hX⟩ := Fibre.exists_over x
  have hX₁ : ∀ z, algebraMap 𝕂 ℂ_[p] (a₁ z) = X (algebraMap _ _ (a z)) := fun z => (ha₁ z).trans (hX _).symm
  obtain ⟨e, -⟩ := Fibre.exists_matches 𝓕 a X hX₁
  obtain ⟨c₁, hc₁, -⟩ := id hρ
  haveI := 𝓕.finite ((algebraMap _ (TateFractionAlgebraicClosure p)).comp a)
  obtain ⟨c, hc, int⟩ := exists_integral (IsBaseChange.comp_equiv e c₁ hc₁)
  obtain ⟨R, hR⟩ := Fibre.exists_matrices 𝓕 hc
  obtain ⟨δ, pos, hδ⟩ := hn d Γ _ (Fibre.isSystem 𝓕 gal fix level hc int hR)
  refine ⟨δ, pos, fun w y b hw hy hb => ?_⟩
  obtain ⟨Y, hY⟩ := Fibre.exists_over y
  obtain ⟨h, ovr, mv, fib⟩ := Fibre.exists_isFibre 𝓕 fix hc hR (x := X) (w := 1) (by rw [hX, hx, map_one]) hX₁
  obtain ⟨h', ovr', mv', fib'⟩ := Fibre.exists_isFibre 𝓕 fix hc hR (x := Y) (w := w) ((hY _).trans hy)
    fun z => (hb z).trans (hY _).symm
  have sim := hδ X Y (by rw [hT, hX, hx]) (by
    rw [hT, hY, hy, ← map_one (algebraMap ℚ_[p] ℂ_[p]), ← map_sub, norm_algebraMap']
    exact hw)
  let f : Γ → 𝒞.Pairs Γ X Y := fun g => ⟨(h g, h' g), by rw [gal, ovr]; exact g.2, by rw [gal, gal, ovr, ovr'],
    fun z => by rw [gal]; exact mv g z, fun z => by rw [gal]; exact mv' g z⟩
  have sim' := sim.comp f
  have eg : (fun k : 𝒞.Pairs Γ X Y => 𝒞.gal k.1.1) ∘ f = fun g : Γ => (g : PadicAbsoluteGaloisGroup₃ p) := funext fun g => (gal (h g)).trans (ovr g)
  rw [eg] at sim'
  exact ⟨_, fib', (IsRep.sim hρ fib _).trans sim'⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
