import Gln.Results.Clauses.Motives.HomologicalMotives.Steps
import Gln.Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Theorems

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DirectSum ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂ galMap bcMap bc)

namespace MainClauses.ArithmeticGeometry.Chow

namespace GradedGaloisDescent

theorem average {G I : Type} [Group G] [Fintype I] {S : I → Type} [∀ j, Fintype (S j)] [∀ j, MulAction G (S j)] (s : ∀ j, S j)
    (trans : ∀ j t, ∃ g : G, g • t = s j) : ∃ r : I → ℚ, ∀ (K V : Type) [Field K] [CharZero K] [AddCommGroup V] [Module K V] (w : ∀ j, S j → V) (u : V),
      (∀ g : G, u = ∑ j, w j (g • s j)) → u = ∑ j, (r j : K) • ∑ t, w j t := by
  classical
  let O := MulAction.orbit G s
  have : Fintype O := Fintype.ofFinite O
  have : Nonempty O := ⟨⟨s, MulAction.mem_orbit_self s⟩⟩
  let n : ∀ j, S j → ℕ := fun j t => (Finset.univ.filter fun x : O => x.1 j = t).card
  have const : ∀ j t, n j t = n j (s j) := fun j t => by
    obtain ⟨g, hg⟩ := trans j t
    refine Finset.card_equiv (MulAction.toPerm g) fun x => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hg]
    exact (smul_left_cancel_iff g).symm
  refine ⟨fun j => n j (s j) / Fintype.card O, fun K V _ _ _ _ w u hu => ?_⟩
  have ne : (Fintype.card O : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have one : (Fintype.card O : K) • u = ∑ x : O, ∑ j, w j (x.1 j) := by
    rw [Nat.cast_smul_eq_nsmul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl ?_
    rintro ⟨_, g, rfl⟩ -
    exact hu g
  refine smul_right_injective V ne (one.trans ?_)
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) Finset.smul_sum.symm
  rw [smul_smul, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, mul_div_cancel₀ _ ne, Finset.smul_sum,
    ← Finset.sum_fiberwise' Finset.univ (fun x : O => x.1 j) (w j)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_const, Nat.cast_smul_eq_nsmul, ← const j t]

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y T Z Z' : Scheme.{0}} {d : ℕ}

theorem pull_pull (a : X ⟶ Y) (b : Y ⟶ Z) (i : ℕ) (x : H ℓ Z i) : pull a i (pull b i x) = pull (a ≫ b) i x :=
  (LinearMap.congr_fun ((EtaleCohomologyTheory.weilCoh ℓ).pull_comp a b i) x).symm

theorem pull_id (i : ℕ) (x : H ℓ X i) : pull (𝟙 X) i x = x := LinearMap.congr_fun ((EtaleCohomologyTheory.weilCoh ℓ).pull_id X i) x

theorem pull_inv (a : X ⟶ Y) [IsIso a] (i : ℕ) (x : H ℓ X i) : pull a i (pull (inv a) i x) = x := by
  rw [pull_pull, IsIso.hom_inv_id, pull_id]

theorem inv_pull (a : X ⟶ Y) [IsIso a] (i : ℕ) (x : H ℓ Y i) : pull (inv a) i (pull a i x) = x := by
  rw [pull_pull, IsIso.inv_hom_id, pull_id]

theorem isIso_specMap_ringAut {A : Type} [CommRing A] (σ : A ≃+* A) : IsIso (spectrumMap₂ σ.toRingHom) :=
  inferInstanceAs (IsIso (Spec.map σ.toCommRingCatIso.hom))

theorem image_mem {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (h : A ≃ₜ B) {s : Set A} (hs : s ∈ irreducibleComponents A) :
    h '' s ∈ irreducibleComponents B := by
  refine ⟨hs.1.image h h.continuous.continuousOn, fun t ht le y hy => ?_⟩
  exact ⟨h.symm y, hs.2 (ht.image h.symm h.symm.continuous.continuousOn) (fun x hx => ⟨h x, le ⟨x, hx, rfl⟩, h.symm_apply_apply x⟩) ⟨y, hy, rfl⟩,
    h.apply_symm_apply y⟩

theorem exists_iso (γ : Z' ⟶ Z) [IsIso γ] (C' : irreducibleComponents Z') (C : irreducibleComponents Z) (h : γ '' C'.1 = C.1) :
    ∃ ε, IsIso ε ∧ ε ≫ component C = component C' ≫ γ := by
  have key : (component C).ker = (component C' ≫ γ).ker := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι,
      Scheme.IdealSheafData.map_vanishingIdeal]
    congr 1
    refine TopologicalSpace.Closeds.ext ?_
    change C.1 = closure (γ '' C'.1)
    rw [h, (isClosed_of_mem_irreducibleComponents C.1 C.2).closure_eq]
  exact ⟨_, IsClosedImmersion.isIso_lift _ _ key, IsClosedImmersion.lift_fac _ _ _⟩

theorem isPure {R : Type} [CommRing R] {f : X ⟶ Sp R} (h : IsVariety d f) : IsPure d f := by
  refine ⟨h.2, ⊤, dense_univ, ?_⟩
  have := h.1
  have key : SmoothOfRelativeDimension (0 + d) ((⊤ : X.Opens).ι ≫ f) := inferInstance
  rwa [zero_add] at key

section galois

variable {R A : Type} [CommRing R] [CommRing A] {φ : R →+* A} {σ : A →+* A} (fix : σ.comp φ = φ) (f : X ⟶ Sp R)
include fix

theorem gal_fst : galMap f φ σ ≫ pullback.fst _ _ = pullback.fst _ _ := by
  rw [galMap, dite_eq_left fix]
  exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)

theorem gal_snd : galMap f φ σ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spectrumMap₂ σ := by
  rw [galMap, dite_eq_left fix]
  exact pullback.lift_snd _ _ _

theorem isIso_gal [IsIso (spectrumMap₂ σ)] : IsIso (galMap f φ σ) := by
  rw [galMap, dite_eq_left fix]
  infer_instance

omit fix
variable {f} {g : Z ⟶ Sp R} {c : Z ⟶ X} (hc : c ≫ f = g)

theorem map_fst : bcMap φ c hc ≫ pullback.fst _ _ = pullback.fst _ _ ≫ c := pullback.lift_fst _ _ _

theorem map_snd : bcMap φ c hc ≫ pullback.snd _ _ = pullback.snd _ _ := (pullback.lift_snd _ _ _).trans (Category.comp_id _)

include fix in
theorem gal_map : galMap g φ σ ≫ bcMap φ c hc = bcMap φ c hc ≫ galMap f φ σ := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, gal_fst fix, map_fst, ← Category.assoc, gal_fst fix]
  · rw [Category.assoc, Category.assoc, gal_snd fix, map_snd, ← Category.assoc, map_snd, gal_snd fix]

end galois

theorem iso_component [IsReduced T] (ι : T ⟶ Z) [IsClosedImmersion ι] (C : irreducibleComponents Z) (h : Set.range ι = C.1) :
    ∃ ε, IsIso ε ∧ ε ≫ component C = ι := by
  have key : (component C).ker = ι.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, ← Scheme.IdealSheafData.map_bot ι, ← Scheme.nilradical_eq_bot, ← Scheme.IdealSheafData.vanishingIdeal_top,
      Scheme.IdealSheafData.map_vanishingIdeal]
    congr 1
    refine TopologicalSpace.Closeds.ext ?_
    change C.1 = closure (ι '' Set.univ)
    rw [Set.image_univ, h, (isClosed_of_mem_irreducibleComponents C.1 C.2).closure_eq]
  exact ⟨_, IsClosedImmersion.isIso_lift _ _ key, IsClosedImmersion.lift_fac _ _ _⟩

theorem trace_prime (sheets : SheetsOfFiniteMap) (prime : St_prime) {z : Z ⟶ Sp CharactersWithLocalConditions.Qb} (hz : IsPrime d z) (x : H ℓ Z (2 * d)) :
    Chow.trace ℓ d z x = primeTrace ℓ d z x := by
  have := hz.1
  let C : irreducibleComponents Z := ⟨Set.univ, by rw [irreducibleComponents_eq_singleton]; rfl⟩
  have all : ∀ D : irreducibleComponents Z, D = C := fun D => Subtype.ext (irreducibleComponents_eq_singleton.le D.2)
  obtain ⟨ε, _, hε⟩ := iso_component (𝟙 Z) C (Set.range_eq_univ.2 fun y => ⟨y, rfl⟩)
  have : IsIso (component C) := IsIso.of_isIso_fac_left hε
  have key := ((prime _ ℓ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero) d Z).1 z hz).2.2.2 _ (component C) (((sheets _ d Z).2 z hz.2).2.1 C)
    ⟨⊤, ⟨⟨Classical.arbitrary Z, trivial⟩⟩, inferInstance⟩
  rw [Chow.trace, finsum_eq_single _ C fun D h => absurd (all D) h]
  exact LinearMap.congr_fun key x

section action

variable {k : CharactersWithLocalConditions.Fld}

abbrev gal (z : Z ⟶ Sp k) (g : Gal(CharactersWithLocalConditions.Qb/k)) : bc z (algebraMap k CharactersWithLocalConditions.Qb) ⟶ bc z (algebraMap k CharactersWithLocalConditions.Qb) :=
  galMap z (algebraMap k CharactersWithLocalConditions.Qb) (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb)

theorem fix (g : Gal(CharactersWithLocalConditions.Qb/k)) : (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb).comp (algebraMap k CharactersWithLocalConditions.Qb) = algebraMap k CharactersWithLocalConditions.Qb := RingHom.ext g.commutes

theorem isIso (z : Z ⟶ Sp k) (g : Gal(CharactersWithLocalConditions.Qb/k)) : IsIso (gal z g) :=
  have : IsIso (spectrumMap₂ (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb)) := isIso_specMap_ringAut g.toRingEquiv
  isIso_gal (fix g) z

theorem gal_one (z : Z ⟶ Sp k) : gal z 1 = 𝟙 _ := by
  refine pullback.hom_ext ((gal_fst (fix 1) z).trans (Category.id_comp _).symm) ((gal_snd (fix 1) z).trans ?_)
  have : spectrumMap₂ ((1 : Gal(CharactersWithLocalConditions.Qb/k)) : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb) = 𝟙 _ := Spec.map_id (.of CharactersWithLocalConditions.Qb)
  rw [this, Category.comp_id, Category.id_comp]

theorem gal_mul (z : Z ⟶ Sp k) (g h : Gal(CharactersWithLocalConditions.Qb/k)) : gal z (g * h) = gal z g ≫ gal z h := by
  have : spectrumMap₂ ((g * h : Gal(CharactersWithLocalConditions.Qb/k)) : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb) = spectrumMap₂ (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb) ≫ spectrumMap₂ (h : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb) :=
    Spec.map_comp (CommRingCat.ofHom (h : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb)) (CommRingCat.ofHom (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb))
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, gal_fst (fix _), gal_fst (fix _), gal_fst (fix _)]
  · rw [Category.assoc, gal_snd (fix _), gal_snd (fix _), ← Category.assoc, gal_snd (fix _), Category.assoc, this]

abbrev action (z : Z ⟶ Sp k) : MulAction Gal(CharactersWithLocalConditions.Qb/k) (irreducibleComponents (bc z (algebraMap k CharactersWithLocalConditions.Qb))) where
  smul g C := ⟨gal z g ⁻¹' C.1, by
    have := isIso z g
    have key := image_mem (gal z g).homeomorph.symm C.2
    rwa [Homeomorph.image_symm] at key⟩
  one_smul C := Subtype.ext (by
    change gal z 1 ⁻¹' C.1 = C.1
    rw [gal_one]
    rfl)
  mul_smul g h C := Subtype.ext (by
    change gal z (g * h) ⁻¹' C.1 = gal z g ⁻¹' (gal z h ⁻¹' C.1)
    rw [gal_mul]
    rfl)

theorem gal_over (z : Z ⟶ Sp k) (g : Gal(CharactersWithLocalConditions.Qb/k)) : gal z g ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spectrumMap₂ g.toRingEquiv.toRingHom :=
  (gal_snd (fix g) z).trans (congrArg (fun τ => pullback.snd z _ ≫ spectrumMap₂ τ) (RingHom.ext fun _ => rfl))

end action

variable (h : Hyper ℓ CharactersWithLocalConditions.Qb) {e : ℕ} {r : ℤ}

variable (ℓ) in
abbrev cyclotomicCharacterInv (σ : CharactersWithLocalConditions.Qb ≃+* CharactersWithLocalConditions.Qb) : ℚ_[ℓ] := (((cyclotomicCharacter CharactersWithLocalConditions.Qb ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) : ℚ_[ℓ])⁻¹

theorem chi_ne (σ : CharactersWithLocalConditions.Qb ≃+* CharactersWithLocalConditions.Qb) : cyclotomicCharacterInv ℓ σ ≠ 0 :=
  inv_ne_zero fun hc => (cyclotomicCharacter CharactersWithLocalConditions.Qb ℓ σ).ne_zero (Subtype.ext hc)

theorem total_lof (a : Z ⟶ X) (i : ℕ) (x : H ℓ X i) : pullTotal ℓ a (lof ℚ_[ℓ] ℕ (H ℓ X) i x) = lof ℚ_[ℓ] ℕ (H ℓ Z) i (pull a i x) :=
  toModule_lof _ _ _

theorem total_surjective (a : Z ⟶ X) [IsIso a] : Function.Surjective (pullTotal ℓ a) := by
  have key : pullTotal ℓ a ∘ₗ pullTotal ℓ (inv a) = LinearMap.id := by
    refine linearMap_ext _ fun i => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, total_lof, pull_inv, LinearMap.id_apply]
  exact fun x => ⟨_, LinearMap.congr_fun key x⟩

theorem roof_lof_eq_push_pull (y : Y ⟶ Sp CharactersWithLocalConditions.Qb) (a : Z ⟶ X) (b : Z ⟶ Y) (i : ℕ) (hi : 2 * e ≤ i + 2 * d) (x : H ℓ X i) :
    totalPushPull h e d y a b (lof ℚ_[ℓ] ℕ (H ℓ X) i x) = lof ℚ_[ℓ] ℕ (H ℓ Y) _ (push h e d y b i (i + 2 * d - 2 * e) (pull a i x)) := by
  rw [totalPushPull, toModule_lof, if_pos hi]
  rfl

theorem pushPull_lof_eq_zero (y : Y ⟶ Sp CharactersWithLocalConditions.Qb) (a : Z ⟶ X) (b : Z ⟶ Y) (i : ℕ) (hi : ¬2 * e ≤ i + 2 * d) (x : H ℓ X i) :
    totalPushPull h e d y a b (lof ℚ_[ℓ] ℕ (H ℓ X) i x) = 0 := by
  rw [totalPushPull, toModule_lof, if_neg hi]
  rfl

theorem integral_sum (sheets : SheetsOfFiniteMap) (prime : St_prime) (hp : St_push) {z : Z ⟶ Sp CharactersWithLocalConditions.Qb} (hz : IsPure e z) [Fintype (irreducibleComponents Z)]
    (x : H ℓ Z (2 * e)) : integral h e z x = ∑ C : irreducibleComponents Z, integral h e (component C ≫ z) (pull (component C) _ x) := by
  have right : Chow.trace ℓ e z = ∑ C : irreducibleComponents Z, primeTrace ℓ e (component C ≫ z) ∘ₗ pull (component C) (2 * e) :=
    finsum_eq_sum_of_fintype _
  refine smul_left_injective ℚ_[ℓ] (h.top e).1 (((hp ℓ h).1 e Z z x).symm.trans (Eq.trans ?_ Finset.sum_smul.symm))
  rw [right, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun C _ => (trace_prime sheets prime (((sheets _ e Z).2 _ hz).2.1 C) _).symm.trans ((hp ℓ h).1 e _ _ _)

theorem roof_eq_sum_components (ring : Cup) (sheets : SheetsOfFiniteMap) (prime : St_prime) (hp : St_push) {y : Y ⟶ Sp CharactersWithLocalConditions.Qb} (hy : IsVariety d y) (a : Z ⟶ X) {b : Z ⟶ Y}
    (hb : IsPure e (b ≫ y)) [Fintype (irreducibleComponents Z)] :
    totalPushPull h e d y a b = ∑ C : irreducibleComponents Z, totalPushPull h e d y (component C ≫ a) (component C ≫ b) := by
  refine linearMap_ext _ fun i => LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply]
  by_cases hi : 2 * e ≤ i + 2 * d
  swap
  · simp only [pushPull_lof_eq_zero h _ _ _ i hi, Finset.sum_const_zero]
  have hi' : i + 2 * d = i + 2 * d - 2 * e + 2 * e := by omega
  have key := (((hp ℓ h).2 d Y Z y b hy).2 e i _ hi'
    (∑ C : irreducibleComponents Z, push h e d y (component C ≫ b) i _ ∘ₗ pull (component C) i)).1 fun j h₁ h₂ u w => by
      rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply, map_sum, integral_sum h sheets prime hp hb]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [LinearMap.comp_apply, (((hp ℓ h).2 d Y _ y (component C ≫ b) hy).2 e i _ hi' _).2 rfl j h₁ h₂, Category.assoc, (ring ℓ).pull_cup, pull_pull]
  rw [roof_lof_eq_push_pull h _ _ _ i hi, ← key, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [roof_lof_eq_push_pull h _ _ _ i hi, LinearMap.comp_apply, pull_pull]

theorem roof_eq_cyclotomic_smul_comp_pullTotal (ring : Cup) (hp : St_push) (twist : St_twist) {y : Y ⟶ Sp CharactersWithLocalConditions.Qb} (hy : IsVariety d y) (hr : e + r = d) {a : Z ⟶ X} {b : Z ⟶ Y} {a' : Z' ⟶ X} {b' : Z' ⟶ Y}
    (hb : IsPure e (b ≫ y)) (hb' : IsPure e (b' ≫ y)) (σ : CharactersWithLocalConditions.Qb ≃+* CharactersWithLocalConditions.Qb) (β : X ⟶ X) (γ : Y ⟶ Y) [IsIso γ] (δ : Z' ⟶ Z) [IsIso δ]
    (hγ : γ ≫ y = y ≫ spectrumMap₂ σ.toRingHom) (ha : δ ≫ a = a' ≫ β) (hδ : δ ≫ b = b' ≫ γ) :
    pullTotal ℓ γ ∘ₗ totalPushPull h e d y a b = cyclotomicCharacterInv ℓ σ ^ r • (totalPushPull h e d y a' b' ∘ₗ pullTotal ℓ β) := by
  refine linearMap_ext _ fun i => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, total_lof]
  by_cases hi : 2 * e ≤ i + 2 * d
  swap
  · simp only [pushPull_lof_eq_zero h _ _ _ i hi, map_zero, smul_zero]
  have hi' : i + 2 * d = i + 2 * d - 2 * e + 2 * e := by omega
  have natY := (twist ℓ h).2 σ d Y Y y y γ (isPure hy) (isPure hy) hγ
  have natZ := (twist ℓ h).2 σ e Z Z' _ _ δ hb hb' (by rw [reassoc_of% hδ, hγ, Category.assoc])
  have ne : cyclotomicCharacterInv ℓ σ ^ r ≠ 0 := zpow_ne_zero r (chi_ne σ)
  have pow : cyclotomicCharacterInv ℓ σ ^ d = cyclotomicCharacterInv ℓ σ ^ r * cyclotomicCharacterInv ℓ σ ^ e := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (chi_ne σ), ← hr, add_comm]
  have key := (((hp ℓ h).2 d Y Z' y b' hy).2 e i _ hi'
    ((cyclotomicCharacterInv ℓ σ ^ r)⁻¹ • (pull γ _ ∘ₗ push h e d y b i _ ∘ₗ pull (inv δ) i))).1 fun j h₁ h₂ u w => by
      obtain ⟨u, rfl⟩ : ∃ u', u = pull δ i u' := ⟨_, (pull_inv δ i u).symm⟩
      obtain ⟨w, rfl⟩ : ∃ w', w = pull γ j w' := ⟨_, (pull_inv γ j w).symm⟩
      have swap : pull b' j (pull γ j w) = pull δ j (pull b j w) := by rw [pull_pull, pull_pull, hδ]
      rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, map_smul, LinearMap.comp_apply, LinearMap.comp_apply, inv_pull, ← (ring ℓ).pull_cup, natY,
        (((hp ℓ h).2 d Y Z y b hy).2 e i _ hi' _).2 rfl j h₁ h₂, swap, ← (ring ℓ).pull_cup, natZ, pow, smul_eq_mul, mul_assoc, inv_mul_cancel_left₀ ne]
  rw [roof_lof_eq_push_pull h _ _ _ i hi, roof_lof_eq_push_pull h _ _ _ i hi, total_lof, ← key, LinearMap.smul_apply, map_smul, smul_inv_smul₀ ne, pull_pull a', ← ha, ← pull_pull δ,
    LinearMap.comp_apply, LinearMap.comp_apply, inv_pull]

variable {k : CharactersWithLocalConditions.Fld} {A B : Variety k}

theorem bar (A : Variety k) : IsVariety A.d (pullback.snd A.f (spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb))) := A.variety.baseChange (IsPullback.of_hasPullback A.f _)

theorem pure_bar (sheets : SheetsOfFiniteMap) (c : Roof A B r) : IsPure c.e (bcMap (algebraMap k CharactersWithLocalConditions.Qb) c.b c.hb ≫ pullback.snd B.f _) := by
  rw [map_snd c.hb]
  exact ((sheets k c.e c.Z).2 c.g c.pure).2.2.2 CharactersWithLocalConditions.Qb (algebraMap k CharactersWithLocalConditions.Qb)

theorem act_eq (c : Roof A B r) : c.act h = totalPushPull (X := A.bar) (Y := B.bar) h c.e B.d (pullback.snd B.f _) (bcMap (algebraMap k CharactersWithLocalConditions.Qb) c.a c.ha)
    (bcMap (algebraMap k CharactersWithLocalConditions.Qb) c.b c.hb) := rfl

theorem galois_eq (g : Gal(CharactersWithLocalConditions.Qb/k)) : A.galois ℓ g = pullTotal (X := A.bar) (Z := A.bar) ℓ (gal A.f g) := rfl

theorem galois_surjective (g : Gal(CharactersWithLocalConditions.Qb/k)) : Function.Surjective (A.galois ℓ g) := by
  have := GradedGaloisDescent.isIso A.f g
  rw [galois_eq]
  exact total_surjective (X := A.bar) (Z := A.bar) (gal A.f g)

theorem act_gal (ring : Cup) (sheets : SheetsOfFiniteMap) (hp : St_push) (twist : St_twist) (c : Roof A B r) (g : Gal(CharactersWithLocalConditions.Qb/k)) :
    B.galois ℓ g ∘ₗ c.act h = cyclotomicCharacterInv ℓ g.toRingEquiv ^ r • (c.act h ∘ₗ A.galois ℓ g) := by
  have := GradedGaloisDescent.isIso c.g g
  have := GradedGaloisDescent.isIso B.f g
  rw [act_eq, galois_eq, galois_eq]
  exact roof_eq_cyclotomic_smul_comp_pullTotal (X := A.bar) (Y := B.bar) h ring hp twist (bar B) c.degree (pure_bar sheets c) (pure_bar sheets c) g.toRingEquiv (gal A.f g) (gal B.f g) (gal c.g g)
    (gal_over B.f g) (gal_map (fix g) c.ha) (gal_map (fix g) c.hb)

def part (c : Roof A B r) (C : irreducibleComponents (bc c.g (algebraMap k CharactersWithLocalConditions.Qb))) : Total ℓ A.bar →ₗ[ℚ_[ℓ]] Total ℓ B.bar :=
  totalPushPull (X := A.bar) (Y := B.bar) h c.e B.d (pullback.snd B.f _) (component C ≫ bcMap (algebraMap k CharactersWithLocalConditions.Qb) c.a c.ha) (component C ≫ bcMap (algebraMap k CharactersWithLocalConditions.Qb) c.b c.hb)

theorem act_sum (ring : Cup) (sheets : SheetsOfFiniteMap) (prime : St_prime) (hp : St_push) (c : Roof A B r)
    [Fintype (irreducibleComponents (bc c.g (algebraMap k CharactersWithLocalConditions.Qb)))] : c.act h = ∑ C, part h c C :=
  (act_eq h c).trans (roof_eq_sum_components (X := A.bar) (Y := B.bar) h ring sheets prime hp (bar B) _ (pure_bar sheets c))

theorem part_gal (ring : Cup) (sheets : SheetsOfFiniteMap) (hp : St_push) (twist : St_twist) (c : Roof A B r) (hr : e + r = B.d)
    (ι : T ⟶ bc c.g (algebraMap k CharactersWithLocalConditions.Qb)) [IsClosedImmersion ι] {a : T ⟶ A.bar} {b : T ⟶ B.bar} (ha : ι ≫ bcMap _ c.a c.ha = a)
    (hb : ι ≫ bcMap _ c.b c.hb = b) (hT : IsPrime e (b ≫ pullback.snd B.f _)) (mem : Set.range ι ∈ irreducibleComponents _) (g : Gal(CharactersWithLocalConditions.Qb/k))
    (C : irreducibleComponents (bc c.g (algebraMap k CharactersWithLocalConditions.Qb))) (hC : C.1 = gal c.g g ⁻¹' Set.range ι) :
    B.galois ℓ g ∘ₗ totalPushPull (X := A.bar) (Y := B.bar) h e B.d (pullback.snd B.f _) a b = cyclotomicCharacterInv ℓ g.toRingEquiv ^ r • (part h c C ∘ₗ A.galois ℓ g) := by
  obtain rfl : e = c.e := by
    have := c.degree
    omega
  have := hT.1
  have := GradedGaloisDescent.isIso c.g g
  have := GradedGaloisDescent.isIso B.f g
  obtain ⟨ε, _, hε⟩ := iso_component ι ⟨_, mem⟩ rfl
  obtain ⟨η, _, hη⟩ := GradedGaloisDescent.exists_iso (gal c.g g) C ⟨_, mem⟩ (by rw [hC]; exact Set.image_preimage_eq _ (gal c.g g).homeomorph.surjective)
  have hδ : (η ≫ inv ε) ≫ ι = component C ≫ gal c.g g := by
    rw [← hη, Category.assoc]
    exact congrArg (η ≫ ·) ((IsIso.inv_comp_eq ε).2 hε.symm)
  have move : ∀ (D : Variety k) {u : c.Z ⟶ D.X} (hu : u ≫ D.f = c.g), (η ≫ inv ε) ≫ ι ≫ bcMap _ u hu = (component C ≫ bcMap _ u hu) ≫ gal D.f g := fun D _ hu => by
    rw [← Category.assoc, hδ, Category.assoc, Category.assoc, gal_map (fix g) hu]
  have pure := (((sheets _ _ _).2 _ (pure_bar sheets c)).2.1 C).2
  rw [← Category.assoc] at pure
  subst ha hb
  rw [part, galois_eq, galois_eq]
  exact roof_eq_cyclotomic_smul_comp_pullTotal (X := A.bar) (Y := B.bar) h ring hp twist (bar B) hr hT.2 pure g.toRingEquiv (gal A.f g) (gal B.f g) (η ≫ inv ε) (gal_over B.f g) (move A c.ha) (move B c.hb)

theorem cancel {K V W I : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Fintype I] {t : K} (ht : t ≠ 0) {α : V →ₗ[K] V}
    (hα : Function.Surjective α) {β : W →ₗ[K] W} {u : V →ₗ[K] W} {q : I → K} {v w : I → V →ₗ[K] W} (hu : u = ∑ j, q j • v j) (comm : β ∘ₗ u = t • (u ∘ₗ α))
    (each : ∀ j, β ∘ₗ v j = t • (w j ∘ₗ α)) : u = ∑ j, q j • w j := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := hα x
  refine smul_right_injective W ht ((LinearMap.congr_fun comm x).symm.trans ?_)
  beta_reduce
  rw [LinearMap.comp_apply, hu, LinearMap.sum_apply, LinearMap.sum_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_comm t]
  exact congrArg (q j • ·) (LinearMap.congr_fun (each j) x)

end GradedGaloisDescent

open GradedGaloisDescent

theorem st_descentM (cup : Cup) (sheets : SheetsOfFiniteMap) (prime : St_prime) (_duality : St_duality) (push : St_push) (twist : St_twist) (orbit : GradedCorrespondenceOrbit) :
    GradedCorrespondenceDescent := by
  refine fun k X Y r => ⟨fun c ℓ _ h g => act_gal h cup sheets push twist c g, ?_⟩
  rintro u ⟨e, C, a, q, ha, hr, hu⟩ comm
  choose c ι closed ea eb mem trans using fun j => orbit k X Y r e (C.Z j) (a j) (C.ι j) (hr ⟨j⟩) (ha j) (C.prime j)
  letI := C.fin
  have fin : ∀ j, Fintype (irreducibleComponents (bc (c j).g (algebraMap k CharactersWithLocalConditions.Qb))) := fun j =>
    @Fintype.ofFinite _ ((sheets _ _ _).2 _ (pure_bar sheets (c j))).1
  letI := fun j => action (c j).g
  obtain ⟨n, hn⟩ := average (G := Gal(CharactersWithLocalConditions.Qb/k)) (S := fun j => irreducibleComponents (bc (c j).g (algebraMap k CharactersWithLocalConditions.Qb))) (fun j => ⟨_, mem j⟩)
    fun j t => (trans j t.1 t.2).imp fun g hg => Subtype.ext hg
  refine ⟨∑ j, Finsupp.single (c j) (n j * q j), fun ℓ _ h => ?_⟩
  rw [← Finsupp.sum_finsetSum_index (fun _ => by rw [Rat.cast_zero, zero_smul]) fun _ _ _ => by rw [Rat.cast_add, add_smul]]
  refine (hn ℚ_[ℓ] _ (fun j t => (q j : ℚ_[ℓ]) • GradedGaloisDescent.part h (c j) t) (u ℓ h) fun g => ?_).trans (Finset.sum_congr rfl fun j _ => ?_)
  · exact cancel (zpow_ne_zero r (chi_ne g.toRingEquiv)) (galois_surjective g) (hu ℓ h) (comm ℓ h g) fun j =>
      part_gal h cup sheets push twist (c j) (hr ⟨j⟩) (ι j) (ea j) (eb j) (C.prime j) (mem j) g _ rfl
  · rw [Finsupp.sum_single_index (by rw [Rat.cast_zero, zero_smul]), act_sum h cup sheets prime push, ← Finset.smul_sum, smul_smul, Rat.cast_mul]

theorem GradedGaloisDescent.algebraic {k : CharactersWithLocalConditions.Fld} {X Y : Variety k} {r : ℤ} (sheets : SheetsOfFiniteMap) (compose : GradedCorrespondenceComposition) (c : Roof X Y r) :
    IsAlgebraicOf (X := X.bar) (Y := Y.bar) r Y.d (pullback.snd X.f (spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb))) (pullback.snd Y.f (spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb))) fun _ _ h => c.act h :=
  (compose X.bar Y.bar _ _ _ r (bar Y)).1 c.e _ _ _ ((map_snd c.ha).trans (map_snd c.hb).symm) (pure_bar sheets c) c.degree

theorem GradedGaloisDescent.comp {k : CharactersWithLocalConditions.Fld} {X Y W : Variety k} {r s : ℤ} (sheets : SheetsOfFiniteMap) (compose : GradedCorrespondenceComposition) (descent : GradedCorrespondenceDescent) (c : Roof X Y r) (c' : Roof Y W s) :
    ∃ p : Roof X W (r + s) →₀ ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ CharactersWithLocalConditions.Qb), c'.act h ∘ₗ c.act h = p.sum fun z q => (q : ℚ_[ℓ]) • z.act h := by
  refine (descent k X W (r + s)).2 (fun _ _ h => c'.act h ∘ₗ c.act h) ?_ fun ℓ _ h g => ?_
  · exact (compose X.bar Y.bar _ _ _ r (bar Y)).2 W.bar _ _ s (bar W) (fun _ _ h => c.act h) (fun _ _ h => c'.act h) (algebraic sheets compose c)
      (algebraic sheets compose c')
  · have one := (descent k X Y r).1 c ℓ h g
    have two := (descent k Y W s).1 c' ℓ h g
    beta_reduce at one two ⊢
    rw [← LinearMap.comp_assoc, two, LinearMap.smul_comp, LinearMap.comp_assoc, one, LinearMap.comp_smul, smul_smul, ← zpow_add₀ (chi_ne _), add_comm s,
      LinearMap.comp_assoc]

end MainClauses.ArithmeticGeometry.Chow
