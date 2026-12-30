import Gln.Results.Clauses.Motives.CorrespondenceRing.CompositionSteps
import Gln.Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Theorems

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂ galMap bcMap bc)

namespace MainClauses.ArithmeticGeometry.Chow

namespace Descent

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

theorem isIso_specMap_ringEquiv {A : Type} [CommRing A] (σ : A ≃+* A) : IsIso (spectrumMap₂ σ.toRingHom) :=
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

theorem gysin_sum (ring : Cup) (sheets : SheetsOfFiniteMap) (prime : St_prime) (duality : St_duality) {f : X ⟶ Sp CharactersWithLocalConditions.Qb} (hf : IsVariety d f) {b : Z ⟶ X}
    (hb : IsPure d (b ≫ f)) [Fintype (irreducibleComponents Z)] (i : ℕ) :
    gysin ℓ d f b i = ∑ C : irreducibleComponents Z, gysin ℓ d f (component C ≫ b) i ∘ₗ pull (component C) i := by
  have unique := (duality ℓ d X f hf).2.2.1
  refine (unique Z b i).unique (Classical.epsilon_spec (unique Z b i).exists) fun j h x y => ?_
  rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply, map_sum]
  have right : Chow.trace ℓ d (b ≫ f) = ∑ C : irreducibleComponents Z, primeTrace ℓ d (component C ≫ b ≫ f) ∘ₗ pull (component C) (2 * d) :=
    finsum_eq_sum_of_fintype _
  rw [right, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun C _ => ?_
  have one : IsGysin d f (component C ≫ b) (gysin ℓ d f (component C ≫ b) i) := Classical.epsilon_spec (unique _ _ i).exists
  rw [LinearMap.comp_apply, one j h, Category.assoc, trace_prime sheets prime (((sheets _ d Z).2 _ hb).2.1 C), LinearMap.comp_apply, (ring ℓ).pull_cup]
  exact congrArg (fun w => primeTrace ℓ d _ (adicCupProduct _ h (pull (component C) i x) w)) (pull_pull _ _ j y).symm

theorem gysin_iso (ring : Cup) (natural : St_natural) (duality : St_duality) {f : X ⟶ Sp CharactersWithLocalConditions.Qb} (hf : IsVariety d f) {b : Z ⟶ X} {b' : Z' ⟶ X}
    (hb : IsPure d (b ≫ f)) (hb' : IsPure d (b' ≫ f)) (σ : CharactersWithLocalConditions.Qb ≃+* CharactersWithLocalConditions.Qb) (γ : X ⟶ X) [IsIso γ] (δ : Z' ⟶ Z) [IsIso δ]
    (hγ : γ ≫ f = f ≫ spectrumMap₂ σ.toRingHom) (hδ : δ ≫ b = b' ≫ γ) (i : ℕ) (x : H ℓ Z i) : gysin ℓ d f b' i (pull δ i x) = pull γ i (gysin ℓ d f b i x) := by
  obtain ⟨⟨m, _, hm⟩, nat⟩ := natural CharactersWithLocalConditions.Qb ℓ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero) d σ
  have natX := LinearMap.congr_fun (nat m hm X X f f γ (isPure hf) (isPure hf) hγ)
  have natZ := LinearMap.congr_fun (nat m hm Z Z' _ _ δ hb hb' (by rw [reassoc_of% hδ, hγ, Category.assoc]))
  simp only [LinearMap.comp_apply] at natX natZ
  have unique := (duality ℓ d X f hf).2.2.1
  have one : IsGysin d f b (gysin ℓ d f b i) := Classical.epsilon_spec (unique Z b i).exists
  have one' : IsGysin d f b' (gysin ℓ d f b' i) := Classical.epsilon_spec (unique Z' b' i).exists
  have two : IsGysin d f b' (pull γ i ∘ₗ gysin ℓ d f b i ∘ₗ pull (inv δ) i) := fun j h u v => by
    obtain ⟨u, rfl⟩ : ∃ u', u = pull δ i u' := ⟨_, (pull_inv δ i u).symm⟩
    obtain ⟨v, rfl⟩ : ∃ v', v = pull γ j v' := ⟨_, (pull_inv γ j v).symm⟩
    have swap : pull b' j (pull γ j v) = pull δ j (pull b j v) := by rw [pull_pull, pull_pull, hδ]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, inv_pull, ← (ring ℓ).pull_cup, natX, one j h, ← natZ, (ring ℓ).pull_cup]
    exact congrArg (fun w => Chow.trace ℓ d (b' ≫ f) (adicCupProduct _ h (pull δ i u) w)) swap.symm
  refine (LinearMap.congr_fun ((unique Z' b' i).unique one' two) _).trans ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, inv_pull]

abbrev action {G : Type} [Group G] (δ : G → (Z ⟶ Z)) [∀ g, IsIso (δ g)] (one : δ 1 = 𝟙 Z) (mul : ∀ g h, δ (g * h) = δ g ≫ δ h) :
    MulAction G (irreducibleComponents Z) where
  smul g C := ⟨δ g ⁻¹' C.1, by
    have key := image_mem (δ g).homeomorph.symm C.2
    rwa [Homeomorph.image_symm] at key⟩
  one_smul C := Subtype.ext (by
    change δ 1 ⁻¹' C.1 = C.1
    rw [one]
    rfl)
  mul_smul g h C := Subtype.ext (by
    change δ (g * h) ⁻¹' C.1 = δ g ⁻¹' (δ h ⁻¹' C.1)
    rw [mul]
    rfl)

section abstract

variable (ring : Cup) (sheets : SheetsOfFiniteMap) (prime : St_prime) (natural : St_natural) (duality : St_duality) {f : X ⟶ Sp CharactersWithLocalConditions.Qb} (hf : IsVariety d f)
include ring sheets duality hf

include prime in
theorem act_sum (a : Z ⟶ X) {b : Z ⟶ X} (hb : IsPure d (b ≫ f)) [Fintype (irreducibleComponents Z)] (i : ℕ) : gysin ℓ d f b i ∘ₗ pull a i =
    ∑ C : irreducibleComponents Z, gysin ℓ d f (component C ≫ b) i ∘ₗ pull (component C ≫ a) i := by
  refine LinearMap.ext fun x => ?_
  rw [gysin_sum ring sheets prime duality hf hb i, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pull_pull]

include natural

theorem conjugate {α β : Z ⟶ X} (pure : IsPure d (β ≫ f)) (σ : CharactersWithLocalConditions.Qb ≃+* CharactersWithLocalConditions.Qb) (γ : X ⟶ X) [IsIso γ] (δ : Z ⟶ Z) [IsIso δ]
    (hγ : γ ≫ f = f ≫ spectrumMap₂ σ.toRingHom) (hα : δ ≫ α = α ≫ γ) (hβ : δ ≫ β = β ≫ γ) (ι : T ⟶ Z) [IsClosedImmersion ι] {a b : T ⟶ X} (ha : ι ≫ α = a)
    (hb : ι ≫ β = b) (hT : IsPrime d (b ≫ f)) (mem : Set.range ι ∈ irreducibleComponents Z) (C : irreducibleComponents Z) (hC : C.1 = δ ⁻¹' Set.range ι)
    (i : ℕ) (x : H ℓ X i) : gysin ℓ d f (component C ≫ β) i (pull (component C ≫ α) i (pull γ i x)) = pull γ i (gysin ℓ d f b i (pull a i x)) := by
  have := hT.1
  obtain ⟨ε, _, hε⟩ := iso_component ι ⟨_, mem⟩ rfl
  obtain ⟨η, _, hη⟩ := Descent.exists_iso δ C ⟨_, mem⟩ (by rw [hC]; exact Set.image_preimage_eq _ δ.homeomorph.surjective)
  have hδ : (η ≫ inv ε) ≫ ι = component C ≫ δ := by
    rw [← hη, Category.assoc]
    exact congrArg (η ≫ ·) ((IsIso.inv_comp_eq ε).2 hε.symm)
  have move : ∀ {e : Z ⟶ X}, δ ≫ e = e ≫ γ → (η ≫ inv ε) ≫ ι ≫ e = (component C ≫ e) ≫ γ := fun he => by
    rw [← Category.assoc, hδ, Category.assoc, Category.assoc, he]
  have pure' : IsPure d ((component C ≫ β) ≫ f) := by
    rw [Category.assoc]
    exact (((sheets _ d _).2 _ pure).2.1 C).2
  subst ha hb
  rw [← gysin_iso ring natural duality hf hT.2 pure' σ γ (η ≫ inv ε) hγ (move hβ), pull_pull _ γ, pull_pull (η ≫ inv ε), move hα]

omit [Fact ℓ.Prime] in
include prime in
theorem core {G : Type} {P : Type 1} [Group G] (σ : G → CharactersWithLocalConditions.Qb ≃+* CharactersWithLocalConditions.Qb) (γ : G → (X ⟶ X)) (isoγ : ∀ g, IsIso (γ g)) (hγ : ∀ g, γ g ≫ f = f ≫ spectrumMap₂ (σ g).toRingHom)
    (W : P → Scheme.{0}) (α β : ∀ c, W c ⟶ X) (pure : ∀ c, IsPure d (β c ≫ f)) (δ : ∀ c, G → (W c ⟶ W c)) (isoδ : ∀ c g, IsIso (δ c g))
    (one : ∀ c, δ c 1 = 𝟙 _) (mul : ∀ c g h, δ c (g * h) = δ c g ≫ δ c h) (hα : ∀ c g, δ c g ≫ α c = α c ≫ γ g) (hβ : ∀ c g, δ c g ≫ β c = β c ≫ γ g)
    (orbit : ∀ (T : Scheme.{0}) (a b : T ⟶ X), a ≫ f = b ≫ f → IsPrime d (b ≫ f) → ∃ (c : P) (ι : T ⟶ W c), IsClosedImmersion ι ∧ ι ≫ α c = a ∧ ι ≫ β c = b ∧
      Set.range ι ∈ irreducibleComponents _ ∧ ∀ C ∈ irreducibleComponents (W c), ∃ g, δ c g ⁻¹' C = Set.range ι)
    (act : P → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), Module.End ℚ_[ℓ] (H ℓ X i))
    (hact : ∀ c (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), act c ℓ i = gysin ℓ d f (β c) i ∘ₗ pull (α c) i)
    (ρ : G → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), Module.End ℚ_[ℓ] (H ℓ X i)) (hρ : ∀ g (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), ρ g ℓ i = pull (γ g) i)
    (u : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), Module.End ℚ_[ℓ] (H ℓ X i)) (alg : IsAlgebraic d f @u)
    (comm : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) g, Commute (u ℓ i) (ρ g ℓ i)) :
    ∃ p : P →₀ ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), u ℓ i = p.sum fun c q => (q : ℚ_[ℓ]) • act c ℓ i := by
  obtain ⟨C, a, q, ha, hu⟩ := alg
  choose c ι closed ea eb mem trans using fun j => orbit (C.Z j) (a j) (C.ι j) (ha j) (C.prime j)
  let _ := C.fin
  have fin : ∀ j, Fintype (irreducibleComponents (W (c j))) := fun j => @Fintype.ofFinite _ ((sheets _ d _).2 _ (pure (c j))).1
  let _ := fun j => action (δ (c j)) (one _) (mul _)
  obtain ⟨r, hr⟩ := average (G := G) (S := fun j => irreducibleComponents (W (c j))) (fun j => ⟨_, mem j⟩)
    fun j t => (trans j t.1 t.2).imp fun g hg => Subtype.ext hg
  refine ⟨∑ j, Finsupp.single (c j) (r j * q j), fun ℓ _ i => ?_⟩
  rw [← Finsupp.sum_finsetSum_index (fun _ => by rw [Rat.cast_zero, zero_smul]) fun _ _ _ => by rw [Rat.cast_add, add_smul]]
  refine (hr ℚ_[ℓ] _ (fun j t => (q j : ℚ_[ℓ]) • (gysin ℓ d f (component t ≫ β _) i ∘ₗ pull (component t ≫ α _) i)) (u ℓ i) fun g => ?_).trans
    (Finset.sum_congr rfl fun j _ => ?_)
  · refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ : ∃ y, x = pull (γ g) i y := ⟨_, (pull_inv _ i x).symm⟩
    have swap := LinearMap.congr_fun (comm ℓ i g).eq x
    rw [Module.End.mul_apply, Module.End.mul_apply, hρ] at swap
    rw [swap, hu, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, LinearMap.comp_apply, LinearMap.comp_apply]
    exact congrArg _ (conjugate ring sheets natural duality hf (pure _) (σ g) (γ g) (δ _ g) (hγ g) (hα _ g) (hβ _ g) (ι j) (ea j) (eb j) (C.prime j) (mem j)
      _ rfl i x).symm
  · rw [Finsupp.sum_single_index (by rw [Rat.cast_zero, zero_smul]), hact, act_sum ring sheets prime duality hf _ (pure _), ← Finset.smul_sum, smul_smul,
      Rat.cast_mul]

end abstract

variable {k : CharactersWithLocalConditions.Fld}

abbrev gal (z : Z ⟶ Sp k) (g : Gal(CharactersWithLocalConditions.Qb/k)) : bc z (algebraMap k CharactersWithLocalConditions.Qb) ⟶ bc z (algebraMap k CharactersWithLocalConditions.Qb) :=
  galMap z (algebraMap k CharactersWithLocalConditions.Qb) (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb)

theorem fix (g : Gal(CharactersWithLocalConditions.Qb/k)) : (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb).comp (algebraMap k CharactersWithLocalConditions.Qb) = algebraMap k CharactersWithLocalConditions.Qb := RingHom.ext g.commutes

theorem isIso (z : Z ⟶ Sp k) (g : Gal(CharactersWithLocalConditions.Qb/k)) : IsIso (gal z g) :=
  have : IsIso (spectrumMap₂ (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb)) := isIso_specMap_ringEquiv g.toRingEquiv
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

variable {f : X ⟶ Sp k}

theorem isPure_bcMap (sheets : SheetsOfFiniteMap) (c : Correspondence d f) : IsPure d (bcMap (algebraMap k CharactersWithLocalConditions.Qb) c.b c.hb ≫ pullback.snd f _) := by
  rw [map_snd c.hb]
  exact ((sheets k d c.Z).2 c.g c.pure).2.2.2 CharactersWithLocalConditions.Qb (algebraMap k CharactersWithLocalConditions.Qb)

theorem act_eq (i : ℕ) (c : Correspondence d f) :
    c.act ℓ i = gysin ℓ d (pullback.snd f _) (bcMap (algebraMap k CharactersWithLocalConditions.Qb) c.b c.hb) i ∘ₗ pull (bcMap (algebraMap k CharactersWithLocalConditions.Qb) c.a c.ha) i := rfl

theorem variety (hf : IsVariety d f) : IsVariety d (pullback.snd f (spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb))) := hf.baseChange (IsPullback.of_hasPullback f _)

theorem galois_eq (i : ℕ) (g : Gal(CharactersWithLocalConditions.Qb/k)) : Projector.galois f ℓ i g = pull (gal f g) i := rfl

theorem gal_base (g : Gal(CharactersWithLocalConditions.Qb/k)) : gal f g ≫ pullback.snd f (spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb)) =
    pullback.snd f (spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb)) ≫ spectrumMap₂ g.toRingEquiv.toRingHom := by
  have same : g.toRingEquiv.toRingHom = (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb) := RingHom.ext fun _ => rfl
  rw [same]
  exact gal_snd (fix g) f

end Descent

end MainClauses.ArithmeticGeometry.Chow
