import Gln.Results.AllFields.AbelianVarieties.CohomologySteps
import Gln.Results.AllFields.AbelianVarieties.TorsionCharacters
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.IntegralCohomologyFunctor

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MonObj EtaleCohomologyTheory Matrix

noncomputable section
namespace MainClauses.ArithmeticGeometry.AbelGeometry.Limit
open MainClauses.AbelianCuspForms (AbelianVariety Coord)
open PadicInt (toZModPow)
open ReciprocityAllWeights.EtaleCohomologyOfVarieties (integralCohomologyPullback)

variable {Ω : Type} [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime] {A B : AbelianVariety Ω} {N N' : ℕ}
  {cl : ∀ (A : AbelianVariety Ω) (N : ℕ) (M : ModuleCat.{0} ℤ_[ℓ]), (Torsion A N → M) → ConstantSheafCohomology A.X.left M 1}

theorem level_ne (n : ℕ) : ℓ ^ n ≠ 0 := pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero

def modulo (n : ℕ) : ℤ_[ℓ] →ₗ[ℤ_[ℓ]] Zn ℓ n where
  toFun z := (toZModPow n z : ZMod (ℓ ^ n))
  map_add' := map_add (toZModPow n)
  map_smul' := map_mul (toZModPow n)

theorem r_modulo {n m : ℕ} (h : m ≤ n) (z : ℤ_[ℓ]) : Zn.r h (modulo n z) = modulo m z := RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow m n h) z

theorem pow_left {T : Over (Spec (.of Ω))} (y : T ⟶ A.X) (k : ℕ) : y.left ≫ (𝟙 A.X ^ k).left = (y ^ k).left := by
  rw [← Over.comp_left, MonObj.comp_pow, Category.comp_id]

def down (m k : ℕ) (y : Torsion A (ℓ ^ (m + k))) : Torsion A (ℓ ^ m) := ⟨y.1 ^ ℓ ^ k, by
  rw [← pow_mul, ← pow_add, add_comm k m]
  exact y.2⟩

theorem cl_inj (L : IsLevel cl) {n : ℕ} (hn : n ≠ 0) {M : ModuleCat.{0} ℤ_[ℓ]} {χ χ' : Torsion A n → M} (h : IsCharacter χ) (h' : IsCharacter χ')
    (e : cl A n M χ = cl A n M χ') : χ = χ' := by
  have hd : IsCharacter (χ - χ') := fun x y z hz => by
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, h x y z hz, h' x y z hz]
    abel
  have h1 := L.add A n M _ _ hn hd h'
  rw [sub_add_cancel, e] at h1
  exact sub_eq_zero.1 (L.injective A n M _ hn hd (add_right_cancel (h1.symm.trans (zero_add _).symm)))

variable (S : Coord ℓ N A.Pt)

def primePowerTorsionPoint (n : ℕ) (x : Fin N → ℤ_[ℓ]) : Torsion A (ℓ ^ n) := ⟨pt S n x, pt_torsion S n x⟩

theorem exists_tp_eq_torsion {n : ℕ} (y : Torsion A (ℓ ^ n)) : ∃ x, primePowerTorsionPoint S n x = y :=
  (pt_surj S n y.1 y.2).imp fun _ hx => Subtype.ext hx

theorem down_torsionPoint (m k : ℕ) (x : Fin N → ℤ_[ℓ]) : down m k (primePowerTorsionPoint S (m + k) x) = primePowerTorsionPoint S m x := Subtype.ext (pt_pow S m k x)

theorem character_iff {n : ℕ} {M : Type} [Add M] (χ : Torsion A (ℓ ^ n) → M) : IsCharacter χ ↔ ∀ x y, χ (primePowerTorsionPoint S n (x + y)) = χ (primePowerTorsionPoint S n x) + χ (primePowerTorsionPoint S n y) := by
  refine ⟨fun h x y => h _ _ _ (pt_add S n x y), fun h x y z hz => ?_⟩
  obtain ⟨a, rfl⟩ := exists_tp_eq_torsion S x
  obtain ⟨b, rfl⟩ := exists_tp_eq_torsion S y
  have e : z = primePowerTorsionPoint S n (a + b) := Subtype.ext (hz.trans (pt_add S n a b).symm)
  rw [e, h]

theorem torsionPoint_ext {n : ℕ} {M : Type} {χ χ' : Torsion A (ℓ ^ n) → M} (h : ∀ x, χ (primePowerTorsionPoint S n x) = χ' (primePowerTorsionPoint S n x)) : χ = χ' := by
  funext y
  obtain ⟨a, rfl⟩ := exists_tp_eq_torsion S y
  exact h a

def torsionCharacter (n : ℕ) (u : Fin N → ℤ_[ℓ]) (y : Torsion A (ℓ ^ n)) : Zn ℓ n := modulo n (u ⬝ᵥ Function.invFun (pt S n) y.1)

theorem torsionCharacter_torsionPoint (n : ℕ) (u x : Fin N → ℤ_[ℓ]) : torsionCharacter S n u (primePowerTorsionPoint S n x) = modulo n (u ⬝ᵥ x) := character_point_eq_toZModPow_dotProduct S n u x

theorem chr_character (n : ℕ) (u : Fin N → ℤ_[ℓ]) : IsCharacter (torsionCharacter S n u) :=
  (character_iff S _).2 fun x y => by rw [torsionCharacter_torsionPoint, torsionCharacter_torsionPoint, torsionCharacter_torsionPoint, dotProduct_add, map_add]

include S in
theorem down_character {m : ℕ} (k : ℕ) {M : Type} [Add M] {χ : Torsion A (ℓ ^ m) → M} (h : IsCharacter χ) : IsCharacter (χ ∘ down m k) :=
  (character_iff S _).2 fun x y => by
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, down_torsionPoint, down_torsionPoint, down_torsionPoint]
    exact (character_iff S χ).1 h x y

variable (L : IsLevel cl)
include L

include S in
theorem cl_down {m : ℕ} (k : ℕ) {M : ModuleCat.{0} ℤ_[ℓ]} {χ : Torsion A (ℓ ^ m) → M} (h : IsCharacter χ) : cl A (ℓ ^ (m + k)) M (χ ∘ down m k) = cl A (ℓ ^ m) M χ := by
  have e := L.natural A A _ _ M (𝟙 _) (𝟙 A.X ^ ℓ ^ k).left (𝟙 _) (down m k) χ (level_ne _) (level_ne _)
    ((pow_left _ _).trans (by rw [← pow_mul, ← pow_add, add_comm k m, Category.comp_id])) (fun y => (pow_left y.1 _).trans (Category.id_comp _).symm)
    ((pow_left _ _).trans (by rw [one_pow]; exact (Category.id_comp _).symm)) h (down_character S k h)
  rw [e, ConstantSheafCohomology.pull_id]
  rfl

theorem cl_red (u : Fin N → ℤ_[ℓ]) (n m : ℕ) (h : m ≤ n) : red A.X.left h 1 (cl A (ℓ ^ n) (Zn ℓ n) (torsionCharacter S n u)) = cl A (ℓ ^ m) (Zn ℓ m) (torsionCharacter S m u) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have e : Zn.r h ∘ torsionCharacter S (m + k) u = torsionCharacter S m u ∘ down m k := torsionPoint_ext S fun x => by
    rw [Function.comp_apply, Function.comp_apply, down_torsionPoint, torsionCharacter_torsionPoint, torsionCharacter_torsionPoint, r_modulo]
  refine (L.coefficients A _ _ _ (Zn.r h) _ (level_ne _) (chr_character S _ u)).symm.trans ?_
  rw [e]
  exact cl_down S L k (chr_character S m u)

theorem cl_add (n : ℕ) (u v : Fin N → ℤ_[ℓ]) : cl A (ℓ ^ n) (Zn ℓ n) (torsionCharacter S n (u + v)) = cl A (ℓ ^ n) (Zn ℓ n) (torsionCharacter S n u) + cl A (ℓ ^ n) (Zn ℓ n) (torsionCharacter S n v) := by
  have e : torsionCharacter S n (u + v) = torsionCharacter S n u + torsionCharacter S n v := torsionPoint_ext S fun x => by
    rw [Pi.add_apply, torsionCharacter_torsionPoint, torsionCharacter_torsionPoint, torsionCharacter_torsionPoint, add_dotProduct, map_add]
  rw [e]
  exact L.add A _ _ _ _ (level_ne _) (chr_character S n u) (chr_character S n v)

theorem cl_smul (n : ℕ) (c : ℤ_[ℓ]) (u : Fin N → ℤ_[ℓ]) : cl A (ℓ ^ n) (Zn ℓ n) (torsionCharacter S n (c • u)) = c • cl A (ℓ ^ n) (Zn ℓ n) (torsionCharacter S n u) := by
  have e : torsionCharacter S n (c • u) = (c • 𝟙 (Zn ℓ n) : Zn ℓ n ⟶ Zn ℓ n) ∘ torsionCharacter S n u := torsionPoint_ext S fun x => by
    rw [Function.comp_apply, torsionCharacter_torsionPoint, torsionCharacter_torsionPoint, smul_dotProduct, map_smul]
    rfl
  rw [e]
  refine (L.coefficients A _ _ _ _ _ (level_ne _) (chr_character S n u)).trans ?_
  rw [ConstantSheafCohomology.map_smul', ConstantSheafCohomology.map_id]
  rfl

def classes : (Fin N → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] IntegralAdicCohomology ℓ A.X.left 1 where
  toFun u := ⟨fun n => cl A (ℓ ^ n) (Zn ℓ n) (torsionCharacter S n u), cl_red S L u⟩
  map_add' u v := Subtype.ext (funext fun n => cl_add S L n u v)
  map_smul' c u := Subtype.ext (funext fun n => cl_smul S L n c u)

theorem classes_apply (u : Fin N → ℤ_[ℓ]) (n : ℕ) : (classes S L u).1 n = cl A (ℓ ^ n) (Zn ℓ n) (torsionCharacter S n u) := rfl

theorem classes_injective : Function.Injective (classes S L) := fun u v h => by
  funext i
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  have h1 : cl A (ℓ ^ n) (Zn ℓ n) (torsionCharacter S n u) = cl A (ℓ ^ n) (Zn ℓ n) (torsionCharacter S n v) := by rw [← classes_apply S L, h, classes_apply]
  have h2 := congrFun (cl_inj L (level_ne n) (chr_character S n u) (chr_character S n v) h1) (primePowerTorsionPoint S n (Pi.single i 1))
  rw [torsionCharacter_torsionPoint, torsionCharacter_torsionPoint, dotProduct_single_one, dotProduct_single_one] at h2
  exact h2

theorem classes_surjective (kill : ∀ (n : ℕ) (c : TorsionEtaleCohomology ℓ A.X.left n 1), ConstantSheafCohomology.pull (𝟙 A.X ^ ℓ ^ n).left (Zn ℓ n) 1 c = 0) : Function.Surjective (classes S L) := fun t => by
  choose χ hχ ht using fun n => L.surjective A (ℓ ^ n) (Zn ℓ n) (t.1 n) (level_ne n) (kill n _)
  have compat : ∀ x n m (h : m ≤ n), Zn.r h (χ n (primePowerTorsionPoint S n x)) = χ m (primePowerTorsionPoint S m x) := fun x n m h => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hr : IsCharacter (Zn.r h ∘ χ (m + k)) := fun a b c hc => by
      rw [Function.comp_apply, hχ _ a b c hc]
      exact map_add (Zn.r h).hom _ _
    have e : Zn.r h ∘ χ (m + k) = χ m ∘ down m k := by
      refine cl_inj L (level_ne _) hr (down_character S k (hχ m)) ?_
      rw [L.coefficients A _ _ _ (Zn.r h) _ (level_ne _) (hχ _), cl_down S L k (hχ m), ht, ht]
      exact t.2 _ _ h
    exact (congrFun e (primePowerTorsionPoint S (m + k) x)).trans (congrArg (χ m) (down_torsionPoint S m k x))
  choose u hu using fun i : Fin N => exists_padicInt_of_compatible_zmod (l := ℓ) (fun n => χ n (primePowerTorsionPoint S n (Pi.single i 1))) (compat (Pi.single i 1))
  refine ⟨u, Subtype.ext (funext fun n => ?_)⟩
  have e : χ n = torsionCharacter S n u := torsionPoint_ext S fun x =>
    (additive_eq (fun x => χ n (primePowerTorsionPoint S n x)) ((character_iff S _).1 (hχ n)) u (fun i => hu i n) x).trans (torsionCharacter_torsionPoint S n u x).symm
  rw [classes_apply, ← e, ht]

theorem classes_natural (T : Coord ℓ N' B.Pt) (g : A.X.left ⟶ B.X.left) (s : Spec (.of Ω) ⟶ Spec (.of Ω)) (G : Matrix (Fin N') (Fin N) ℤ_[ℓ])
    (hg : ∀ k : ℕ, g ≫ (𝟙 B.X ^ k).left = (𝟙 A.X ^ k).left ≫ g)
    (hG : ∀ x, (S.p (.ofAdd x)).left ≫ g = s ≫ (T.p (.ofAdd (G.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) *ᵥ x))).left) (u : Fin N' → ℤ_[ℓ]) :
    integralCohomologyPullback ℓ g 1 (classes T L u) = classes S L (u ᵥ* G) := by
  refine Subtype.ext (funext fun n => ?_)
  let w : Torsion A (ℓ ^ n) → Torsion B (ℓ ^ n) := fun y => primePowerTorsionPoint T n (G *ᵥ Function.invFun (pt S n) y.1)
  have e : torsionCharacter T n u ∘ w = torsionCharacter S n (u ᵥ* G) := funext fun y => (torsionCharacter_torsionPoint T n u _).trans (congrArg (modulo n) (dotProduct_mulVec _ _ _))
  have h1 : ∀ y : Torsion A (ℓ ^ n), y.1.left ≫ g = s ≫ (w y).1.left := fun y => by
    have h := hG (divPrimePow n (Function.invFun (pt S n) y.1))
    rw [← quo_mulVec] at h
    exact (congrArg (fun z : A.Pt => z.left ≫ g) (Function.invFun_eq (pt_surj S n y.1 y.2))).symm.trans h
  have h2 := hG 0
  rw [mulVec_zero, p_zero, p_zero] at h2
  rw [ReciprocityAllWeights.EtaleCohomologyOfVarieties.Functor.integralCohomologyPullback_apply, classes_apply, classes_apply, ← e]
  exact (L.natural A B _ _ _ g g s w _ (level_ne n) (level_ne n) (hg _) h1 h2 (chr_character T n u) (e ▸ chr_character S n _)).symm

omit L

theorem exists_mkCoh (T : Scheme.{0} → ℕ → Type) [∀ X i, AddCommMonoid (T X i)] [∀ X i, Module ℤ_[ℓ] (T X i)]
    (P : ∀ {X Y : Scheme.{0}}, (X ⟶ Y) → ∀ i, T Y i →ₗ[ℤ_[ℓ]] T X i) (R : ∀ {X Y : Scheme.{0}}, (X ⟶ Y) → ∀ i, T X i →ₗ[ℤ_[ℓ]] T Y i) (V : UnitarySimilitudeShimura.Coh ℓ) (hV : V = mkCoh T P R) :
    ∃ β : ∀ (X : Scheme.{0}) (N : ℕ), ((Fin N → ℤ_[ℓ]) ≃ₗ[ℤ_[ℓ]] T X 1) → Module.Basis (Fin N) ℚ_[ℓ] (V.H X 1), ∀ X Y N N' e₁ e₂ (g : X ⟶ Y) (G : Matrix (Fin N') (Fin N) ℤ_[ℓ]),
      (∀ u, P g 1 (e₂ u) = e₁ (u ᵥ* G)) → LinearMap.toMatrix (β Y N' e₂) (β X N e₁) (V.pull g 1) = (G.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]))ᵀ := by
  subst hV
  refine ⟨fun X N e => Algebra.TensorProduct.basis ℚ_[ℓ] (Module.Basis.ofEquivFun e.symm), fun X Y N N' e₁ e₂ g G h => ?_⟩
  refine (LinearMap.toMatrix_baseChange ℚ_[ℓ] (P g 1) _ _).trans ?_
  rw [toMatrix_of e₁ e₂ _ G h]
  rfl

variable (Ω ℓ) in
theorem exists_basis [IsAlgClosed Ω] [CharZero Ω] (l : St_level) (k : St_kill) :
    ∃ b : ∀ (A : AbelianVariety Ω) (N : ℕ), Coord ℓ N A.Pt → Module.Basis (Fin N) ℚ_[ℓ] ((W ℓ).H A.X.left 1),
      ∀ (A B : AbelianVariety Ω) N N' S T (g : A.X.left ⟶ B.X.left) (s : Spec (.of Ω) ⟶ Spec (.of Ω)) (F : Matrix (Fin N') (Fin N) ℚ_[ℓ]),
        (∃ G : Matrix (Fin N') (Fin N) ℤ_[ℓ], F = G.map (algebraMap ℤ_[ℓ] ℚ_[ℓ])) → (∀ k : ℕ, g ≫ (𝟙 B.X ^ k).left = (𝟙 A.X ^ k).left ≫ g) →
        (∀ x, (S.p (.ofAdd x)).left ≫ g = s ≫ (T.p (.ofAdd (F *ᵥ x))).left) → LinearMap.toMatrix (b B N' T) (b A N S) ((W ℓ).pull g 1) = Fᵀ := by
  obtain ⟨cl, L⟩ := l Ω ℤ_[ℓ]
  obtain ⟨β, hβ⟩ := exists_mkCoh _ _ _ (W ℓ) W_eq_mkCoh
  refine ⟨fun A N S => β _ N (LinearEquiv.ofBijective (classes S L) ⟨classes_injective S L, classes_surjective S L fun n c => k Ω A ℓ n c⟩), ?_⟩
  rintro A B N N' S T g s F ⟨G, rfl⟩ hg hG
  exact hβ _ _ _ _ _ _ g G (classes_natural S L T g s G hg hG)

end MainClauses.ArithmeticGeometry.AbelGeometry.Limit
