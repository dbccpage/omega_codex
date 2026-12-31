import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.InhomogeneousCochains
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Main
import Gln.Reciprocity.RegularWeight.Statements.MiddleDegreeVanishing.ComparisonTheorem
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Reduction
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.SelfInjectivity
section
open CategoryTheory groupHomology
noncomputable section
namespace UnitaryCusps
namespace SelfInjectiveCohomologyDuality
open UniformisedCohomology UniformisedCohomology.ShortComplexDuality UniformisedCohomology.InhomogeneousChains₂

theorem fac {R : Type} [CommRing R] [Module.Injective R R] {A C : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup C] [Module R C] (d : A →ₗ[R] C) (f : A →ₗ[R] R) (h : ∀ x, d x = 0 → f x = 0) :
    ∃ g : C →ₗ[R] R, ∀ x, g (d x) = f x := by
  obtain ⟨g, hg⟩ := Module.Injective.out (R := R) (Q := R) ((LinearMap.ker d).liftQ d le_rfl)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)) ((LinearMap.ker d).liftQ f fun x hx => h x hx)
  exact ⟨g, fun x => hg (Submodule.Quotient.mk x)⟩

section dual
variable {R : Type} [CommRing R] [Module.Injective R R] (T U : ShortComplex (ModuleCat.{0} R))
  (e : U.X₂ ≃ₗ[R] Module.Dual R T.X₂)
  (h1 : ∀ x, U.g x = 0 ↔ ∀ y, e x (T.f y) = 0)
  (h2 : ∀ x, (∃ y, U.f y = x) ↔ ∀ b, T.g b = 0 → e x b = 0)

def pairCyc : U.cycles →ₗ[R] Module.Dual R T.cycles :=
  T.iCycles.hom.dualMap ∘ₗ e.toLinearMap ∘ₗ U.iCycles.hom

lemma pairCyc_apply (z : U.cycles) (w : T.cycles) : pairCyc T U e z w = e (U.iCycles z) (T.iCycles w) := rfl

include h1 in
lemma pair_to (z : U.cycles) (y : T.X₁) : pairCyc T U e z (T.toCycles y) = 0 := by
  rw [pairCyc_apply, to_i]
  exact (h1 _).1 (g_i U z) y

include h2 in
lemma pair_to' (y : U.X₁) (w : T.cycles) : pairCyc T U e (U.toCycles y) w = 0 := by
  rw [pairCyc_apply, to_i]
  exact (h2 _).1 ⟨y, rfl⟩ _ (g_i T w)

def pairLeft (h1 : ∀ x, U.g x = 0 ↔ ∀ y, e x (T.f y) = 0) : U.cycles →ₗ[R] Module.Dual R T.homology where
  toFun z := homologyFunctional T (pairCyc T U e z) (pair_to T U e h1 z)
  map_add' a b := by
    ext h
    obtain ⟨w, rfl⟩ := pi_surj T h
    simp only [homologyFunctional_homologyProj, LinearMap.add_apply, map_add]
  map_smul' r a := by
    ext h
    obtain ⟨w, rfl⟩ := pi_surj T h
    simp only [homologyFunctional_homologyProj, LinearMap.smul_apply, map_smul, RingHom.id_apply]

lemma pairLeft_pi (z : U.cycles) (w : T.cycles) :
    pairLeft T U e h1 z (T.homologyπ w) = e (U.iCycles z) (T.iCycles w) := homologyFunctional_homologyProj T _ (pair_to T U e h1 z) w

include h2 in
lemma pairLeft_to (y : U.X₁) : pairLeft T U e h1 (U.toCycles y) = 0 := by
  refine LinearMap.ext fun h => ?_
  obtain ⟨w, rfl⟩ := pi_surj T h
  exact (pairLeft_pi T U e h1 _ w).trans (pair_to' T U e h2 y w)

def homologyPairing (h1 : ∀ x, U.g x = 0 ↔ ∀ y, e x (T.f y) = 0)
    (h2 : ∀ x, (∃ y, U.f y = x) ↔ ∀ b, T.g b = 0 → e x b = 0) : U.homology →ₗ[R] Module.Dual R T.homology :=
  (U.descHomology (A := ModuleCat.of R (Module.Dual R T.homology)) (ModuleCat.ofHom (pairLeft T U e h1))
    (ModuleCat.hom_ext (LinearMap.ext fun y => pairLeft_to T U e h1 h2 y))).hom

lemma homologyPairing_cycles (z : U.cycles) (w : T.cycles) :
    homologyPairing T U e h1 h2 (U.homologyπ z) (T.homologyπ w) = e (U.iCycles z) (T.iCycles w) := by
  have : homologyPairing T U e h1 h2 (U.homologyπ z) = pairLeft T U e h1 z :=
    congr(($(U.π_descHomology (A := ModuleCat.of R (Module.Dual R T.homology))
      (ModuleCat.ofHom (pairLeft T U e h1))
      (ModuleCat.hom_ext (LinearMap.ext fun y => pairLeft_to T U e h1 h2 y)))).hom z)
  rw [this, pairLeft_pi]

lemma homologyPairing_injective : Function.Injective (homologyPairing T U e h1 h2) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, rfl⟩ := pi_surj U x
  refine (pi_eq_zero U z).2 ((h2 _).2 fun b hb => ?_)
  obtain ⟨w, rfl⟩ := exists_cycle T b hb
  rw [← homologyPairing_cycles T U e h1 h2, hx]
  rfl

lemma homologyPairing_surjective : Function.Surjective (homologyPairing T U e h1 h2) := by
  intro χ
  obtain ⟨φ, hφ⟩ := Module.Injective.out (R := R) (Q := R) T.iCycles.hom (i_inj T) (χ ∘ₗ T.homologyπ.hom)
  have key : ∀ w, φ (T.iCycles w) = χ (T.homologyπ w) := fun w => hφ w
  have hz : U.g (e.symm φ) = 0 := by
    refine (h1 _).2 fun y => ?_
    rw [LinearEquiv.apply_symm_apply, ← to_i, key, pi_to, map_zero]
  obtain ⟨z, hz'⟩ := exists_cycle U _ hz
  refine ⟨U.homologyπ z, LinearMap.ext fun h => ?_⟩
  obtain ⟨w, rfl⟩ := pi_surj T h
  rw [homologyPairing_cycles, hz', LinearEquiv.apply_symm_apply, key]

def dualSc (h1 : ∀ x, U.g x = 0 ↔ ∀ y, e x (T.f y) = 0)
    (h2 : ∀ x, (∃ y, U.f y = x) ↔ ∀ b, T.g b = 0 → e x b = 0) : U.homology ≃ₗ[R] Module.Dual R T.homology :=
  LinearEquiv.ofBijective (homologyPairing T U e h1 h2) ⟨homologyPairing_injective T U e h1 h2, homologyPairing_surjective T U e h1 h2⟩

end dual
section complexes
variable {R : Type} [CommRing R] [Module.Injective R R] (K : ChainComplex (ModuleCat.{0} R) ℕ) (L : CochainComplex (ModuleCat.{0} R) ℕ)
  (e : ∀ n, L.X n ≃ₗ[R] Module.Dual R (K.X n))
  (adj : ∀ i j (x : L.X i) (y : K.X j), e j (L.d i j x) y = e i x (K.d j i y))

include adj in
lemma adj_one (n : ℕ) (x : L.X n) :
    L.d n ((ComplexShape.up ℕ).next n) x = 0 ↔ ∀ y, e n x (K.d ((ComplexShape.down ℕ).prev n) n y) = 0 := by
  have hab : (ComplexShape.up ℕ).next n = (ComplexShape.down ℕ).prev n :=
    (CochainComplex.next ℕ n).trans (ChainComplex.prev ℕ n).symm
  generalize (ComplexShape.up ℕ).next n = a at hab ⊢
  generalize (ComplexShape.down ℕ).prev n = b at hab ⊢
  subst hab
  constructor
  · intro h y
    rw [← adj, h, map_zero]
    rfl
  · intro h
    refine (e a).map_eq_zero_iff.1 (LinearMap.ext fun y => ?_)
    rw [adj]
    exact h y

include adj in
lemma adj_two (n : ℕ) (x : L.X n) :
    (∃ y, L.d ((ComplexShape.up ℕ).prev n) n y = x) ↔
      ∀ b, K.d n ((ComplexShape.down ℕ).next n) b = 0 → e n x b = 0 := by
  have hab : (ComplexShape.up ℕ).prev n = (ComplexShape.down ℕ).next n := by
    cases n <;> simp
  generalize (ComplexShape.up ℕ).prev n = a at hab ⊢
  generalize (ComplexShape.down ℕ).next n = c at hab ⊢
  subst hab
  constructor
  · rintro ⟨y, rfl⟩ b hb
    rw [adj, hb, map_zero]
  · intro h
    obtain ⟨ψ, hψ⟩ := fac (K.d n a).hom (e n x) h
    refine ⟨(e a).symm ψ, (e n).injective (LinearMap.ext fun b => ?_)⟩
    rw [adj, LinearEquiv.apply_symm_apply]
    exact hψ b

def dualHomology (adj : ∀ i j (x : L.X i) (y : K.X j), e j (L.d i j x) y = e i x (K.d j i y)) (n : ℕ) :
    L.homology n ≃ₗ[R] Module.Dual R (K.homology n) :=
  dualSc (K.sc n) (L.sc n) (e n) (adj_one K L e adj n) (adj_two K L e adj n)

lemma dualHomology_pi (n : ℕ) (z : L.cycles n) (w : K.cycles n) :
    dualHomology K L e adj n (L.homologyπ n z) (K.homologyπ n w) = e n (L.iCycles n z) (K.iCycles n w) :=
  homologyPairing_cycles (K.sc n) (L.sc n) (e n) (adj_one K L e adj n) (adj_two K L e adj n) z w

variable {K L} {K' : ChainComplex (ModuleCat.{0} R) ℕ} {L' : CochainComplex (ModuleCat.{0} R) ℕ}
  {e} (e' : ∀ n, L'.X n ≃ₗ[R] Module.Dual R (K'.X n))
  (adj' : ∀ i j (x : L'.X i) (y : K'.X j), e' j (L'.d i j x) y = e' i x (K'.d j i y))

lemma dualHomology_nat (f : K ⟶ K') (f' : L' ⟶ L)
    (hf : ∀ n x y, e n (f'.f n x) y = e' n x (f.f n y)) (n : ℕ) (x : L'.homology n) :
    dualHomology K L e adj n (HomologicalComplex.homologyMap f' n x) =
      (dualHomology K' L' e' adj' n x) ∘ₗ (HomologicalComplex.homologyMap f n).hom := by
  obtain ⟨z, rfl⟩ : ∃ z : L'.cycles n, L'.homologyπ n z = x := pi_surj (L'.sc n) x
  refine LinearMap.ext fun h => ?_
  obtain ⟨w, rfl⟩ : ∃ w : K.cycles n, K.homologyπ n w = h := pi_surj (K.sc n) h
  have h1 : HomologicalComplex.homologyMap f' n (L'.homologyπ n z) =
      L.homologyπ n (HomologicalComplex.cyclesMap f' n z) :=
    congr(($(HomologicalComplex.homologyπ_naturality f' n)).hom z)
  have h2 : HomologicalComplex.homologyMap f n (K.homologyπ n w) =
      K'.homologyπ n (HomologicalComplex.cyclesMap f n w) :=
    congr(($(HomologicalComplex.homologyπ_naturality f n)).hom w)
  have h3 : L.iCycles n (HomologicalComplex.cyclesMap f' n z) = f'.f n (L'.iCycles n z) :=
    congr(($(HomologicalComplex.cyclesMap_i f' n)).hom z)
  have h4 : K'.iCycles n (HomologicalComplex.cyclesMap f n w) = f.f n (K.iCycles n w) :=
    congr(($(HomologicalComplex.cyclesMap_i f n)).hom w)
  change dualHomology K L e adj n (HomologicalComplex.homologyMap f' n (L'.homologyπ n z)) (K.homologyπ n w) =
    dualHomology K' L' e' adj' n (L'.homologyπ n z) (HomologicalComplex.homologyMap f n (K.homologyπ n w))
  rw [h1, h2, dualHomology_pi, dualHomology_pi, h3, h4, hf]

end complexes
section
variable (Λ : Type) [CommRing Λ] [Module.Injective Λ Λ] (G : Type) [Group G] (S : Type) [MulAction G S]

def dualIso (n : ℕ) : groupCohomology (funRep Λ G S) n ≃ₗ[Λ] Module.Dual Λ (groupHomology (Rep.ofMulAction Λ G S) n) :=
  dualHomology (chainsOf Λ G S) (cochainsOf Λ G S) (pairCo Λ G S) pairCo_adj n

theorem dualIso_pi (n : ℕ) (z : (cochainsOf Λ G S).cycles n) (w : (chainsOf Λ G S).cycles n) :
    dualIso Λ G S n ((cochainsOf Λ G S).homologyπ n z) ((chainsOf Λ G S).homologyπ n w) =
      pairCo Λ G S n ((cochainsOf Λ G S).iCycles n z) ((chainsOf Λ G S).iCycles n w) :=
  dualHomology_pi _ _ _ _ n z w

variable {Λ G} {T U : Type} [MulAction G T] [MulAction G U]

set_option backward.isDefEq.respectTransparency false in
theorem dualIso_nat (f : Rep.ofMulAction Λ G T ⟶ Rep.ofMulAction Λ G U) (fd : funRep Λ G U ⟶ funRep Λ G T)
    (hd : ∀ (a : U → Λ) (t : T), (fd.hom a : T → Λ) t = pairFun Λ U a (f.hom (MonoidAlgebra.single t 1)))
    (n : ℕ) (x : groupCohomology (funRep Λ G U) n) :
    dualIso Λ G T n (groupCohomology.map (MonoidHom.id G) fd n x) =
      dualIso Λ G U n x ∘ₗ (groupHomology.map (MonoidHom.id G) f n).hom :=
  dualHomology_nat (K := chainsOf Λ G T) (L := cochainsOf Λ G T) (e := pairCo Λ G T) pairCo_adj
    (pairCo Λ G U) pairCo_adj
    (chainsMap (A := Rep.ofMulAction Λ G T) (B := Rep.ofMulAction Λ G U) (MonoidHom.id G) f)
    (groupCohomology.cochainsMap (A := funRep Λ G U) (B := funRep Λ G T) (MonoidHom.id G) fd)
    (fun n c y => pair_map f fd hd n c y) n x

theorem dualIso_pull (π : T →[G] U) (n : ℕ) (x : groupCohomology (funRep Λ G U) n) :
    dualIso Λ G T n (groupCohomology.map (MonoidHom.id G) (funPull Λ π) n x) =
      dualIso Λ G U n x ∘ₗ (groupHomology.map (MonoidHom.id G) (pushRep Λ π) n).hom :=
  dualIso_nat _ _ (fun a t => by
    rw [pushRep_single, pairFun_single, one_mul]
    rfl) n x

theorem dualIso_tr (π : T →[G] U) (hfin : ∀ u, (π ⁻¹' {u}).Finite) (σ : funRep Λ G T ⟶ funRep Λ G U)
    (hσ : ∀ (a : T → Λ) (u : U), (σ.hom a : U → Λ) u = ∑ᶠ t ∈ π ⁻¹' {u}, a t)
    (n : ℕ) (x : groupCohomology (funRep Λ G T) n) :
    dualIso Λ G U n (groupCohomology.map (MonoidHom.id G) σ n x) =
      dualIso Λ G T n x ∘ₗ (groupHomology.map (MonoidHom.id G) (pullRep Λ π hfin) n).hom :=
  dualIso_nat _ _ (fun a u => by
    rw [hσ, pullRep_single, one_smul, map_sum, finsum_mem_eq_finite_toFinset_sum _ (hfin u)]
    simp [pairFun_single]) n x
end
end SelfInjectiveCohomologyDuality
end UnitaryCusps
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UnitaryCusps
namespace SelfInjectiveCohomologyDuality
open UniformisedCohomology UniformisedCohomology.CupProductFunctoriality UniformisedCohomology.ZeroChainClasses
section
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]

abbrev topDeg (n : ℕ) : ℤ := (n : ℤ) - ((0 : ℕ) : ℤ)

structure PoincareDualityData (U : UniformisationData₃ Λ G D) (n : ℕ)
    (θ : ∀ k : ℕ, EtaleHypercohomology U.J (n - k) ≃ₗ[Λ] groupHomology (Rep.ofMulAction Λ G U.S) k)
    (t₀ : EtaleHypercohomology U.J (topDeg n) →ₗ[Λ] Λ) : Prop where
  hP : ∀ (i m : ℤ) (h : m + i = topDeg n), Function.Bijective fun v : DerivedArrowOver (𝟙 U.Xb) m U.J U.J =>
    (t₀ ∘ₗ v.actLinearMap i _ h : Module.Dual Λ (EtaleHypercohomology U.J i))
  cupProductCompat : ∀ (x : EtaleHypercohomology (done Λ U.X) 0) (v : DerivedArrowOver (𝟙 U.Xb) 0 U.J U.J), U.IsCup x v →
    ∀ (a : U.S → Λ) (ha : ∀ (g : G) s, a (g • s) = a s),
    (∀ z s, lcEquiv U.X (ModuleCat.of Λ Λ) x (U.u z s).pt = a s) → ∀ (k : ℕ) (y : EtaleHypercohomology U.J (n - k)),
      θ k (v.act y (n - k)) = mulH Λ G a ha k (θ k y)

theorem zero_act {X Y : SmallScheme₂} {f : X ⟶ Y} {m n : ℤ} {K : EtaleCohomologyTheory.D Λ X} {L : EtaleCohomologyTheory.D Λ Y} (c : EtaleHypercohomology L n) (k : ℤ)
    (h : m + n = k) : (0 : DerivedArrowOver f m K L).act c k h = 0 := by
  have := DerivedArrowOver.smul_act (0 : Λ) (0 : DerivedArrowOver f m K L) c h
  rwa [zero_smul, zero_smul] at this

variable {U : UniformisationData₃ Λ G D} {n : ℕ} {θ : ∀ k : ℕ, EtaleHypercohomology U.J (n - k) ≃ₗ[Λ] groupHomology (Rep.ofMulAction Λ G U.S) k}
  {t₀ : EtaleHypercohomology U.J (topDeg n) →ₗ[Λ] Λ}

def tfun (θ : ∀ k : ℕ, EtaleHypercohomology U.J (n - k) ≃ₗ[Λ] groupHomology (Rep.ofMulAction Λ G U.S) k) : EtaleHypercohomology U.J (topDeg n) →ₗ[Λ] Λ :=
  homAug Λ G U.S ∘ₗ (θ 0).toLinearMap

variable (P : PoincareDualityData U n θ t₀) [PreconnectedSpace D] (z₀ : D)
include P

theorem actFn (x : EtaleHypercohomology (done Λ U.X) 0) (k : ℕ) (y : EtaleHypercohomology U.J (n - k)) :
    θ k ((cupOperatorEquiv U 0 x).act y (n - k)) = mulH Λ G (DegreeZeroClassValues.fnOn U z₀ x) (DegreeZeroClassValues.fn_inv U z₀ x) k (θ k y) :=
  P.cupProductCompat x _ (cupOperatorEquiv_isCup U x) _ _ (DegreeZeroClassValues.fn_spec U z₀ x) k y

theorem keyEq (x : EtaleHypercohomology (done Λ U.X) 0) (s : U.S) :
    tfun θ ((cupOperatorEquiv U 0 x).act ((θ 0).symm (clsPt Λ G s)) (topDeg n) (zero_add _)) = DegreeZeroClassValues.fnOn U z₀ x s := by
  show homAug Λ G U.S (θ 0 _) = _
  rw [actFn P z₀, LinearEquiv.apply_symm_apply, mul_pointClass_eq_smul, map_smul, homAug_cls, smul_eq_mul, mul_one]

theorem kerOne (x : EtaleHypercohomology (done Λ U.X) 0) (h0 : ∀ s, DegreeZeroClassValues.fnOn U z₀ x s = 0) : x = 0 := by
  have h1 : ∀ y : EtaleHypercohomology U.J (topDeg n), (cupOperatorEquiv U 0 x).act y (topDeg n) (zero_add _) = 0 := fun y =>
    (θ 0).injective (by rw [actFn P z₀, groupHomology_mul_eq_zero_of_zero _ _ h0, map_zero])
  have h2 : cupOperatorEquiv U 0 x = 0 := (P.hP (topDeg n) 0 (zero_add _)).1 (LinearMap.ext fun y => by
    show t₀ ((cupOperatorEquiv U 0 x).act y _ _) = t₀ ((0 : DerivedArrowOver (𝟙 U.Xb) 0 U.J U.J).act y _ _)
    rw [h1, zero_act])
  exact (cupOperatorEquiv U 0).map_eq_zero_iff.1 h2

theorem fn_comp (x y : EtaleHypercohomology (done Λ U.X) 0) (s : U.S) :
    DegreeZeroClassValues.fnOn U z₀ (x.comp y (𝟙 U.X) 0) s = DegreeZeroClassValues.fnOn U z₀ x s * DegreeZeroClassValues.fnOn U z₀ y s := by
  have e1 : (cupOperatorEquiv U 0 (x.comp y (𝟙 U.X) 0)).act ((θ 0).symm (clsPt Λ G s)) (topDeg n) (zero_add _) =
      (cupOperatorEquiv U 0 x).act ((cupOperatorEquiv U 0 y).act ((θ 0).symm (clsPt Λ G s)) (topDeg n) (zero_add _)) (topDeg n) (zero_add _) := by
    rw [cupOperatorEquiv_comp U (zero_add (0 : ℤ))]
    exact (DerivedArrowOver.act_act _ _ _ (by simp) (zero_add _) (zero_add _) (zero_add _)).symm
  have e2 : θ 0 ((cupOperatorEquiv U 0 y).act ((θ 0).symm (clsPt Λ G s)) (topDeg n) (zero_add _)) = DegreeZeroClassValues.fnOn U z₀ y s • clsPt Λ G s := by
    rw [actFn P z₀, LinearEquiv.apply_symm_apply, mul_pointClass_eq_smul]
  rw [← keyEq P z₀ (x.comp y (𝟙 U.X) 0) s, e1]
  show homAug Λ G U.S (θ 0 _) = _
  rw [actFn P z₀, e2, map_smul, mul_pointClass_eq_smul, map_smul, map_smul, homAug_cls, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
end
section
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]
variable {U : UniformisationData₃ Λ G D} {n : ℕ} {θ : ∀ k : ℕ, EtaleHypercohomology U.J (n - k) ≃ₗ[Λ] groupHomology (Rep.ofMulAction Λ G U.S) k}
  {t₀ : EtaleHypercohomology U.J (topDeg n) →ₗ[Λ] Λ}

theorem degEq (n b : ℕ) : (b : ℤ) + ((n : ℤ) - (b : ℤ)) = topDeg n := by simp [topDeg]

variable (P : PoincareDualityData U n θ t₀) [PreconnectedSpace D] (z₀ : D)
include P

omit P [PreconnectedSpace D] in
theorem fn_id (s : U.S) : DegreeZeroClassValues.fnOn U z₀ (DerivedArrowOver.id (done Λ U.X)) s = 1 := lcEquiv_id _

theorem fn_inj {x y : EtaleHypercohomology (done Λ U.X) 0} (h : ∀ s, DegreeZeroClassValues.fnOn U z₀ x s = DegreeZeroClassValues.fnOn U z₀ y s) : x = y := by
  have : x - y = 0 := kerOne P z₀ (x - y) fun s => by
    simp only [DegreeZeroClassValues.fnOn, map_sub, LocallyConstant.sub_apply]
    exact sub_eq_zero.2 (h s)
  exact sub_eq_zero.1 this

omit [PreconnectedSpace D] in
theorem exists_w : ∃ e : EtaleHypercohomology (done Λ U.X) 0, ∀ y : EtaleHypercohomology U.J (topDeg n),
    tfun θ y = t₀ ((cupOperatorEquiv U 0 e).act y (topDeg n) (zero_add _)) := by
  obtain ⟨w, hw⟩ := (P.hP (topDeg n) 0 (zero_add _)).2 (tfun θ)
  refine ⟨(cupOperatorEquiv U 0).symm w, fun y => ?_⟩
  rw [LinearEquiv.apply_symm_apply]
  exact (LinearMap.congr_fun hw y).symm

variable {e : EtaleHypercohomology (done Λ U.X) 0} (he : ∀ y : EtaleHypercohomology U.J (topDeg n), tfun θ y = t₀ ((cupOperatorEquiv U 0 e).act y (topDeg n) (zero_add _)))
include he

omit P [PreconnectedSpace D] in
theorem traceFunctional_cup_act (x : EtaleHypercohomology (done Λ U.X) 0) (y : EtaleHypercohomology U.J (topDeg n)) :
    tfun θ ((cupOperatorEquiv U 0 x).act y (topDeg n) (zero_add _)) =
      t₀ ((cupOperatorEquiv U 0 (e.comp x (𝟙 U.X) 0)).act y (topDeg n) (zero_add _)) := by
  rw [he, cupOperatorEquiv_comp U (zero_add (0 : ℤ)), DerivedArrowOver.act_act _ _ _ (Category.comp_id (𝟙 U.Xb)) (zero_add _) (zero_add _) (zero_add _)]

include z₀ in
theorem eq_zero_of_mul_lcEquiv_eq_zero (p : U.X) (r : Λ) (hp : r * lcEquiv U.X (ModuleCat.of Λ Λ) e p = 0) : r = 0 := by
  classical
  let ℓ := lcEquiv U.X (ModuleCat.of Λ Λ) e
  let L : LocallyConstant U.X (ModuleCat.of Λ Λ) := ℓ.map fun c : Λ => if r * c = 0 then r else 0
  let g := (lcEquiv U.X (ModuleCat.of Λ Λ)).symm L
  have hg : ∀ s, DegreeZeroClassValues.fnOn U z₀ g s = if r * DegreeZeroClassValues.fnOn U z₀ e s = 0 then r else 0 := fun s => by
    show lcEquiv U.X (ModuleCat.of Λ Λ) g _ = _
    rw [show lcEquiv U.X (ModuleCat.of Λ Λ) g = L from LinearEquiv.apply_symm_apply _ _]
    rfl
  have h1 : e.comp g (𝟙 U.X) 0 = 0 := kerOne P z₀ _ fun s => by
    rw [fn_comp P z₀, hg]
    split_ifs with h
    · rw [mul_comm, h]
    · rw [mul_zero]
  have h2 : ∀ s, DegreeZeroClassValues.fnOn U z₀ g s = 0 := fun s => by
    rw [← keyEq P z₀ g s, traceFunctional_cup_act he, h1, map_zero (cupOperatorEquiv U 0), zero_act, map_zero]
  have h3 : g = 0 := kerOne P z₀ g h2
  have h4 : L = 0 := by
    rw [← LinearEquiv.apply_symm_apply (lcEquiv U.X (ModuleCat.of Λ Λ)) L]
    exact (congrArg _ h3).trans (map_zero _)
  have h5 : (if r * lcEquiv U.X (ModuleCat.of Λ Λ) e p = 0 then r else 0) = 0 := congrArg (fun l => l p) h4
  rwa [if_pos hp] at h5

include z₀ in
theorem inv_e (hu : ∀ a : Λ, (∀ r : Λ, r * a = 0 → r = 0) → IsUnit a) :
    ∃ e' : EtaleHypercohomology (done Λ U.X) 0, e.comp e' (𝟙 U.X) 0 = DerivedArrowOver.id _ ∧ e'.comp e (𝟙 U.X) 0 = DerivedArrowOver.id _ := by
  let ℓ := lcEquiv U.X (ModuleCat.of Λ Λ) e
  let L : LocallyConstant U.X (ModuleCat.of Λ Λ) := ℓ.map fun c : Λ => Ring.inverse c
  let e' := (lcEquiv U.X (ModuleCat.of Λ Λ)).symm L
  have hg : ∀ s, DegreeZeroClassValues.fnOn U z₀ e' s = Ring.inverse (DegreeZeroClassValues.fnOn U z₀ e s) := fun s => by
    show lcEquiv U.X (ModuleCat.of Λ Λ) e' _ = _
    rw [show lcEquiv U.X (ModuleCat.of Λ Λ) e' = L from LinearEquiv.apply_symm_apply _ _]
    rfl
  refine ⟨e', fn_inj P z₀ fun s => ?_, fn_inj P z₀ fun s => ?_⟩
  · rw [fn_comp P z₀, hg, fn_id]
    exact Ring.mul_inverse_cancel _ (hu _ (eq_zero_of_mul_lcEquiv_eq_zero P z₀ he (U.u z₀ s).pt))
  · rw [fn_comp P z₀, hg, fn_id]
    exact Ring.inverse_mul_cancel _ (hu _ (eq_zero_of_mul_lcEquiv_eq_zero P z₀ he (U.u z₀ s).pt))
omit he

include z₀ in
theorem perfect (hu : ∀ a : Λ, (∀ r : Λ, r * a = 0 → r = 0) → IsUnit a) (b : ℕ) : Function.Bijective fun v : DerivedArrowOver (𝟙 U.Xb) b U.J U.J =>
    (tfun θ ∘ₗ v.actLinearMap (n - b) (topDeg n) (degEq n b) : Module.Dual Λ (EtaleHypercohomology U.J (n - b))) := by
  obtain ⟨e, he⟩ := exists_w P
  obtain ⟨e', h1, h2⟩ := inv_e P z₀ he hu
  have hw1 : (cupOperatorEquiv U 0 e).comp (cupOperatorEquiv U 0 e') (𝟙 U.Xb) 0 = DerivedArrowOver.id U.J := by
    rw [← cupOperatorEquiv_comp U (zero_add (0 : ℤ)), h1, cupOperatorEquiv_id]
  have hw2 : (cupOperatorEquiv U 0 e').comp (cupOperatorEquiv U 0 e) (𝟙 U.Xb) 0 = DerivedArrowOver.id U.J := by
    rw [← cupOperatorEquiv_comp U (zero_add (0 : ℤ)), h2, cupOperatorEquiv_id]
  have bij : Function.Bijective fun v : DerivedArrowOver (𝟙 U.Xb) b U.J U.J => (cupOperatorEquiv U 0 e).comp v (𝟙 U.Xb) b := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun v => (cupOperatorEquiv U 0 e').comp v (𝟙 U.Xb) b, fun v => ?_, fun v => ?_⟩
    · show (cupOperatorEquiv U 0 e').comp ((cupOperatorEquiv U 0 e).comp v (𝟙 U.Xb) b) (𝟙 U.Xb) b = v
      rw [← DerivedArrowOver.comp_assoc _ _ v (Category.comp_id (𝟙 U.Xb)) (Category.comp_id (𝟙 U.Xb)) (Category.comp_id (𝟙 U.Xb)) (zero_add (0 : ℤ)) (zero_add _) (zero_add _), hw2, DerivedArrowOver.id_comp]
    · show (cupOperatorEquiv U 0 e).comp ((cupOperatorEquiv U 0 e').comp v (𝟙 U.Xb) b) (𝟙 U.Xb) b = v
      rw [← DerivedArrowOver.comp_assoc _ _ v (Category.comp_id (𝟙 U.Xb)) (Category.comp_id (𝟙 U.Xb)) (Category.comp_id (𝟙 U.Xb)) (zero_add (0 : ℤ)) (zero_add _) (zero_add _), hw1, DerivedArrowOver.id_comp]
  have eq : (fun v : DerivedArrowOver (𝟙 U.Xb) b U.J U.J =>
      (tfun θ ∘ₗ v.actLinearMap (n - b) (topDeg n) (degEq n b) : Module.Dual Λ (EtaleHypercohomology U.J (n - b)))) =
      (fun v : DerivedArrowOver (𝟙 U.Xb) b U.J U.J => (t₀ ∘ₗ v.actLinearMap (n - b) (topDeg n) (degEq n b) : Module.Dual Λ (EtaleHypercohomology U.J (n - b)))) ∘
        fun v => (cupOperatorEquiv U 0 e).comp v (𝟙 U.Xb) b := funext fun v => LinearMap.ext fun y => by
    show tfun θ (v.act y _ (degEq n b)) = t₀ (((cupOperatorEquiv U 0 e).comp v (𝟙 U.Xb) b).act y _ (degEq n b))
    rw [he, DerivedArrowOver.act_act _ v y (Category.comp_id (𝟙 U.Xb)) (degEq n b) (zero_add _) (zero_add _)]
  rw [eq]
  exact (P.hP _ _ (degEq n b)).comp bij
end
end SelfInjectiveCohomologyDuality
end UnitaryCusps
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UnitaryCusps
namespace SelfInjectiveCohomologyDuality
open UniformisedCohomology UniformisedCohomology.CupProductFunctoriality UniformisedCohomology.ZeroChainClasses
section
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]

theorem dual_hecke [Module.Injective Λ Λ] {S T : Type} [MulAction G S] [MulAction G T] (π₁ π₂ : T →[G] S)
    (fin₂ : ∀ s, (π₂ ⁻¹' {s}).Finite) (σ : funRep Λ G T ⟶ funRep Λ G S)
    (hσ : ∀ (a : T → Λ) (s : S), (σ.hom a : S → Λ) s = ∑ᶠ t ∈ π₂ ⁻¹' {s}, a t) (b : ℕ)
    (w : groupCohomology (funRep Λ G S) b) (h : groupHomology (Rep.ofMulAction Λ G S) b) :
    dualIso Λ G S b (groupCohomology.map (MonoidHom.id G) (funPull Λ π₁ ≫ σ) b w) h =
      dualIso Λ G S b w (groupHomology.map (MonoidHom.id G) (pushRep Λ π₁) b
        (groupHomology.map (MonoidHom.id G) (pullRep Λ π₂ fin₂) b h)) := by
  rw [groupCohomology.map_id_comp]
  show dualIso Λ G S b (groupCohomology.map (MonoidHom.id G) σ b
    (groupCohomology.map (MonoidHom.id G) (funPull Λ π₁) b w)) h = _
  rw [dualIso_tr π₂ fin₂ σ hσ b]
  show dualIso Λ G T b (groupCohomology.map (MonoidHom.id G) (funPull Λ π₁) b w) _ = _
  rw [dualIso_pull π₁ b]
  rfl

variable {n : ℕ} (θ : ∀ (U : UniformisationData₃ Λ G D) (k : ℕ), EtaleHypercohomology U.J (n - k) ≃ₗ[Λ] groupHomology (Rep.ofMulAction Λ G U.S) k)

def compTraceFunctional (U : UniformisationData₃ Λ G D) (b : ℕ) : DerivedArrowOver (𝟙 U.Xb) b U.J U.J →ₗ[Λ] Module.Dual Λ (EtaleHypercohomology U.J (n - b)) where
  toFun v := tfun (θ U) ∘ₗ v.actLinearMap (n - b) (topDeg n) (degEq n b)
  map_add' v w := LinearMap.ext fun y => by
    show tfun (θ U) ((v + w).act y _ _) = tfun (θ U) (v.act y _ _) + tfun (θ U) (w.act y _ _)
    rw [DerivedArrowOver.add_act, map_add]
  map_smul' r v := LinearMap.ext fun y => by
    show tfun (θ U) ((r • v).act y _ _) = r • tfun (θ U) (v.act y _ _)
    rw [DerivedArrowOver.smul_act, map_smul]

def poincarePairingEquiv (U : UniformisationData₃ Λ G D) (hbij : ∀ b, Function.Bijective (compTraceFunctional θ U b)) (b : ℕ) :
    EtaleHypercohomology (done Λ U.X) b ≃ₗ[Λ] Module.Dual Λ (groupHomology (Rep.ofMulAction Λ G U.S) b) :=
  (cupOperatorEquiv U b).trans ((LinearEquiv.ofBijective (compTraceFunctional θ U b) (hbij b)).trans (θ U b).symm.dualMap)

theorem poincarePairingEquiv_apply (U : UniformisationData₃ Λ G D) (hbij : ∀ b, Function.Bijective (compTraceFunctional θ U b)) (b : ℕ)
    (x : EtaleHypercohomology (done Λ U.X) b) (h : groupHomology (Rep.ofMulAction Λ G U.S) b) :
    poincarePairingEquiv θ U hbij b x h = tfun (θ U) ((cupOperatorEquiv U b x).act ((θ U b).symm h) (topDeg n) (degEq n b)) := rfl

theorem traceFun_shriek (htr : ∀ (U' U : UniformisationData₃ Λ G D) (m : U'.Mor U) (Q : EtaleCohomologyTheory.D Λ U.Xb) (ψ : DerivedArrowOver m.cb 0 U'.J Q)
      (κ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q) (h : m.IsTrace ψ κ) (k : ℕ) (y : EtaleHypercohomology U'.J (n - k)),
      θ U k (m.shriekPushforward₂ h.1 κ (n - k) y) = groupHomology.map (MonoidHom.id G) (pushRep Λ m.π) k (θ U' k y))
    {U' U : UniformisationData₃ Λ G D} (m : U'.Mor U) {Q : EtaleCohomologyTheory.D Λ U.Xb} {ψ : DerivedArrowOver m.cb 0 U'.J Q} {κ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q}
    (h : m.IsTrace ψ κ) (z : EtaleHypercohomology U'.J (topDeg n)) : tfun (θ U) (m.shriekPushforward₂ h.1 κ (topDeg n) z) = tfun (θ U') z := by
  show homAug Λ G U.S (θ U 0 _) = homAug Λ G U'.S (θ U' 0 z)
  rw [htr U' U m Q ψ κ h 0 z, homAug_push]

theorem hecke (hPF : FiniteEtaleProjectionFormula Λ G D)
    (hpull : ∀ (U' U : UniformisationData₃ Λ G D) (m : U'.Mor U) (a : DerivedArrowOver m.cb 0 U'.J U.J), m.IsPull a → ∀ (k : ℕ) (y : EtaleHypercohomology U.J (n - k)),
      θ U' k (a.act y (n - k)) = groupHomology.map (MonoidHom.id G) (pullRep Λ m.π m.finiteFibres₂) k (θ U k y))
    (htr : ∀ (U' U : UniformisationData₃ Λ G D) (m : U'.Mor U) (Q : EtaleCohomologyTheory.D Λ U.Xb) (ψ : DerivedArrowOver m.cb 0 U'.J Q)
      (κ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q) (h : m.IsTrace ψ κ) (k : ℕ) (y : EtaleHypercohomology U'.J (n - k)),
      θ U k (m.shriekPushforward₂ h.1 κ (n - k) y) = groupHomology.map (MonoidHom.id G) (pushRep Λ m.π) k (θ U' k y))
    {U' U : UniformisationData₃ Λ G D} (hbij : ∀ b, Function.Bijective (compTraceFunctional θ U b)) (m₁ m₂ : U'.Mor U)
    {Q₁ : EtaleCohomologyTheory.D Λ U.Xb} {ψ₁ : DerivedArrowOver m₁.cb 0 U'.J Q₁} {κ₁ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q₁} {P₁ : EtaleCohomologyTheory.D Λ U.X}
    {φ₁ : DerivedArrowOver m₁.c 0 (done Λ U'.X) P₁} {τ₁ : DerivedArrowOver (𝟙 U.X) 0 (done Λ U.X) P₁} {ρ₁ : DerivedArrowOver U.j 0 P₁ Q₁}
    (h₁ : m₁.IsTraceD ψ₁ κ₁ φ₁ τ₁ ρ₁)
    {Q₂ : EtaleCohomologyTheory.D Λ U.Xb} {ψ₂ : DerivedArrowOver m₂.cb 0 U'.J Q₂} {κ₂ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q₂} {P₂ : EtaleCohomologyTheory.D Λ U.X}
    {φ₂ : DerivedArrowOver m₂.c 0 (done Λ U'.X) P₂} {τ₂ : DerivedArrowOver (𝟙 U.X) 0 (done Λ U.X) P₂} {ρ₂ : DerivedArrowOver U.j 0 P₂ Q₂}
    (h₂ : m₂.IsTraceD ψ₂ κ₂ φ₂ τ₂ ρ₂) (b : ℕ) (x : EtaleHypercohomology (done Λ U.X) b)
    (h : groupHomology (Rep.ofMulAction Λ G U.S) b) :
    poincarePairingEquiv θ U hbij b (trL h₂.2.1 τ₂ b ((DerivedArrowOver.u m₁.c).act x b)) h =
      poincarePairingEquiv θ U hbij b x (groupHomology.map (MonoidHom.id G) (pushRep Λ m₁.π) b
        (groupHomology.map (MonoidHom.id G) (pullRep Λ m₂.π m₂.finiteFibres₂) b h)) := by
  obtain ⟨a₂, ha₂⟩ := PullbackTraceCompatibility.exists_pull m₂
  rw [poincarePairingEquiv_apply, poincarePairingEquiv_apply]
  have e := PullbackTraceCompatibility.core hPF m₁ m₂ h₁ h₂ a₂ ha₂ b ((n : ℤ) - (b : ℤ)) (topDeg n) (degEq n b) (tfun (θ U)) (tfun (θ U'))
    (traceFun_shriek θ htr m₁ (PullbackTraceCompatibility.isTrace h₁)) (traceFun_shriek θ htr m₂ (PullbackTraceCompatibility.isTrace h₂)) x ((θ U b).symm h)
  have e2 : m₁.shriekPushforward₂ h₁.1 κ₁ ((n : ℤ) - (b : ℤ)) (a₂.act ((θ U b).symm h) ((n : ℤ) - (b : ℤ))) =
      (θ U b).symm (groupHomology.map (MonoidHom.id G) (pushRep Λ m₁.π) b
        (groupHomology.map (MonoidHom.id G) (pullRep Λ m₂.π m₂.finiteFibres₂) b h)) := by
    rw [LinearEquiv.eq_symm_apply, htr U' U m₁ Q₁ ψ₁ κ₁ (PullbackTraceCompatibility.isTrace h₁) b, hpull U' U m₂ a₂ ha₂ b,
      LinearEquiv.apply_symm_apply]
  rw [e, e2]
end
section
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]
theorem exists_t₀ {p k : ℕ} [hΛ : Coef Λ p k] {d : ℕ} (U : UniformisationData₃ Λ G D)
    [SmoothOfRelativeDimension d (U.j ≫ U.f)] : ∃ t₀ : EtaleHypercohomology U.J (topDeg (2 * d)) →ₗ[Λ] Λ,
    ∀ (i m : ℤ) (h : m + i = topDeg (2 * d)), Function.Bijective fun v : DerivedArrowOver (𝟙 U.Xb) m U.J U.J =>
      (t₀ ∘ₗ v.actLinearMap i _ h : Module.Dual Λ (EtaleHypercohomology U.J i)) := by
  have hpr : IsProper U.f := U.pf.isProper
  have hl : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hΛ.pr.ne_zero
  have hpbc : UniversalPushforwardBaseChange Λ U.f := properBaseChange_of_isProj (n := p ^ k) (by rw [Nat.cast_pow]; exact (isUnit_iff_ne_zero.2 hl).pow k) U.pf
  obtain ⟨t, ht⟩ := poincare_open hl U.j U.f hpbc (d := d) U.he
  have h1 : U.J.IsGE 0 := isGE_of_isExt0 U.he 0
  have h2 : U.J.IsLE 0 := isLE_of_isExt0 U.he 0
  have ht' := ht U.J 0 0 U.he.2
  have hd : topDeg (2 * d) = 2 * (d : ℤ) := by simp [topDeg]
  refine ⟨t ∘ₗ (DerivedArrowOver.id U.J).actLinearMap (topDeg (2 * d)) (2 * d) (by rw [zero_add, hd]), fun i m h => ?_⟩
  have h' : m + i = 2 * (d : ℤ) := h.trans hd
  have e : (fun v : DerivedArrowOver (𝟙 U.Xb) m U.J U.J => ((t ∘ₗ (DerivedArrowOver.id U.J).actLinearMap (topDeg (2 * d)) (2 * d) (by rw [zero_add, hd])) ∘ₗ
      v.actLinearMap i _ h : Module.Dual Λ (EtaleHypercohomology U.J i))) =
      fun v : DerivedArrowOver (𝟙 U.Xb) m U.J U.J => (t ∘ₗ v.actLinearMap i _ h' : Module.Dual Λ (EtaleHypercohomology U.J i)) :=
    funext fun v => LinearMap.ext fun y => by
      show t ((DerivedArrowOver.id U.J).act (v.act y _ h) _ _) = t (v.act y _ h')
      rw [DerivedArrowOver.act_act _ _ _ (Category.comp_id (𝟙 U.Xb)) h (by rw [zero_add, hd]) (zero_add _), DerivedArrowOver.id_comp]
  rw [e]
  exact ht' i m h'
end
end SelfInjectiveCohomologyDuality
end UnitaryCusps
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UnitaryCusps
namespace SelfInjectiveCohomologyDuality
open UniformisedCohomology UniformisedCohomology.CupProductFunctoriality UniformisedCohomology.ZeroChainClasses UniformisedCohomology.UniformisedVarietyConstruction₂ UniformisedCohomology.BarChainComplex UniformisedCohomology.BarCohomologyComparison UniformisedCohomology.TopMain
theorem unit_of {Λ : Type} [CommRing Λ] {p k : ℕ} [Coef Λ p k] (a : Λ) (h : ∀ r : Λ, r * a = 0 → r = 0) : IsUnit a := by
  obtain ⟨c, hc⟩ := exists_mul_eq_of_annihilator_le₂ a 1 fun r hr => by rw [h r hr, zero_mul]
  exact IsUnit.of_mul_eq_one_right c hc

theorem stHc (Λ : Type) [CommRing Λ] (p k : ℕ) [Coef Λ p k] (G D : Type) [Group G] [TopologicalSpace D] [MulAction G D]
    (hH : StHomeo) (hP : StPtsMap) (hFun : StFun) (hEx : StEx Λ) (hCA : StCAll Λ (p ^ k)) (closedPointIsoCriterion₂ : ClosedPointIsoCriterion Λ)
    (hPt : StPt Λ) (hHA : ResolutionComputesCohomology Λ) (hIota : StIota Λ) (hSum : StSum Λ) (hOri : SheetOrientationCohomology Λ) (hBar : StBar2 Λ)
    (hSourceGaloisDataForLargePrimes : ∀ (n : ℕ) (h : Hy Λ G D n), StHcPull h) (hTr : ∀ (n : ℕ) (h : Hy Λ G D n), StHcTr h)
    (hCup : ∀ (n : ℕ) (h : Hy Λ G D n), StHcCup h) : StHc Λ G D := by
  intro n ⟨hD⟩ hO
  obtain ⟨H, _, _, _, _, _, ρ, hρ⟩ := id hO
  obtain ⟨o, c1, c2, c3, c4⟩ := hOri n D hD H
  let h : Hy Λ G D n :=
    { hD := hD, hH := hH, hP := hP, hFun := hFun, hO := hO, hEx := hEx, hCA := hCA, closedPointIsoCriterion₂ := closedPointIsoCriterion₂, hPt := hPt,
      hHA := hHA, hIota := hIota, hSum := hSum, H := H, ρ := ρ, hρ := hρ, o := o,
      ho := ⟨c1, c2, fun T _ _ s hs g hg _ hs' => c3 T s hs g hg hs', c4⟩, hBar := hBar,
      hTor := ⟨p ^ k, inferInstance⟩ }
  exact ⟨θ h, vanish h, hSourceGaloisDataForLargePrimes n h, hTr n h, hCup n h⟩

theorem main
    (hHc : ∀ (Λ : Type) [CommRing Λ] (p k : ℕ) [Coef Λ p k] (G D : Type) [Group G] [TopologicalSpace D]
      [MulAction G D], StHc Λ G D)
    (hPF : ∀ (Λ : Type) [CommRing Λ] (p k : ℕ) [Coef Λ p k] (G D : Type) [Group G] [TopologicalSpace D]
      [MulAction G D], FiniteEtaleProjectionFormula Λ G D)
    (hTr : ∀ (Λ : Type) [CommRing Λ] (p k : ℕ) [Coef Λ p k] (G D : Type) [Group G] [TopologicalSpace D]
      [MulAction G D], ExistsTraceData Λ p k G D) : UnitaryVanishing.MainZ := by
  intro Λ _ p k _ d X Xb j _ f _ G D S _ _ _ _ u hproj hD hO hU
  obtain ⟨eD⟩ := id hD
  have : Module.Injective Λ Λ := (cpt_baer (Λ := Λ)).injective
  have : PreconnectedSpace D := DegreeZeroClassValues.preconnected_of_homeomorph_euclidean eD
  obtain ⟨θ, -, hpull, htr, cupProductCompat⟩ := hHc Λ p k G D (2 * d) hD hO
  let U : UniformisationData₃ Λ G D := uniformisedVariety Λ G D j f hproj S u hU
  have : SmoothOfRelativeDimension d (U.j ≫ U.f) := ‹SmoothOfRelativeDimension d (j ≫ f)›
  obtain ⟨t₀, ht₀⟩ := exists_t₀ (p := p) (d := d) U
  have P : PoincareDualityData U (2 * d) (θ U) t₀ := ⟨ht₀, fun x v hv a ha hs i y => cupProductCompat U x v hv a ha hs i y⟩
  have hbij : ∀ b, Function.Bijective (compTraceFunctional θ U b) := fun b => perfect P (eD.symm 0) unit_of b
  refine ⟨fun b => (poincarePairingEquiv θ U hbij b).trans (dualIso Λ G S b).symm, ?_⟩
  intro C c₁ c₂ _ _ _ _ h S' _ u' π₁ π₂ hU' hc₁ hc₂ fin₁ fin₂ Cb jC _ cb₁ cb₂ hCp hov sq₁ sq₂ P₂ φ hφ τ hτ σ hσ b x
  have eq : c₁ ≫ j ≫ f = jC ≫ cb₁ ≫ f := by rw [← Category.assoc, ← Category.assoc, sq₁.w]
  let U' : UniformisationData₃ Λ G D := uniformisedVariety Λ G D jC (cb₁ ≫ f) hCp S' (fun x s => ptsCast eq (u' x s)) (unif_cast eq hU')
  let m₁ : U'.Mor U := { c := c₁, cb := cb₁, sq := sq₁, ov := rfl, π := π₁, finiteFibres₂ := fin₁, hu := fun x s => hc₁ x s }
  let m₂ : U'.Mor U := { c := c₂, cb := cb₂, sq := sq₂, ov := hov, π := π₂, finiteFibres₂ := fin₂, hu := fun x s => hc₂ x s }
  obtain ⟨Q₂, ψ₂, κ₂, ρ₂, h₂⟩ := hTr Λ p k G D U' U m₂ P₂ φ τ hφ hτ
  obtain ⟨P₁, φ₁, -, hφ₁⟩ := DerivedArrowOver.exists_push c₁ (done Λ C) 0
  obtain ⟨τ₁, hτ₁, -⟩ := exists_isTr c₁ hφ₁
  obtain ⟨Q₁, ψ₁, κ₁, ρ₁, h₁⟩ := hTr Λ p k G D U' U m₁ P₁ φ₁ τ₁ hφ₁ hτ₁
  apply (dualIso Λ G S b).injective
  refine LinearMap.ext fun hh => ?_
  have l : ∀ z, (dualIso Λ G S b) (((poincarePairingEquiv θ U hbij b).trans (dualIso Λ G S b).symm) z) = poincarePairingEquiv θ U hbij b z :=
    fun z => LinearEquiv.apply_symm_apply _ _
  rw [l, dual_hecke π₁ π₂ fin₂ σ hσ b, l]
  exact hecke θ (hPF Λ p k G D) hpull htr hbij m₁ m₂ h₁ h₂ b x hh

theorem mainCond
    (hTr : ∀ (Λ : Type) [CommRing Λ] (p k : ℕ) [Coef Λ p k] (G D : Type) [Group G] [TopologicalSpace D] [MulAction G D]
      (n : ℕ) (h : Hy Λ G D n), StHcTr h)
    : UnitaryVanishing.MainZ := by
  refine main (fun Λ _ p k _ G D _ _ _ => ?_) (fun Λ _ p k _ G D _ _ _ => finiteEtaleProjectionFormula_holds Λ G D)
    (fun Λ _ p k _ G D _ _ _ => existsTraceData_holds Λ p k G D)
  have hIota : StIota Λ := stIota (topologicalProperBaseChange_holds Λ) (comparison_at_points_holds Λ)
  have hSum : StSum Λ := stSum (comparison_at_points_holds Λ)
  have hCharacterProjectionTrace : StProj Λ := stProj Λ (topologicalProperBaseChange_holds Λ) (calcH0 Λ) (cohomological_dim_zero_holds Λ) (cohDimEuclideanSubspace_holds Λ) (mayer_vietoris_holds Λ) (tautness_holds Λ)
  have hCube : StCube Λ := stCube Λ hCharacterProjectionTrace (stRes Λ) (stGermEx Λ) (calcCP Λ) (comparison_at_points_holds Λ) (topologicalProperBaseChange_holds Λ) hSum (cohomological_dim_zero_holds Λ)
  have hHtp : HomotopyInvariance Λ := stHtp hCharacterProjectionTrace (stRes Λ) (stGerm Λ) (comparison_at_points_holds Λ)
  exact stHc Λ p k G D stHomeo stPtsMap stFun (calcEx Λ) (calcAll Λ (comparisonProjectiveLine_holds Λ (p ^ k))) (comparison_at_points_holds Λ) (stPt Λ)
    (UniformisedCompactification.AbstractCohomologySyzygies.resolutionComputesCohomology_of_stCP Λ (calcCP Λ)) hIota hSum (stOri hIota (stModel Λ hCube hIota) hHtp) (stBar2 Λ (stGermEx Λ) hSum)
    (fun n h => UniformisedCompactification.CompactSupportPullback.stHcPull h) (hTr Λ p k G D) (fun n h => stHcCup h)
end SelfInjectiveCohomologyDuality
theorem mainZ : UnitaryVanishing.MainZ := SelfInjectiveCohomologyDuality.mainCond fun _ _ _ _ _ _ _ _ _ _ _ h => UniformisedCompactification.CoverTraceComparison.stHcTr h
end UnitaryCusps
end
end
