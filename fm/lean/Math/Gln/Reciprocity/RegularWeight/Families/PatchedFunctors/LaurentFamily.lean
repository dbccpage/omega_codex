import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryCohomology.LevelDescent
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.HeckeGenerators
section

open Classicality

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight
namespace T
namespace LaurentFamilyEquivariance
open LaurentSymmetricFunctions

theorem t_mem (T : Type) [CommRing T] (q m M : ℕ) (z : PlaceRankIndex q m) :
    ((levelLaurentUnit T q m M z : (LevelLaurentRing T q m M)ˣ) : LevelLaurentRing T q m M) ∈ LaurentSubalgebra T q m M :=
  Algebra.subset_adjoin (Set.mem_union_left _ ⟨z, rfl⟩)

theorem t_inv_mem (T : Type) [CommRing T] (q m M : ℕ) (z : PlaceRankIndex q m) :
    (((levelLaurentUnit T q m M z)⁻¹ : (LevelLaurentRing T q m M)ˣ) : LevelLaurentRing T q m M) ∈ LaurentSubalgebra T q m M :=
  Algebra.subset_adjoin (Set.mem_union_right _ ⟨z, rfl⟩)

theorem t_zpow_mem (T : Type) [CommRing T] (q m M : ℕ) (z : PlaceRankIndex q m) (k : ℤ) :
    ((levelLaurentUnit T q m M z ^ k : (LevelLaurentRing T q m M)ˣ) : LevelLaurentRing T q m M) ∈ LaurentSubalgebra T q m M := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]
    exact pow_mem (t_mem T q m M z) _
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    exact pow_mem (t_inv_mem T q m M z) _

theorem t_zpow_smul (T : Type) [CommRing T] (q m M : ℕ) (w : NormFunctor.WQ q m) (z : PlaceRankIndex q m) (k : ℤ) :
    w • ((levelLaurentUnit T q m M z ^ k : (LevelLaurentRing T q m M)ˣ) : LevelLaurentRing T q m M) = ((levelLaurentUnit T q m M (w • z) ^ k : (LevelLaurentRing T q m M)ˣ) : LevelLaurentRing T q m M) := by
  have e : Units.map (MulSemiringAction.toRingHom (NormFunctor.WQ q m) (LevelLaurentRing T q m M) w).toMonoidHom (levelLaurentUnit T q m M z) =
      levelLaurentUnit T q m M (w • z) := Units.ext (NormFunctor.DiamondLaurentRing.smul_t (NormFunctor.WQ q m) w z)
  have := congrArg Units.val (map_zpow (Units.map (MulSemiringAction.toRingHom (NormFunctor.WQ q m) (LevelLaurentRing T q m M) w).toMonoidHom)
    (levelLaurentUnit T q m M z) k)
  rw [e] at this
  exact this

section
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A) {O : Type} [CommRing O] [Algebra O A]

theorem laurent_single (n : ℕ) (e : PlaceRankIndex q m → ℤ) (b : O) : 𝒬.laurentToHecke J n (AddMonoidAlgebra.single e b) =
    𝒬.o J n (algebraMap O A b) * ∏ z, ((levelLaurentUnit (𝒬.T J n) q m (l ^ n) z ^ e z : (LevelLaurentRing (𝒬.T J n) q m (l ^ n))ˣ) : LevelLaurentRing (𝒬.T J n) q m (l ^ n)) := by
  simp [GlobalLevelData.laurentToHecke, AddMonoidAlgebra.liftNCRingHom, AddMonoidAlgebra.liftNC_single, GlobalLevelData.t]

theorem o_mem (n : ℕ) (a : A) : 𝒬.o J n a ∈ LaurentSubalgebra (𝒬.T J n) q m (l ^ n) := Subalgebra.algebraMap_mem _ _

theorem o_fix (n : ℕ) (a : A) (w : NormFunctor.WQ q m) : w • 𝒬.o J n a = 𝒬.o J n a := NormFunctor.DiamondLaurentRing.smul_alg (NormFunctor.WQ q m) w _

theorem laurent_mem (n : ℕ) (x : LaurentRingAtQ O q m) : 𝒬.laurentToHecke J n x ∈ LaurentSubalgebra (𝒬.T J n) q m (l ^ n) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | single e b =>
    rw [laurent_single]
    exact mul_mem (o_mem 𝒬 J n _) (prod_mem fun z _ => t_zpow_mem _ q m _ z _)

theorem smul_laurent (n : ℕ) (w : NormFunctor.WQ q m) (x : LaurentRingAtQ O q m) :
    w • 𝒬.laurentToHecke J n x = 𝒬.laurentToHecke J n (AddMonoidAlgebra.mapDomain (fun e y => e (w⁻¹ • y)) x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp [AddMonoidAlgebra.mapDomain]
  | add f g hf hg => rw [map_add, smul_add, hf, hg, AddMonoidAlgebra.mapDomain_add, map_add]
  | single e b =>
    rw [AddMonoidAlgebra.mapDomain_single, laurent_single, laurent_single, smul_mul', o_fix, Finset.smul_prod']
    congr 1
    simp_rw [t_zpow_smul]
    exact Fintype.prod_equiv (MulAction.toPerm w) _ _ fun z => by simp

theorem p_mem {h : ℕ} (η : Fin h → A) (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) (n : ℕ) (z : PlaceRankIndex q m) :
    𝒬.P J η c n z ∈ LaurentSubalgebra (𝒬.T J n) q m (l ^ n) :=
  sum_mem fun a _ => mul_mem (o_mem 𝒬 J n _) (laurent_mem 𝒬 J n _)

theorem p_smul {h : ℕ} (η : Fin h → A) (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) (hc : Eqv c) (n : ℕ)
    (w : NormFunctor.WQ q m) (z : PlaceRankIndex q m) : w • 𝒬.P J η c n z = 𝒬.P J η c n (w • z) := by
  simp only [GlobalLevelData.P, Finset.smul_sum, smul_mul', o_fix, smul_laurent, hc n w z]
end

theorem ne_zero {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} (Λ : AuxiliaryLocalData F l q U) (n : ℕ)
    (i : Fin q) : l ^ n ≠ 0 := by
  intro h0
  have hd := (Λ.tw n i).dvd
  rw [h0, zero_dvd_iff] at hd
  have h1 : Ideal.absNorm (Λ.w n i).asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact (Λ.w n i).ne_bot
  have h2 : Ideal.absNorm (Λ.w n i).asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact (Λ.w n i).isPrime.ne_top
  omega

end LaurentFamilyEquivariance
end T
end ChangeOfWeight
end
end
section

open Classicality CategoryTheory

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight
namespace T
namespace OperatorGeneration
open LaurentSymmetricFunctions

theorem kill {A Γ ι : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
    {𝒞 ℰ : PrimeToPFunctor A Γ U R} {M : ℕ → ℕ} {δ : ∀ n, ι → (R n)ˣ} {P : ∀ n, ι → R n} (h : IsElim 𝒞 ℰ M δ P) (n : ℕ)
    (X : ModuleCat.{0} A) (v : ((ℰ.F n).obj X).V) (r : R n) (hr : r ∈ NormFunctor.diamondEliminationIdeal (δ n) (P n)) : r • v = 0 := by
  have key : ∀ G : ModuleCat.{0} A ⥤ Rep.{0} (R n) Γ, G = 𝒞.F n ⋙ idealQuotientRepFunctor (NormFunctor.diamondEliminationIdeal (δ n) (P n)) →
      ∀ v : ((G).obj X).V, r • v = 0 := by
    rintro G rfl v
    change ((𝒞.F n).obj X).V ⧸ (NormFunctor.diamondEliminationIdeal (δ n) (P n) • ⊤ : Submodule (R n) ((𝒞.F n).obj X).V) at v
    induction v using Submodule.Quotient.induction_on with
    | H y =>
      change Submodule.Quotient.mk (r • y) = (0 : ((𝒞.F n).obj X).V ⧸ (NormFunctor.diamondEliminationIdeal (δ n) (P n) • ⊤ : Submodule (R n) ((𝒞.F n).obj X).V))
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hr trivial
  exact key _ (h.F n) v

theorem inv_fix {R W : Type} [CommRing R] [Group W] [MulSemiringAction W R] (e u : R) (he : ∀ w : W, w • e = e)
    (hu : u * e = 1) (w : W) : w • u = u := by
  have h1 : (w • u) * e = 1 := by rw [← he w, ← smul_mul', hu, smul_one]
  calc w • u = (w • u) * (e * u) := by rw [mul_comm e u, hu, mul_one]
    _ = u := by rw [← mul_assoc, h1, one_mul]

theorem esymm_top_units {R : Type} [CommRing R] {m : ℕ} (t : Fin m → Rˣ) :
    NormFunctor.elementarySymmetricValue (fun a => (t a : R)) m = ((∏ a, t a : Rˣ) : R) := by
  rw [Units.coe_prod]
  unfold NormFunctor.elementarySymmetricValue
  have e : (Finset.univ : Finset (Fin m)).powersetCard m = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin m))
  rw [e, Finset.sum_singleton]

theorem opGen_of (h1 : Subst) (h2 : LaurentInvariantsGenerated) : OpGen := by
  intro F _ _ l q U Λ m ℋ _ 𝒬 A _ J Γ Z _ _ _ O _ _ h η c Pk n x hc
  intro S
  obtain ⟨g, hg, hgw, hd⟩ := h1 (𝒬.T J n) q m (l ^ n) (𝒬.P J η c n) (fun z => LaurentFamilyEquivariance.ne_zero Λ n z.1)
    (LaurentFamilyEquivariance.p_mem 𝒬 J η c n) (LaurentFamilyEquivariance.p_smul 𝒬 J η c hc n) (InvariantRing.val _ _ x) (fun w => x.2 w)
  have hC : ∀ y ∈ S, y ∈ Subring.closure (S ∪ {y | ∃ x ∈ S, x * y = 1}) :=
    fun y hy => Subring.subset_closure (Or.inl hy)
  have hT : ∀ p : 𝒬.T J n, 𝒬.tW J n p ∈ Subring.closure (S ∪ {y | ∃ x ∈ S, x * y = 1}) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact hC _ (Or.inl (Or.inl ⟨a, rfl⟩))
    | add p p' hp hp' => rw [map_add]; exact add_mem hp hp'
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (hC _ (Or.inl (Or.inr ⟨i, rfl⟩)))
  have hfix : ∀ i k (w : NormFunctor.WQ q m), w • NormFunctor.elementarySymmetricValue (fun a => (𝒬.t J n (i, a) : 𝒬.R J n)) k =
      NormFunctor.elementarySymmetricValue (fun a => (𝒬.t J n (i, a) : 𝒬.R J n)) k := by
    intro i k w
    have e1 : ∀ a, w • (𝒬.t J n (i, a) : 𝒬.R J n) = (𝒬.t J n (i, w i a) : 𝒬.R J n) :=
      fun a => NormFunctor.DiamondLaurentRing.smul_t (NormFunctor.WQ q m) w (i, a)
    unfold NormFunctor.elementarySymmetricValue
    rw [Finset.smul_sum]
    simp_rw [Finset.smul_prod', e1]
    exact NormFunctor.DiamondLaurentRing.esymm_comp_perm₂ (fun a => (𝒬.t J n (i, a) : 𝒬.R J n)) (w i) k
  let E : ∀ i k, 𝒬.WeylInvariantLevelRing J n := fun i k => ⟨NormFunctor.elementarySymmetricValue (fun a => (𝒬.t J n (i, a) : 𝒬.R J n)) k, fun w => hfix i k w⟩
  have hES : ∀ i k, k ≤ m → E i k ∈ S := fun i k hk => Or.inr ⟨i, k, hk, rfl⟩
  let B : Subring (𝒬.R J n) := (Subring.closure (S ∪ {y | ∃ x ∈ S, x * y = 1})).map (InvariantRing.val _ _)
  have hB := h2 (𝒬.T J n) q m (l ^ n) B (by rintro _ ⟨p, rfl⟩; exact Subring.mem_map.2 ⟨_, hT p, rfl⟩)
    (fun i k hk => Subring.mem_map.2 ⟨_, hC _ (hES i k hk), rfl⟩) (by
      intro i
      let u : (𝒬.R J n)ˣ := (∏ a, 𝒬.t J n (i, a))⁻¹
      have hu : (u : 𝒬.R J n) * NormFunctor.elementarySymmetricValue (fun a => (𝒬.t J n (i, a) : 𝒬.R J n)) m = 1 := by
        rw [esymm_top_units (fun a => 𝒬.t J n (i, a))]; exact (∏ a, 𝒬.t J n (i, a)).inv_mul
      let y : 𝒬.WeylInvariantLevelRing J n := ⟨u, fun w => inv_fix _ _ (hfix i m) hu w⟩
      refine ⟨u, Subring.mem_map.2 ⟨y, Subring.subset_closure (Or.inr ⟨E i m, hES i m le_rfl, ?_⟩), rfl⟩, hu⟩
      exact Subtype.ext (by rw [mul_comm]; exact hu)) g hg hgw
  obtain ⟨x', hx'C, hx'v⟩ := Subring.mem_map.1 hB
  refine ⟨x', hx'C, fun X v => Pk.hD.inj n X ?_⟩
  rw [Pk.hD.lin, Pk.hD.lin, hx'v]
  have := kill Pk.hE n X (Pk.i n X v) _ hd
  rwa [sub_smul, sub_eq_zero] at this

end OperatorGeneration
end T
end ChangeOfWeight
end
end
section

open Classicality

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight
namespace T
namespace LaurentSubstitution
open LaurentSymmetricFunctions LaurentMonomialUnits NormFunctor.DiamondLaurentRing

attribute [local instance] rAct

variable {T : Type} [CommRing T] {q m M : ℕ} (P : PlaceRankIndex q m → DiamondLaurentAlgebra T (PlaceRankIndex q m) M)

def mon (p : DiamondLaurentExponent (PlaceRankIndex q m) M) : DiamondLaurentAlgebra T (PlaceRankIndex q m) M :=
  (∏ z, (1 + P z) ^ (p.1 z).val) * ∏ z, ((tUnit z ^ p.2 z : (DiamondLaurentAlgebra T (PlaceRankIndex q m) M)ˣ) : DiamondLaurentAlgebra T (PlaceRankIndex q m) M)

def monomialSubstitution (r : DiamondLaurentAlgebra T (PlaceRankIndex q m) M) : DiamondLaurentAlgebra T (PlaceRankIndex q m) M := Finsupp.sum r.coeff fun p c => c • mon P p

theorem monomialSubstitution_single (p : DiamondLaurentExponent (PlaceRankIndex q m) M) (c : T) : monomialSubstitution P (AddMonoidAlgebra.single p c) = c • mon P p :=
  Finsupp.sum_single_index (zero_smul _ _)

theorem monomialSubstitution_add (r r' : DiamondLaurentAlgebra T (PlaceRankIndex q m) M) : monomialSubstitution P (r + r') = monomialSubstitution P r + monomialSubstitution P r' :=
  Finsupp.sum_add_index' (h := fun (p : DiamondLaurentExponent (PlaceRankIndex q m) M) (c : T) => c • mon P p) (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem monomialSubstitution_zero : monomialSubstitution P (0 : DiamondLaurentAlgebra T (PlaceRankIndex q m) M) = 0 := Finsupp.sum_zero_index (h := fun (p : DiamondLaurentExponent (PlaceRankIndex q m) M) (c : T) => c • mon P p)

theorem smul_tUnit_pow (w : NormFunctor.WQ q m) (z : PlaceRankIndex q m) (k : ℤ) :
    w • ((tUnit z ^ k : (DiamondLaurentAlgebra T (PlaceRankIndex q m) M)ˣ) : DiamondLaurentAlgebra T (PlaceRankIndex q m) M) =
      ((tUnit (w • z) ^ k : (DiamondLaurentAlgebra T (PlaceRankIndex q m) M)ˣ) : DiamondLaurentAlgebra T (PlaceRankIndex q m) M) := by
  have e : Units.map (MulSemiringAction.toRingHom (NormFunctor.WQ q m) (DiamondLaurentAlgebra T (PlaceRankIndex q m) M) w).toMonoidHom
      (tUnit z : (DiamondLaurentAlgebra T (PlaceRankIndex q m) M)ˣ) = tUnit (w • z) := Units.ext (smul_t (NormFunctor.WQ q m) w z)
  have := congrArg Units.val (map_zpow (Units.map (MulSemiringAction.toRingHom (NormFunctor.WQ q m) (DiamondLaurentAlgebra T (PlaceRankIndex q m) M) w).toMonoidHom)
    (tUnit z : (DiamondLaurentAlgebra T (PlaceRankIndex q m) M)ˣ) k)
  rw [e] at this
  exact this

theorem mon_mem (hP : ∀ z, P z ∈ LaurentSubalgebra T q m M) (p : DiamondLaurentExponent (PlaceRankIndex q m) M) : mon P p ∈ LaurentSubalgebra T q m M :=
  mul_mem (prod_mem fun z _ => pow_mem (add_mem (one_mem _) (hP z)) _)
    (prod_mem fun z _ => LaurentFamilyEquivariance.t_zpow_mem T q m M z (p.2 z))

theorem monomialSubstitution_mem (hP : ∀ z, P z ∈ LaurentSubalgebra T q m M) (r : DiamondLaurentAlgebra T (PlaceRankIndex q m) M) : monomialSubstitution P r ∈ LaurentSubalgebra T q m M := by
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => rw [monomialSubstitution_zero]; exact zero_mem _
  | add f g hf hg => rw [monomialSubstitution_add]; exact add_mem hf hg
  | single p c =>
    rw [monomialSubstitution_single, Algebra.smul_def]
    exact mul_mem (Subalgebra.algebraMap_mem (LaurentSubalgebra T q m M) c) (mon_mem P hP p)

theorem mon_smul (hPe : ∀ (w : NormFunctor.WQ q m) z, w • P z = P (w • z)) (w : NormFunctor.WQ q m) (p : DiamondLaurentExponent (PlaceRankIndex q m) M) :
    w • mon P p = mon P (exponentPermEquiv (NormFunctor.WQ q m) w p) := by
  unfold mon
  rw [smul_mul', Finset.smul_prod', Finset.smul_prod']
  simp_rw [smul_pow', smul_add, smul_one, hPe, smul_tUnit_pow]
  congr 1
  · exact Fintype.prod_equiv (MulAction.toPerm w) _ _ fun z => by simp [exponentPermEquiv]
  · exact Fintype.prod_equiv (MulAction.toPerm w) _ _ fun z => by simp [exponentPermEquiv]

theorem monomialSubstitution_smul (hPe : ∀ (w : NormFunctor.WQ q m) z, w • P z = P (w • z)) (w : NormFunctor.WQ q m) (r : DiamondLaurentAlgebra T (PlaceRankIndex q m) M) :
    monomialSubstitution P (w • r) = w • monomialSubstitution P r := by
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => rw [smul_zero, monomialSubstitution_zero, smul_zero]
  | add f g hf hg => rw [smul_add, monomialSubstitution_add, monomialSubstitution_add, hf, hg, smul_add]
  | single p c =>
    rw [smul_single, monomialSubstitution_single, monomialSubstitution_single, Algebra.smul_def, Algebra.smul_def, smul_mul', smul_alg, mon_smul P hPe]

theorem sub_mem' (hM : ∀ _ : PlaceRankIndex q m, M ≠ 0) (r : DiamondLaurentAlgebra T (PlaceRankIndex q m) M) :
    r - monomialSubstitution P r ∈ NormFunctor.diamondEliminationIdeal (fun z => (diamondLaurentDeltaUnit z : (DiamondLaurentAlgebra T (PlaceRankIndex q m) M)ˣ)) P := by
  have hδ : ∀ z, Ideal.Quotient.mk (NormFunctor.diamondEliminationIdeal (fun z => (diamondLaurentDeltaUnit z : (DiamondLaurentAlgebra T (PlaceRankIndex q m) M)ˣ)) P)
      ((diamondLaurentDeltaUnit z : (DiamondLaurentAlgebra T (PlaceRankIndex q m) M)ˣ) : DiamondLaurentAlgebra T (PlaceRankIndex q m) M) = Ideal.Quotient.mk _ (1 + P z) := fun z =>
    Ideal.Quotient.eq.2 (by rw [← sub_sub]; exact Ideal.subset_span ⟨z, rfl⟩)
  have key : ∀ p, AddMonoidAlgebra.single p 1 - mon P p ∈ NormFunctor.diamondEliminationIdeal (fun z => (diamondLaurentDeltaUnit z : (DiamondLaurentAlgebra T (PlaceRankIndex q m) M)ˣ)) P := by
    intro p
    rw [single_eq hM p, mon, ← sub_mul]
    apply Ideal.mul_mem_right
    rw [← Ideal.Quotient.eq, map_prod, map_prod]
    exact Finset.prod_congr rfl fun z _ => by rw [map_pow, map_pow, hδ z]
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => rw [monomialSubstitution_zero, sub_zero]; exact zero_mem _
  | add f g hf hg => rw [monomialSubstitution_add, add_sub_add_comm]; exact add_mem hf hg
  | single p c =>
    rw [monomialSubstitution_single, show AddMonoidAlgebra.single p c = c • AddMonoidAlgebra.single p (1 : T) by
      rw [AddMonoidAlgebra.smul_single', mul_one], ← smul_sub, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (key p)

end LaurentSubstitution

theorem LaurentSubstitution.subst_holds : LaurentSymmetricFunctions.Subst := by
  intro T _ q m M P hM hP hPe r hr
  exact ⟨LaurentSubstitution.monomialSubstitution P r, LaurentSubstitution.monomialSubstitution_mem P hP r,
    fun w => (LaurentSubstitution.monomialSubstitution_smul P hPe w r).symm.trans (congrArg (LaurentSubstitution.monomialSubstitution P) (hr w)), LaurentSubstitution.sub_mem' P hM r⟩
end T
end ChangeOfWeight
end
end
section

namespace ChangeOfWeight
namespace T

theorem opGen_holds : OpGen := OperatorGeneration.opGen_of LaurentSubstitution.subst_holds AutomorphicCohomology.laurentInvariantsGenerated_holds

end T
end ChangeOfWeight

end
