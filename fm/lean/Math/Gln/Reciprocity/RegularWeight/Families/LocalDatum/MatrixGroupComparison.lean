import Gln.Reciprocity.RegularWeight.Families.DistributionModules.LocalDataComparison
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.IwahoriValuedField
import Gln.Reciprocity.RegularWeight.Families.LocalDatum.Uniformizer
import Gln.Reciprocity.RegularWeight.Families.Patching.AdicCompletenessLocalBase
section

noncomputable section
namespace ChangeOfWeight
namespace LocalMatrixDictionary
open Matrix PhiModuleTheory.D

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} (D : LocalDataDictionary O' LB LC)

def placeComponentMap (v : LC.V) : LB.Op →+* LC.K v :=
  (LC.Ov v).subtype.comp ((Pi.evalRingHom (fun v => LC.Ov v) v).comp D.op.toRingHom)

theorem psi_apply (v : LC.V) (x : LB.Op) : placeComponentMap D v x = (D.op x v : LC.K v) := rfl

theorem psi_inj {x y : LB.Op} (h : ∀ v, placeComponentMap D v x = placeComponentMap D v y) : x = y :=
  D.op.injective (funext fun v => Subtype.ext (h v))

theorem psi_ϖ (v : LC.V) : placeComponentMap D v LB.ϖp = ((LC.ϖ v : (LC.K v)ˣ) : LC.K v) := D.op_ϖ v

theorem phi_val (δ : LB.IwahoriTorusMonoid) (v : LC.V) : ((D.φ δ : LC.G LB.m) v).val = (δ : LB.IntegralMatrix₂).map (placeComponentMap D v) := by
  ext i j; rw [D.φ_eq]; rfl

theorem mat_inj {M N : LB.IntegralMatrix₂} (h : ∀ v, M.map (placeComponentMap D v) = N.map (placeComponentMap D v)) : M = N := by
  ext i j; exact psi_inj D fun v => congrFun (congrFun (h v) i) j

theorem phi_inj : Function.Injective fun δ : LB.IwahoriTorusMonoid => (D.φ δ : LC.G LB.m) := by
  intro δ δ' h
  apply Subtype.ext; apply mat_inj D; intro v
  rw [← phi_val, ← phi_val]; exact congrArg (fun g : LC.G LB.m => (g v).val) h

def matrixOfPlaceComponents (f : ∀ v, Matrix (Fin LB.m) (Fin LB.m) (LC.K v)) (hf : ∀ v i j, f v i j ∈ LC.Ov v) : LB.IntegralMatrix₂ :=
  Matrix.of fun i j => D.op.symm fun v => ⟨f v i j, hf v i j⟩

theorem matrixOfPlaceComponents_map (f : ∀ v, Matrix (Fin LB.m) (Fin LB.m) (LC.K v)) (hf : ∀ v i j, f v i j ∈ LC.Ov v) (v : LC.V) :
    (matrixOfPlaceComponents D f hf).map (placeComponentMap D v) = f v := by
  ext i j; simp [matrixOfPlaceComponents, psi_apply]

theorem exists_preimage_of_mem_iwahori {g : LC.G LB.m} (hg : g ∈ LC.SemilocalIwahoriSubgroup LB.m) : ∃ δ : LB.IwahoriTorusMonoid, (δ : LB.IntegralMatrix₂) ∈ LB.IwahoriSet₂ ∧ (D.φ δ : LC.G LB.m) = g := by
  have hg' := (mem_iwahori_iff_isIwahoriElement LC LB.m).1 hg
  let M := matrixOfPlaceComponents D (fun v => (g v).val) fun v i j => (hg' v i j).1
  let M' := matrixOfPlaceComponents D (fun v => ((g v)⁻¹).val) fun v i j => (hg' v i j).2.1
  have hMM : M * M' = 1 := mat_inj D fun v => by
    rw [Matrix.map_mul, matrixOfPlaceComponents_map, matrixOfPlaceComponents_map, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero _)
      (map_one _)]
  have hI : M ∈ LB.IwahoriSet₂ := by
    refine ⟨Matrix.isUnit_det_of_right_inverse hMM, fun i j hij => Ideal.mem_span_singleton'.2 ?_⟩
    refine ⟨D.op.symm fun v => ⟨(g v).val i j * ((LC.ϖ v : (LC.K v)ˣ) : LC.K v)⁻¹, (hg' v i j).2.2 hij⟩, ?_⟩
    apply psi_inj D; intro v
    rw [map_mul, psi_ϖ]
    simp only [M, matrixOfPlaceComponents, Matrix.of_apply, psi_apply, RingEquiv.apply_symm_apply]
    rw [inv_mul_cancel_right₀ (ϖ_ne LC v)]
  refine ⟨⟨M, Submonoid.subset_closure (Or.inl hI)⟩, hI, ?_⟩
  funext v; apply Units.ext; rw [phi_val]; exact matrixOfPlaceComponents_map D _ _ v

theorem phi_mem_iwahori_iff (δ : LB.IwahoriTorusMonoid) : (D.φ δ : LC.G LB.m) ∈ LC.SemilocalIwahoriSubgroup LB.m ↔ (δ : LB.IntegralMatrix₂) ∈ LB.IwahoriSet₂ := by
  constructor
  · intro h
    obtain ⟨δ', h', e⟩ := exists_preimage_of_mem_iwahori D h
    rwa [phi_inj D e] at h'
  · intro h
    refine (mem_iwahori_iff_isIwahoriElement LC LB.m).2 fun v i j => ⟨?_, ?_, fun hij => ?_⟩
    · change ((D.φ δ : LC.G LB.m) v).val i j ∈ _
      rw [phi_val]; exact (D.op _ v).2
    · have hN : (δ : LB.IntegralMatrix₂) * (δ : LB.IntegralMatrix₂)⁻¹ = 1 := Matrix.mul_nonsing_inv _ h.1
      have e : (((D.φ δ : LC.G LB.m) v)⁻¹).val = ((δ : LB.IntegralMatrix₂)⁻¹).map (placeComponentMap D v) := by
        rw [Matrix.coe_units_inv]
        apply Matrix.inv_eq_right_inv
        rw [phi_val, ← Matrix.map_mul, hN, Matrix.map_one _ (map_zero _) (map_one _)]
      change (((D.φ δ : LC.G LB.m) v)⁻¹).val i j ∈ _
      rw [e]; exact (D.op _ v).2
    · obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (h.2 i j hij)
      change ((D.φ δ : LC.G LB.m) v).val i j * _ ∈ _
      rw [phi_val, Matrix.map_apply, ← ha, map_mul, psi_ϖ, mul_inv_cancel_right₀ (ϖ_ne LC v)]
      exact (D.op a v).2

end
end LocalMatrixDictionary
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalMatrixDictionary
open Matrix PhiModuleTheory.D

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (LC : Classicality.LocalDataAtPrime p O E)

theorem zpow_nonneg_of_mem (v : LC.V) {k : ℤ} (h : ((LC.ϖ v ^ k : (LC.K v)ˣ) : LC.K v) ∈ LC.Ov v) : 0 ≤ k := by
  by_contra hk
  apply uniformizer_inv_notMem_valuationRing LC v
  have e : ((LC.ϖ v : (LC.K v)ˣ) : LC.K v)⁻¹ =
      ((LC.ϖ v ^ k : (LC.K v)ˣ) : LC.K v) * ((LC.ϖ v : (LC.K v)ˣ) : LC.K v) ^ (-k - 1).toNat := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
      ← _root_.zpow_add, show k + (-k - 1) = -1 by ring, _root_.zpow_neg_one, Units.val_inv_eq_inv_val]
  rw [e]; exact mul_mem h (pow_mem (ϖ_mem LC v) _)

theorem val_fac (v : LC.V) {x : LC.K v} (hx : x ∈ LC.Ov v) (h0 : x ≠ 0) :
    ∃ k : ℤ, 0 ≤ k ∧ ∃ u : (LC.K v)ˣ, (u : LC.K v) ∈ LC.Ov v ∧ ((u⁻¹ : (LC.K v)ˣ) : LC.K v) ∈ LC.Ov v ∧
      x = ((LC.ϖ v ^ k : (LC.K v)ˣ) : LC.K v) * u := by
  obtain ⟨k, u, hu, hu', e⟩ := LC.fac v (Units.mk0 x h0)
  have ex : x = ((LC.ϖ v ^ k : (LC.K v)ˣ) : LC.K v) * u := by
    have := congrArg Units.val e; simpa using this
  refine ⟨k, zpow_nonneg_of_mem LC v ?_, u, hu, hu', ex⟩
  have : ((LC.ϖ v ^ k : (LC.K v)ˣ) : LC.K v) = x * ((u⁻¹ : (LC.K v)ˣ) : LC.K v) := by
    rw [ex, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  rw [this]; exact mul_mem hx hu'

theorem isIwahoriElement_of_diagonal {F : Type} [Field F] {O : ValuationSubring F} {ϖ : F} {m : ℕ} {g : GL (Fin m) F} {e e' : Fin m → F}
    (h1 : g.val = diagonal e) (h2 : (g⁻¹).val = diagonal e') (he : ∀ i, e i ∈ O) (he' : ∀ i, e' i ∈ O) : IsIwahoriElement O ϖ g := by
  intro i j
  rw [h1, h2, diagonal_apply, diagonal_apply]
  refine ⟨?_, ?_, fun hij => ?_⟩
  · split_ifs with h; exacts [he i, zero_mem _]
  · split_ifs with h; exacts [he' i, zero_mem _]
  · rw [if_neg (Fin.ne_of_gt hij), zero_mul]; exact zero_mem _

variable {O' : Subring E} {LB : LocalDataAtP O'} {LC} (D : LocalDataDictionary O' LB LC)

theorem exists_iwahori_torus_decomp_of_mem_TpS (δ : LB.IwahoriTorusMonoid) (hδ : (δ : LB.IntegralMatrix₂) ∈ LB.TpS) : ∃ a : LC.V → Fin LB.m → ℤ, (∀ v, Antitone (a v) ∧ 0 ≤ a v) ∧
    ∃ k ∈ LC.SemilocalIwahoriSubgroup LB.m, ∃ k' ∈ LC.SemilocalIwahoriSubgroup LB.m, (D.φ δ : LC.G LB.m) = k * LC.tor a * k' := by
  obtain ⟨dd, K, hdiv, hdivp, hδe⟩ := hδ
  have hx : ∀ v i, placeComponentMap D v (dd i) ∈ LC.Ov v := fun v i => (D.op _ v).2
  have h0 : ∀ v i, placeComponentMap D v (dd i) ≠ 0 := by
    intro v i h
    obtain ⟨c, hc⟩ := hdivp i
    have := congrArg (placeComponentMap D v) hc
    rw [map_pow, psi_ϖ, map_mul, h, zero_mul] at this
    exact pow_ne_zero _ (ϖ_ne LC v) this
  choose a ha u hu hu' hxe using fun v i => val_fac LC v (hx v i) (h0 v i)
  have hanti : ∀ v, Antitone (a v) := by
    intro v i j hij
    obtain ⟨c, hc⟩ := hdiv i j hij
    have e := congrArg (placeComponentMap D v) hc
    rw [map_mul, hxe, hxe] at e
    refine sub_nonneg.1 (zpow_nonneg_of_mem LC v ?_)
    have : ((LC.ϖ v ^ (a v i - a v j) : (LC.K v)ˣ) : LC.K v) =
        (u v j : LC.K v) * placeComponentMap D v c * ((u v i)⁻¹ : (LC.K v)ˣ) := by
      have n1 : ((LC.ϖ v ^ a v j : (LC.K v)ˣ) : LC.K v) ≠ 0 := Units.ne_zero _
      have n2 : ((u v i : (LC.K v)ˣ) : LC.K v) ≠ 0 := Units.ne_zero _
      rw [_root_.zpow_sub, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
      field_simp
      linear_combination e
    rw [this]; exact mul_mem (mul_mem (hu v j) (D.op c v).2) (hu' v i)
  have hφ : ∀ v, ((D.φ δ : LC.G LB.m) v).val = diagonal fun i => placeComponentMap D v (dd i) := fun v => by
    rw [phi_val, hδe, Matrix.diagonal_map (map_zero _)]
  refine ⟨a, fun v => ⟨hanti v, fun i => ha v i⟩, 1, one_mem _, (LC.tor a)⁻¹ * D.φ δ, ?_, by group⟩
  refine (mem_iwahori_iff_isIwahoriElement LC LB.m).2 fun v => isIwahoriElement_of_diagonal (e := fun i => (u v i : LC.K v))
    (e' := fun i => ((u v i)⁻¹ : (LC.K v)ˣ)) ?_ ?_ (hu v) (hu' v)
  · change ((LC.tor a v)⁻¹ * (D.φ δ : LC.G LB.m) v).val = _
    rw [Units.val_mul, diag_inv_val (fun i => Units.ne_zero _) (tor_val LC a v), hφ, diagonal_mul_diagonal]
    congr 1; funext i; rw [hxe, ← mul_assoc, ← Units.val_inv_eq_inv_val, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul]
  · change (((LC.tor a v)⁻¹ * (D.φ δ : LC.G LB.m) v)⁻¹).val = _
    rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, diag_inv_val (h0 v) (hφ v), tor_val, diagonal_mul_diagonal]
    congr 1; funext i
    have n2 : ((u v i : (LC.K v)ˣ) : LC.K v) ≠ 0 := Units.ne_zero _
    have n1 : ((LC.ϖ v ^ a v i : (LC.K v)ˣ) : LC.K v) ≠ 0 := Units.ne_zero _
    rw [hxe, Units.val_inv_eq_inv_val]; field_simp

end

end LocalMatrixDictionary
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalMatrixDictionary
open Matrix PhiModuleTheory.D

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} (D : LocalDataDictionary O' LB LC)

def IsDominantNonnegExponent (a : LC.V → Fin LB.m → ℤ) : Prop := ∀ v, Antitone (a v) ∧ 0 ≤ a v

theorem exists_iwahori_torus_decomp_of_Dl (δ : LB.IwahoriTorusMonoid) : ∃ a, IsDominantNonnegExponent a ∧
    ∃ k ∈ LC.SemilocalIwahoriSubgroup LB.m, ∃ k' ∈ LC.SemilocalIwahoriSubgroup LB.m, (D.φ δ : LC.G LB.m) = k * LC.tor a * k' := by
  obtain ⟨x, hx⟩ := δ
  refine Submonoid.closure_induction (motive := fun x hx => ∃ a, IsDominantNonnegExponent a ∧
    ∃ k ∈ LC.SemilocalIwahoriSubgroup LB.m, ∃ k' ∈ LC.SemilocalIwahoriSubgroup LB.m, (D.φ ⟨x, hx⟩ : LC.G LB.m) = k * LC.tor a * k') ?_ ?_ ?_
    (show x ∈ Submonoid.closure (LB.IwahoriSet₂ ∪ LB.TpS) from hx)
  · intro x hx
    rcases hx with h | h
    · refine ⟨0, fun v => ⟨fun _ _ _ => le_rfl, le_rfl⟩, _, (phi_mem_iwahori_iff D ⟨x, Submonoid.subset_closure (Or.inl h)⟩).2 h, 1, one_mem _, ?_⟩
      rw [tor_zero, mul_one, mul_one]
    · exact exists_iwahori_torus_decomp_of_mem_TpS D ⟨x, Submonoid.subset_closure (Or.inr h)⟩ h
  · refine ⟨0, fun v => ⟨fun _ _ _ => le_rfl, le_rfl⟩, 1, one_mem _, 1, one_mem _, ?_⟩
    rw [tor_zero, mul_one, mul_one]
    exact congrArg Subtype.val (map_one D.φ)
  · intro x y hx hy ihx ihy
    obtain ⟨a, ha, k₁, hk₁, k₁', hk₁', e₁⟩ := ihx
    obtain ⟨b, hb, k₂, hk₂, k₂', hk₂', e₂⟩ := ihy
    obtain ⟨α, hα, β, hβ, e⟩ := (iwAx LC LB.m).mono (tor_mem LC a fun v => (ha v).1) (tor_mem LC b fun v => (hb v).1)
      (mul_mem hk₁' hk₂)
    refine ⟨a + b, fun v => ⟨(ha v).1.add (hb v).1, add_nonneg (ha v).2 (hb v).2⟩, k₁ * α, mul_mem hk₁ hα,
      β * k₂', mul_mem hβ hk₂', ?_⟩
    have hm : (D.φ ⟨x * y, mul_mem hx hy⟩ : LC.G LB.m) = (D.φ ⟨x, hx⟩ : LC.G LB.m) * D.φ ⟨y, hy⟩ :=
      congrArg Subtype.val (map_mul D.φ ⟨x, hx⟩ ⟨y, hy⟩)
    rw [hm, e₁, e₂, ← tor_mul]
    calc k₁ * LC.tor a * k₁' * (k₂ * LC.tor b * k₂') = k₁ * (LC.tor a * (k₁' * k₂) * LC.tor b) * k₂' := by group
      _ = _ := by rw [e]; group

def uniformizerPowVec (n : LC.V → ℕ) : LB.Op :=
  D.op.symm fun v => ⟨((LC.ϖ v : (LC.K v)ˣ) : LC.K v) ^ n v, pow_mem (ϖ_mem LC v) _⟩

theorem placeComponentMap_uniformizerPowVec (n : LC.V → ℕ) (v : LC.V) : placeComponentMap D v (uniformizerPowVec D n) = ((LC.ϖ v : (LC.K v)ˣ) : LC.K v) ^ n v := by
  simp [uniformizerPowVec, psi_apply]

theorem tor_pre (a : LC.V → Fin LB.m → ℤ) (ha : IsDominantNonnegExponent a) : ∃ δ : LB.IwahoriTorusMonoid, (D.φ δ : LC.G LB.m) = LC.tor a := by
  classical
  let N : ℕ := ∑ v, ∑ i, (a v i).toNat
  have hN : ∀ v i, (a v i).toNat ≤ N := fun v i =>
    (Finset.single_le_sum (f := fun i => (a v i).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun v => ∑ i, (a v i).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
  let dd : Fin LB.m → LB.Op := fun i => uniformizerPowVec D fun v => (a v i).toNat
  have hT : (diagonal dd : LB.IntegralMatrix₂) ∈ LB.TpS := by
    refine ⟨dd, N, fun i j hij => ⟨uniformizerPowVec D fun v => (a v i).toNat - (a v j).toNat, psi_inj D fun v => ?_⟩,
      fun i => ⟨uniformizerPowVec D fun v => N - (a v i).toNat, psi_inj D fun v => ?_⟩, rfl⟩
    · have hle : (a v j).toNat ≤ (a v i).toNat := Int.toNat_le_toNat ((ha v).1 hij)
      rw [map_mul]; simp only [dd, placeComponentMap_uniformizerPowVec]; rw [← pow_add, Nat.add_sub_cancel' hle]
    · rw [map_mul, map_pow, psi_ϖ]; simp only [dd, placeComponentMap_uniformizerPowVec]; rw [← pow_add, Nat.add_sub_cancel' (hN v i)]
  refine ⟨⟨diagonal dd, Submonoid.subset_closure (Or.inr hT)⟩, ?_⟩
  funext v; apply Units.ext
  rw [phi_val, tor_val]
  change (diagonal dd).map (placeComponentMap D v) = _
  rw [diagonal_map (map_zero _)]
  congr 1; funext i
  rw [placeComponentMap_uniformizerPowVec]
  conv_rhs => rw [← Int.toNat_of_nonneg ((ha v).2 i)]
  rw [zpow_natCast, Units.val_pow_eq_pow_val]

theorem phi_t0 : (D.φ ⟨LB.t0, LB.t0_mem⟩ : LC.G LB.m) = LC.tor fun _ i => ((LB.m - 1 - (i : ℕ) : ℕ) : ℤ) := by
  funext v; apply Units.ext
  rw [phi_val, tor_val]
  change (LB.t0).map (placeComponentMap D v) = _
  rw [LocalDataAtP.t0, diagonal_map (map_zero _)]
  congr 1; funext i
  rw [map_pow, psi_ϖ, zpow_natCast, Units.val_pow_eq_pow_val]

end
end LocalMatrixDictionary
end ChangeOfWeight
end
end
section

noncomputable section
open Matrix

namespace ChangeOfWeight.LoLb

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (LC : Classicality.LocalDataAtPrime p O E) {m : ℕ}

theorem phiF_mem (δ : (localBaseOfDatum LC m).IwahoriTorusMonoid) : toProdGL LC δ ∈ LC.IwahoriDominantMonoid m := by
  obtain ⟨g, hg⟩ := δ
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨d, k, hdd, hk, rfl⟩
    · exact le_sup_left (b := LC.Tp m) (toProdGL_mem_iwahori LC hx _)
    · exact toProdGL_diagonal_mem_Dl LC hdd hk _
  | one =>
    rw [show (⟨1, _⟩ : (localBaseOfDatum LC m).IwahoriTorusMonoid) = 1 from rfl, toProdGL_one]
    exact one_mem _
  | mul x y hx hy ihx ihy =>
    rw [show (⟨x * y, _⟩ : (localBaseOfDatum LC m).IwahoriTorusMonoid) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, toProdGL_mul]
    exact mul_mem ihx ihy

def entrywiseMonoidHom : (localBaseOfDatum LC m).IwahoriTorusMonoid →* LC.IwahoriDominantMonoid m where
  toFun δ := ⟨toProdGL LC δ, phiF_mem LC δ⟩
  map_one' := Subtype.ext (toProdGL_one LC)
  map_mul' δ δ' := Subtype.ext (toProdGL_mul LC δ δ')

def localBaseDictionary (hi : Function.Injective (algebraMap O E)) (m : ℕ) : PhiModuleTheory.D.LocalDataDictionary (imageSubring O E) (localBaseOfDatum LC m) LC where
  oe := equivRangeRing hi
  coe_integerMap_eq_algebraMap _ := rfl
  op := RingEquiv.refl _
  op_ϖ _ := rfl
  em := Equiv.refl _
  τ_eq _ _ := rfl
  φ := entrywiseMonoidHom LC
  φ_eq _ _ _ _ := rfl

theorem localBaseDictionary_oe (hi : Function.Injective (algebraMap O E)) (m : ℕ) : (localBaseDictionary LC hi m).oe = equivRangeRing hi := rfl
end

end ChangeOfWeight.LoLb
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalMatrixDictionary
open Matrix PhiModuleTheory.D

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} (D : LocalDataDictionary O' LB LC)

def comparisonGroupHom : LB.IwahoriTorusMonoid →* LC.G LB.m := (LC.IwahoriDominantMonoid LB.m).subtype.comp D.φ
def DeltaS : Submonoid (LC.G LB.m) := MonoidHom.mrange (comparisonGroupHom D)

def monoidEquivRange : LB.IwahoriTorusMonoid ≃* DeltaS D :=
  MulEquiv.ofBijective (comparisonGroupHom D).mrangeRestrict (show Function.Bijective (comparisonGroupHom D).mrangeRestrict from
    ⟨fun x y h => phi_inj D (by have h' := congrArg Subtype.val h; exact h'), MonoidHom.mrangeRestrict_surjective _⟩)
def rangeEquivMonoid : DeltaS D ≃* LB.IwahoriTorusMonoid := (monoidEquivRange D).symm

theorem eqv_symm_val (δ : LB.IwahoriTorusMonoid) : (((rangeEquivMonoid D).symm δ : DeltaS D) : LC.G LB.m) = D.φ δ := by
  rw [rangeEquivMonoid, MulEquiv.symm_symm]; rfl

theorem phi_eqv (x : DeltaS D) : (D.φ (rangeEquivMonoid D x) : LC.G LB.m) = x := by
  have := eqv_symm_val D (rangeEquivMonoid D x); rw [MulEquiv.symm_apply_apply] at this; exact this.symm

theorem k_mem_delta {k : LC.G LB.m} (hk : k ∈ LC.SemilocalIwahoriSubgroup LB.m) : k ∈ DeltaS D := by
  obtain ⟨δ, -, e⟩ := exists_preimage_of_mem_iwahori D hk; exact ⟨δ, e⟩

theorem tor_mem_delta {a : LC.V → Fin LB.m → ℤ} (ha : IsDominantNonnegExponent a) : LC.tor a ∈ DeltaS D := by
  obtain ⟨δ, e⟩ := tor_pre D a ha; exact ⟨δ, e⟩

def expo (t : LB.IwahoriDoubleCoset₃) : LC.V → Fin LB.m → ℤ := (exists_iwahori_torus_decomp_of_Dl D (Quot.out t)).choose
theorem goodE_expo (t : LB.IwahoriDoubleCoset₃) : IsDominantNonnegExponent (expo D t) := (exists_iwahori_torus_decomp_of_Dl D (Quot.out t)).choose_spec.1
theorem exists_eq_iwahori_mul_tor_expo_mul (t : LB.IwahoriDoubleCoset₃) : ∃ k ∈ LC.SemilocalIwahoriSubgroup LB.m, ∃ k' ∈ LC.SemilocalIwahoriSubgroup LB.m,
    (D.φ (Quot.out t) : LC.G LB.m) = k * LC.tor (expo D t) * k' := (exists_iwahori_torus_decomp_of_Dl D (Quot.out t)).choose_spec.2

def ptTor (t : LB.IwahoriDoubleCoset₃) : DeltaS D := ⟨LC.tor (expo D t), tor_mem_delta D (goodE_expo D t)⟩

theorem cls_iff (x y : DeltaS D) : LB.cls (rangeEquivMonoid D x) = LB.cls (rangeEquivMonoid D y) ↔
    ∃ k ∈ LC.SemilocalIwahoriSubgroup LB.m, ∃ k' ∈ LC.SemilocalIwahoriSubgroup LB.m, (y : LC.G LB.m) = k * x * k' := by
  rw [LocalDataAtP.cls_eq_iff]
  constructor
  · rintro ⟨κ, hκ, κ', hκ', e⟩
    let κD : LB.IwahoriTorusMonoid := ⟨κ, Submonoid.subset_closure (Or.inl hκ)⟩
    let κD' : LB.IwahoriTorusMonoid := ⟨κ', Submonoid.subset_closure (Or.inl hκ')⟩
    have e' : rangeEquivMonoid D y = κD * rangeEquivMonoid D x * κD' := Subtype.ext e
    refine ⟨D.φ κD, (phi_mem_iwahori_iff D κD).2 hκ, D.φ κD', (phi_mem_iwahori_iff D κD').2 hκ', ?_⟩
    rw [← phi_eqv D y, e', map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul, phi_eqv]
  · rintro ⟨k, hk, k', hk', e⟩
    obtain ⟨κ, hκ, rfl⟩ := exists_preimage_of_mem_iwahori D hk
    obtain ⟨κ', hκ', rfl⟩ := exists_preimage_of_mem_iwahori D hk'
    refine ⟨κ, hκ, κ', hκ', ?_⟩
    have : rangeEquivMonoid D y = κ * rangeEquivMonoid D x * κ' := phi_inj D (by
      simp only [map_mul, Submonoid.coe_mul, phi_eqv]; exact e)
    exact congrArg Subtype.val this

theorem cls_pt (t : LB.IwahoriDoubleCoset₃) : LB.cls (rangeEquivMonoid D (ptTor D t)) = t := by
  obtain ⟨k, hk, k', hk', e⟩ := exists_eq_iwahori_mul_tor_expo_mul D t
  have h1 : LB.cls (rangeEquivMonoid D ((rangeEquivMonoid D).symm (Quot.out t))) = t := by
    rw [MulEquiv.apply_symm_apply]; exact Quot.out_eq t
  have h2 : LB.cls (rangeEquivMonoid D ((rangeEquivMonoid D).symm (Quot.out t))) = LB.cls (rangeEquivMonoid D (ptTor D t)) := by
    refine (cls_iff D _ _).2 ⟨k⁻¹, inv_mem hk, k'⁻¹, inv_mem hk', ?_⟩
    rw [eqv_symm_val, e]; change LC.tor (expo D t) = _; group
  rw [← h2, h1]

theorem cls_eq_t (δ : DeltaS D) (t : LB.IwahoriDoubleCoset₃) :
    (∃ k ∈ LC.SemilocalIwahoriSubgroup LB.m, ∃ k' ∈ LC.SemilocalIwahoriSubgroup LB.m, (δ : LC.G LB.m) = k * (ptTor D t : LC.G LB.m) * k') ↔ LB.cls (rangeEquivMonoid D δ) = t := by
  conv_rhs => rw [← cls_pt D t, eq_comm, cls_iff]

theorem expo_cls_eq_of_doubleCoset (δ : LB.IwahoriTorusMonoid) (a : LC.V → Fin LB.m → ℤ) {k k' : LC.G LB.m} (hk : k ∈ LC.SemilocalIwahoriSubgroup LB.m)
    (hk' : k' ∈ LC.SemilocalIwahoriSubgroup LB.m) (h : (D.φ δ : LC.G LB.m) = k * LC.tor a * k') : expo D (LB.cls δ) = a := by
  have h1 : LB.cls (rangeEquivMonoid D ((rangeEquivMonoid D).symm δ)) = LB.cls δ := by rw [MulEquiv.apply_symm_apply]
  obtain ⟨l, hl, l', hl', e⟩ := (cls_eq_t D _ _).2 h1
  rw [eqv_symm_val, h] at e
  change _ = l * LC.tor (expo D (LB.cls δ)) * l' at e
  symm
  refine tor_uniq LC (fun v => (goodE_expo D _ v).1) (mul_mem (inv_mem hk) hl) (mul_mem hl' (inv_mem hk')) ?_
  calc LC.tor a = k⁻¹ * (k * LC.tor a * k') * k'⁻¹ := by group
    _ = _ := by rw [e]; group

end
end LocalMatrixDictionary
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalMatrixDictionary
open PhiModuleTheory.D

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} (D : LocalDataDictionary O' LB LC)

theorem pt_val (t : LB.IwahoriDoubleCoset₃) : (ptTor D t : LC.G LB.m) = LC.tor (expo D t) := rfl
theorem pt_mem (t : LB.IwahoriDoubleCoset₃) : (ptTor D t : LC.G LB.m) ∈ DominantDiagonalSet LC LB.m := tor_mem LC _ fun v => (goodE_expo D t v).1

def iwahoriDoubleCosetCosets (t : LB.IwahoriDoubleCoset₃) : Set (LC.G LB.m ⧸ LC.SemilocalIwahoriSubgroup LB.m) :=
  {q | ∃ k ∈ LC.SemilocalIwahoriSubgroup LB.m, q = ((k * (ptTor D t : LC.G LB.m) : LC.G LB.m) : LC.G LB.m ⧸ LC.SemilocalIwahoriSubgroup LB.m)}
theorem iwahoriDoubleCosetCosets_finite (t : LB.IwahoriDoubleCoset₃) : (iwahoriDoubleCosetCosets D t).Finite := coset_fin LC LB.m (expo D t) fun v => (goodE_expo D t v).1

open Classical in
def iwahoriCosetRep₂ (t : LB.IwahoriDoubleCoset₃) (q : LC.G LB.m ⧸ LC.SemilocalIwahoriSubgroup LB.m) : DeltaS D :=
  if h : ∃ k ∈ LC.SemilocalIwahoriSubgroup LB.m, q = ((k * (ptTor D t : LC.G LB.m) : LC.G LB.m) : LC.G LB.m ⧸ LC.SemilocalIwahoriSubgroup LB.m) then
    ⟨h.choose * (ptTor D t : LC.G LB.m), mul_mem (k_mem_delta D h.choose_spec.1) (ptTor D t).2⟩ else 1

theorem iwahoriCosetRep_spec {t : LB.IwahoriDoubleCoset₃} {q : LC.G LB.m ⧸ LC.SemilocalIwahoriSubgroup LB.m} (hq : q ∈ iwahoriDoubleCosetCosets D t) :
    ∃ k ∈ LC.SemilocalIwahoriSubgroup LB.m, (iwahoriCosetRep₂ D t q : LC.G LB.m) = k * (ptTor D t : LC.G LB.m) ∧
      (((iwahoriCosetRep₂ D t q : LC.G LB.m)) : LC.G LB.m ⧸ LC.SemilocalIwahoriSubgroup LB.m) = q := by
  classical
  have hq' : ∃ k ∈ LC.SemilocalIwahoriSubgroup LB.m, q = ((k * (ptTor D t : LC.G LB.m) : LC.G LB.m) : LC.G LB.m ⧸ LC.SemilocalIwahoriSubgroup LB.m) := hq
  unfold iwahoriCosetRep₂; rw [dif_pos hq']
  exact ⟨_, hq'.choose_spec.1, rfl, hq'.choose_spec.2.symm⟩

open Classical in
def iwahoriCosetReps₂ (t : LB.IwahoriDoubleCoset₃) : Finset (DeltaS D) := (iwahoriDoubleCosetCosets_finite D t).toFinset.image (iwahoriCosetRep₂ D t)

theorem exists_iwahori_mul_of_mem_iwahoriCosetReps {t : LB.IwahoriDoubleCoset₃} {x : DeltaS D} (hx : x ∈ iwahoriCosetReps₂ D t) :
    ∃ k ∈ LC.SemilocalIwahoriSubgroup LB.m, (x : LC.G LB.m) = k * (ptTor D t : LC.G LB.m) := by
  classical
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨k, hk, e, -⟩ := iwahoriCosetRep_spec D ((Set.Finite.mem_toFinset _).1 hq)
  exact ⟨k, hk, e⟩

theorem eq_of_mem_iwahoriCosetReps_of_coset_eq {t : LB.IwahoriDoubleCoset₃} {x y : DeltaS D} (hx : x ∈ iwahoriCosetReps₂ D t) (hy : y ∈ iwahoriCosetReps₂ D t)
    (h : ((x : LC.G LB.m) : LC.G LB.m ⧸ LC.SemilocalIwahoriSubgroup LB.m) = ((y : LC.G LB.m) : LC.G LB.m ⧸ LC.SemilocalIwahoriSubgroup LB.m)) : x = y := by
  classical
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨-, -, -, e⟩ := iwahoriCosetRep_spec D ((Set.Finite.mem_toFinset _).1 hq)
  obtain ⟨-, -, -, e'⟩ := iwahoriCosetRep_spec D ((Set.Finite.mem_toFinset _).1 hq')
  rw [e, e'] at h; rw [h]

theorem exists_mem_iwahoriCosetReps_coset_eq (t : LB.IwahoriDoubleCoset₃) {k : LC.G LB.m} (hk : k ∈ LC.SemilocalIwahoriSubgroup LB.m) : ∃ x ∈ iwahoriCosetReps₂ D t,
    ((x : LC.G LB.m) : LC.G LB.m ⧸ LC.SemilocalIwahoriSubgroup LB.m) = ((k * (ptTor D t : LC.G LB.m) : LC.G LB.m) : LC.G LB.m ⧸ LC.SemilocalIwahoriSubgroup LB.m) := by
  classical
  have hq : ((k * (ptTor D t : LC.G LB.m) : LC.G LB.m) : LC.G LB.m ⧸ LC.SemilocalIwahoriSubgroup LB.m) ∈ iwahoriDoubleCosetCosets D t := ⟨k, hk, rfl⟩
  refine ⟨iwahoriCosetRep₂ D t _, Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2 hq), ?_⟩
  obtain ⟨-, -, -, e⟩ := iwahoriCosetRep_spec D hq
  exact e

end
end LocalMatrixDictionary
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalMatrixDictionary
open PhiModuleTheory.D

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} (D : LocalDataDictionary O' LB LC)

def cosetOfRepProduct (a b : LB.IwahoriDoubleCoset₃) (z : iwahoriCosetReps₂ D a × iwahoriCosetReps₂ D b) : LC.G LB.m ⧸ LC.SemilocalIwahoriSubgroup LB.m :=
  (((z.1 : DeltaS D) : LC.G LB.m) * ((z.2 : DeltaS D) : LC.G LB.m) : LC.G LB.m)

theorem cosetOfRepProduct_injective (a b : LB.IwahoriDoubleCoset₃) : Function.Injective (cosetOfRepProduct D a b) := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ h
  have h' := QuotientGroup.eq.1 h
  simp only at h'
  obtain ⟨k1, hk1, e1⟩ := exists_iwahori_mul_of_mem_iwahoriCosetReps D hx
  obtain ⟨k2, hk2, e2⟩ := exists_iwahori_mul_of_mem_iwahoriCosetReps D hy
  obtain ⟨k1', hk1', e1'⟩ := exists_iwahori_mul_of_mem_iwahoriCosetReps D hx'
  obtain ⟨k2', hk2', e2'⟩ := exists_iwahori_mul_of_mem_iwahoriCosetReps D hy'
  have hxx := (iwAx LC LB.m).inj (pt_mem D a) (pt_mem D b) ⟨k1, hk1, 1, one_mem _, by rw [e1, mul_one]⟩
    ⟨k2, hk2, 1, one_mem _, by rw [e2, mul_one]⟩ ⟨k1', hk1', 1, one_mem _, by rw [e1', mul_one]⟩
    ⟨k2', hk2', 1, one_mem _, by rw [e2', mul_one]⟩ h'
  have ex : x = x' := eq_of_mem_iwahoriCosetReps_of_coset_eq D hx hx' (QuotientGroup.eq.2 hxx)
  subst ex
  have hyy : ((y : LC.G LB.m))⁻¹ * (y' : LC.G LB.m) ∈ LC.SemilocalIwahoriSubgroup LB.m := by
    convert h' using 1; group
  have ey : y = y' := eq_of_mem_iwahoriCosetReps_of_coset_eq D hy hy' (QuotientGroup.eq.2 hyy)
  subst ey; rfl

theorem range_cosetOfRepProduct (a b : LB.IwahoriDoubleCoset₃) : Set.range (cosetOfRepProduct D a b) = {q | ∃ k ∈ LC.SemilocalIwahoriSubgroup LB.m, ∃ k' ∈ LC.SemilocalIwahoriSubgroup LB.m,
    q = ((k * ((ptTor D a : LC.G LB.m) * (ptTor D b : LC.G LB.m)) * k' : LC.G LB.m) : LC.G LB.m ⧸ LC.SemilocalIwahoriSubgroup LB.m)} := by
  ext q; constructor
  · rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩
    obtain ⟨k1, hk1, e1⟩ := exists_iwahori_mul_of_mem_iwahoriCosetReps D hx
    obtain ⟨k2, hk2, e2⟩ := exists_iwahori_mul_of_mem_iwahoriCosetReps D hy
    obtain ⟨α, hα, β, hβ, e⟩ := (iwAx LC LB.m).mono (pt_mem D a) (pt_mem D b) hk2
    refine ⟨k1 * α, mul_mem hk1 hα, β, hβ, ?_⟩
    show ((((x : LC.G LB.m)) * (y : LC.G LB.m) : LC.G LB.m) : LC.G LB.m ⧸ LC.SemilocalIwahoriSubgroup LB.m) = _
    rw [e1, e2]; congr 1
    calc k1 * (ptTor D a : LC.G LB.m) * (k2 * (ptTor D b : LC.G LB.m)) =
        k1 * ((ptTor D a : LC.G LB.m) * k2 * (ptTor D b : LC.G LB.m)) := by group
      _ = _ := by rw [e]; group
  · rintro ⟨k, hk, k', hk', rfl⟩
    obtain ⟨x, hx, ex⟩ := exists_mem_iwahoriCosetReps_coset_eq D a hk
    have hκ := QuotientGroup.eq.1 ex
    obtain ⟨y, hy, ey⟩ := exists_mem_iwahoriCosetReps_coset_eq D b hκ
    have hκ' := QuotientGroup.eq.1 ey
    refine ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, ?_⟩
    show ((((x : LC.G LB.m)) * (y : LC.G LB.m) : LC.G LB.m) : LC.G LB.m ⧸ LC.SemilocalIwahoriSubgroup LB.m) = _
    rw [QuotientGroup.eq]
    convert mul_mem hκ' hk' using 1; group

theorem pt_comm (a b : LB.IwahoriDoubleCoset₃) :
    (ptTor D a : LC.G LB.m) * (ptTor D b : LC.G LB.m) = (ptTor D b : LC.G LB.m) * (ptTor D a : LC.G LB.m) := by
  rw [pt_val, pt_val, tor_mul, tor_mul, add_comm]

theorem rep_comm (a b : LB.IwahoriDoubleCoset₃) : ∃ e : iwahoriCosetReps₂ D a × iwahoriCosetReps₂ D b ≃ iwahoriCosetReps₂ D b × iwahoriCosetReps₂ D a, ∀ z,
    (((z.1 : DeltaS D) : LC.G LB.m) * ((z.2 : DeltaS D) : LC.G LB.m))⁻¹ *
      ((((e z).1 : DeltaS D) : LC.G LB.m) * (((e z).2 : DeltaS D) : LC.G LB.m)) ∈ LC.SemilocalIwahoriSubgroup LB.m := by
  have hr : Set.range (cosetOfRepProduct D a b) = Set.range (cosetOfRepProduct D b a) := by
    rw [range_cosetOfRepProduct, range_cosetOfRepProduct, pt_comm]
  refine ⟨(Equiv.ofInjective _ (cosetOfRepProduct_injective D a b)).trans ((CompatibilityTheory.Equiv.setCongr hr).trans
    (Equiv.ofInjective _ (cosetOfRepProduct_injective D b a)).symm), fun z => ?_⟩
  have key := Equiv.apply_ofInjective_symm (cosetOfRepProduct_injective D b a) ((CompatibilityTheory.Equiv.setCongr hr) ((Equiv.ofInjective _
    (cosetOfRepProduct_injective D a b)) z))
  simp only [CompatibilityTheory.Equiv.setCongr_apply, Equiv.ofInjective_apply] at key
  exact QuotientGroup.eq.1 key.symm

end
end LocalMatrixDictionary
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalMatrixDictionary
open PhiModuleTheory.D

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} (D : LocalDataDictionary O' LB LC)

def iwahoriHeckeDatum (Γ : Type) [Group Γ] (ι : Γ →* LC.G LB.m) : Classicality.HeckeMonoidDatum Γ (LC.G LB.m) LB.IwahoriDoubleCoset₃ where
  ι := ι
  K := LC.SemilocalIwahoriSubgroup LB.m
  Δ := DeltaS D
  le := fun k hk => k_mem_delta D hk
  t := ptTor D
  rep := iwahoriCosetReps₂ D
  dc := fun a x hx => by
    obtain ⟨k, hk, e⟩ := exists_iwahori_mul_of_mem_iwahoriCosetReps D hx
    exact ⟨k, hk, 1, one_mem _, by rw [e, mul_one]⟩
  uniq := fun a k hk => by
    obtain ⟨x, hx, ex⟩ := exists_mem_iwahoriCosetReps_coset_eq D a hk
    exact ⟨x, ⟨hx, QuotientGroup.eq.1 ex⟩, fun y ⟨hy, hy'⟩ => eq_of_mem_iwahoriCosetReps_of_coset_eq D hy hx ((QuotientGroup.eq.2 hy').trans ex.symm)⟩
  comm := fun a b => rep_comm D a b

theorem cls_mul (t t' : LB.IwahoriDoubleCoset₃) (δ δ' : DeltaS D) (h : LB.cls (rangeEquivMonoid D δ) = t) (h' : LB.cls (rangeEquivMonoid D δ') = t') :
    LB.cls (rangeEquivMonoid D (δ * δ')) = LB.cls (rangeEquivMonoid D (ptTor D t * ptTor D t')) := by
  obtain ⟨k1, hk1, k1', hk1', e1⟩ := (cls_eq_t D δ t).2 h
  obtain ⟨k2, hk2, k2', hk2', e2⟩ := (cls_eq_t D δ' t').2 h'
  obtain ⟨α, hα, β, hβ, e⟩ := (iwAx LC LB.m).mono (pt_mem D t) (pt_mem D t') (mul_mem hk1' hk2)
  refine ((cls_iff D _ _).2 ⟨k1 * α, mul_mem hk1 hα, β * k2', mul_mem hβ hk2', ?_⟩).symm
  rw [Submonoid.coe_mul, Submonoid.coe_mul, e1, e2]
  calc k1 * (ptTor D t : LC.G LB.m) * k1' * (k2 * (ptTor D t' : LC.G LB.m) * k2') =
      k1 * ((ptTor D t : LC.G LB.m) * (k1' * k2) * (ptTor D t' : LC.G LB.m)) * k2' := by group
    _ = _ := by rw [e]; group

theorem mult_one (t t' : LB.IwahoriDoubleCoset₃) (g : DeltaS D) (hg : LB.cls (rangeEquivMonoid D g) = LB.cls (rangeEquivMonoid D (ptTor D t * ptTor D t'))) :
    ∃! x : LC.G LB.m ⧸ LC.SemilocalIwahoriSubgroup LB.m, (∃ δ : DeltaS D, LB.cls (rangeEquivMonoid D δ) = t ∧ (δ : LC.G LB.m) = x.out) ∧
      ∃ δ' : DeltaS D, LB.cls (rangeEquivMonoid D δ') = t' ∧ (δ' : LC.G LB.m) = x.out⁻¹ * g := by
  obtain ⟨k, hk, k', hk', eg⟩ := (cls_iff D _ _).1 hg.symm
  rw [Submonoid.coe_mul] at eg
  obtain ⟨κ, hout⟩ := QuotientGroup.mk_out_eq_mul (LC.SemilocalIwahoriSubgroup LB.m) (k * (ptTor D t : LC.G LB.m))
  have m1 : (((k * (ptTor D t : LC.G LB.m) : LC.G LB.m) : LC.G LB.m ⧸ LC.SemilocalIwahoriSubgroup LB.m)).out ∈ DeltaS D := by
    rw [hout]; exact mul_mem (mul_mem (k_mem_delta D hk) (ptTor D t).2) (k_mem_delta D κ.2)
  have e2 : (((k * (ptTor D t : LC.G LB.m) : LC.G LB.m) : LC.G LB.m ⧸ LC.SemilocalIwahoriSubgroup LB.m)).out⁻¹ * (g : LC.G LB.m) =
      (κ : LC.G LB.m)⁻¹ * (ptTor D t' : LC.G LB.m) * k' := by rw [hout, eg]; group
  have m2 : (((k * (ptTor D t : LC.G LB.m) : LC.G LB.m) : LC.G LB.m ⧸ LC.SemilocalIwahoriSubgroup LB.m)).out⁻¹ * (g : LC.G LB.m) ∈ DeltaS D := by
    rw [e2]; exact mul_mem (mul_mem (k_mem_delta D (inv_mem κ.2)) (ptTor D t').2) (k_mem_delta D hk')
  refine ⟨_, ⟨⟨⟨_, m1⟩, (cls_eq_t D _ t).1 ⟨k, hk, κ, κ.2, hout⟩, rfl⟩,
    ⟨⟨_, m2⟩, (cls_eq_t D _ t').1 ⟨(κ : LC.G LB.m)⁻¹, inv_mem κ.2, k', hk', e2⟩, rfl⟩⟩, ?_⟩
  have uniq2 : ∀ x y : LC.G LB.m ⧸ LC.SemilocalIwahoriSubgroup LB.m,
      ((∃ δ : DeltaS D, LB.cls (rangeEquivMonoid D δ) = t ∧ (δ : LC.G LB.m) = x.out) ∧
        ∃ δ' : DeltaS D, LB.cls (rangeEquivMonoid D δ') = t' ∧ (δ' : LC.G LB.m) = x.out⁻¹ * g) →
      ((∃ δ : DeltaS D, LB.cls (rangeEquivMonoid D δ) = t ∧ (δ : LC.G LB.m) = y.out) ∧
        ∃ δ' : DeltaS D, LB.cls (rangeEquivMonoid D δ') = t' ∧ (δ' : LC.G LB.m) = y.out⁻¹ * g) → x = y := by
    rintro x y ⟨⟨δ1, h1, e1⟩, ⟨δ1', h1', e1'⟩⟩ ⟨⟨δ2, h2, e2⟩, ⟨δ2', h2', e2'⟩⟩
    obtain ⟨a1, ha1, b1, hb1, f1⟩ := (cls_eq_t D _ _).2 h1
    obtain ⟨a1', ha1', b1', hb1', f1'⟩ := (cls_eq_t D _ _).2 h1'
    obtain ⟨a2, ha2, b2, hb2, f2⟩ := (cls_eq_t D _ _).2 h2
    obtain ⟨a2', ha2', b2', hb2', f2'⟩ := (cls_eq_t D _ _).2 h2'
    rw [e1] at f1; rw [e1'] at f1'; rw [e2] at f2; rw [e2'] at f2'
    have hK := (iwAx LC LB.m).inj (pt_mem D t) (pt_mem D t') ⟨a1, ha1, b1, hb1, f1⟩ ⟨a1', ha1', b1', hb1', f1'⟩
      ⟨a2, ha2, b2, hb2, f2⟩ ⟨a2', ha2', b2', hb2', f2'⟩ (by
        rw [show (x.out * (x.out⁻¹ * (g : LC.G LB.m)))⁻¹ * (y.out * (y.out⁻¹ * (g : LC.G LB.m))) = 1 by group]
        exact one_mem _)
    rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y]
    exact QuotientGroup.eq.2 hK
  exact fun y hy => (uniq2 _ _ ⟨⟨⟨_, m1⟩, (cls_eq_t D _ t).1 ⟨k, hk, κ, κ.2, hout⟩, rfl⟩,
    ⟨⟨_, m2⟩, (cls_eq_t D _ t').1 ⟨(κ : LC.G LB.m)⁻¹, inv_mem κ.2, k', hk', e2⟩, rfl⟩⟩ hy).symm

end
end LocalMatrixDictionary
end ChangeOfWeight
end
end
