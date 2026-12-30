import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TypesByRanks
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.MonodromyCocycle
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.TensorWithLattice
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.ChangeOfWeightLifting
import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.CharacterWeights
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.SymmetricPowerPurity
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.UnitMoves
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.BoundedMatrixGroups
section

open scoped Matrix Classical
open PadicHodge PolarisedDeformation

namespace SemistableCompatibility
namespace TensorPermutationLattice
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open KroneckerProductRank RestrictedTypeWeight TensorRepresentationFamily PhiModuleTheory.G.BlockMatrixSucc ConjugationStepCharacters TwoClusterSumset TensorReindexEntries TwistHodgeTateWeights

theorem cast_val {n n' : ℕ} (h : n = n') (R : LRep p n) (g : Γ p) (s t : Fin n') :
    ((h ▸ R) g).val s t = (R g).val (Fin.cast h.symm s) (Fin.cast h.symm t) := by
  subst h
  rfl

theorem goodC_mono (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {m G : ℕ} {H H' : Subgroup (Γ p)} {C : LRep p m}
    {J : Matrix (Fin m) (Fin m) ℤ} (h : IsRealisedByMonodromyDatum H C J G) (ho : IsOpen (H' : Set (Γ p))) (le : H' ≤ H) :
    IsRealisedByMonodromyDatum H' C J G := by
  obtain ⟨s, i, t, E, fd, lam, δ, N, F, hF, ε, α, ν, cs, blk, lev, β, h1, h2, h3, h4, h5, h6, ⟨ρ₀, h7, h8⟩, rest⟩ := h
  exact ⟨(localConditions_restrict_subgroup hL ho le).1 s, fun g hg => i g (le hg), (localConditions_restrict_subgroup hL ho le).2.2.1 J t, E, fd, lam, δ, N, F, hF, ε, α, ν,
    cs, blk, lev, β, h1, h2, h3, fun h hh => h4 h (le hh), h5, h6,
    ⟨ρ₀, GaloisMonodromyMonotone.galN_of_open_le h7 ho le, fun g hg => h8 g (le hg)⟩, rest⟩

theorem chr_mul_prod_index (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {m m₁ m₂ : ℕ} {H : Subgroup (Γ p)} {χ₁ : Fin m₁ → Γ p → (Qp p)ˣ}
    {χ₂ : Fin m₂ → Γ p → (Qp p)ˣ} {a₁ : Γ p → Fin m₁ → ℤ} {a₂ : Γ p → Fin m₂ → ℤ}
    (h₁ : PhiModuleTheory.P.Chr H χ₁ a₁) (h₂ : PhiModuleTheory.P.Chr H χ₂ a₂) (φ : Fin m ≃ Fin m₁ × Fin m₂) :
    PhiModuleTheory.P.Chr H (fun z g => χ₁ (φ z).1 g * χ₂ (φ z).2 g) (fun γ z => a₁ γ (φ z).1 + a₂ γ (φ z).2) := fun z => by
  have c := fun γ => chr_mul hL (γ := γ) (a := a₁ γ (φ z).1) (b := a₂ γ (φ z).2) (h₁ (φ z).1).1 (h₂ (φ z).2).1
  exact ⟨(c 1).1, fun γ => (c γ).2 ((h₁ _).2 γ) ((h₂ _).2 γ)⟩

theorem map2 {m m₁ m₂ : ℕ} (φ : Fin m ≃ Fin m₁ × Fin m₂) (a₁ : Fin m₁ → ℤ) (a₂ : Fin m₂ → ℤ) :
    (Finset.univ : Finset (Fin m)).val.map (fun z => a₁ (φ z).1 + a₂ (φ z).2) =
      multisetSumset ((Finset.univ : Finset (Fin m₁)).val.map a₁) ((Finset.univ : Finset (Fin m₂)).val.map a₂) := by
  rw [← map_prod_add a₁ a₂]
  exact map_equiv φ (fun x => a₁ x.1 + a₂ x.2)

def tensorLeftReindex {n n' k : ℕ} (E : Fin n ≃ Fin n') : Fin (n * k) ≃ Fin (n' * k) :=
  finProdFinEquiv.symm.trans ((E.prodCongr (Equiv.refl _)).trans finProdFinEquiv)

theorem tens_perm {n n' k : ℕ} (E : Fin n ≃ Fin n') {X : LRep p n} {Z : LRep p n'} (W : LRep p k) {g : Γ p}
    (h : ∀ s t, (X g).val s t = (Z g).val (E s) (E t)) (s t : Fin (n * k)) :
    (tensorRepRight X W g).val s t = (tensorRepRight Z W g).val (tensorLeftReindex E s) (tensorLeftReindex E t) := by
  simp only [tR_val, kro_apply_finProdFinEquiv, tensorLeftReindex, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply,
    Prod.map, Equiv.coe_refl, id, h]

end
end TensorPermutationLattice
end SemistableCompatibility
end
section

open scoped Matrix Classical
open PadicHodge PolarisedDeformation

namespace SemistableCompatibility
namespace ClusterIndices
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open KroneckerProductRank RestrictedTypeWeight TensorRepresentationFamily ConjugationStepCharacters TwoClusterSumset TwistHodgeTateWeights

def clusterIndices₂ {m a : ℕ} (φ : Fin (2 * a * m) ≃ Fin m × (Fin 2 × Fin a)) (j : Fin 2) : Finset (Fin (2 * a * m)) :=
  Finset.univ.filter fun z => (φ z).2.1 = j

theorem mem_clus_iff {m a : ℕ} (φ : Fin (2 * a * m) ≃ Fin m × (Fin 2 × Fin a)) (j : Fin 2) (z : Fin (2 * a * m)) :
    z ∈ clusterIndices₂ φ j ↔ (φ z).2.1 = j := by
  simp [clusterIndices₂]

def clusterEquiv {m a : ℕ} (φ : Fin (2 * a * m) ≃ Fin m × (Fin 2 × Fin a)) (j : Fin 2) :
    {z // (φ z).2.1 = j} ≃ Fin m × Fin a where
  toFun z := ((φ z.1).1, (φ z.1).2.2)
  invFun x := ⟨φ.symm (x.1, (j, x.2)), by simp⟩
  left_inv z := Subtype.ext (φ.injective (by simp [← z.2]))
  right_inv x := by simp

theorem two_mul_card_clus {m a : ℕ} (φ : Fin (2 * a * m) ≃ Fin m × (Fin 2 × Fin a)) (j : Fin 2) :
    2 * (clusterIndices₂ φ j).card = 2 * a * m := by
  rw [clusterIndices₂, ← Fintype.card_subtype, Fintype.card_congr (clusterEquiv φ j), Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  ring

theorem fin2_eq {j j' : Fin 2} (h : j ≠ j') : (j = 0 ∧ j' = 1) ∨ (j = 1 ∧ j' = 0) := by
  fin_cases j <;> fin_cases j' <;> simp_all

theorem isClusteredCrystallineTuple_of (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {m a G : ℕ} {H : Subgroup (Γ p)}
    (φ : Fin (2 * a * m) ≃ Fin m × (Fin 2 × Fin a)) {χ : Fin m → Γ p → (Qp p)ˣ} {aχ : Γ p → Fin m → ℤ}
    {δs : Fin 2 → Γ p → (Qp p)ˣ} {aδ : Γ p → Fin 2 → ℤ} {α : Fin a → Γ p → (Qp p)ˣ} {aα : Γ p → Fin a → ℤ}
    (hχ : PhiModuleTheory.P.Chr H χ aχ) (hδ : PhiModuleTheory.P.Chr H δs aδ) (hα : PhiModuleTheory.P.Chr H α aα) (W ν : Γ p → Multiset ℤ)
    (mχ : ∀ γ, (Finset.univ : Finset (Fin m)).val.map (aχ γ) = W γ)
    (mα : ∀ γ, (Finset.univ : Finset (Fin a)).val.map (aα γ) = ν γ)
    (δ₁ δ₂ : Γ p → ℤ) (e0 : ∀ γ, aδ γ 0 = δ₁ γ) (e1 : ∀ γ, aδ γ 1 = δ₂ γ)
    (wid : ∀ γ, ∀ x ∈ multisetSumset (W γ) (ν γ), ∀ y ∈ multisetSumset (W γ) (ν γ), |x - y| + 4 * ((2 * a * m : ℕ) : ℤ) * m < G)
    (nod : ∀ γ, (multisetSumset (W γ) (ν γ)).Nodup) (gap : ∀ γ, (m * G : ℤ) + 2 * G < |δ₂ γ - δ₁ γ|)
    (clu : ∃ γ₁ γ₂, δ₁ γ₁ < δ₂ γ₁ ∧ δ₂ γ₂ < δ₁ γ₂) :
    IsClusteredCrystallineTuple H m G (fun z g => χ (φ z).1 g * (δs (φ z).2.1 g * α (φ z).2.2 g)) := by
  let A : Γ p → Fin (2 * a * m) → ℤ := fun γ z => aχ γ (φ z).1 + (aδ γ (φ z).2.1 + aα γ (φ z).2.2)
  let s : Γ p → Fin (2 * a * m) → ℤ := fun γ z => aχ γ (φ z).1 + aα γ (φ z).2.2
  have hA : ∀ γ z, A γ z = s γ z + aδ γ (φ z).2.1 := fun γ z => by simp only [A, s]; ring
  have memS : ∀ γ z, s γ z ∈ multisetSumset (W γ) (ν γ) := fun γ z =>
    add_mem_sumset (mχ γ ▸ Multiset.mem_map_of_mem _ (by simp)) (mα γ ▸ Multiset.mem_map_of_mem _ (by simp))
  have G0 : (0 : ℤ) ≤ G := by positivity
  have m0 : (0 : ℤ) ≤ m * G := by positivity
  have close : ∀ γ z z', |s γ z - s γ z'| < G := fun γ z z' => by
    have := wid γ _ (memS γ z) _ (memS γ z')
    have : (0 : ℤ) ≤ 4 * ((2 * a * m : ℕ) : ℤ) * m := by positivity
    linarith
  have dδ : ∀ γ (j : Fin 2), aδ γ j = if j = 0 then δ₁ γ else δ₂ γ := fun γ j => by
    fin_cases j
    · simp [e0]
    · simp [e1]
  have injS : ∀ γ z z', s γ z = s γ z' → (φ z).1 = (φ z').1 ∧ (φ z).2.2 = (φ z').2.2 := fun γ z z' h => by
    have nd : ((Finset.univ : Finset (Fin m × Fin a)).val.map fun x => aχ γ x.1 + aα γ x.2).Nodup := by
      rw [map_prod_add, mχ, mα]
      exact nod γ
    have := Multiset.inj_on_of_nodup_map nd ((φ z).1, (φ z).2.2) (by simp) ((φ z').1, (φ z').2.2) (by simp) h
    simp only [Prod.mk.injEq] at this
    exact this
  have sep : ∀ γ z z', (φ z).2.1 = 0 → (φ z').2.1 = 1 →
      (δ₁ γ < δ₂ γ → A γ z + m * G < A γ z') ∧ (δ₂ γ < δ₁ γ → A γ z' + m * G < A γ z) := fun γ z z' h h' => by
    have c1 := close γ z z'
    have g := gap γ
    rw [hA, hA, dδ, dδ, h, h']
    simp only [if_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false]
    rw [abs_lt] at c1
    constructor
    · intro hlt
      rw [abs_of_pos (by linarith)] at g
      linarith
    · intro hlt
      rw [abs_of_neg (by linarith)] at g
      linarith
  have δne : ∀ γ, δ₁ γ ≠ δ₂ γ := fun γ h => by
    have := gap γ
    rw [h, sub_self, abs_zero] at this
    linarith
  have o1 : ∀ j : Fin 2, j ≠ 0 → j = 1 := by decide
  have o2 : ∀ j j' : Fin 2, (j = 0 ↔ j' = 0) → j = j' := by decide
  have o3 : ∀ j j' : Fin 2, (j = 1 ↔ j' = 1) → j = j' := by decide
  have widA : ∀ γ x y, (φ x).2.1 = (φ y).2.1 → |A γ x - A γ y| + 4 * ((2 * a * m : ℕ) : ℤ) * m < G :=
    fun γ x y h => by
      rw [hA, hA, h, show s γ x + aδ γ (φ y).2.1 - (s γ y + aδ γ (φ y).2.1) = s γ x - s γ y by ring]
      exact wid γ _ (memS γ x) _ (memS γ y)
  refine ⟨A, characterFamily_mul_three hL hχ hδ hα φ, PhiModuleTheory.P.PermutationAlignment.chr_int (characterFamily_mul_three hL hχ hδ hα φ), fun γ z z' h => ?_, fun k hk hk' => ?_,
    fun γ => ?_⟩
  · by_cases hj : (φ z).2.1 = (φ z').2.1
    · have h' := h
      simp only [hA, hj] at h'
      have := injS γ z z' (by linarith)
      apply φ.injective
      exact Prod.ext this.1 (Prod.ext hj this.2)
    · exfalso
      have h' : A γ z = A γ z' := h
      rcases fin2_eq hj with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · have := sep γ z z' h0 h1
        rcases lt_or_gt_of_ne (δne γ) with hl | hl
        · linarith [this.1 hl]
        · linarith [this.2 hl]
      · have := sep γ z' z h0 h1
        rcases lt_or_gt_of_ne (δne γ) with hl | hl
        · linarith [this.1 hl]
        · linarith [this.2 hl]
  · have hpos : 0 < 2 * a * m := by omega
    have ha : 0 < a := Nat.pos_of_ne_zero fun h => by simp [h] at hpos
    have hm : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hpos
    obtain ⟨γ₁, γ₂, c₁, c₂⟩ := clu
    have tc : TwoClusterSumset.TwoCl A (fun z => (φ z).2.1 = 0) :=
      ⟨⟨φ.symm (⟨0, hm⟩, (0, ⟨0, ha⟩)), by simp⟩, ⟨φ.symm (⟨0, hm⟩, (1, ⟨0, ha⟩)), by simp⟩, γ₁, γ₂,
        fun x y hx hy => by linarith [(sep γ₁ x y hx (o1 _ hy)).1 c₁],
        fun x y hx hy => by linarith [(sep γ₂ x y hx (o1 _ hy)).2 c₂]⟩
    intro hb
    rcases (break_iff_of_twoClusters tc k).1 hb with h | h <;> omega
  · by_cases hlt : δ₁ γ < δ₂ γ
    · refine ⟨clusterIndices₂ φ 0, two_mul_card_clus φ 0, fun x y hxy => ?_, fun x hx y hy => ?_⟩
      · rw [mem_clus_iff, mem_clus_iff] at hxy
        exact widA γ x y (o2 _ _ hxy)
      · rw [mem_clus_iff] at hx hy
        exact (sep γ x y hx (o1 _ hy)).1 hlt
    · have hlt' : δ₂ γ < δ₁ γ := lt_of_le_of_ne (not_lt.1 hlt) (δne γ).symm
      refine ⟨clusterIndices₂ φ 1, two_mul_card_clus φ 1, fun x y hxy => ?_, fun x hx y hy => ?_⟩
      · rw [mem_clus_iff, mem_clus_iff] at hxy
        exact widA γ x y (o3 _ _ hxy)
      · rw [mem_clus_iff] at hx hy
        have hy0 : (φ y).2.1 = 0 := by
          by_contra h
          exact hy (o1 _ h)
        exact (sep γ y x hy0 hx).2 hlt'

end
end ClusterIndices
end SemistableCompatibility
end
section

open scoped Matrix Classical
open PadicHodge PolarisedDeformation

namespace SemistableCompatibility
namespace TwistReindexEntries
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open KroneckerProductRank RestrictedTypeWeight TensorRepresentationFamily PhiModuleTheory.G.BlockMatrixSucc ConjugationStepCharacters TwoClusterSumset BlockIntegralRelation TensorReindexEntries TwistHodgeTateWeights

def reindexBlockPairs (I : Type) (m N : ℕ) : I × ((Fin m × Fin 2) × Fin N) ≃ ((I × Fin N) × Fin m) × Fin 2 where
  toFun x := (((x.1, x.2.2), x.2.1.1), x.2.1.2)
  invFun y := (y.1.1.1, ((y.1.2, y.2), y.1.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

def tensorBlockNumbering {I : Type} {m N M₂ : ℕ} (g₂ : Fin M₂ ≃ Fin m × Fin 2) (eB : Fin m ≃ I × Fin N) :
    I × Fin (M₂ * N) ≃ Fin (m * m * 2) :=
  (((Equiv.refl _).prodCongr (finProdFinEquiv.symm.trans (g₂.prodCongr (Equiv.refl _)))).trans (reindexBlockPairs I m N)).trans
    ((((eB.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv).prodCongr (Equiv.refl _)).trans finProdFinEquiv)

def tensorBlockIndexEquiv {I : Type} {K m N M₂ : ℕ} (EQ : Fin K ≃ I × Fin (M₂ * N)) (g₂ : Fin M₂ ≃ Fin m × Fin 2)
    (eB : Fin m ≃ I × Fin N) : Fin K ≃ Fin (m * m * 2) := EQ.trans (tensorBlockNumbering g₂ eB)

theorem entry_eq_tensor_tensorBlockIndexEquiv {I : Type} [Fintype I] {K m N M₂ : ℕ} (EQ : Fin K ≃ I × Fin (M₂ * N))
    (g₂ : Fin M₂ ≃ Fin m × Fin 2) (eB : Fin m ≃ I × Fin N) (X : I → LRep p N) (u : I → ℤ)
    (c : Fin m → Γ p → (Qp p)ˣ) (δ : Fin 2 → Γ p → (Qp p)ˣ) (g : Γ p) (s t : Fin K) :
    (blkRep EQ (fun w => tensorRepRight (dgL fun z g => epsL g ^ (-u w) * (c (g₂ z).1 g * δ (g₂ z).2 g)) (X w)) g).val s t =
      (tensorRepRight (tensorRepRight (blkRep eB fun w => twL (-u w) (X w)) (dgL c)) (dgL δ) g).val
        (tensorBlockIndexEquiv EQ g₂ eB s) (tensorBlockIndexEquiv EQ g₂ eB t) := by
  let G : I × ((Fin m × Fin 2) × Fin N) ≃ Fin K :=
    ((Equiv.refl _).prodCongr ((g₂.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv)).trans EQ.symm
  obtain ⟨⟨w, ⟨i, j⟩, d⟩, rfl⟩ := G.surjective s
  obtain ⟨⟨w', ⟨i', j'⟩, d'⟩, rfl⟩ := G.surjective t
  simp only [G, tensorBlockIndexEquiv, tensorBlockNumbering, reindexBlockPairs, tR_val, kro_apply_finProdFinEquiv, diagonalRep_apply, blk_apply, tateTwist_val, Matrix.smul_apply,
    smul_eq_mul, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, id, Prod.map,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply, Equiv.coe_fn_mk, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq]
  by_cases h0 : w = w'
  · subst h0
    by_cases h1 : i = i' <;> by_cases h3 : j = j' <;> simp [h1, h3] <;> ring
  · simp [h0]

def reindexClusterTensor (m a : ℕ) : (Fin m × (Fin 2 × Fin a)) × Fin m ≃ ((Fin m × Fin m) × Fin 2) × Fin a where
  toFun x := (((x.1.1, x.2), x.1.2.1), x.1.2.2)
  invFun y := ((y.1.1.1, (y.1.2, y.2)), y.1.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def tripleTensorIndexEquiv {n₀ m a : ℕ} (φ : Fin n₀ ≃ Fin m × (Fin 2 × Fin a)) : Fin (n₀ * m) ≃ Fin (m * m * 2 * a) :=
  finProdFinEquiv.symm.trans (((φ.prodCongr (Equiv.refl _)).trans (reindexClusterTensor m a)).trans
    ((((finProdFinEquiv).prodCongr (Equiv.refl _)).trans finProdFinEquiv).prodCongr (Equiv.refl _) |>.trans
      finProdFinEquiv))

theorem entry_eq_tensor_tripleTensorIndexEquiv {n₀ m a : ℕ} (φ : Fin n₀ ≃ Fin m × (Fin 2 × Fin a)) (χ : Fin m → Γ p → (Qp p)ˣ) (C : LRep p m)
    (δ : Fin 2 → Γ p → (Qp p)ˣ) (α : Fin a → Γ p → (Qp p)ˣ) (g : Γ p) (s t : Fin (n₀ * m)) :
    (tensorRepRight (dgL fun z g => χ (φ z).1 g * (δ (φ z).2.1 g * α (φ z).2.2 g)) C g).val s t =
      (tensorRepRight (tensorRepRight (tensorRepRight (dgL χ) C) (dgL δ)) (dgL α) g).val (tripleTensorIndexEquiv φ s) (tripleTensorIndexEquiv φ t) := by
  let G : (Fin m × (Fin 2 × Fin a)) × Fin m ≃ Fin (n₀ * m) := (φ.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  obtain ⟨⟨⟨l, j, k⟩, i⟩, rfl⟩ := G.surjective s
  obtain ⟨⟨⟨l', j', k'⟩, i'⟩, rfl⟩ := G.surjective t
  simp only [G, tripleTensorIndexEquiv, reindexClusterTensor, tR_val, kro_apply_finProdFinEquiv, diagonalRep_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    id, Prod.map, Equiv.symm_apply_apply, Equiv.apply_symm_apply, Equiv.coe_fn_mk, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq]
  by_cases h1 : l = l' <;> by_cases h2 : j = j' <;> by_cases h3 : k = k' <;> simp [h1, h2, h3] <;> ring

theorem charTwist_val_apply {N : ℕ} (θ : Γ p → (Qp p)ˣ) (X : LRep p N) (g : Γ p) (a b : Fin N) :
    (SemistableCompatibility.I.twL θ X g).val a b = (θ g : Qp p) * (X g).val a b := by
  simp [SemistableCompatibility.I.twL, Units.smul_def, Matrix.smul_apply]

theorem entry_eq_blkRep_tensor_diagonal {I I₂ : Type} [Fintype I] [Fintype I₂] {K N M₂ : ℕ} {H : Set (Γ p)}
    (e : Fin K ≃ (I × I₂) × Fin N) (EQ : Fin K ≃ I × Fin (M₂ * N)) (f : Fin M₂ ≃ I₂) (X : I → LRep p N)
    (θ : I → I₂ → Γ p → (Qp p)ˣ) (ρ : LRep p K)
    (h : IsBlk H e (fun x => SemistableCompatibility.I.twL (θ x.1 x.2) (X x.1)) ρ) :
    ∀ g ∈ H, ∀ s t, (ρ g).val s t =
      (blkRep EQ (fun i => tensorRepRight (dgL fun z => θ i (f z)) (X i)) g).val ((e.trans (blockPairIndexEquiv EQ f).symm) s)
        ((e.trans (blockPairIndexEquiv EQ f).symm) t) := fun g hg s t => by
  rw [h g hg, entry_eq_ite_blockPairIndexEquiv]
  simp [charTwist_val_apply]

end
end TwistReindexEntries
end SemistableCompatibility
end
section

open scoped Matrix Classical
open PadicHodge PolarisedDeformation

namespace SemistableCompatibility
namespace GridWeightRelation
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open KroneckerProductRank RestrictedTypeWeight TensorRepresentationFamily PhiModuleTheory.G.BlockMatrixSucc ConjugationStepCharacters TwoClusterSumset BlockIntegralRelation TwistHodgeTateWeights TensorPermutationLattice

theorem map_fin2' (f : Fin 2 → ℤ) : (Finset.univ : Finset (Fin 2)).val.map f = {f 0, f 1} := rfl

theorem grid_wt {m G : ℕ} (hG : 0 < G) {b : Fin m → ℤ}
    (mc : (Finset.univ : Finset (Fin m)).val.map b = (Multiset.range m).map fun i => ((i * G : ℕ) : ℤ)) :
    Function.Injective b ∧ ∀ i, 0 ≤ b i ∧ b i < m * G := by
  refine ⟨inj_of_nodup ?_, fun i => ?_⟩
  · rw [mc]
    refine (Multiset.nodup_range m).map fun x y h => ?_
    have h' : x * G = y * G := by exact_mod_cast h
    exact Nat.eq_of_mul_eq_mul_right hG h'
  · have hm : b i ∈ (Multiset.range m).map fun i => ((i * G : ℕ) : ℤ) :=
      mc ▸ Multiset.mem_map_of_mem _ (by simp)
    obtain ⟨k, hk, e⟩ := Multiset.mem_map.1 hm
    rw [Multiset.mem_range] at hk
    rw [← e]
    constructor
    · positivity
    · have : k * G < m * G := Nat.mul_lt_mul_of_pos_right hk hG
      exact_mod_cast this

theorem relK (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) (hR : T.OrbitConnectedBasicLaws p) (hR3 : T.RelationConjugationSumLaws p)
    (hB : T.FiniteDirectSumLaws p) (hPD : PhiModuleTheory.P.PDp p) {I : Type} [Fintype I] {N m M₂ Kn G : ℕ} {K : Subgroup (Γ p)}
    (ho : IsOpen (K : Set (Γ p))) (EQ : Fin Kn ≃ I × Fin (M₂ * N)) (g₂ : Fin M₂ ≃ Fin m × Fin 2)
    (X : I → LRep p N) (JX : I → Matrix (Fin N) (Fin N) ℤ) (u : I → ℤ)
    (hX : ∀ w, SSt K (X w) ∧ IsIntegralRepOn K (X w) ∧ TyL (JX w) K (X w))
    {c : Fin m → Γ p → (Qp p)ˣ} {ac : Γ p → Fin m → ℤ} (hc : PhiModuleTheory.P.Chr K c ac)
    (mc : ∀ γ, (Finset.univ : Finset (Fin m)).val.map (ac γ) = (Multiset.range m).map fun i => ((i * G : ℕ) : ℤ))
    (hG : 0 < G) (hm : 0 < m) {δs : Fin 2 → Γ p → (Qp p)ˣ} {aδ : Γ p → Fin 2 → ℤ} (hδ : PhiModuleTheory.P.Chr K δs aδ)
    (δ₁ δ₂ : Γ p → ℤ) (e0 : ∀ γ, aδ γ 0 = δ₁ γ) (e1 : ∀ γ, aδ γ 1 = δ₂ γ)
    (gap : ∀ γ, (m * G : ℤ) + 2 * G < |δ₂ γ - δ₁ γ|) (clu : ∃ γ₁ γ₂, δ₁ γ₁ < δ₂ γ₁ ∧ δ₂ γ₂ < δ₁ γ₂)
    {θ : I → Fin M₂ → Γ p → (Qp p)ˣ} {aθ : I → Γ p → Fin M₂ → ℤ} (hθ : ∀ w, PhiModuleTheory.P.Chr K (θ w) (aθ w))
    (cθ : ∀ w, ∃ P : Fin M₂ → Prop, TwoClusterSumset.TwoCl (aθ w) P)
    (wθ : ∀ w γ, (Finset.univ : Finset (Fin M₂)).val.map (aθ w γ) = (grid m G (δ₁ γ) (δ₂ γ)).map (· + u w)) :
    ∃ JT, SSt K (blkRep EQ fun w => tensorRepRight (dgL fun z g => epsL g ^ (-u w) * (c (g₂ z).1 g * δs (g₂ z).2 g)) (X w)) ∧
      IsIntegralRepOn K (blkRep EQ fun w => tensorRepRight (dgL fun z g => epsL g ^ (-u w) * (c (g₂ z).1 g * δs (g₂ z).2 g)) (X w)) ∧
      TyL JT K (blkRep EQ fun w => tensorRepRight (dgL fun z g => epsL g ^ (-u w) * (c (g₂ z).1 g * δs (g₂ z).2 g)) (X w)) ∧
      OrbitConnected JT (blkRep EQ fun w => tensorRepRight (dgL fun z g => epsL g ^ (-u w) * (c (g₂ z).1 g * δs (g₂ z).2 g)) (X w))
        (blkRep EQ fun w => tensorRepRight (dgL (θ w)) (X w)) := by
  have hW := PadicHodge.weilDeligneProperties_holds p
  let κ : I → Fin M₂ → Γ p → (Qp p)ˣ := fun w z g => epsL g ^ (-u w) * (c (g₂ z).1 g * δs (g₂ z).2 g)
  let aκ : I → Γ p → Fin M₂ → ℤ := fun w γ z => (ac γ (g₂ z).1 + aδ γ (g₂ z).2) + u w
  have Cκ : ∀ w, PhiModuleTheory.P.Chr K (κ w) (aκ w) := fun w => PhiModuleTheory.P.PermutationAlignment.chr_tw (chr_mul_prod_index hL hc hδ g₂) (u w)
  have gw := fun γ => grid_wt hG (mc γ)
  have G0 : (0 : ℤ) ≤ G := by positivity
  have o1 : ∀ j : Fin 2, ¬ j = 0 → j = 1 := by decide
  have o : ∀ j j' : Fin 2, j ≠ j' → (j = 1 ∧ j' = 0) ∨ (j = 0 ∧ j' = 1) := by decide
  have eqκ : ∀ w γ, (Finset.univ : Finset (Fin M₂)).val.map (aκ w γ) =
      (Finset.univ : Finset (Fin M₂)).val.map (aθ w γ) := fun w γ => by
    have e : (Finset.univ : Finset (Fin M₂)).val.map (aκ w γ) =
        ((Finset.univ : Finset (Fin M₂)).val.map fun z => ac γ (g₂ z).1 + aδ γ (g₂ z).2).map (· + u w) := by
      rw [Multiset.map_map]
      rfl
    rw [e, map2, mc γ, map_fin2', e0, e1, wθ]
    rfl
  have injκ : ∀ w γ, Function.Injective (aκ w γ) := fun w γ z z' h => by
    have h' : ac γ (g₂ z).1 + aδ γ (g₂ z).2 = ac γ (g₂ z').1 + aδ γ (g₂ z').2 := by
      have h2 : ac γ (g₂ z).1 + aδ γ (g₂ z).2 + u w = ac γ (g₂ z').1 + aδ γ (g₂ z').2 + u w := h
      linarith
    apply g₂.injective
    by_cases hj : (g₂ z).2 = (g₂ z').2
    · rw [hj] at h'
      exact Prod.ext ((gw γ).1 (by linarith)) hj
    · exfalso
      obtain ⟨b1, b2⟩ := (gw γ).2 (g₂ z).1
      obtain ⟨b3, b4⟩ := (gw γ).2 (g₂ z').1
      have g := gap γ
      have hd : |aδ γ (g₂ z).2 - aδ γ (g₂ z').2| = |δ₂ γ - δ₁ γ| := by
        rcases o _ _ hj with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · rw [a1, a2, e0, e1]
        · rw [a1, a2, e0, e1, abs_sub_comm]
      have e : aδ γ (g₂ z).2 - aδ γ (g₂ z').2 = ac γ (g₂ z').1 - ac γ (g₂ z).1 := by linarith
      rw [e] at hd
      have : |ac γ (g₂ z').1 - ac γ (g₂ z).1| < m * G := abs_lt.2 ⟨by linarith, by linarith⟩
      linarith
  have clκ : ∀ w, TwoClusterSumset.TwoCl (aκ w) (fun z => (g₂ z).2 = 0) := fun w => by
    obtain ⟨γ₁, γ₂, c₁, c₂⟩ := clu
    refine ⟨⟨g₂.symm (⟨0, hm⟩, 0), by simp⟩, ⟨g₂.symm (⟨0, hm⟩, 1), by simp⟩, γ₁, γ₂, fun x y hx hy => ?_,
      fun x y hx hy => ?_⟩
    · show ac γ₁ (g₂ x).1 + aδ γ₁ (g₂ x).2 + u w < ac γ₁ (g₂ y).1 + aδ γ₁ (g₂ y).2 + u w
      rw [hx, o1 _ hy, e0, e1]
      have g := gap γ₁
      rw [abs_of_pos (by linarith)] at g
      obtain ⟨b1, b2⟩ := (gw γ₁).2 (g₂ x).1
      obtain ⟨b3, b4⟩ := (gw γ₁).2 (g₂ y).1
      linarith
    · show ac γ₂ (g₂ y).1 + aδ γ₂ (g₂ y).2 + u w < ac γ₂ (g₂ x).1 + aδ γ₂ (g₂ x).2 + u w
      rw [hx, o1 _ hy, e0, e1]
      have g := gap γ₂
      rw [abs_of_neg (by linarith)] at g
      obtain ⟨b1, b2⟩ := (gw γ₂).2 (g₂ x).1
      obtain ⟨b3, b4⟩ := (gw γ₂).2 (g₂ y).1
      linarith
  have pdκ : ∀ w, PadicHodge.Rel (dgL (κ w)) (dgL (θ w)) := fun w => by
    obtain ⟨P, hP⟩ := cθ w
    exact rel_diagonalRep_of_twoClusters hPD (Cκ w) (hθ w) (injκ w) (eqκ w) (clκ w) hP
  have sdg : ∀ {n : ℕ} {χ' : Fin n → Γ p → (Qp p)ˣ} {a' : Γ p → Fin n → ℤ}, PhiModuleTheory.P.Chr K χ' a' →
      SSt K (dgL χ') ∧ TyL 0 K (dgL χ') ∧ IsIntegralRepOn K (dgL χ') := fun h =>
    ⟨(semistable_and_type_zero_of_crystalline hN hW hD (crystalline_diagonalRep hL ho h)).1, (semistable_and_type_zero_of_crystalline hN hW hD (crystalline_diagonalRep hL ho h)).2, PhiModuleTheory.P.PermutationAlignment.chr_int h⟩
  have nb : ∀ {χ' : Fin M₂ → Γ p → (Qp p)ˣ} {a' : Γ p → Fin M₂ → ℤ} (w : I),
      PhiModuleTheory.P.Chr K χ' a' → SSt K (tensorRepRight (dgL χ') (X w)) ∧ IsIntegralRepOn K (tensorRepRight (dgL χ') (X w)) ∧
        TyL (reindexedKronecker₂ 0 1 + reindexedKronecker₂ 1 (JX w)) K (tensorRepRight (dgL χ') (X w)) := fun w h => by
    obtain ⟨s1, t1, i1⟩ := sdg h
    have T := semistable_and_type_tensorRepRight hL hN hD ho le_rfl (hX w).1 (hX w).2.2 s1 t1
    exact ⟨T.1, fun g hg a b => norm_kro_le_one (i1 g hg) (fun a b => (hX w).2.1 g hg a b) a b, T.2⟩
  obtain ⟨JT, tJT, rJT⟩ := blk_rel hL hD hR3 hB EQ ho (ρ := fun w => tensorRepRight (dgL (κ w)) (X w))
    (ρ' := fun w => tensorRepRight (dgL (θ w)) (X w)) (Jb := fun w => reindexedKronecker₂ 0 1 + reindexedKronecker₂ 1 (JX w))
    (fun w => nb w (Cκ w)) (fun w => nb w (hθ w)) fun w =>
      TensorRepresentationFamily.tens hL hN hD (hX w).1 (hX w).2.1 (hX w).2.2 (fun g _ => rfl) (fun g _ => rfl) (hR.cris _ _ _ (pdκ w))
  exact ⟨JT, (hB I Kn (M₂ * N) K EQ _ _ ho (isBlk_blkRep EQ _ _)).1 fun w => (nb w (Cκ w)).1,
    int_blk EQ fun w => (nb w (Cκ w)).2.1, tJT, rJT⟩

end
end GridWeightRelation
end SemistableCompatibility
end
section

open scoped Matrix Classical
open PadicHodge PolarisedDeformation

namespace SemistableCompatibility
namespace TensorLatticeRelation
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open KroneckerProductRank RestrictedTypeWeight TensorRepresentationFamily PhiModuleTheory.G.BlockMatrixSucc ConjugationStepCharacters TwoClusterSumset BlockIntegralRelation TensorReindexEntries TwistHodgeTateWeights TensorPermutationLattice TwistReindexEntries GridWeightRelation

theorem relV (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) (hR : T.OrbitConnectedBasicLaws p) (hR3 : T.RelationConjugationSumLaws p)
    (hB : T.FiniteDirectSumLaws p) (hPD : PhiModuleTheory.P.PDp p) {I I₂ : Type} [Fintype I] [Fintype I₂] {N m a G : ℕ}
    {K H' : Subgroup (Γ p)} (ho : IsOpen (K : Set (Γ p))) (le : K ≤ H')
    (EQ : Fin (Fintype.card (I × I₂) * N) ≃ I × Fin (Fintype.card I₂ * N)) (g₂ : Fin (Fintype.card I₂) ≃ Fin m × Fin 2)
    (X : I → LRep p N) (JX : I → Matrix (Fin N) (Fin N) ℤ) (u : I → ℤ)
    (hX : ∀ w, SSt K (X w) ∧ IsIntegralRepOn K (X w) ∧ TyL (JX w) K (X w))
    {c : Fin m → Γ p → (Qp p)ˣ} {ac : Γ p → Fin m → ℤ} (hc : PhiModuleTheory.P.Chr K c ac)
    (mc : ∀ γ, (Finset.univ : Finset (Fin m)).val.map (ac γ) = (Multiset.range m).map fun i => ((i * G : ℕ) : ℤ))
    (hG : 0 < G) (hm : 0 < m) {δs : Fin 2 → Γ p → (Qp p)ˣ} {aδ : Γ p → Fin 2 → ℤ} (hδ : PhiModuleTheory.P.Chr K δs aδ)
    (δ₁ δ₂ : Γ p → ℤ) (e0 : ∀ γ, aδ γ 0 = δ₁ γ) (e1 : ∀ γ, aδ γ 1 = δ₂ γ)
    (gap : ∀ γ, (m * G : ℤ) + 2 * G < |δ₂ γ - δ₁ γ|) (clu : ∃ γ₁ γ₂, δ₁ γ₁ < δ₂ γ₁ ∧ δ₂ γ₂ < δ₁ γ₂)
    (θ : I → I₂ → Γ p → (Qp p)ˣ) (aθ : I → I₂ → Γ p → ℤ) (hθ : ∀ w, CrystallineCharacterClusters H' (θ w) (aθ w))
    (wθ : ∀ w γ, Finset.univ.val.map (fun y => aθ w y γ) = (grid m G (δ₁ γ) (δ₂ γ)).map (· + u w))
    {α : Fin a → Γ p → (Qp p)ˣ} {aα : Γ p → Fin a → ℤ} (hα : PhiModuleTheory.P.Chr K α aα) (A : LRep p a)
    (hA : SSt K A ∧ IsIntegralRepOn K A ∧ TyL 0 K A) (relA : OrbitConnected 0 A (dgL α))
    (e : Fin (Fintype.card (I × I₂) * N) ≃ (I × I₂) × Fin N) (ρ : LRep p (Fintype.card (I × I₂) * N))
    (R : LRep p (Fintype.card (I × I₂) * N * a))
    (hρ : IsBlk (K : Set (Γ p)) e (fun x => SemistableCompatibility.I.twL (θ x.1 x.2) (X x.1)) ρ) (hRt : IsTensorOn (K : Set (Γ p)) ρ A R) :
    ∃ Jv, SSt K (tensorRepRight (blkRep EQ fun w => tensorRepRight (dgL fun z g => epsL g ^ (-u w) * (c (g₂ z).1 g * δs (g₂ z).2 g))
        (X w)) (dgL α)) ∧
      IsIntegralRepOn K (tensorRepRight (blkRep EQ fun w => tensorRepRight (dgL fun z g => epsL g ^ (-u w) * (c (g₂ z).1 g * δs (g₂ z).2 g))
        (X w)) (dgL α)) ∧
      TyL Jv K (tensorRepRight (blkRep EQ fun w => tensorRepRight (dgL fun z g => epsL g ^ (-u w) * (c (g₂ z).1 g * δs (g₂ z).2 g))
        (X w)) (dgL α)) ∧
      OrbitConnected Jv (tensorRepRight (blkRep EQ fun w => tensorRepRight (dgL fun z g => epsL g ^ (-u w) * (c (g₂ z).1 g * δs (g₂ z).2 g))
        (X w)) (dgL α)) R := by
  have hW := PadicHodge.weilDeligneProperties_holds p
  let f : Fin (Fintype.card I₂) ≃ I₂ := (Fintype.equivFin I₂).symm
  obtain ⟨JT, sK, iK, tK, rK⟩ := relK hL hN hD hR hR3 hB hPD ho EQ g₂ X JX u hX hc mc hG hm hδ δ₁ δ₂ e0 e1 gap clu
    (θ := fun w z => θ w (f z)) (aθ := fun w γ z => aθ w (f z) γ)
    (fun w => chr_mono hL (chr_of_cl f (hθ w)) ho le) (fun w => twoCl_of f (hθ w))
    (fun w γ => by rw [map_equiv f (fun y => aθ w y γ)]; exact wθ w γ)
  obtain ⟨Hθ, -, sθ, tθ, iθ, -⟩ := relWt hL hN sK tK iK rK
  have rρ := rel_of_perm_basis hL sθ tθ iθ ho (e.trans (blockPairIndexEquiv EQ f).symm) (entry_eq_blkRep_tensor_diagonal e EQ f X θ ρ hρ)
  have sα := (semistable_and_type_zero_of_crystalline hN hW hD (crystalline_diagonalRep hL ho hα))
  have iα := PhiModuleTheory.P.PermutationAlignment.chr_int hα
  have r1 := TensorRepresentationFamily.tens hL hN hD hA.1 hA.2.1 hA.2.2 (τ := tensorRepRight (blkRep EQ fun w => tensorRepRight (dgL fun z g =>
    epsL g ^ (-u w) * (c (g₂ z).1 g * δs (g₂ z).2 g)) (X w)) A) (τ' := tensorRepRight ρ A) (fun g _ => rfl) (fun g _ => rfl)
    (rK.trans rρ)
  have r0 := LeftTensorSemistableChain.tens hL hN hD sK iK tK (τ := tensorRepRight (blkRep EQ fun w => tensorRepRight (dgL fun z g =>
    epsL g ^ (-u w) * (c (g₂ z).1 g * δs (g₂ z).2 g)) (X w)) (dgL α)) (τ' := tensorRepRight (blkRep EQ fun w =>
    tensorRepRight (dgL fun z g => epsL g ^ (-u w) * (c (g₂ z).1 g * δs (g₂ z).2 g)) (X w)) A) (fun g _ => rfl)
    (fun g _ => rfl) (RestrictedTypeWeight.symm hL relA)
  have T0 := semistable_and_type_tensorRepRight hL hN hD ho le_rfl sα.1 sα.2 sK tK
  have i0 : IsIntegralRepOn K (tensorRepRight (blkRep EQ fun w => tensorRepRight (dgL fun z g => epsL g ^ (-u w) * (c (g₂ z).1 g *
      δs (g₂ z).2 g)) (X w)) (dgL α)) := fun g hg i j => norm_kro_le_one (iK g hg) (iα g hg) i j
  obtain ⟨H₁, le₁, s₁, t₁, i₁, -⟩ := relWt hL hN T0.1 T0.2 i0 (r0.trans r1)
  refine ⟨_, T0.1, i0, T0.2, hR3.eq _ _ H₁ _ _ R s₁.1.1 (r0.trans r1) s₁ t₁ i₁ fun g hg => ?_⟩
  exact Units.ext (hRt g (le₁ hg))

end
end TensorLatticeRelation
end SemistableCompatibility
end
section

open scoped Matrix Classical
open PadicHodge PolarisedDeformation

namespace SemistableCompatibility
namespace LocalPairSide
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open KroneckerProductRank RestrictedTypeWeight TensorRepresentationFamily PhiModuleTheory.G.BlockMatrixSucc ConjugationStepCharacters TwoClusterSumset BlockIntegralRelation TensorReindexEntries TwistHodgeTateWeights TensorPermutationLattice TwistReindexEntries GridWeightRelation TensorLatticeRelation

theorem side (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) (hR : T.OrbitConnectedBasicLaws p) (hR3 : T.RelationConjugationSumLaws p)
    (hB : T.FiniteDirectSumLaws p) (hPD : PhiModuleTheory.P.PDp p) {I I₂ : Type} [Fintype I] [Fintype I₂] {N m a G : ℕ}
    {K H' : Subgroup (Γ p)} (ho : IsOpen (K : Set (Γ p))) (le : K ≤ H') (hI₂ : Fintype.card I₂ = m * 2)
    (eB : Fin m ≃ I × Fin N) (X : I → LRep p N) (JX : I → Matrix (Fin N) (Fin N) ℤ) (u : I → ℤ)
    (hX : ∀ w, SSt K (X w) ∧ IsIntegralRepOn K (X w) ∧ TyL (JX w) K (X w))
    {c : Fin m → Γ p → (Qp p)ˣ} {ac : Γ p → Fin m → ℤ} (hc : PhiModuleTheory.P.Chr K c ac)
    (mc : ∀ γ, (Finset.univ : Finset (Fin m)).val.map (ac γ) = (Multiset.range m).map fun i => ((i * G : ℕ) : ℤ))
    (hG : 0 < G) (hm : 0 < m) {δs : Fin 2 → Γ p → (Qp p)ˣ} {aδ : Γ p → Fin 2 → ℤ} (hδ : PhiModuleTheory.P.Chr K δs aδ)
    (δ₁ δ₂ : Γ p → ℤ) (e0 : ∀ γ, aδ γ 0 = δ₁ γ) (e1 : ∀ γ, aδ γ 1 = δ₂ γ)
    (gap : ∀ γ, (m * G : ℤ) + 2 * G < |δ₂ γ - δ₁ γ|) (clu : ∃ γ₁ γ₂, δ₁ γ₁ < δ₂ γ₁ ∧ δ₂ γ₂ < δ₁ γ₂)
    (θ : I → I₂ → Γ p → (Qp p)ˣ) (aθ : I → I₂ → Γ p → ℤ) (hθ : ∀ w, CrystallineCharacterClusters H' (θ w) (aθ w))
    (wθ : ∀ w γ, Finset.univ.val.map (fun y => aθ w y γ) = (grid m G (δ₁ γ) (δ₂ γ)).map (· + u w))
    {JB : Matrix (Fin m) (Fin m) ℤ}
    (hY : SSt K (blkRep eB fun w => twL (-u w) (X w)) ∧ IsIntegralRepOn K (blkRep eB fun w => twL (-u w) (X w)) ∧
      TyL JB K (blkRep eB fun w => twL (-u w) (X w)))
    {χY : Fin m → Γ p → (Qp p)ˣ} {aχ : Γ p → Fin m → ℤ} (hχ : PhiModuleTheory.P.Chr K χY aχ) {C : LRep p m}
    {Jc : Matrix (Fin m) (Fin m) ℤ} (hC : SSt K C ∧ IsIntegralRepOn K C ∧ TyL Jc K C)
    (rel : OrbitConnected (reindexedKronecker₂ JB 1) (tensorRepRight (blkRep eB fun w => twL (-u w) (X w)) (dgL c)) (tensorRepRight (dgL χY) C))
    {α : Fin a → Γ p → (Qp p)ˣ} {aα : Γ p → Fin a → ℤ} (hα : PhiModuleTheory.P.Chr K α aα) (A : LRep p a)
    (hA : SSt K A ∧ IsIntegralRepOn K A ∧ TyL 0 K A) (relA : OrbitConnected 0 A (dgL α))
    (e : Fin (Fintype.card (I × I₂) * N) ≃ (I × I₂) × Fin N) (ρ : LRep p (Fintype.card (I × I₂) * N))
    (R : LRep p (Fintype.card (I × I₂) * N * a))
    (hρ : IsBlk (K : Set (Γ p)) e (fun x => SemistableCompatibility.I.twL (θ x.1 x.2) (X x.1)) ρ) (hRt : IsTensorOn (K : Set (Γ p)) ρ A R)
    (φ : Fin (2 * a * m) ≃ Fin m × (Fin 2 × Fin a)) (h : Fintype.card (I × I₂) * N * a = 2 * a * m * m)
    (τ : LRep p (2 * a * m * m))
    (hτ : IsTensorOn Set.univ (dgL fun z g => χY (φ z).1 g * (δs (φ z).2.1 g * α (φ z).2.2 g)) C τ) :
    OrbitConnected (reindexedKronecker₂ 1 Jc) (h ▸ R) τ := by
  have hW := PadicHodge.weilDeligneProperties_holds p
  let g₂ : Fin (Fintype.card I₂) ≃ Fin m × Fin 2 := Fintype.equivOfCardEq (by simp [hI₂])
  let EQ : Fin (Fintype.card (I × I₂) * N) ≃ I × Fin (Fintype.card I₂ * N) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, mul_assoc])
  obtain ⟨Jv, sV, iV, tV, rV⟩ := relV hL hN hD hR hR3 hB hPD ho le EQ g₂ X JX u hX hc mc hG hm hδ δ₁ δ₂ e0 e1
    gap clu θ aθ hθ wθ hα A hA relA e ρ R hρ hRt
  have sdg : ∀ {n : ℕ} {χ' : Fin n → Γ p → (Qp p)ˣ} {a' : Γ p → Fin n → ℤ}, PhiModuleTheory.P.Chr K χ' a' →
      SSt K (dgL χ') ∧ TyL 0 K (dgL χ') ∧ IsIntegralRepOn K (dgL χ') := fun h =>
    ⟨(semistable_and_type_zero_of_crystalline hN hW hD (crystalline_diagonalRep hL ho h)).1, (semistable_and_type_zero_of_crystalline hN hW hD (crystalline_diagonalRep hL ho h)).2, PhiModuleTheory.P.PermutationAlignment.chr_int h⟩
  obtain ⟨sc, tc, ic⟩ := sdg hc
  obtain ⟨sδ, tδ, iδ⟩ := sdg hδ
  obtain ⟨sα, tα, iα⟩ := sdg hα
  have q1 := TensorRepresentationFamily.tens hL hN hD sδ iδ tδ (τ := tensorRepRight (tensorRepRight (blkRep eB fun w => twL (-u w) (X w)) (dgL c)) (dgL δs))
    (τ' := tensorRepRight (tensorRepRight (dgL χY) C) (dgL δs)) (fun g _ => rfl) (fun g _ => rfl) rel
  have q2 := TensorRepresentationFamily.tens hL hN hD sα iα tα
    (τ := tensorRepRight (tensorRepRight (tensorRepRight (blkRep eB fun w => twL (-u w) (X w)) (dgL c)) (dgL δs)) (dgL α))
    (τ' := tensorRepRight (tensorRepRight (tensorRepRight (dgL χY) C) (dgL δs)) (dgL α)) (fun g _ => rfl) (fun g _ => rfl) q1
  simp only [kronecker_zero_right₂, add_zero] at q2
  have T1 := semistable_and_type_tensorRepRight hL hN hD ho le_rfl sc tc hY.1 hY.2.2
  have T2 := semistable_and_type_tensorRepRight hL hN hD ho le_rfl sδ tδ T1.1 T1.2
  have T3 := semistable_and_type_tensorRepRight hL hN hD ho le_rfl sα tα T2.1 T2.2
  simp only [kronecker_zero_right₂, add_zero] at T3
  have i3 : IsIntegralRepOn K (tensorRepRight (tensorRepRight (tensorRepRight (blkRep eB fun w => twL (-u w) (X w)) (dgL c)) (dgL δs)) (dgL α)) :=
    fun g hg i j => norm_kro_le_one (fun a b => norm_kro_le_one (fun a b => norm_kro_le_one (hY.2.1 g hg) (ic g hg) a b) (iδ g hg) a b)
      (iα g hg) i j
  obtain ⟨H₂, -, s₂, t₂, i₂, -⟩ := relWt hL hN T3.1 T3.2 i3 q2
  obtain rfl := eq_tR hτ
  obtain ⟨sf, tf, i_f⟩ := sdg (characterFamily_mul_three hL hχ hδ hα φ)
  have T4 := semistable_and_type_tensorRepRight hL hN hD ho le_rfl hC.1 hC.2.2 sf tf
  rw [AttachedMonodromyNilpotent.zero_kronecker_eq_zero, zero_add] at T4
  have i4 : IsIntegralRepOn K (tensorRepRight (dgL fun z g => χY (φ z).1 g * (δs (φ z).2.1 g * α (φ z).2.2 g)) C) :=
    fun g hg i j => norm_kro_le_one (i_f g hg) (hC.2.1 g hg) i j
  have h₂ : m * m * 2 * a = 2 * a * m * m := by ring
  have L1 := rel_of_perm_basis hL T4.1 T4.2 i4 ho (σ := h₂ ▸ tensorRepRight (tensorRepRight (tensorRepRight (dgL χY) C) (dgL δs)) (dgL α))
    ((finCongr h₂.symm).trans (tripleTensorIndexEquiv φ).symm) fun g _ s t => by
      rw [cast_val, entry_eq_tensor_tripleTensorIndexEquiv]
      simp
  have N1 := nice_rel hL hN ⟨K, T4.1, T4.2, i4⟩ L1
  obtain ⟨J2, tJ2, rJ2⟩ := exists_type_rel_of_reindex hL hN h₂.symm (finCongr h₂.symm) s₂ t₂ i₂ (RestrictedTypeWeight.symm hL q2) ho
    (σ := h₂ ▸ tensorRepRight (tensorRepRight (tensorRepRight (dgL χY) C) (dgL δs)) (dgL α))
    (σ' := h₂ ▸ tensorRepRight (tensorRepRight (tensorRepRight (blkRep eB fun w => twL (-u w) (X w)) (dgL c)) (dgL δs)) (dgL α))
    (fun g _ a b => cast_val h₂ _ g a b) (fun g _ a b => cast_val h₂ _ g a b)
  obtain ⟨L2, N2⟩ := link hD hL hN N1 (inf_open s₂.1.1 ho) tJ2 rJ2
  obtain ⟨H3, s3, t3, i3'⟩ := N2
  have L3 := rel_of_perm_basis hL s3 t3 i3' ho (σ := h ▸ tensorRepRight (blkRep EQ fun w => tensorRepRight (dgL fun z g =>
      epsL g ^ (-u w) * (c (g₂ z).1 g * δs (g₂ z).2 g)) (X w)) (dgL α))
    ((finCongr h.symm).trans ((tensorLeftReindex (tensorBlockIndexEquiv EQ g₂ eB)).trans (finCongr h₂))) fun g _ s t => by
      rw [cast_val, cast_val, tens_perm (tensorBlockIndexEquiv EQ g₂ eB) (dgL α) (entry_eq_tensor_tensorBlockIndexEquiv EQ g₂ eB X u c δs g)]
      simp
  have N3 := nice_rel hL hN ⟨H3, s3, t3, i3'⟩ L3
  obtain ⟨J4, tJ4, rJ4⟩ := exists_type_rel_of_reindex hL hN h.symm (finCongr h.symm) sV tV iV rV ho (σ' := h ▸ R)
    (fun g _ a b => cast_val h _ g a b) (fun g _ a b => cast_val h R g a b)
  obtain ⟨L4, -⟩ := link hD hL hN N3 (inf_open sV.1.1 ho) tJ4 rJ4
  exact RestrictedTypeWeight.symm hL (L1.trans (L2.trans (L3.trans L4)))

end
end LocalPairSide
end SemistableCompatibility
end
section

open scoped Matrix Classical
open PadicHodge PolarisedDeformation

namespace SemistableCompatibility.I
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open SemistableCompatibility.KroneckerProductRank SemistableCompatibility.RestrictedTypeWeight SemistableCompatibility.TensorRepresentationFamily PhiModuleTheory.G.BlockMatrixSucc SemistableCompatibility.ConjugationStepCharacters SemistableCompatibility.TwoClusterSumset SemistableCompatibility.BlockIntegralRelation SemistableCompatibility.TwistHodgeTateWeights SemistableCompatibility.TensorPermutationLattice SemistableCompatibility.ClusterIndices
  SemistableCompatibility.LocalPairSide

theorem pairLoc_of (hB2 : SemistableCompatibility.T.BaseL3 p) (hPD : PhiModuleTheory.P.PDp p) (hLPD : PadicHodge.T.LocalPotDiagonalizable p) (hR : SemistableCompatibility.T.OrbitConnectedBasicLaws p)
    (hR2 : SemistableCompatibility.T.OrbitConnectedTensorTwistLaws p) (hR3 : SemistableCompatibility.T.RelationConjugationSumLaws p) (hN : SemistableCompatibility.T.SemistableRepLaws p) (hD : SemistableCompatibility.T.WeilDeligneLaws p) (hB : SemistableCompatibility.T.FiniteDirectSumLaws p)
    (hL : PadicHodge.T.HodgeTateDeRhamProperties p) : T.PairLoc p := by
  intro N I _ H X X' J J' u hne hN0 hoH hX hrk
  have hW := PadicHodge.weilDeligneProperties_holds p
  have hm : 0 < Fintype.card I * N := Nat.mul_pos Fintype.card_pos hN0
  let eB : Fin (Fintype.card I * N) ≃ I × Fin N :=
    finProdFinEquiv.symm.trans ((Fintype.equivFin I).symm.prodCongr (Equiv.refl _))
  have sXt : ∀ {Z : I → LRep p N}, (∀ w, SSt H (Z w)) → ∀ w, SSt H (PadicHodge.twL (-u w) (Z w)) := fun h w =>
    (hL.twist N H _ (PadicHodge.twL (-u w) _) (-u w) fun g _ => tateTwist_val _ _ g).2.1 (h w)
  obtain ⟨sY, iY, JB, tY, rkB⟩ : SSt H (blkRep eB fun w => PadicHodge.twL (-u w) (X w)) ∧
      IsIntegralRepOn H (blkRep eB fun w => PadicHodge.twL (-u w) (X w)) ∧ ∃ JB, TyL JB H (blkRep eB fun w => PadicHodge.twL (-u w) (X w)) ∧
        ∀ k, rkJ JB k = ∑ w, rkJ (J w) k := by
    have BL := hB I _ N H eB _ _ hoH (isBlk_blkRep eB _ fun w => PadicHodge.twL (-u w) (X w))
    exact ⟨BL.1 (sXt fun w => (hX w).1), int_blk eB fun w => (hX w).2.1.tw _,
      BL.2.2.2.2.2 J fun w => hR2.tyw _ _ H _ _ (hX w).2.2.1⟩
  obtain ⟨sY', iY', JB', tY', rkB'⟩ : SSt H (blkRep eB fun w => PadicHodge.twL (-u w) (X' w)) ∧
      IsIntegralRepOn H (blkRep eB fun w => PadicHodge.twL (-u w) (X' w)) ∧ ∃ JB, TyL JB H (blkRep eB fun w => PadicHodge.twL (-u w) (X' w)) ∧
        ∀ k, rkJ JB k = ∑ w, rkJ (J' w) k := by
    have BL := hB I _ N H eB _ _ hoH (isBlk_blkRep eB _ fun w => PadicHodge.twL (-u w) (X' w))
    exact ⟨BL.1 (sXt fun w => (hX w).2.2.2.2.1), int_blk eB fun w => (hX w).2.2.2.2.2.1.tw _,
      BL.2.2.2.2.2 J' fun w => hR2.tyw _ _ H _ _ (hX w).2.2.2.2.2.2.1⟩
  have nB := AttachedMonodromyNilpotent.isNilpotent_of_monodromyType hD tY
  have tY'' : TyL JB H (blkRep eB fun w => PadicHodge.twL (-u w) (X' w)) :=
    RestrictedTypeWeight.monodromyType_congr_of_rank_eq hD (AttachedMonodromyNilpotent.isNilpotent_of_monodromyType hD tY') (fun k => by rw [rkB', rkB, hrk]) tY'
  obtain ⟨H₁, χ, G₀, le₁, hχ, hG⟩ := hB2 (Fin 2) _ H ![blkRep eB fun w => PadicHodge.twL (-u w) (X w),
    blkRep eB fun w => PadicHodge.twL (-u w) (X' w)] JB hm nB hoH fun k => by
      fin_cases k
      · exact ⟨sY, iY, tY⟩
      · exact ⟨sY', iY', tY''⟩
  refine ⟨max G₀ 1, fun G hG0 hGe a I₂ _ A νA H' θ aθ δ₁ δ₂ δc₁ δc₂ μ μ' e ρ B R R' le' ho' hA hμ hθ hδ cd₁ cd₂
    hI₂ waθ wid wid' nod gap clu hρ hBk hRt hRt' => ?_⟩
  obtain ⟨H₂, c, C, Jc, le₂, cc, -, wc, gC, -, rel⟩ := hG G (le_of_max_le_left hG0) hGe
  have hGp : 0 < G := lt_of_lt_of_le Nat.one_pos (le_of_max_le_right hG0)
  obtain ⟨α, HA, cα, -, rA⟩ := hLPD a H' A hA.1 hA.2.1
  have ho₁ : IsOpen (H₁ : Set (Γ p)) := (hχ 0).1.1.1
  have ho₂ : IsOpen (H₂ : Set (Γ p)) := cc.1.1
  have hoA : IsOpen (HA : Set (Γ p)) := cα.1.1
  have hoK : IsOpen ((H' ⊓ H₂ ⊓ HA : Subgroup (Γ p)) : Set (Γ p)) := (ho'.inter ho₂).inter hoA
  have lK' : H' ⊓ H₂ ⊓ HA ≤ H' := inf_le_left.trans inf_le_left
  have lK2 : H' ⊓ H₂ ⊓ HA ≤ H₂ := inf_le_left.trans inf_le_right
  have lKA : H' ⊓ H₂ ⊓ HA ≤ HA := inf_le_right
  have lK1 : H' ⊓ H₂ ⊓ HA ≤ H₁ := lK2.trans le₂
  have lKH : H' ⊓ H₂ ⊓ HA ≤ H := lK'.trans le'
  obtain ⟨ac, Cc⟩ := chr_of hL ((hL.diag _ H₂ c ho₂).1.1 cc)
  obtain ⟨aα, Cα⟩ := chr_of hL ((hL.diag a HA α hoA).1.1 cα)
  have Cχ : ∀ k, ∃ aχ, PhiModuleTheory.P.Chr H₁ (χ k) aχ := fun k => chr_of hL ((hL.diag _ H₁ (χ k) ho₁).1.1 (hχ k).1)
  choose aχ Cχ using Cχ
  let δs : Fin 2 → Γ p → (Qp p)ˣ := ![δc₁, δc₂]
  let aδ : Γ p → Fin 2 → ℤ := fun γ => ![δ₁ γ, δ₂ γ]
  have Cδ : PhiModuleTheory.P.Chr H' δs aδ := fun j => by
    fin_cases j
    · exact ⟨cd₁.1, cd₁.2.2⟩
    · exact ⟨cd₂.1, cd₂.2.2⟩
  have mc : ∀ γ, (Finset.univ : Finset (Fin (Fintype.card I * N))).val.map (ac γ) =
      (Multiset.range _).map fun i => ((i * G : ℕ) : ℤ) := fun γ => by
    rw [hodgeTateWeights_unique (hasHodgeTate_diagonalRep hL ho₂ Cc γ) (wc γ)]
    exact map_range _ fun i => ((i * G : ℕ) : ℤ)
  have rX : ∀ {Z : I → LRep p N} {JZ : I → Matrix (Fin N) (Fin N) ℤ},
      (∀ w, SSt H (Z w) ∧ IsIntegralRepOn H (Z w) ∧ TyL (JZ w) H (Z w)) →
      ∀ w, SSt (H' ⊓ H₂ ⊓ HA) (Z w) ∧ IsIntegralRepOn (H' ⊓ H₂ ⊓ HA) (Z w) ∧ TyL (JZ w) (H' ⊓ H₂ ⊓ HA) (Z w) := fun h w =>
    ⟨(localConditions_restrict_subgroup hL hoK lKH).1 (h w).1, fun g hg => (h w).2.1 g (lKH hg), (localConditions_restrict_subgroup hL hoK lKH).2.2.1 _ (h w).2.2⟩
  have rY : ∀ {Z : LRep p (Fintype.card I * N)}, SSt H Z → IsIntegralRepOn H Z → TyL JB H Z →
      SSt (H' ⊓ H₂ ⊓ HA) Z ∧ IsIntegralRepOn (H' ⊓ H₂ ⊓ HA) Z ∧ TyL JB (H' ⊓ H₂ ⊓ HA) Z := fun s i t =>
    ⟨(localConditions_restrict_subgroup hL hoK lKH).1 s, fun g hg => i g (lKH hg), (localConditions_restrict_subgroup hL hoK lKH).2.2.1 _ t⟩
  have sA := semistable_and_type_zero_of_crystalline hN hW hD hA.1
  have hAK : SSt (H' ⊓ H₂ ⊓ HA) A ∧ IsIntegralRepOn (H' ⊓ H₂ ⊓ HA) A ∧ TyL 0 (H' ⊓ H₂ ⊓ HA) A :=
    ⟨(localConditions_restrict_subgroup hL hoK lK').1 sA.1, fun g hg => hA.2.1 g (lK' hg), (localConditions_restrict_subgroup hL hoK lK').2.2.1 _ sA.2⟩
  have relA : OrbitConnected 0 A (dgL α) := hR.cris _ _ _ rA
  have hCK : SSt (H' ⊓ H₂ ⊓ HA) C ∧ IsIntegralRepOn (H' ⊓ H₂ ⊓ HA) C ∧ TyL Jc (H' ⊓ H₂ ⊓ HA) C :=
    ⟨(localConditions_restrict_subgroup hL hoK lK2).1 gC.1, fun g hg => gC.2.1 g (lK2 hg), (localConditions_restrict_subgroup hL hoK lK2).2.2.1 _ gC.2.2.1⟩
  have gap' : ∀ γ, ((Fintype.card I * N : ℕ) * G : ℤ) + 2 * G < |δ₂ γ - δ₁ γ| := fun γ => by
    have := gap γ
    push_cast
    linarith
  have hI₂' : Fintype.card I₂ = Fintype.card I * N * 2 := by rw [← hI₂]; ring
  let φ : Fin (2 * a * (Fintype.card I * N)) ≃ Fin (Fintype.card I * N) × (Fin 2 × Fin a) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_prod]; ring)
  have htY : ∀ {Z : I → LRep p N} {ν : I → Γ p → Multiset ℤ}, (∀ w, SSt H (Z w)) → (∀ w γ, HasHT H' (Z w) γ (ν w γ)) →
      ∀ γ, HasHT (H' ⊓ H₂ ⊓ HA) (blkRep eB fun w => PadicHodge.twL (-u w) (Z w)) γ (∑ w, (ν w γ).map (· + u w)) :=
    by
      intro Z ν hs hν γ
      have s' : ∀ w, SSt H' (PadicHodge.twL (-u w) (Z w)) := fun w => (localConditions_restrict_subgroup hL ho' le').1 (sXt hs w)
      have BL := hB I _ N H' eB _ _ ho' (isBlk_blkRep eB _ fun w => PadicHodge.twL (-u w) (Z w))
      have h1 := (BL.2.2.1 fun w => hN.dR _ _ _ (s' w)).2 γ _ fun w => ht_tw hL (u w) (hν w γ)
      exact ((localConditions_restrict_subgroup hL hoK lK').2.2.2 (isHodgeTateLocal_of_semistable hL hN (BL.1 s'))).2 γ _ |>.1 h1
  have wχ : ∀ (k : Fin 2) (ν : I → Γ p → Multiset ℤ), (∀ γ, HasHT (H' ⊓ H₂ ⊓ HA) (![blkRep eB fun w => PadicHodge.twL (-u w) (X w),
      blkRep eB fun w => PadicHodge.twL (-u w) (X' w)] k) γ (∑ w, (ν w γ).map (· + u w))) →
      ∀ γ, (Finset.univ : Finset (Fin (Fintype.card I * N))).val.map (aχ k γ) = ∑ w, (ν w γ).map (· + u w) := by
    intro k ν hν γ
    have s1 : SSt H₁ (![blkRep eB fun w => PadicHodge.twL (-u w) (X w), blkRep eB fun w => PadicHodge.twL (-u w) (X' w)] k) := by
      fin_cases k
      · exact (localConditions_restrict_subgroup hL ho₁ le₁).1 sY
      · exact (localConditions_restrict_subgroup hL ho₁ le₁).1 sY'
    have e1 := ((localConditions_restrict_subgroup hL hoK lK1).2.2.2 (isHodgeTateLocal_of_semistable hL hN s1)).2 γ (∑ w, (ν w γ).map (· + u w))
    have sd : SSt H₁ (dgL (χ k)) := (semistable_and_type_zero_of_crystalline hN hW hD (hχ k).1).1
    have e2 := ((localConditions_restrict_subgroup hL hoK lK1).2.2.2 (isHodgeTateLocal_of_semistable hL hN sd)).2 γ (∑ w, (ν w γ).map (· + u w))
    exact hodgeTateWeights_unique (hasHodgeTate_diagonalRep hL hoK (chr_mono hL (Cχ k) hoK lK1) γ) (e2.1 (((hχ k).2.2 γ _).1 (e1.2 (hν γ))))
  have mα : ∀ γ, (Finset.univ : Finset (Fin a)).val.map (aα γ) = νA γ := by
    obtain ⟨H₅, le₅, s₅, -, -, w₅⟩ := relWt hL hN hAK.1 hAK.2.2 hAK.2.1 relA
    have ho₅ : IsOpen (H₅ : Set (Γ p)) := s₅.1.1
    intro γ
    exact hodgeTateWeights_unique (hasHodgeTate_diagonalRep hL ho₅ (chr_mono hL Cα ho₅ (le₅.trans lKA)) γ) ((w₅ γ _).1
      (((localConditions_restrict_subgroup hL ho₅ (le₅.trans lK')).2.2.2 (isHodgeTateLocal_of_semistable hL hN sA.1)).2 γ _ |>.1 (hA.2.2 γ)))
  have tup : ∀ (k : Fin 2) (ν : I → Γ p → Multiset ℤ),
      (∀ γ, HasHT (H' ⊓ H₂ ⊓ HA) (![blkRep eB fun w => PadicHodge.twL (-u w) (X w),
        blkRep eB fun w => PadicHodge.twL (-u w) (X' w)] k) γ (∑ w, (ν w γ).map (· + u w))) →
      (∀ γ, ∀ x ∈ multisetSumset (∑ w, (ν w γ).map (· + u w)) (νA γ), ∀ y ∈ multisetSumset (∑ w, (ν w γ).map (· + u w)) (νA γ),
        |x - y| + 4 * (2 * a * (Fintype.card I * N)) * (Fintype.card I * N) < G) →
      (∀ γ, (multisetSumset (∑ w, (ν w γ).map (· + u w)) (νA γ)).Nodup) →
      IsClusteredCrystallineTuple (H' ⊓ H₂ ⊓ HA) (Fintype.card I * N) G (fun z g => χ k (φ z).1 g * (δs (φ z).2.1 g * α (φ z).2.2 g)) :=
    fun k ν hν wd nd => isClusteredCrystallineTuple_of hL φ (chr_mono hL (Cχ k) hoK lK1) (chr_mono hL Cδ hoK lK')
      (chr_mono hL Cα hoK lKA) (fun γ => ∑ w, (ν w γ).map (· + u w)) νA (wχ k ν hν) mα δ₁ δ₂ (fun _ => rfl)
      (fun _ => rfl) (fun γ x hx y hy => by have := wd γ x hx y hy; push_cast; linarith) nd gap' clu
  refine ⟨C, Jc, fun z g => χ 0 (φ z).1 g * (δs (φ z).2.1 g * α (φ z).2.2 g),
    fun z g => χ 1 (φ z).1 g * (δs (φ z).2.1 g * α (φ z).2.2 g), H' ⊓ H₂ ⊓ HA, lK', goodC_mono hL gC hoK lK2,
    tup 0 μ (htY (fun w => (hX w).1) fun w γ => (hμ w γ).1) wid fun γ => (nod γ).1,
    tup 1 μ' (htY (fun w => (hX w).2.2.2.2.1) fun w γ => (hμ w γ).2) wid' fun γ => (nod γ).2,
    fun h τ τ' hτ hτ' => ⟨?_, ?_⟩⟩
  · exact side hL hN hD hR hR3 hB hPD hoK lK' hI₂' eB X J u (rX fun w => ⟨(hX w).1, (hX w).2.1, (hX w).2.2.1⟩)
      (chr_mono hL Cc hoK lK2) mc hGp hm (chr_mono hL Cδ hoK lK') δ₁ δ₂ (fun _ => rfl) (fun _ => rfl) gap' clu
      θ aθ hθ waθ (rY sY iY tY) (chr_mono hL (Cχ 0) hoK lK1) hCK (rel 0 _ _ (fun g _ => rfl) (fun g _ => rfl))
      (chr_mono hL Cα hoK lKA) A hAK relA e ρ R (fun g hg => hρ g (lK' hg)) (fun g hg => hRt g (lK' hg)) φ h τ hτ
  · exact side hL hN hD hR hR3 hB hPD hoK lK' hI₂' eB X' J' u
      (rX fun w => ⟨(hX w).2.2.2.2.1, (hX w).2.2.2.2.2.1, (hX w).2.2.2.2.2.2.1⟩)
      (chr_mono hL Cc hoK lK2) mc hGp hm (chr_mono hL Cδ hoK lK') δ₁ δ₂ (fun _ => rfl) (fun _ => rfl) gap' clu
      θ aθ hθ waθ (rY sY' iY' tY'') (chr_mono hL (Cχ 1) hoK lK1) hCK (rel 1 _ _ (fun g _ => rfl) (fun g _ => rfl))
      (chr_mono hL Cα hoK lKA) A hAK relA e B R' (fun g hg => hBk g (lK' hg)) (fun g hg => hRt' g (lK' hg)) φ h τ' hτ'

end
end SemistableCompatibility.I
end
section

namespace SemistableCompatibility.I
theorem pairLoc (p : ℕ) [Fact p.Prime] (h : SemistableCompatibility.T.BaseL3 p) : T.PairLoc p :=
  pairLoc_of h (PhiModuleTheory.P.crystalline_character_sums_potentially_connected p) (PadicHodge.localPotDiagonalizable_of_EG p (BreuilKisin.eg p)) (Main0.relL p) (Main0.relL2 p)
    (SemistableCompatibility.relL3_of_relL (A.lawN p) (A.weilDeligneLaws_holds p) (PadicHodge.local_admissibility_laws p) (Main0.relL p)) (A.lawN p) (A.weilDeligneLaws_holds p)
    (Main0.locS p).2.2.2.2.1 (PadicHodge.local_admissibility_laws p)
end SemistableCompatibility.I
end
section

namespace SemistableCompatibility.I
theorem pairLocC (p : ℕ) [Fact p.Prime] : T.PairLoc p := pairLoc p (SemistableCompatibility.D.exists_crystalline_tensor_link p)
end SemistableCompatibility.I
end
