import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TraceRelations.DoubleCosetSystems
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TraceCharacterisation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.RestrictionAndNorms
section

open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DoubleCosetSystemRestriction

variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)]

def extendByOne₃ (S : Set ι) (x : ∀ i, G i) : ∀ i, G i := fun i => if i ∈ S then x i else 1

theorem extendByOne_of_mem₂ {S : Set ι} {x : ∀ i, G i} {i : ι} (h : i ∈ S) : extendByOne₃ S x i = x i := by
  simp [extendByOne₃, h]

theorem extendByOne_of_notMem₂ {S : Set ι} {x : ∀ i, G i} {i : ι} (h : i ∉ S) : extendByOne₃ S x i = 1 := by
  simp [extendByOne₃, h]

theorem memPi {H : ∀ i, Subgroup (G i)} {x : ∀ i, G i} : x ∈ Subgroup.pi Set.univ H ↔ ∀ i, x i ∈ H i := by
  simp [Subgroup.mem_pi]

theorem extendByOne_mem_pi {H : ∀ i, Subgroup (G i)} (S : Set ι) {x : ∀ i, G i} (hx : x ∈ Subgroup.pi Set.univ H) :
    extendByOne₃ S x ∈ Subgroup.pi Set.univ H := by
  rw [memPi] at hx ⊢
  intro i
  by_cases hi : i ∈ S
  · rw [extendByOne_of_mem₂ hi]; exact hx i
  · rw [extendByOne_of_notMem₂ hi]; exact one_mem _

theorem doubleCoset_apply_mem_of_notMem {H : ∀ i, Subgroup (G i)} {S : Set ι} {g z : ∀ i, G i} (hg : ∀ i, i ∉ S → g i = 1)
    (hz : ∃ c ∈ Subgroup.pi Set.univ H, ∃ c' ∈ Subgroup.pi Set.univ H, z = c * g * c') (i : ι) (hi : i ∉ S) :
    z i ∈ H i := by
  obtain ⟨c, hc, c', hc', rfl⟩ := hz
  rw [memPi] at hc hc'
  simp only [Pi.mul_apply, hg i hi, mul_one]
  exact mul_mem (hc i) (hc' i)

end DoubleCosetSystemRestriction
end Classicality
end
end
section

open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DoubleCosetSystemProduct
open DoubleCosetSystemRestriction DoubleCosetSystemLemmas

variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)] {H : ∀ i, Subgroup (G i)}

theorem isDoubleCosetTransversal_mul [DecidableEq (∀ i, G i)] (S : Set ι) (ga gb : ∀ i, G i) (Za Zb : Finset (∀ i, G i))
    (hga : ∀ i, i ∉ S → ga i = 1) (hgb : ∀ i, i ∉ Sᶜ → gb i = 1)
    (hZa : ∀ z ∈ Za, ∀ i, i ∉ S → z i = 1) (hZb : ∀ z ∈ Zb, ∀ i, i ∉ Sᶜ → z i = 1)
    (ha : IsDoubleCosetTransversal (Subgroup.pi Set.univ H) ga Za) (hb : IsDoubleCosetTransversal (Subgroup.pi Set.univ H) gb Zb) :
    IsDoubleCosetTransversal (Subgroup.pi Set.univ H) (ga * gb) (Finset.image₂ (· * ·) Za Zb) := by
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨a, haZ, b, hbZ, rfl⟩ := Finset.mem_image₂.mp hz
    obtain ⟨c1, hc1, c1', hc1', e1⟩ := ha.1 a haZ
    obtain ⟨c2, hc2, c2', hc2', e2⟩ := hb.1 b hbZ
    refine ⟨extendByOne₃ S c1 * extendByOne₃ Sᶜ c2, mul_mem (extendByOne_mem_pi S hc1) (extendByOne_mem_pi _ hc2),
      extendByOne₃ S c1' * extendByOne₃ Sᶜ c2', mul_mem (extendByOne_mem_pi S hc1') (extendByOne_mem_pi _ hc2'), ?_⟩
    funext i
    have h1 := congrFun e1 i
    have h2 := congrFun e2 i
    simp only [Pi.mul_apply] at h1 h2 ⊢
    by_cases hi : i ∈ S
    · have hi' : i ∉ Sᶜ := by simpa using hi
      rw [extendByOne_of_mem₂ hi, extendByOne_of_mem₂ hi, extendByOne_of_notMem₂ hi', extendByOne_of_notMem₂ hi', hZb b hbZ i hi', hgb i hi', h1]
      group
    · have hi' : i ∈ Sᶜ := hi
      rw [extendByOne_of_notMem₂ hi, extendByOne_of_notMem₂ hi, extendByOne_of_mem₂ hi', extendByOne_of_mem₂ hi', hZa a haZ i hi, hga i hi, h2]
      group
  · intro c hc
    obtain ⟨za, ⟨hza, hza'⟩, hzau⟩ := ha.2 (extendByOne₃ S c) (extendByOne_mem_pi S hc)
    obtain ⟨zb, ⟨hzb, hzb'⟩, hzbu⟩ := hb.2 (extendByOne₃ Sᶜ c) (extendByOne_mem_pi _ hc)
    refine ⟨za * zb, ⟨Finset.mem_image₂_of_mem hza hzb, ?_⟩, ?_⟩
    · rw [memPi] at hza' hzb' ⊢
      intro i
      have h1 := hza' i
      have h2 := hzb' i
      simp only [Pi.mul_apply, Pi.inv_apply] at h1 h2 ⊢
      by_cases hi : i ∈ S
      · have hi' : i ∉ Sᶜ := by simpa using hi
        rw [extendByOne_of_mem₂ hi] at h1
        rw [hZb zb hzb i hi', hgb i hi']
        simpa using h1
      · have hi' : i ∈ Sᶜ := hi
        rw [extendByOne_of_mem₂ hi'] at h2
        rw [hZa za hza i hi, hga i hi]
        simpa using h2
    · rintro z ⟨hz, hz'⟩
      obtain ⟨a, haZ, b, hbZ, rfl⟩ := Finset.mem_image₂.mp hz
      rw [memPi] at hz'
      have ea : a = za := by
        refine hzau a ⟨haZ, ?_⟩
        rw [memPi]
        intro i
        have h := hz' i
        simp only [Pi.mul_apply, Pi.inv_apply] at h ⊢
        by_cases hi : i ∈ S
        · have hi' : i ∉ Sᶜ := by simpa using hi
          rw [extendByOne_of_mem₂ hi]
          rw [hZb b hbZ i hi', hgb i hi'] at h
          simpa using h
        · rw [extendByOne_of_notMem₂ hi, hZa a haZ i hi, hga i hi]
          simp
      have eb : b = zb := by
        refine hzbu b ⟨hbZ, ?_⟩
        rw [memPi]
        intro i
        have h := hz' i
        simp only [Pi.mul_apply, Pi.inv_apply] at h ⊢
        by_cases hi : i ∈ S
        · have hi' : i ∉ Sᶜ := by simpa using hi
          rw [extendByOne_of_notMem₂ hi', hZb b hbZ i hi', hgb i hi']
          simp
        · have hi' : i ∈ Sᶜ := hi
          rw [extendByOne_of_mem₂ hi']
          rw [hZa a haZ i hi, hga i hi] at h
          simpa using h
      rw [ea, eb]

end DoubleCosetSystemProduct
end Classicality
end
end
section

open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DoubleCosetSystemTrimming
open DoubleCosetSystemRestriction DoubleCosetSystemLemmas

variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)] {H : ∀ i, Subgroup (G i)}

theorem isDoubleCosetTransversal_image_extendByOne (S : Set ι) (g : ∀ i, G i) (Z : Finset (∀ i, G i)) (hg : ∀ i, i ∉ S → g i = 1)
    (h : IsDoubleCosetTransversal (Subgroup.pi Set.univ H) g Z) :
    (∀ z ∈ Z.image (extendByOne₃ S), ∀ i, i ∉ S → z i = 1) ∧ IsDoubleCosetTransversal (Subgroup.pi Set.univ H) g (Z.image (extendByOne₃ S)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz i hi
    obtain ⟨z1, -, rfl⟩ := Finset.mem_image.mp hz
    exact extendByOne_of_notMem₂ hi
  · intro z hz
    obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨c, hc, c', hc', e⟩ := h.1 z1 hz1
    refine ⟨extendByOne₃ S c, extendByOne_mem_pi S hc, extendByOne₃ S c', extendByOne_mem_pi S hc', ?_⟩
    funext i
    have h1 := congrFun e i
    simp only [Pi.mul_apply] at h1 ⊢
    by_cases hi : i ∈ S
    · rw [extendByOne_of_mem₂ hi, extendByOne_of_mem₂ hi, extendByOne_of_mem₂ hi, h1]
    · rw [extendByOne_of_notMem₂ hi, extendByOne_of_notMem₂ hi, extendByOne_of_notMem₂ hi, hg i hi]
      group
  · intro c hc
    obtain ⟨z, ⟨hz, hz'⟩, hzu⟩ := h.2 (extendByOne₃ S c) (extendByOne_mem_pi S hc)
    refine ⟨extendByOne₃ S z, ⟨Finset.mem_image_of_mem _ hz, ?_⟩, ?_⟩
    · rw [memPi] at hz' hc ⊢
      intro i
      have h1 := hz' i
      simp only [Pi.mul_apply, Pi.inv_apply] at h1 ⊢
      by_cases hi : i ∈ S
      · rw [extendByOne_of_mem₂ hi] at h1 ⊢
        exact h1
      · rw [extendByOne_of_notMem₂ hi, hg i hi]
        simpa using hc i
    · rintro z2 ⟨hz2, hz2'⟩
      obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp hz2
      rw [hzu z1 ⟨hz1, ?_⟩]
      rw [memPi] at hz2' ⊢
      intro i
      have h1 := hz2' i
      simp only [Pi.mul_apply, Pi.inv_apply] at h1 ⊢
      by_cases hi : i ∈ S
      · rw [extendByOne_of_mem₂ hi] at h1 ⊢
        exact h1
      · rw [extendByOne_of_notMem₂ hi, hg i hi]
        simpa using inv_mem (doubleCoset_apply_mem_of_notMem hg (h.1 z1 hz1) i hi)

end DoubleCosetSystemTrimming
end Classicality
end
end
section

open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DoubleCosetSystemCounting
open DoubleCosetSystemRestriction DoubleCosetSystemLemmas

variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)]

def cnt (J : Subgroup (∀ i, G i)) (Y Zb : Finset (∀ i, G i)) (y' : ∀ i, G i) : ℕ :=
  ∑ y ∈ Y, (Zb.filter (fun z => y'⁻¹ * (y * z) ∈ J)).card

def inverseDoubleCosetSystem (J : Subgroup (∀ i, G i)) (g : ∀ i, G i) (Y : Finset (∀ i, G i)) (y' : ∀ i, G i) : Finset (∀ i, G i) :=
  (Y.filter (fun y => ∃ a ∈ J, ∃ b ∈ J, y'⁻¹ * y = a * g⁻¹ * b)).image (fun y => y'⁻¹ * y)

theorem cntEq {J : Subgroup (∀ i, G i)} {g : ∀ i, G i} {Y Zb : Finset (∀ i, G i)} (hs : IsDoubleCosetTransversal J g Zb)
    (y' : ∀ i, G i) : cnt J Y Zb y' = (inverseDoubleCosetSystem J g Y y').card := by
  rw [inverseDoubleCosetSystem, Finset.card_image_of_injective _ (mul_right_injective y'⁻¹), Finset.card_filter, cnt]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  split_ifs with hP
  · obtain ⟨a, ha, b, hb, e⟩ := hP
    obtain ⟨z, ⟨hz, hz'⟩, hzu⟩ := hs.2 b⁻¹ (inv_mem hb)
    rw [Finset.card_eq_one]
    refine ⟨z, ?_⟩
    ext z2
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hz2, h2⟩
      apply hzu z2 ⟨hz2, ?_⟩
      rw [show y'⁻¹ * (y * z2) = a * g⁻¹ * b * z2 by rw [← mul_assoc, e]] at h2
      have : z2⁻¹ * (b⁻¹ * g) = (a⁻¹ * (a * g⁻¹ * b * z2))⁻¹ := by group
      rw [this]
      exact inv_mem (mul_mem (inv_mem ha) h2)
    · intro e2
      rw [e2]
      refine ⟨hz, ?_⟩
      rw [show y'⁻¹ * (y * z) = a * g⁻¹ * b * z by rw [← mul_assoc, e]]
      have : a * g⁻¹ * b * z = a * (z⁻¹ * (b⁻¹ * g))⁻¹ := by group
      rw [this]
      exact mul_mem ha (inv_mem hz')
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z hz h2
    apply hP
    obtain ⟨c, hc, c', hc', ez⟩ := hs.1 z hz
    refine ⟨y'⁻¹ * (y * z) * c'⁻¹, mul_mem h2 (inv_mem hc'), c⁻¹, inv_mem hc, ?_⟩
    rw [ez]
    group

end DoubleCosetSystemCounting
end Classicality
end
end
section

open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DoubleCosetSystemSums
open DoubleCosetSystemRestriction DoubleCosetSystemCounting DoubleCosetSystemLemmas

variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)] {H K : ∀ i, Subgroup (G i)}

theorem mem_subgroup_pi_of_le (hHK : ∀ i, H i ≤ K i) {x : ∀ i, G i} (hx : x ∈ Subgroup.pi Set.univ H) :
    x ∈ Subgroup.pi Set.univ K := by
  rw [memPi] at hx ⊢
  exact fun i => hHK i (hx i)

theorem sumEq {V : Type} [AddCommMonoid V] (φ : (∀ i, G i) → V) (hHK : ∀ i, H i ≤ K i) (S : Set ι)
    (g : ∀ i, G i) (Zb Y : Finset (∀ i, G i)) (hgK : g ∈ Subgroup.pi Set.univ K)
    (hZ : ∀ z ∈ Zb, ∀ i, i ∉ S → z i = 1) (hs : IsDoubleCosetTransversal (Subgroup.pi Set.univ H) g Zb)
    (hY : ∀ y ∈ Y, y ∈ Subgroup.pi Set.univ K ∧ ∀ i, i ∉ S → y i = 1)
    (hYu : ∀ k ∈ Subgroup.pi Set.univ K, (∀ i, i ∉ S → k i = 1) →
      ∃! y, y ∈ Y ∧ y⁻¹ * k ∈ Subgroup.pi Set.univ H)
    (hφ : ∀ u, ∀ k ∈ Subgroup.pi Set.univ H, φ (u * k) = φ u) :
    ∑ y ∈ Y, ∑ z ∈ Zb, φ (y * z) = ∑ y' ∈ Y, cnt (Subgroup.pi Set.univ H) Y Zb y' • φ y' := by
  have key : ∀ y ∈ Y, ∀ z ∈ Zb, φ (y * z) =
      ∑ y' ∈ Y, if y'⁻¹ * (y * z) ∈ Subgroup.pi Set.univ H then φ y' else 0 := by
    intro y hy z hz
    have hzK : z ∈ Subgroup.pi Set.univ K := by
      obtain ⟨c, hc, c', hc', e⟩ := hs.1 z hz
      rw [e]
      exact mul_mem (mul_mem (mem_subgroup_pi_of_le hHK hc) hgK) (mem_subgroup_pi_of_le hHK hc')
    have hsupp : ∀ i, i ∉ S → (y * z) i = 1 := by
      intro i hi
      simp [Pi.mul_apply, (hY y hy).2 i hi, hZ z hz i hi]
    obtain ⟨y0, ⟨hy0, hy0'⟩, hu⟩ := hYu (y * z) (mul_mem (hY y hy).1 hzK) hsupp
    rw [Finset.sum_eq_single_of_mem y0 hy0 (fun b hb hne => if_neg (fun h => hne (hu b ⟨hb, h⟩))),
      if_pos hy0']
    calc φ (y * z) = φ (y0 * (y0⁻¹ * (y * z))) := by rw [mul_inv_cancel_left]
      _ = φ y0 := hφ _ _ hy0'
  rw [Finset.sum_congr rfl (fun y hy => Finset.sum_congr rfl (fun z hz => key y hy z hz))]
  calc _ = ∑ y ∈ Y, ∑ y' ∈ Y, ∑ z ∈ Zb,
        (if y'⁻¹ * (y * z) ∈ Subgroup.pi Set.univ H then φ y' else 0) :=
        Finset.sum_congr rfl (fun y _ => Finset.sum_comm)
    _ = ∑ y' ∈ Y, ∑ y ∈ Y, ∑ z ∈ Zb,
        (if y'⁻¹ * (y * z) ∈ Subgroup.pi Set.univ H then φ y' else 0) := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun y' _ => ?_)
      rw [cnt, Finset.sum_smul]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const]

end DoubleCosetSystemSums
end Classicality
end
end
section

open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DoubleCosetSystemAbsorption
open DoubleCosetSystemRestriction DoubleCosetSystemCounting DoubleCosetSystemSums DoubleCosetSystemLemmas

variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)] {H K : ∀ i, Subgroup (G i)}

theorem isDoubleCosetSystem_inverseDoubleCosetSystem (hHK : ∀ i, H i ≤ K i) (S : Set ι) (g : ∀ i, G i) (Y : Finset (∀ i, G i))
    (hgK : g ∈ Subgroup.pi Set.univ K) (hg : ∀ i, i ∉ S → g i = 1)
    (hY : ∀ y ∈ Y, y ∈ Subgroup.pi Set.univ K ∧ ∀ i, i ∉ S → y i = 1)
    (hYu : ∀ k ∈ Subgroup.pi Set.univ K, (∀ i, i ∉ S → k i = 1) →
      ∃! y, y ∈ Y ∧ y⁻¹ * k ∈ Subgroup.pi Set.univ H)
    {y' : ∀ i, G i} (hy' : y' ∈ Y) : IsDoubleCosetTransversal (Subgroup.pi Set.univ H) g⁻¹ (inverseDoubleCosetSystem (Subgroup.pi Set.univ H) g Y y') := by
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hy).2
  · intro c hc
    obtain ⟨k, hkdef⟩ : ∃ k, k = y' * extendByOne₃ S c * g⁻¹ := ⟨_, rfl⟩
    have hk : k ∈ Subgroup.pi Set.univ K := by
      rw [hkdef]
      exact mul_mem (mul_mem (hY y' hy').1 (mem_subgroup_pi_of_le hHK (extendByOne_mem_pi S hc))) (inv_mem hgK)
    have hks : ∀ i, i ∉ S → k i = 1 := by
      intro i hi
      simp [hkdef, Pi.mul_apply, (hY y' hy').2 i hi, extendByOne_of_notMem₂ hi, hg i hi]
    obtain ⟨y0, ⟨hy0, hy0'⟩, hu⟩ := hYu k hk hks
    have equiv : ∀ y1 ∈ Y, ((y'⁻¹ * y1)⁻¹ * (c * g⁻¹) ∈ Subgroup.pi Set.univ H ↔
        y1⁻¹ * k ∈ Subgroup.pi Set.univ H) := by
      intro y1 hy1
      rw [memPi, memPi]
      rw [memPi] at hc
      refine forall_congr' (fun i => ?_)
      by_cases hi : i ∈ S
      · simp [hkdef, Pi.mul_apply, extendByOne_of_mem₂ hi, mul_assoc]
      · simp [hkdef, Pi.mul_apply, extendByOne_of_notMem₂ hi, (hY y' hy').2 i hi, (hY y1 hy1).2 i hi, hg i hi, hc i]
    refine ⟨y'⁻¹ * y0, ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy0, ?_⟩), (equiv y0 hy0).mpr hy0'⟩, ?_⟩
    · refine ⟨extendByOne₃ S c, extendByOne_mem_pi S hc, (y0⁻¹ * k)⁻¹, inv_mem hy0', ?_⟩
      rw [hkdef]
      group
    · rintro z ⟨hz, hz'⟩
      obtain ⟨y1, hy1, rfl⟩ := Finset.mem_image.mp hz
      have hy1Y := (Finset.mem_filter.mp hy1).1
      rw [hu y1 ⟨hy1Y, (equiv y1 hy1Y).mp hz'⟩]

theorem sum_double_coset_absorb {V : Type} [AddCommMonoid V] (φ : (∀ i, G i) → V) (hHK : ∀ i, H i ≤ K i) (S : Set ι)
    (g : ∀ i, G i) (Zb Y : Finset (∀ i, G i)) (hgK : g ∈ Subgroup.pi Set.univ K) (hg : ∀ i, i ∉ S → g i = 1)
    (hZ : ∀ z ∈ Zb, ∀ i, i ∉ S → z i = 1) (hs : IsDoubleCosetTransversal (Subgroup.pi Set.univ H) g Zb)
    (hY : ∀ y ∈ Y, y ∈ Subgroup.pi Set.univ K ∧ ∀ i, i ∉ S → y i = 1)
    (hYu : ∀ k ∈ Subgroup.pi Set.univ K, (∀ i, i ∉ S → k i = 1) →
      ∃! y, y ∈ Y ∧ y⁻¹ * k ∈ Subgroup.pi Set.univ H)
    (hφ : ∀ u, ∀ k ∈ Subgroup.pi Set.univ H, φ (u * k) = φ u) :
    ∃ N : (∀ i, G i) → ℕ, (∀ u, ∃ Z', IsDoubleCosetTransversal (Subgroup.pi Set.univ H) g⁻¹ Z' ∧ Z'.card = N u) ∧
      ∑ y ∈ Y, ∑ z ∈ Zb, φ (y * z) = ∑ y ∈ Y, N y • φ y := by
  obtain ⟨y0, ⟨hy0, -⟩, -⟩ := hYu 1 (one_mem _) (fun i _ => rfl)
  refine ⟨fun u => if u ∈ Y then cnt (Subgroup.pi Set.univ H) Y Zb u else cnt (Subgroup.pi Set.univ H) Y Zb y0,
    ?_, ?_⟩
  · intro u
    by_cases hu : u ∈ Y
    · exact ⟨_, isDoubleCosetSystem_inverseDoubleCosetSystem hHK S g Y hgK hg hY hYu hu, by simp [hu, cntEq hs]⟩
    · exact ⟨_, isDoubleCosetSystem_inverseDoubleCosetSystem hHK S g Y hgK hg hY hYu hy0, by simp [hu, cntEq hs]⟩
  · rw [sumEq φ hHK S g Zb Y hgK hZ hs hY hYu hφ]
    exact Finset.sum_congr rfl (fun y hy => by simp [hy])

end DoubleCosetSystemAbsorption
end Classicality
end
end
section

open NumberField
open NormFunctor (MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DoubleCosetSystemLemmas
namespace LevelLeMaximalCompact

theorem iwahori_le_maximalCompact {F : Type} [Field F] [NumberField F] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (a : ℕ) :
    TameTaylorWilesSystems.IwahoriSubgroup₃ v a ≤ TameTaylorWilesSystems.Kx v a :=
  Subgroup.closure_mono fun g hg => ⟨hg.1, fun i j h => absurd h (lt_irrefl 0)⟩

theorem kOne_le_maximalCompact {F : Type} [Field F] [NumberField F] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (m M : ℕ) :
    NormFunctor.IwahoriPowerSubgroup v m M ≤ TameTaylorWilesSystems.Kx v m :=
  le_trans inf_le_left (iwahori_le_maximalCompact v m)

end LevelLeMaximalCompact

theorem prod_holds : Prod := by
  intro F _ _ p m M w S ga gb Za Zb hga hgb hZa hZb ha hb
  exact DoubleCosetSystemProduct.isDoubleCosetTransversal_mul S ga gb Za Zb hga hgb hZa hZb ha hb

theorem trim_holds : Trim := by
  intro F _ _ p m M w S g Z hg h
  obtain ⟨h1, h2⟩ := DoubleCosetSystemTrimming.isDoubleCosetTransversal_image_extendByOne S g Z hg h
  exact ⟨_, h1, h2⟩

theorem traceAbsorbsTransversal_holds : TraceAbsorbsTransversal := by
  intro F _ _ p m M w S g Zb Y V _ φ hgK hg hZ hs hY hYu hφ
  exact DoubleCosetSystemAbsorption.sum_double_coset_absorb φ (fun i => LevelLeMaximalCompact.kOne_le_maximalCompact (w i) m M) S g Zb Y hgK hg hZ hs hY hYu hφ

end DoubleCosetSystemLemmas
end Classicality

end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CoefficientCastComparison
open T TraceMapCharacterisation
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m}
theorem weyl_smul_invariant_val {F : Type} [Field F] [NumberField F] {l' q' : ℕ} {Λ' : AuxiliaryLocalData F l' q' U} {ℋ : Type} [Group ℋ] {𝒬' : GlobalLevelData Λ' m ℋ}
    (n : ℕ) (r : 𝒬'.WeylInvariantLevelRing J n) (w : NormFunctor.WQ q' m) : w • InvariantRing.val _ _ r = InvariantRing.val _ _ r := r.2 w
def Cmp (hD : IsDbl Λ Λ₂) (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (n : ℕ)
    (a : 𝒬.R J n) (b : 𝒬₂.R J n) : Prop :=
  ∀ X Y, IsRep Λ₂ m n Y → ∀ x x₂, (∀ z, Pk.e n X x z = xc hD J n X (TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) z)) →
    ∀ z, Pk.e n X (a • x) z = xc hD J n X (TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X (b • x₂)) z)
theorem sum_smul (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c) (n : ℕ) (r : 𝒬.WeylInvariantLevelRing J n) (X) (x) :
    InvariantRing.val _ _ r • ∑ w, Pk.s n w X (eliminationClass Pk.hE n X x) = ∑ w, Pk.s n w X (eliminationClass Pk.hE n X (InvariantRing.val _ _ r • x)) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← QuotientClassAdditivity.cls_smul, Pk.hD.s_smul, weyl_smul_invariant_val]
theorem sum_smul₂ (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (n : ℕ) (r : 𝒬₂.WeylInvariantLevelRing J n) (X) (x) :
    InvariantRing.val _ _ r • ∑ w, Pk₂.s n w X (eliminationClass Pk₂.hE n X x) = ∑ w, Pk₂.s n w X (eliminationClass Pk₂.hE n X (InvariantRing.val _ _ r • x)) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← QuotientClassAdditivity.cls_smul, Pk₂.hD.s_smul, weyl_smul_invariant_val]
theorem cor_of (hD : IsDbl Λ Λ₂) {Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c} {Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂}
    {τ : ∀ n X, ((Pk.𝒟.F n).obj X).V →+ ((Pk₂.𝒟.F n).obj X).V} {τ' : ∀ n X, ((Pk₂.𝒟.F n).obj X).V →+ ((Pk.𝒟.F n).obj X).V}
    (hT : IsTr hD Pk Pk₂ τ τ') (n : ℕ) (r : 𝒬.WeylInvariantLevelRing J n) (r' : 𝒬₂.WeylInvariantLevelRing J n)
    (H : Cmp hD Pk Pk₂ n (InvariantRing.val _ _ r) (InvariantRing.val _ _ r')) : Cor τ τ' n r r' := by
  obtain ⟨Y, hY⟩ := hT.rep n
  refine ⟨fun X v => ?_, fun X v₂ => ?_⟩
  · obtain ⟨y, hy⟩ := (Pk.hD.rng n X (Pk.i n X v)).1 ⟨v, rfl⟩
    obtain ⟨x, rfl⟩ := QuotientClassAdditivity.cls_surj Pk.hE n X y
    obtain ⟨x₂, hx₂⟩ := hT.onto n X Y hY x
    have h1 := hT.up n X Y hY v x x₂ hy.symm hx₂
    have h2 : Pk.i n X (r • v) = ∑ w, Pk.s n w X (eliminationClass Pk.hE n X (InvariantRing.val _ _ r • x)) := by
      rw [Pk.hD.lin, ← hy, sum_smul]
    have h3 := hT.up n X Y hY (r • v) _ _ h2 (H X Y hY x x₂ hx₂)
    apply Pk₂.hD.inj n X
    rw [h3, Pk₂.hD.lin, h1, sum_smul₂]
  · obtain ⟨x₂, hx₂⟩ := QuotientClassAdditivity.cls_surj Pk₂.hE n X (Pk₂.i n X v₂)
    obtain ⟨x, hx⟩ := hT.tr n X Y hY x₂
    have h1 := hT.dn n X Y hY v₂ x₂ x hx₂.symm hx
    have h2 : Pk₂.i n X (r' • v₂) = eliminationClass Pk₂.hE n X (InvariantRing.val _ _ r' • x₂) := by
      rw [Pk₂.hD.lin, ← hx₂, QuotientClassAdditivity.cls_smul]
    have h3 := hT.dn n X Y hY _ _ _ h2 (H X Y hY x x₂ hx)
    apply Pk.hD.inj n X
    refine h3.trans ?_
    refine Eq.trans ?_ (Pk.hD.lin n X r (τ' n X v₂)).symm
    exact (QuotientClassAdditivity.cls_smul Pk.hE n X _ x).symm.trans (congrArg (fun y => InvariantRing.val _ _ r • y) h1.symm)
theorem castAdd (X : ModuleCat.{0} A) {k k' : ℕ} (hk : k' = k) (a b : (moduleReductionFunctor (J ^ k')).obj X) :
    cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) hk) (a + b) =
      cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) hk) a + cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) hk) b := by
  subst hk; rfl
theorem castZero (X : ModuleCat.{0} A) {k k' : ℕ} (hk : k' = k) :
    cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) hk) (0 : (moduleReductionFunctor (J ^ k')).obj X) = 0 := by
  subst hk; rfl
theorem coefficientComparison_multiset_sum (hD : IsDbl Λ Λ₂) (n : ℕ) (X : ModuleCat.{0} A) {ι : Type} (s : Multiset ι) (f : ι → CoefficientReduction Λ₂ J n X) :
    xc hD J n X (s.map f).sum = (s.map fun g => xc hD J n X (f g)).sum := by
  induction s using Multiset.induction_on with
  | empty => exact castZero X (congrFun hD.κ n)
  | cons a s ih => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, ← ih]; exact castAdd X (congrFun hD.κ n) _ _
theorem cmp_of (hD : IsDbl Λ Λ₂) (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (n : ℕ)
    (j : 𝒬.I n) (b : 𝒬₂.R J n) (H : ∀ X Y, IsRep Λ₂ m n Y → ∀ x₂ z, TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X (b • x₂)) z =
      ((𝒬.X n j).map fun g => TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) (g⁻¹ • z)).sum) :
    Cmp hD Pk Pk₂ n (InvariantRing.val _ _ (𝒬.tW J n (X j))) b := by
  intro X Y hY x x₂ hx z
  change Pk.e n X (𝒬.op J n j • x) z = _
  rw [Pk.hC.operatorDatum, H X Y hY x₂ z, coefficientComparison_multiset_sum]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun g _ => hx _)
end
end CoefficientCastComparison
end Classicality
end
end
