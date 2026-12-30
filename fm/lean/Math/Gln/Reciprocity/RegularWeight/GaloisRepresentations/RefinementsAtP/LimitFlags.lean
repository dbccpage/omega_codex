import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.FrobeniusInvariants
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LimitPeriods
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenTraceBound
section

open Polynomial Filter Topology

namespace SemistableCompatibility
namespace InitialProductRootChoice
noncomputable section
variable {K : Type} [Field K]

theorem prod_filter {n : ℕ} (β : Fin n → K) (i : ℕ) (hi : i ≤ n) :
    ∏ l ∈ Finset.univ.filter (fun l : Fin n => (l : ℕ) < i), β l = ∏ k : Fin i, β (Fin.castLE hi k) := by
  rw [show ∏ k : Fin i, β (Fin.castLE hi k) = ∏ l ∈ Finset.univ.map (Fin.castLEEmb hi), β l by
    rw [Finset.prod_map]; rfl]
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
  constructor
  · intro h
    exact ⟨⟨l, h⟩, Fin.ext rfl⟩
  · rintro ⟨k, rfl⟩
    simp

theorem charpoly1 (κ : K) :
    (Matrix.scalar (Fin 1) κ : Matrix (Fin 1) (Fin 1) K).charpoly = ∏ _l : Fin 1, (X - C κ) := by
  rw [Matrix.charpoly, Matrix.det_unique, Fin.prod_univ_one, Matrix.charmatrix_apply_eq]
  simp

theorem roots_choice {L : Type} [NormedField L] [IsAlgClosed L] (f : ℕ) (hf : 0 < f) (κ P : ℕ → L)
    (hκ : ∀ t, κ t ≠ 0) (a b : L) (hb : b ^ f = a) (hb0 : b ≠ 0)
    (hlim : Tendsto (fun t => P t ^ f / κ t) atTop (𝓝 a)) :
    ∃ γ : ℕ → L, (∀ t, γ t ^ f = κ t) ∧ (∀ t, γ t ≠ 0) ∧ Tendsto (fun t => P t / γ t) atTop (𝓝 b) := by
  choose γ0 hγ0 using fun t => IsAlgClosed.exists_pow_nat_eq (κ t) hf
  have hγ00 : ∀ t, γ0 t ≠ 0 := fun t h => hκ t (by rw [← hγ0 t, h, zero_pow hf.ne'])
  obtain ⟨ζ, hζ1, hζ2⟩ := RootConvergence.root_conv f hf hb hb0 (fun t => P t / γ0 t) (by
    refine hlim.congr fun t => ?_
    rw [div_pow, hγ0])
  have hζ0 : ∀ t, ζ t ≠ 0 := fun t h => by have := hζ1 t; rw [h, zero_pow hf.ne'] at this; exact zero_ne_one this
  refine ⟨fun t => γ0 t / ζ t, fun t => by rw [div_pow, hζ1, div_one, hγ0], fun t => div_ne_zero (hγ00 t) (hζ0 t),
    hζ2.congr fun t => ?_⟩
  field_simp

end
end InitialProductRootChoice
end SemistableCompatibility
end
section

open scoped Matrix Topology
open Filter

namespace SemistableCompatibility
open PadicHodge PadicHodge.Z PadicHodge.W
variable {p : ℕ} [Fact p.Prime]

theorem limFm_of (hPT : SemistableCompatibility.T.BoundedPolePeriodLimit p) (hFS : SemistableCompatibility.T.OpenSubgroupInvariantsStructure p) (hFA : PartialFlagRelations.FlagAm) (hEig : SemistableCompatibility.T.Eig p)
    (hFB : SemistableCompatibility.T.InvariantMinorsFiltrationBound p) (_hMono : PhiModuleTheory.X.Mono p) (hLaw : SemistableCompatibility.T.WeilDeligneLaws p) : SemistableCompatibility.T.PartialFlagLimitUpTo p := by
  intro n m f bd H ρ ρs A α M ψ κ k a hmn hH hf hExD hDeR hIntL hρs hconv hHT hFm hchar hinj hψ hκFm hκ0 hk hψc
    ha hlim
  have hLL := PadicHodge.local_admissibility_laws p
  choose! bb hbb using fun i (_ : i ≤ m) => IsAlgClosed.exists_pow_nat_eq (a i) hf
  have hbb0 : ∀ i ≤ m, bb i ≠ 0 := fun i hi h => ha i hi (by rw [← hbb i hi, h, zero_pow hf.ne'])
  choose β hβ using fun t l => IsAlgClosed.exists_pow_nat_eq (α t l) hf
  choose d hd1 hd2 using fun t => hEig n f H (ρs t) (A t) (α t) (β t) hH hExD (hρs t).1 (hFm t) (hchar t)
    (hinj t) (hβ t)
  have hγ : ∀ i (hi : i ≤ m), ∃ γ : ℕ → Qp p, (∀ t, γ t ^ f = κ t i) ∧ (∀ t, γ t ≠ 0) ∧
      Tendsto (fun t => (∏ k : Fin i, β t (Fin.castLE (hi.trans hmn) k)) / γ t) atTop (𝓝 (bb i)) := by
    intro i hi
    refine InitialProductRootChoice.roots_choice f hf (fun t => κ t i) (fun t => ∏ k : Fin i, β t (Fin.castLE (hi.trans hmn) k))
      (fun t => hκ0 t i hi) (a i) (bb i) (hbb i hi) (hbb0 i hi) ((hlim i hi).congr fun t => ?_)
    congr 1
    rw [← Finset.prod_pow, ← InitialProductRootChoice.prod_filter (fun l => β t l ^ f) i (hi.trans hmn)]
    exact Finset.prod_congr rfl fun l _ => (hβ t l).symm
  choose! γ hγ1 hγ2 hγ3 using hγ
  choose! u hu1 hu2 using fun t i (hi : i ≤ m) => hEig 1 f H (ch1 (ψ t i)) (Matrix.scalar _ (κ t i))
    (fun _ => κ t i) (fun _ => γ i t) hH hExD (hψ t i hi).1 (hκFm t i hi) (InitialProductRootChoice.charpoly1 _)
    (fun a b _ => Subsingleton.elim a b) (fun _ => hγ1 i hi t)
  let x : ℕ → ∀ i : ℕ, (Fin i → Fin n) → TT p := fun t i => MinorVectorFlag.wedgePeriods (d t).val ((u t i)⁻¹.val 0 0) i
  have hxp : ∀ t i (h : i ≤ n), x t i = CharacterPeriodFrobenius.per (d t) (u t i) i h := fun t i h => by
    funext s
    simp only [x, MinorVectorFlag.wedgePeriods, CharacterPeriodFrobenius.per, dif_pos h]
  let as : ℕ → ℕ → Qp p := fun t i =>
    if h : i ≤ n then (∏ k : Fin i, β t (Fin.castLE h k)) / γ i t else 0
  have hase : ∀ t i (h : i ≤ n), as t i = (∏ k : Fin i, β t (Fin.castLE h k)) / γ i t := fun t i h => by
    simp only [as, dif_pos h]
  refine PartialFlagLimit.limFm_of_x hPT hFS hFA hLaw n m f bd hmn H hH ρ hDeR.1 hIntL ρs
    (fun t => ⟨(hρs t).1.1, (hρs t).2⟩) hconv ψ (fun t i hi => (hψ t i hi).1.1) hψc a bb hbb0 hbb as
    (fun i hi => (hγ3 i hi).congr fun t => (hase t i (hi.trans hmn)).symm) x
    (fun t i hi => by rw [hxp t i (hi.trans hmn)]; exact CharacterPeriodFrobenius.per_ne (d t) (u t i) i _)
    (fun t i hi g hg => by
      rw [hxp t i (hi.trans hmn)]
      exact CharacterPeriodFrobenius.per_inv (d t) (u t i) (hd1 t g hg) (hu1 t i hi g hg) i _)
    (fun t i hi s => by
      rw [hxp t i (hi.trans hmn), hase t i (hi.trans hmn)]
      exact CharacterPeriodFrobenius.per_phi (d t) (u t i) (β t) (γ i t) (hγ2 i hi t) (hd2 t) (hu2 t i hi) i _ s)
    (fun t i hi s => by
      rw [hxp t i (hi.trans hmn)]
      exact CharacterPeriodFrobenius.per_F0 (d t) (u t i) i _ bd (fun δ => lowSum (M t δ⁻¹) i) (fun δ => k t i δ⁻¹)
        (fun δ s => hFB n H (ρs t) (M t) (d t) hH (hLL.cris_dR _ _ _ (hρs t).1) (hHT t) (hd1 t) i s
          (Fin.castLE (hi.trans hmn)) δ)
        (DualCharacterFiltration.exists_eval_inv_period_eq_zpow_mul hLL hFB hH (hψ t i hi).1 (k t i) (hψ t i hi).2 (u t i) (hu1 t i hi))
        (fun δ => hk t i δ⁻¹ hi) s)
    (fun t => MinorVectorFlag.isPartialFlag_wedgePeriods hmn (d t) (fun i => (u t i)⁻¹.val 0 0))

end SemistableCompatibility
end
