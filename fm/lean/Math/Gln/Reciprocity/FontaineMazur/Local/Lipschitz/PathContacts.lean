import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.Defs
import Gln.Reciprocity.FontaineMazur.Local.Fibres.Gauge
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Contact

noncomputable section

open MeasureTheory Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Local.Lipschitz

open Principle Bundle

theorem add_le_contact_add {Λ : DepthSpace} {E : Bundle Λ} {S S' T : E.Sub} {δ η : Λ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (le : S ≤ S') (span : S' ≤ S ⊔ T) : contact δ S' T + contact η S (S' ⊓ T) ≤ contact (η + δ) S T := by
  have hΔ := add_nonneg hη hδ
  have up := Sub.red_sup_vadd (E := E) (le_add_of_nonneg_right hδ : η ≤ η + δ)
  have top : S ⊔ S' ⊓ T = S' := by rw [inf_comm, ← sup_inf_assoc_of_le _ le, inf_eq_right.2 span]
  have ab := Sub.red_mono le (η + δ)
  obtain ⟨W, hW⟩ : ∃ W, W = S'.red (η + δ) ⊓ T.red (η + δ) := ⟨_, rfl⟩
  have h1 := val_sup_add_val_inf (S.red (η + δ)) W
  rw [show S.red (η + δ) ⊓ W = S.red (η + δ) ⊓ T.red (η + δ) by rw [hW, ← inf_assoc, inf_eq_left.2 ab]] at h1
  have l2 : S.red (η + δ) ⊔ W ≤ S'.red (η + δ) := sup_le ab (hW ▸ inf_le_left)
  have h2 := relVal_sup_sup_le (S'.red (η + δ)) (S.red (η + δ) ⊔ W) (-η +ᵥ E.o)
  rw [relVal_of_ge l2, relVal_of_ge (sup_le_sup_right l2 _), sup_sup_distrib_right, up, up] at h2
  have l3 : (S' ⊓ T).red η ≤ W ⊔ (-η +ᵥ E.o) := by
    rw [← up, hW]; exact sup_le_sup_right (Sub.le_red_inf_red ..) _
  have h3 := relVal_sup_sup_le (W ⊔ (-η +ᵥ E.o)) ((S' ⊓ T).red η) (S.red η)
  rw [relVal_of_ge l3, relVal_of_ge (sup_le_sup_right l3 _), sup_comm _ (S.red η), sup_comm _ (S.red η)] at h3
  have h4 := val_sup_add_val_inf W (-η +ᵥ E.o)
  have low : W ⊓ (-η +ᵥ E.o) = -η +ᵥ (S'.red δ ⊓ T.red δ) := by
    rw [hW, inf_inf_distrib_right, Sub.red_add_inf_vadd hη hδ, Sub.red_add_inf_vadd hη hδ]
    exact ((Lat.twistIso E (-η)).map_inf ..).symm
  have twist : val (-η +ᵥ (S'.red δ ⊓ T.red δ)) = val (S'.red δ ⊓ T.red δ) + val (-η +ᵥ E.o) := by simp
  rw [low, twist] at h4
  have h5 := val_sup_add_val_inf S (S' ⊓ T)
  rw [top, ← inf_assoc, inf_eq_left.2 le] at h5
  rw [contact_eq_inf hδ, contact_eq_sup hη, contact_eq_inf hΔ, top]
  simp only [Sub.val_red hδ, Sub.val_red hη, Sub.val_red hΔ, size_add] at *
  linarith [congrArg ((size η + size δ) * ·) h5]

variable {K : Type} [Group K] [TowerGroup K] {g : Gauge K} {A θ : ℝ} {D L : Pt K → ℝ}

theorem isDivisor_of_isLip (h : IsLip g A D) : g.IsDivisor D := ⟨h.nonneg, h.hasCompactSupport, A, h.lipschitz⟩

theorem isLip_of_le {B : ℝ} (h : IsLip g A D) (nonneg : 0 ≤ L) (le : L ≤ D) (lip : g.Lipschitz B L) : IsLip g B L :=
  ⟨nonneg, h.hasCompactSupport.mono fun x hx zero => hx (le_antisymm ((le x).trans zero.le) (nonneg x)), lip⟩

theorem thin_induction (hD : IsLip g A D) (one : 1 ≤ A) (pos : 0 < θ) {p : (Pt K → ℝ) → Prop} (zero : p 0)
    (step : ∀ L ξ x, IsLip g (A + A) L → IsLip g (A + A) ξ → (∀ y, ξ y ≤ θ) → Function.support ξ ⊆ g.ball x θ →
      L + ξ ≤ D → x ∈ tsupport D → p L → p (L + ξ)) : p D := by
  obtain ⟨r, rfl⟩ : ∃ r, θ = 2 * r := ⟨θ / 2, by ring⟩
  have hr : 0 < r := by linarith
  have layer (a : ℝ) (ha : 0 ≤ a) (h : p (D ⊓ fun _ => a)) (s : Finset (tsupport D)) :
      ∃ χ, g.Lipschitz A χ ∧ (∀ y, a ≤ χ y ∧ χ y ≤ a + r) ∧ (∀ x ∈ s, ∀ y ∈ g.ball x r, χ y = a + r) ∧ p (D ⊓ χ) := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨_, Gauge.lipschitz_const a (by linarith), by simp [hr.le], by simp, h⟩
    | insert x s _ ih =>
      obtain ⟨χ, lip, mem, full, ih⟩ := ih
      obtain ⟨χ', lip', eq⟩ : ∃ χ', g.Lipschitz A χ' ∧ ∀ y, χ' y = max (χ y) (a + r * g.plateau x r y) :=
        ⟨_, lip.sup (((Gauge.lipschitz_const a le_rfl).add ((g.lipschitz_plateau (x := x) hr).smul hr.le)).mono
          (by simpa [hr.ne'] using one)), fun _ => rfl⟩
      have le y : χ y ≤ χ' y := eq y ▸ le_max_left ..
      have le' y : χ' y ≤ a + r := eq y ▸ max_le (mem y).2 (by nlinarith [g.plateau_le_one (x := x) (r := r) (y := y)])
      refine ⟨χ', lip', fun y => ⟨(mem y).1.trans (le y), le' y⟩, fun z hz y hy => (le' y).antisymm ?_, ?_⟩
      · obtain rfl | hz := Finset.mem_insert.1 hz
        · simp [eq, Gauge.plateau_eq_one hr (le_of_lt hy)]
        · exact (full z hz y hy).ge.trans (le y)
      have nonneg : 0 ≤ D ⊓ χ := le_inf hD.nonneg fun y => ha.trans (mem y).1
      rw [← add_sub_cancel (D ⊓ χ) (D ⊓ χ')]
      refine step _ _ x (isLip_of_le hD nonneg inf_le_left ((hD.lipschitz.inf lip).mono (by linarith)))
        (isLip_of_le hD (sub_nonneg.2 (inf_le_inf_left _ le)) ((sub_le_self _ nonneg).trans inf_le_left)
          ((hD.lipschitz.inf lip').sub (hD.lipschitz.inf lip))) (fun y => ?_) (fun y hy => ?_) (by simp) x.2 ih
      · have := le' y
        have := (mem y).1
        simp only [Pi.sub_apply, Pi.inf_apply]
        grind
      · exact Gauge.dist_lt_of_plateau_ne hr fun z => hy (by simp [eq, z, (mem y).1])
  obtain ⟨s, hs⟩ := hD.hasCompactSupport.isCompact.elim_finite_subcover (fun x : tsupport D => g.ball x r)
    (fun _ => g.isOpen_ball ..) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, by simpa [Gauge.ball]⟩
  have all (j : ℕ) : p (D ⊓ fun _ => j * r) := by
    induction j with
    | zero => convert zero using 1; ext y; simpa using hD.nonneg y
    | succ j ih =>
      obtain ⟨χ, -, mem, full, h⟩ := layer _ (by positivity) ih s
      convert h using 1
      ext y
      by_cases hy : y ∈ tsupport D
      · obtain ⟨x, hx, near⟩ := mem_iUnion₂.1 (hs hy)
        simp [full x hx y near, add_mul]
      · simp only [Pi.inf_apply, image_eq_zero_of_notMem_tsupport hy]
        rw [min_eq_left (by positivity), min_eq_left (le_trans (by positivity) (mem y).1)]
  obtain ⟨C, hC⟩ := hD.lipschitz.continuous.bddAbove_range_of_hasCompactSupport hD.hasCompactSupport
  obtain ⟨j, hj⟩ := exists_nat_ge (C / r)
  have le : D ≤ fun _ => j * r := fun y => (hC ⟨y, rfl⟩).trans ((div_le_iff₀ hr).1 hj)
  simpa only [inf_eq_left.2 le] using all j

end FontaineMazurTheory.Local.Lipschitz
