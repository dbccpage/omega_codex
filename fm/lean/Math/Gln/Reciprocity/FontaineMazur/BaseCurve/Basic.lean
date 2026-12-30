import Gln.Reciprocity.FontaineMazur.BaseCurve.Defs
import Gln.Reciprocity.FontaineMazur.WeilPairing.SmoothFunctions.Basic

open MeasureTheory Real Filter Topology MetricLattice

namespace FontaineMazurTheory

open Weil

variable {Λ : DepthSpace} {E : Bundle Λ} {S : (ℝ → ℝ) → E.Sub} {D D' L M M' : ℝ → ℝ}

namespace BaseCurve

namespace IsDivisor

theorem apply_nonneg (hD : IsDivisor D) (u : ℝ) : 0 ≤ D u := hD.nonneg u

theorem zero : IsDivisor 0 := ⟨le_rfl, integrable_zero ..⟩

theorem add (hD : IsDivisor D) (hD' : IsDivisor D') : IsDivisor (D + D') :=
  ⟨add_nonneg hD.1 hD'.1, hD.2.add hD'.2⟩

theorem sub (hD : IsDivisor D) (hD' : IsDivisor D') (le : D' ≤ D) : IsDivisor (D - D') :=
  ⟨sub_nonneg.2 le, hD.2.sub hD'.2⟩

theorem smul (hD : IsDivisor D) {t : ℝ} (ht : 0 ≤ t) : IsDivisor (t • D) :=
  ⟨smul_nonneg ht hD.1, hD.2.smul t⟩

theorem sup (hD : IsDivisor D) (hD' : IsDivisor D') : IsDivisor (D ⊔ D') :=
  ⟨le_sup_of_le_left hD.1, hD.2.sup hD'.2⟩

theorem inf (hD : IsDivisor D) (hD' : IsDivisor D') : IsDivisor (D ⊓ D') :=
  ⟨le_inf hD.1 hD'.1, hD.2.inf hD'.2⟩

protected theorem indicator (hD : IsDivisor D) {s : Set ℝ} (hs : MeasurableSet s) : IsDivisor (s.indicator D) :=
  ⟨Set.indicator_nonneg fun u _ => hD.1 u, hD.2.indicator hs⟩

protected theorem translate (hD : IsDivisor D) (a : ℝ) : IsDivisor (translate a D) :=
  ⟨fun u => hD.1 (u - a), hD.2.comp_sub_right a⟩

theorem of_regular (hD : Regular D) (h0 : 0 ≤ D) : IsDivisor D := ⟨h0, hD.integrable⟩

theorem of_isTest (hD : IsTest D) (h0 : 0 ≤ D) : IsDivisor D := ⟨h0, hD.integrable⟩

theorem le_add_right (hD : IsDivisor D) : L ≤ L + D := le_add_of_nonneg_right hD.1

theorem le_add_left (hD : IsDivisor D) : L ≤ D + L := le_add_of_nonneg_left hD.1

theorem deg_nonneg (hD : IsDivisor D) : 0 ≤ deg D := Weil.deg_nonneg hD.1

theorem deg_add (hD : IsDivisor D) (hD' : IsDivisor D') : deg (D + D') = deg D + deg D' :=
  integral_add hD.2 hD'.2

theorem deg_mono (hD : IsDivisor D) (hD' : IsDivisor D') (le : D ≤ D') : deg D ≤ deg D' :=
  integral_mono hD.2 hD'.2 le

theorem deg_inf_add_deg_sup (hD : IsDivisor D) (hD' : IsDivisor D') :
    deg (D ⊓ D') + deg (D ⊔ D') = deg D + deg D' := by
  rw [← (hD.inf hD').deg_add (hD.sup hD'), inf_add_sup, hD.deg_add hD']

theorem deg_sup_sub_deg_inf (hD : IsDivisor D) (hD' : IsDivisor D') :
    deg (D ⊔ D') - deg (D ⊓ D') = ∫ u, |D u - D' u| := by
  rw [deg, deg, ← integral_sub (hD.sup hD').2 (hD.inf hD').2]
  simp only [Pi.sup_apply, Pi.inf_apply, max_sub_min_eq_abs']

end IsDivisor

theorem add_sup_add_of_disjoint (hD : 0 ≤ D) (hD' : 0 ≤ D') (h : ∀ u, D u = 0 ∨ D' u = 0) :
    (L + D) ⊔ (L + D') = L + D + D' := by
  ext u
  have := hD u; have := hD' u
  rcases h u with h | h <;> simp_all

theorem add_inf_add_of_disjoint (hD : 0 ≤ D) (hD' : 0 ≤ D') (h : ∀ u, D u = 0 ∨ D' u = 0) :
    (L + D) ⊓ (L + D') = L := by
  ext u
  have := hD u; have := hD' u
  rcases h u with h | h <;> simp_all

theorem Apart.disjoint {p : ℕ} (h : Apart p D D') (u : ℝ) : D u = 0 ∨ D' u = 0 := by simpa using h u 0

theorem FermatBelow.mono {ϖ : Λ} {p : ℕ} (h : FermatBelow ϖ p S M) (le : M' ≤ M) : FermatBelow ϖ p S M' :=
  fun _ _ _ _ _ hL hD hD' h₁ h₂ => h hL hD hD' (h₁.trans le) (h₂.trans le)

theorem UnramifiedBelow.mono {ϖ : Λ} {p : ℕ} (h : UnramifiedBelow ϖ p S M) (le : M' ≤ M) :
    UnramifiedBelow ϖ p S M' := fun _ _ _ _ hL hD hD' h₁ => h hL hD hD' (h₁.trans le)

namespace RochBelow

variable (h : RochBelow S M)

include h

theorem mono (le : M' ≤ M) : RochBelow S M' :=
  ⟨fun hD l => h.val_eq hD (l.trans le), fun hD hD' l l' => h.map_sup hD hD' (l.trans le) (l'.trans le)⟩

theorem anti (hD : IsDivisor D) (hD' : IsDivisor D') (le : D ≤ D') (le' : D' ≤ M) : S D' ≤ S D := by
  rw [← inf_eq_right, ← h.map_sup hD hD' (le.trans le') le', sup_of_le_right le]

theorem val_of_le (hD : IsDivisor D) (le : D ≤ M) (hd : deg D ≤ E.dim) : val (S D) = E.dim - deg D := by
  rw [h.val_eq hD le, max_eq_left (sub_nonneg.2 hd)]

theorem eq_bot (hD : IsDivisor D) (le : D ≤ M) (hd : E.dim ≤ deg D) : S D = ⊥ :=
  CompleteMetricLattice.eq_bot_of_val_nonpos (by rw [h.val_eq hD le, max_eq_right (sub_nonpos.2 hd)])

theorem map_zero (le : 0 ≤ M) : S 0 = ⊤ :=
  eq_of_le_of_val_le le_top (by simp [h.val_eq .zero le])

theorem map_inf (hD : IsDivisor D) (hD' : IsDivisor D') (le : D ≤ M) (le' : D' ≤ M)
    (hd : deg (D ⊔ D') ≤ E.dim) : S (D ⊓ D') = S D ⊔ S D' := by
  have s := hD.sup hD'
  have i := hD.inf hD'
  refine (eq_of_le_of_val_le (sup_le (h.anti i hD inf_le_left le) (h.anti i hD' inf_le_right le')) ?_).symm
  have := val_sup_add_val_inf (S D) (S D')
  rw [← h.map_sup hD hD' le le', h.val_of_le s (sup_le le le') hd,
    h.val_of_le hD le ((hD.deg_mono s le_sup_left).trans hd),
    h.val_of_le hD' le' ((hD'.deg_mono s le_sup_right).trans hd)] at this
  rw [h.val_of_le i (inf_le_of_left_le le) ((i.deg_mono s inf_le_sup).trans hd)]
  linarith [hD.deg_inf_add_deg_sup hD']

theorem relVal_le (hD : IsDivisor D) (hD' : IsDivisor D') (le : D ≤ M) (le' : D' ≤ M) :
    relVal (S D) (S D') ≤ deg (D ⊔ D') - deg D := by
  rw [relVal, ← h.map_sup hD hD' le le', h.val_eq hD le, h.val_eq (hD.sup hD') (sup_le le le')]
  have := hD.deg_mono (hD.sup hD') le_sup_left
  grind

theorem dist_le (hD : IsDivisor D) (hD' : IsDivisor D') (le : D ≤ M) (le' : D' ≤ M) :
    dist (S D) (S D') ≤ ∫ u, |D u - D' u| := by
  have := h.relVal_le hD' hD le' le
  rw [sup_comm] at this
  rw [dist_eq_relVal_add_relVal, ← hD.deg_sup_sub_deg_inf hD']
  linarith [h.relVal_le hD hD' le le', hD.deg_inf_add_deg_sup hD']

protected theorem tendsto {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ} (hF : ∀ᶠ i in l, IsDivisor (F i) ∧ F i ≤ M)
    (hD : IsDivisor D) (le : D ≤ M) (lim : Tendsto (fun i => ∫ u, |F i u - D u|) l (𝓝 0)) :
    Tendsto (fun i => S (F i)) l (𝓝 (S D)) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hF.mono fun _ hi => h.dist_le hi.1 hD hi.2 le) lim

theorem inf_of_disjoint (hL : IsDivisor L) (hD : IsDivisor D) (hD' : IsDivisor D')
    (disj : ∀ u, D u = 0 ∨ D' u = 0) (le : L + D + D' ≤ M) : S (L + D) ⊓ S (L + D') = S (L + D + D') := by
  rw [← add_sup_add_of_disjoint hD.1 hD'.1 disj] at le ⊢
  exact (h.map_sup (hL.add hD) (hL.add hD') (le_sup_left.trans le) (le_sup_right.trans le)).symm

theorem sup_of_disjoint (hL : IsDivisor L) (hD : IsDivisor D) (hD' : IsDivisor D')
    (disj : ∀ u, D u = 0 ∨ D' u = 0) (le : L + D + D' ≤ M) (hd : deg (L + D + D') ≤ E.dim) :
    S (L + D) ⊔ S (L + D') = S L := by
  rw [← add_sup_add_of_disjoint hD.1 hD'.1 disj] at le hd
  rw [← h.map_inf (hL.add hD) (hL.add hD') (le_sup_left.trans le) (le_sup_right.trans le) hd,
    add_inf_add_of_disjoint hD.1 hD'.1 disj]

end RochBelow

end BaseCurve

namespace IsBaseCurve

open BaseCurve

variable {P : PrimeDepths Λ} (h : IsBaseCurve P S) {p : ℕ}

include h

theorem rochBelow (M : ℝ → ℝ) : RochBelow S M := ⟨fun hD _ => h.val_eq hD, fun hD hD' _ _ => h.map_sup hD hD'⟩

theorem fermatBelow (hp : p.Prime) (M : ℝ → ℝ) : FermatBelow (P p) p S M :=
  fun _ _ _ _ _ hL hD hD' _ _ => h.fermat hp hL hD hD'

theorem unramifiedBelow (hp : p.Prime) (M : ℝ → ℝ) : UnramifiedBelow (P p) p S M :=
  fun _ _ _ _ hL hD hD' _ => h.unramified hp hL hD hD'

theorem anti (hD : IsDivisor D) (hD' : IsDivisor D') (le : D ≤ D') : S D' ≤ S D :=
  (h.rochBelow _).anti hD hD' le le_rfl

theorem val_of_le (hD : IsDivisor D) (hd : deg D ≤ E.dim) : val (S D) = E.dim - deg D :=
  (h.rochBelow _).val_of_le hD le_rfl hd

theorem eq_bot (hD : IsDivisor D) (hd : E.dim ≤ deg D) : S D = ⊥ := (h.rochBelow _).eq_bot hD le_rfl hd

theorem map_zero : S 0 = ⊤ := (h.rochBelow _).map_zero le_rfl

theorem map_inf (hD : IsDivisor D) (hD' : IsDivisor D') (hd : deg (D ⊔ D') ≤ E.dim) :
    S (D ⊓ D') = S D ⊔ S D' := (h.rochBelow _).map_inf hD hD' le_sup_left le_sup_right hd

theorem dist_le (hD : IsDivisor D) (hD' : IsDivisor D') : dist (S D) (S D') ≤ ∫ u, |D u - D' u| :=
  (h.rochBelow _).dist_le hD hD' le_sup_left le_sup_right

protected theorem tendsto {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ} (hF : ∀ᶠ i in l, IsDivisor (F i))
    (hD : IsDivisor D) (lim : Tendsto (fun i => ∫ u, |F i u - D u|) l (𝓝 0)) :
    Tendsto (fun i => S (F i)) l (𝓝 (S D)) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hF.mono fun _ hi => h.dist_le hi hD) lim

theorem inf_of_disjoint (hL : IsDivisor L) (hD : IsDivisor D) (hD' : IsDivisor D')
    (disj : ∀ u, D u = 0 ∨ D' u = 0) : S (L + D) ⊓ S (L + D') = S (L + D + D') :=
  (h.rochBelow _).inf_of_disjoint hL hD hD' disj le_rfl

theorem sup_of_disjoint (hL : IsDivisor L) (hD : IsDivisor D) (hD' : IsDivisor D')
    (disj : ∀ u, D u = 0 ∨ D' u = 0) (hd : deg (L + D + D') ≤ E.dim) : S (L + D) ⊔ S (L + D') = S L :=
  (h.rochBelow _).sup_of_disjoint hL hD hD' disj le_rfl hd

end IsBaseCurve

end FontaineMazurTheory
