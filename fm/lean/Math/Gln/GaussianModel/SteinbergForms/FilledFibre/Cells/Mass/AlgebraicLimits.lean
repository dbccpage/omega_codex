import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.Defs

noncomputable section
namespace SteinbergForms.Filling.Cells
open SteinbergRankThree.Half Filter Set
open SteinbergForms.Local (ring add_le sub_le limits)
open SteinbergForms.Leaf (toC norm_toC)

namespace Mass
variable {α E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y z : E} {B : ℝ}

theorem sum_le {s : Finset α} {f : α → E} (p : 0 ≤ B) (h : ∀ a, ‖f a‖ ≤ B) : ‖∑ a ∈ s, f a‖ ≤ B :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg p fun a _ => h a

theorem near_trans (h : ‖x - y‖ ≤ B) (k : ‖y - z‖ ≤ B) : ‖x - z‖ ≤ B := by simpa using (IsUltrametricDist.norm_add_le_max ..).trans (max_le h k)

theorem le_of_near (h : ‖x - y‖ ≤ B) (k : ‖y‖ ≤ B) : ‖x‖ ≤ B := by simpa using near_trans (z := 0) h (by simpa)

theorem le_of_near' (h : ‖y - x‖ ≤ B) (k : ‖y‖ ≤ B) : ‖x‖ ≤ B := le_of_near (norm_sub_rev y x ▸ h) k

end Mass
open Mass

variable [SteinbergRankThree.Datum] {S T α β R R' : Type} [CommRing R] [Algebra R Cl] [CommRing R'] [Algebra R' Cl] {A : Subalgebra R (S → Cl)} {Y : Set S} {Z : Set T}
  {u : α → S → Cl} {v : β → T → Cl} {φ : S → T} {ε B : ℝ} {f g : S → Cl}

namespace closed

theorem bdd (h : f ∈ closed Y A) : ∀ᶠ N in atTop, ∀ s ∈ Y, ‖f s‖ ≤ N :=
  let ⟨M, _, k⟩ := h.1; (eventually_ge_atTop M).mono fun _ l s m => (k s m).trans l

theorem near (h : f ∈ closed Y A) (p : 0 < ε) : ∃ g ∈ A, ∀ s ∈ Y, ‖g s - f s‖ ≤ ε := h.2 ε p

theorem of_mem (h : f ∈ A) (l : ∀ s ∈ Y, ‖f s‖ ≤ B) : f ∈ closed Y A :=
  ⟨⟨max B 1, by simp, fun s m => le_max_of_le_left (l s m)⟩, fun ε p => ⟨f, h, by simp [p.le]⟩⟩

theorem of_near (h : ∀ ε > 0, ∃ g ∈ closed Y A, ∀ s ∈ Y, ‖g s - f s‖ ≤ ε) : f ∈ closed Y A := by
  refine ⟨?_, fun ε p => let ⟨_, m, k⟩ := h ε p; (near m p).imp fun _ => .imp_right fun l s m => near_trans (l s m) (k s m)⟩
  obtain ⟨g, m, k⟩ := h 1 one_pos
  obtain ⟨N, l, b⟩ := ((eventually_ge_atTop 1).and (bdd m)).exists
  exact ⟨N, by linarith, fun s m => le_of_near' ((k s m).trans l) (b s m)⟩

theorem congr (h : f ∈ closed Y A) (e : ∀ s ∈ Y, f s = g s) : g ∈ closed Y A := of_near fun ε p => ⟨f, h, fun s m => by simp [e s m, p.le]⟩

theorem const {A : Subalgebra Cl (S → Cl)} (c : Cl) : (fun _ => c) ∈ closed Y A := algebraMap_mem _ c

theorem mono {Z} (h : f ∈ closed Y A) (l : Z ⊆ Y) : f ∈ closed Z A :=
  ⟨h.1.imp fun _ => .imp_right fun k s m => k s (l m), fun ε p => (h.2 ε p).imp fun _ => .imp_right fun k s m => k s (l m)⟩

theorem comp' {G f} (h : f ∈ closed Z (Algebra.adjoin R' G)) (m : MapsTo φ Y Z) (c : ∀ r : R', (fun _ => algebraMap R' Cl r) ∈ closed Y A)
    (k : ∀ g ∈ G, (fun s => g (φ s)) ∈ closed Y A) : (fun s => f (φ s)) ∈ closed Y A := of_near fun ε p => by
  obtain ⟨g, i, l⟩ := near h p
  refine ⟨fun s => g (φ s), ?_, fun s o => l _ (m o)⟩
  clear l
  induction i using Algebra.adjoin_induction with
  | mem g m => exact k g m
  | algebraMap r => exact c r
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact mul_mem a b

theorem comp {A : Subalgebra Cl (S → Cl)} {f} (h : f ∈ closed Z (ring v)) (m : MapsTo φ Y Z) (k : ∀ j, (fun s => v j (φ s)) ∈ closed Y A) :
    (fun s => f (φ s)) ∈ closed Y A := comp' h m const (forall_mem_range.2 k)

theorem inv (h : f ∈ closed Y A) (k : g ∈ closed Y A) (l : ∀ s ∈ Y, ‖1 - f s * g s‖ ≤ 1 / 2) : f⁻¹ ∈ closed Y A := of_near fun ε p => by
  obtain ⟨N, N₀, b⟩ := k.1
  obtain ⟨j, o⟩ := exists_pow_lt_of_lt_one (div_pos p N₀) one_half_lt_one
  refine ⟨_, mul_mem k (sum_mem (t := .range j) fun i _ => pow_mem (sub_mem (one_mem _) (mul_mem h k)) i), fun s m => ?_⟩
  have e : ‖f s * g s‖ = 1 := (Local.norm_eq_of_near (y := 1) (by grw [norm_sub_rev, l s m]; norm_num)).trans norm_one
  have z : f s ≠ 0 := fun z => by simp [z] at e
  refine le_trans (le_of_eq ?_) (show ‖1 - f s * g s‖ ^ j * ‖g s‖ ≤ ε by grw [l s m, b s m, o, div_mul_cancel₀ _ N₀.ne'])
  rw [eq_inv_of_mul_eq_one_right ((norm_mul ..).symm.trans e), ← norm_inv, ← norm_pow, ← norm_mul, norm_sub_rev]
  congr 1
  simp only [Pi.mul_apply, Finset.sum_apply, Pi.pow_apply, Pi.sub_apply, Pi.one_apply, Pi.inv_apply]
  have := mul_neg_geom_sum (1 - f s * g s) j
  field_simp; linear_combination -this

end closed

theorem eval_mem_alg {A : Subalgebra Cl (S → Cl)} {v : β → S → Cl} (h : ∀ j, v j ∈ A) (p : MvPolynomial β Cl) : (fun s => p.eval (v · s)) ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact algebraMap_mem A c
  | add _ _ a b => simp only [map_add]; exact add_mem a b
  | mul_X _ j a => simp only [map_mul, MvPolynomial.eval_X]; exact mul_mem a (h j)

theorem mem_ring (u : α → S → Cl) (a) : u a ∈ ring u := Algebra.subset_adjoin ⟨a, rfl⟩

theorem ring_comp {A : Subalgebra Cl (S → Cl)} {f} (h : f ∈ ring v) (k : ∀ j, (fun s => v j (φ s)) ∈ A) : (fun s => f (φ s)) ∈ A := by
  obtain ⟨F, e⟩ := Local.exists_of_mem_ring h
  simpa only [e] using eval_mem_alg k F

theorem over_mono {s t} (l : s ≤ t) (h : f ∈ polysIn u s) : f ∈ polysIn u t := by
  induction h using Algebra.adjoin_induction with
  | mem g m => exact Algebra.subset_adjoin (image_mono l.2 m)
  | algebraMap r => exact algebraMap_mem (polysIn u t) (⟨r, l.1 r.2⟩ : t.1.field)
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact mul_mem a b

theorem closed.over_mono {s t} (l : s ≤ t) (h : f ∈ closed Y (polysIn u s)) : f ∈ closed Y (polysIn u t) :=
  ⟨h.1, fun ε p => (h.2 ε p).imp fun _ => .imp_left (Cells.over_mono l)⟩

theorem over_le_ring {s} (h : f ∈ polysIn u s) : f ∈ ring u :=
  Algebra.adjoin_le (S := (ring u).restrictScalars s.1.field) (forall_mem_image.2 fun a _ => mem_ring u a) h

namespace regular

theorem of_closed {s} (h : f ∈ closed Y (polysIn u s)) : f ∈ regular Y u := (eventually_ge_atTop s).mono fun _ l => closed.over_mono l h

theorem closed (h : f ∈ regular Y u) : f ∈ closed Y (ring u) :=
  let ⟨_, h⟩ := Eventually.exists h; ⟨h.1, fun ε p => (h.2 ε p).imp fun _ => .imp_left over_le_ring⟩

theorem congr (h : f ∈ regular Y u) (e : ∀ s ∈ Y, f s = g s) : g ∈ regular Y u := Eventually.mono h fun _ h => closed.congr h e

theorem const (c : Cl) : (fun _ => c) ∈ regular Y u := algebraMap_mem _ c

theorem gen {a} (l : ∀ y ∈ Y, ‖u a y‖ ≤ 1) : u a ∈ regular Y u :=
  of_closed (s := (Classical.arbitrary _, {a})) (closed.of_mem (Algebra.subset_adjoin (by simp)) l)

theorem comp {f} (h : f ∈ regular Z v) (m : MapsTo φ Y Z) (k : ∀ j, (fun s => v j (φ s)) ∈ regular Y u) : (fun s => f (φ s)) ∈ regular Y u := by
  obtain ⟨s, h⟩ := Eventually.exists h
  exact ((eventually_ge_atTop (s.1, ∅)).and (s.2.eventually_all.2 fun j _ => k j)).mono fun t ⟨l, k⟩ =>
    closed.comp' h m (fun r => algebraMap_mem (Cells.closed Y (polysIn u t)) (⟨r, l.1 r.2⟩ : t.1.field)) (forall_mem_image.2 k)

theorem inv (h : f ∈ regular Y u) (k : g ∈ regular Y u) (l : ∀ s ∈ Y, ‖1 - f s * g s‖ ≤ 1 / 2) : f⁻¹ ∈ regular Y u :=
  (Eventually.and h k).mono fun _ h => closed.inv h.1 h.2 l

end regular

theorem limits_of_closed {A : Subalgebra Cl (S → Cl)} (h : f ∈ closed Y A) : (fun y => toC (f y)) ∈ limits A Y :=
  ⟨by simpa only [norm_toC] using h.1, by simpa only [← map_sub, norm_toC] using h.2⟩

theorem limits_of_regular (h : f ∈ regular Y u) : (fun y => toC (f y)) ∈ limits (ring u) Y := limits_of_closed (regular.closed h)

theorem ring_le_regular (h : ∀ a, ∀ y ∈ Y, ‖u a y‖ ≤ 1) : ring u ≤ regular Y u := Algebra.adjoin_le (range_subset_iff.2 fun a => regular.gen (h a))

end SteinbergForms.Filling.Cells
