import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.InvariantFunctions

noncomputable section
namespace RankTwoForms.Leaf.JetValueComparison
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset
open Angle (spot mesh)

variable {τ : Scale} {F : Lin} [Tensor F] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} (H : Heights 𝓛.toFunctions) {X T : Sys 𝓛} {δ w : ℝ} {d : ℕ} {S : Set Site}

def Sys.part (T : Sys 𝓛) (d : ℕ) : Sys 𝓛 := .all (Ico 1 d) fun j => T.rot (spot d j)

def Sys.piece (T : Sys 𝓛) (d : ℕ) (X : Sys 𝓛) : Sys 𝓛 := (T.part d).inf (X.sup T)

def Sys.Slow (X : Sys 𝓛) (d : ℕ) (w : ℝ) : Prop := ∀ᶠ z in generic, ∀ θ, ‖θ‖ ≤ 3 * mesh d → dist (X.fn (z + (θ, 0))) (X.fn z) ≤ w

theorem Sys.Slow.nonneg (h : X.Slow d w) : 0 ≤ w := dist_nonneg.trans (h.exists.choose_spec 0 (by simpa using (Angle.mesh_pos d).le))

theorem Sys.Slow.rot (h : X.Slow d w) (φ) : (X.rot φ).Slow d w := ((tendsto_add (φ, 0)).eventually h).mono fun z h => by simpa [add_right_comm z] using h

theorem exists_spot_add_spot_eq {i j : ℕ} (l : i < j) (l' : j < d) : ∃ k ∈ Ico 1 d, spot d j + spot d k = spot d i :=
  ⟨d + i - j, by grind, by rw [Nat.cast_sub (by omega)]; simp [Angle.spot_sub, Angle.spot_add]⟩

theorem part_le_arc {i : ℕ} (p : 0 < i) (l : i < d) (z) : (T.part d).fn z ≤ T.fn (z + arc d i) := by
  rw [Sys.part, Sys.all_fn]; exact Finset.inf_le (mem_Ico.2 ⟨p, l⟩)

theorem part_le {i j : ℕ} (l : i < j) (l' : j < d) (z) : (T.part d).fn (z + arc d j) ≤ T.fn (z + arc d i) :=
  have ⟨_, m, e⟩ := exists_spot_add_spot_eq l l'; (Finset.inf_le m).trans (by simp [arc_eq, add_assoc, e])

structure Label (S : Set Site) (d : ℕ) (δ : ℝ) (T : Sys 𝓛) : Prop extends IsLabel 𝓛.toFunctions d δ T.fn where
  three : 3 ≤ d
  error : 0 < δ
  size_eq : T.size = δ
  on_fn (z) : On Sᶜ (T.fn z)
  on_jet (m θ) : On (𝒜.sites ∪ Sᶜ) (T.jet m θ)

namespace Label
variable (h : Label S d δ T)
include h

theorem le_mul : δ ≤ d * δ := le_mul_of_one_le_left h.error.le (mod_cast h.pos)

theorem sum_size {I : Finset ℕ} (l : I ⊆ range d) : ∑ j ∈ I, (T.rot (spot d j)).size ≤ d * δ := by
  simpa [h.size_eq, h.error] using card_le_card l

theorem size_part : (T.part d).size ≤ d * δ := h.sum_size (I := Ico 1 d) (by grind)

theorem on_part (m θ) : On (𝒜.sites ∪ Sᶜ) ((T.part d).jet m θ) := by rw [Sys.part, Sys.all_jet]; exact Class.finsetInf _ fun _ _ => h.on_jet ..

theorem on_part_fn (z) : On Sᶜ ((T.part d).fn z) := by rw [Sys.part, Sys.all_fn]; exact Class.finsetInf _ fun _ _ => h.on_fn _

theorem ranks : ∀ᶠ z in generic, rk ((T.part d).fn z ⊓ T.fn z) ≤ δ ∧ 1 / d - d * δ ≤ rk ((T.part d).fn z) ∧ exc ⊤ ((T.part d).fn z ⊔ T.fn z) ≤ 3 * (d * δ) := by
  filter_upwards [h.exhausts, h.rk_near, eventually_rotate h.rk_near] with z a b c
  rw [show range d = insert 0 (Ico 1 d) by grind [h.pos], inf_insert, inf_comm, Nat.cast_zero, arc_zero, add_zero] at a
  replace a : rk ((T.part d).fn z ⊓ T.fn z) ≤ δ := a
  have e : exc ⊤ ((T.part d).fn z) ≤ ∑ _ ∈ Ico 1 d, (1 / d + δ) := (excess_finsetInf_le_sum₅ ..).trans <| sum_le_sum fun j _ => by
    simpa [exc, arc_eq, add_comm δ] using (abs_le.1 (c (arc d j) rfl)).2
  have u : (d : ℝ) * (1 / d) = 1 := by have := h.pos; field_simp
  have : (0 : ℝ) ≤ 1 / d := by positivity
  simp [exc, Nat.cast_sub h.pos, -one_div] at e ⊢
  refine ⟨a, ?_, ?_⟩ <;> linarith [h.error, h.le_mul, rk_sup_add_inf ((T.part d).fn z) (T.fn z), (abs_le.1 b).2]

theorem le_rank : 1 / d - d * δ ≤ rank (T.part d).fn := (T.part d).isFn.le_rank (h.ranks.mono fun _ h => h.2.1)

theorem cover : ∀ᶠ z in generic, exc ⊤ ((range d).sup fun i => (T.part d).fn (z + arc d i)) ≤ d * (3 * (d * δ)) + δ := by
  filter_upwards [h.exhausts, eventually_rotate h.ranks] with z a b
  suffices ∀ k ≤ d, exc ⊤ ((range d).sup fun i => (T.part d).fn (z + arc d i)) ≤ k * (3 * (d * δ)) +
    exc ((range k).inf fun i => T.fn (z + arc d i)) ((range d).sup fun i => (T.part d).fn (z + arc d i)) by grw [this d le_rfl, excess_le_rk₂, a]
  intro k l
  induction k with
  | zero => simp
  | succ k ih =>
    have step {P E T Z : F.Sub Unit} (p : E ≤ P) (z : E ≤ Z) : exc P Z ≤ exc ⊤ (E ⊔ T) + exc (T ⊓ P) Z := by
      grw [excess_triangle₄ P ((E ⊔ T) ⊓ P), ← excess_inf_right_le ⊤ _ P, ← excess_sup_right_le (T ⊓ P) Z E, top_inf_eq, sup_of_le_left z, sup_comm _ E, sup_inf_assoc_of_le _ p]
    grw [ih (by omega), step (Finset.le_inf fun i m => part_le (mem_range.1 m) l z) (le_sup_of_le (mem_range.2 l) le_rfl), (b (arc d k) rfl).2.2, range_add_one,
      inf_insert]
    push_cast; linarith

theorem excess_le (ψ) : (T.part d).excess T ψ ≤ MeasureTheory.volume.real ((· - ψ) ⁻¹' Angle.tile d 0 ∩ Angle.tile d 0) + δ :=
  le_of_tendsto (Sys.tendsto_excess ..) <| h.covers.mono fun z c => (c (Ico 1 d) (by grind) ψ).trans_eq <| by
    congr 2; ext; simp [Angle.index_lt h.pos]

theorem excess_far {ψ} (l : 3 * mesh d < ‖ψ‖) : (T.part d).excess T ψ ≤ δ := by
  grw [h.excess_le, Set.eq_empty_of_forall_notMem (s := _ ∩ Angle.tile d 0) fun φ m => ?_]; · simp
  have a := Angle.norm_sub_spot h.pos φ; have b := Angle.norm_sub_spot h.pos (φ - ψ)
  simp at m; simp [m] at a b; linarith [norm_le_insert φ ψ, Angle.mesh_pos d]

theorem mean_excess : d * mean ((T.part d).excess T) ≤ 1 / d + 10 * (d * δ) := mul_mean_le h.pos (by fun_prop) 0 fun r _ => by
  have m (j) : MeasurableSet ((fun φ => Angle.index d (φ - r)) ⁻¹' {j}) := measurable_sub_const r Angle.measurableSet_tile
  have := (MeasureTheory.sum_measureReal_preimage_singleton (μ := MeasureTheory.volume.restrict (Angle.tile d 0)) (range d) fun j _ => m j).trans_le
    (MeasureTheory.measureReal_mono (Set.subset_univ _))
  simp only [MeasureTheory.measureReal_restrict_apply (m _), MeasureTheory.measureReal_restrict_apply_univ, Angle.volume_tile h.pos] at this
  grw [sum_le_sum fun _ _ => h.excess_le _, sum_add_distrib]
  refine add_le_add (le_of_eq_of_le (sum_congr rfl fun j l => ?_) this) (by simp; linarith [h.error, h.le_mul])
  congr 2; ext φ
  simpa [sub_sub, add_comm r] using (Set.ext_iff.1 (Angle.tile_eq (mem_range.1 l)) (φ - r)).symm

theorem excess_piece (o : ∀ z, On S (X.fn z)) (s : X.Slow d w) (ψ) : (T.piece d X).excess (X.sup T) ψ ≤ w * (T.part d).excess T ψ + 2 * δ := by
  have p := s.nonneg
  have q : 0 ≤ (T.part d).excess T ψ := ge_of_tendsto' (Sys.tendsto_excess ..) fun _ => exc_nonneg ..
  have main (w) (l : ∀ᶠ z in generic, exc (X.fn z) (X.fn (z + (ψ, 0))) ≤ w) : (T.piece d X).excess (X.sup T) ψ ≤ δ + w * (T.part d).excess T ψ := by
    refine le_of_tendsto_of_tendsto (Sys.tendsto_excess ..) (((Sys.tendsto_excess ..).const_mul w).const_add δ) ((h.ranks.and l).mono fun z ⟨r, l⟩ => ?_)
    have e := h.on_part_fn z
    refine (excess_triangle₄ _ (X.fn z ⊓ (T.part d).fn z) _).trans (add_le_add (le_trans ?_ r.1) ((excess_inf_sup_of_on_compl₂ (o _) (o _) e (h.on_fn _)).trans_le (by gcongr; simp)))
    rw [Sys.piece, Sys.inf_fn, Sys.sup_fn]
    generalize (T.part d).fn z = E at *
    have a := inf_sup_pow (X := E) (X' := T.fn z) (Q := X.fn z) (by sites) (by sites [h.on_fn z])
    have : E ⊓ (X.fn z ⊔ T.fn z) ≤ E ⊓ T.fn z ⊔ X.fn z ⊓ E := by
      simp only [pow_unit] at a; rw [← sup_inf_assoc_of_le _ inf_le_left, a, sup_comm]; exact le_inf (inf_le_inf_right _ le_sup_left) inf_le_left
    grw [this, excess_sup_le₂, excess_self₃, excess_le_rk₂, add_zero]
  obtain l | l := lt_or_ge (3 * mesh d) ‖ψ‖
  · nlinarith [main 1 (.of_forall fun z => (excess_le_rk₂ ..).trans (by simpa using rk_le_card (X.fn z))), h.excess_far l]
  linarith [main w (s.mono fun z s => (excess_le_dist₂ ..).trans ((dist_comm ..).trans_le (s ψ l))), h.error]

variable [LabelClaim] [Complete F] [IsRich F]

theorem mass : ∀ᶠ x in late H, d * mean (x.gap (T.part d) T) ≤ 1 / d + 11 * (d * δ) :=
  (eventually_mean_gap H (T.part d) T h.error).mono fun x l => by grw [l]; linarith [h.mean_excess]

theorem follows (o : ∀ z, On S (X.fn z)) (s : X.Slow d w) :
    ∀ᶠ x in late H, d * mean (x.gap (T.piece d X) (X.sup T)) ≤ w * (1 / d + 10 * (d * δ)) + 3 * (d * δ) :=
  (eventually_mean_gap H (T.piece d X) (X.sup T) h.error).mono fun x l => by
    have p := s.nonneg
    grw [l, mean.mono (h.excess_piece o s), ← h.mean_excess]; simp; linarith

end Label
end RankTwoForms.Leaf.JetValueComparison
