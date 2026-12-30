import Gln.GaussianModel.AllRanks.Theta.TwistedHeights
import Gln.GaussianModel.AllRanks.Heights.Discrepancy
import Gln.GaussianModel.Foundations.Sheaves.Main
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Basic
import Gln.GaussianModel.Foundations.Places.Main
import Gln.GaussianModel.Foundations.Places.Values

namespace FormsAsCovers.Graph.Base
open GaussianFoundations Lin.Sub Maass Grand Grand.Theta
open GaussianFoundations.Reduction (lenAt_snd lenAt_fst)

variable {L : Lin} [World L] {z x : Auto L} {E E' : L.Div} {ε : ℝ} {R B : L.Sub (Unit ⊕ Unit)}

structure HasDivisor (z : Auto L) (E E' : L.Div) : Prop where
  scalar : On ∅ z.1.graph
  nonneg : 0 ≤ E
  nonneg' : 0 ≤ E'
  deg_eq : ddeg E' = ddeg E
  size : HasSize z.1.graph (ddeg E) 0
  zeros : lenAt E .snd z.1.graph = 0
  poles : lenAt E' .snd z⁻¹.1.graph = 0

structure HasZeros (ε : ℝ) (E : L.Div) (x : Auto L) : Prop where
  size : HasSize x.1.graph ((1 + ε) * ddeg E) ε
  le : lenAt E .snd x.1.graph ≤ ε * ddeg E

theorem twistHt_eq (p : 0 ≤ E) (R : L.Sub (Unit ⊕ Unit)) : twistHt E R = ht R + lenAt E .snd R := by
  rw [lenAt_snd p, twistHt, deg]; ring

theorem ht_relSymm (b : Bdl R) : ht R.relSymm = ht R := by simpa using twistHt_relSymm (D := 0) (by simp) b

theorem lenAt_relSymm (p : 0 ≤ E) (b : Bdl R) : lenAt E .snd R.relSymm = lenAt E .fst R := by
  have := deg_relSymm (-E) 0 b
  rw [lenAt_snd p, lenAt_fst p]; simp only [deg, ht_relSymm b] at this; linarith

theorem lenAt_le_of_dist {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y : L.Sub ι} (p : 0 ≤ E) (d : dist X Y ≤ ε) :
    lenAt E f X ≤ lenAt E f Y + ε * ddeg E := by
  nlinarith [(le_abs_self _).trans (Places.abs_lenAt_sub_le f X Y p), divisor_degree_nonneg p]

theorem map_snd_graph (x : Auto L) : x.1.graph.map .snd = ⊤ := (Auto.graphIso x).target

theorem le_rk_map (d : dist B x.1.graph ≤ ε) : 1 - ε ≤ rk (B.map .snd) := by
  have := (abs_rk_sub_le (B.map .snd) (x.1.graph.map .snd)).trans ((dist_map_le ..).trans d)
  simp only [map_snd_graph, rk_top, Nat.card_unique, Nat.cast_one] at this
  linarith [(abs_le.1 this).1]

theorem twistHt_le (p : 0 ≤ E) (q : 0 ≤ E') (R : L.Sub (Unit ⊕ Unit)) :
    twistHt (E - E') R ≤ ht R - rk R * ddeg E' + lenAt E .snd R + lenAt E' .fst R := by
  have a := vol_sup_add_inf (Sum.elim (fun _ => -E') fun _ => 0) (Sum.elim (fun _ => 0) fun _ => -E) R
  have b := Degrees.vol_add (Sum.elim (fun _ => 0) fun _ => -(E - E')) (-E') R
  rw [show (Sum.elim (fun _ : Unit => -E') fun _ : Unit => 0) ⊔ (Sum.elim (fun _ => 0) fun _ => -E) = fun _ => 0 by funext i; cases i <;> simpa,
    show (Sum.elim (fun _ : Unit => -E') fun _ : Unit => 0) ⊓ (Sum.elim (fun _ => 0) fun _ => -E) = fun i => Sum.elim (fun _ => 0) (fun _ => -(E - E')) i + -E' by
      funext i; cases i <;> simp [p, q]; abel, b, Degrees.vol_zero] at a
  rw [lenAt_snd p, lenAt_fst q, twistHt, deg]
  change _ ≤ _ + (_ + _ * ddeg (-E')) at a
  rw [map_neg] at a; linarith

namespace HasDivisor
variable (h : HasDivisor z E E')
include h

theorem inv : HasDivisor z⁻¹ E' E :=
  ⟨Auto.inv_mem h.scalar, h.nonneg', h.nonneg, h.deg_eq.symm, by rw [Auto.graph_inv, h.deg_eq]; exact h.size.relSymm, h.poles, by rw [inv_inv, h.zeros]⟩

theorem bundle_graph₂ : Bdl z.1.graph := (hasSize_zero.1 h.size).1

theorem twistHt_le : twistHt (E - E') z.1.graph ≤ 0 := by
  have := Base.twistHt_le h.nonneg h.nonneg' z.1.graph
  rw [← lenAt_relSymm h.nonneg' h.bundle_graph₂, ← Auto.graph_inv, h.zeros, h.poles, h.deg_eq] at this
  simp at this; linarith [(hasSize_zero.1 h.size).2]

theorem hasZeros (k : HasSize (z⁻¹ * x).1.graph (ε * ddeg E) ε) : HasZeros (7 * ε) E x := by
  have e := k.error_nonneg; have n := divisor_degree_nonneg h.nonneg
  have s := h.size.relComp k
  rw [← Auto.graph_mul, mul_inv_cancel_left] at s
  refine ⟨s.mono (by nlinarith) (by linarith), ?_⟩
  obtain ⟨B, b, l, d⟩ := id k
  replace d : dist (z.1.graph.relComp B) x.1.graph ≤ ε := by
    have := dist_relComp z.1.graph z.1.graph B (z⁻¹ * x).1.graph
    rw [← Auto.graph_mul, mul_inv_cancel_left, dist_self] at this; linarith
  have t := twistHt_relComp (D := 0) (D' := E) (by simp) b h.bundle_graph₂
  rw [add_zero, twistHt_zero, twistHt_eq h.nonneg, twistHt_eq h.nonneg, h.zeros] at t
  have u := HasSize.relComp ⟨_, Class.relComp _ h.bundle_graph₂ b, le_rfl, d⟩ k.relSymm
  rw [← Auto.graph_inv, ← Auto.graph_mul, show x * (z⁻¹ * x)⁻¹ = z by group] at u
  obtain ⟨S, c, l', d'⟩ := u
  have w : rk (S.map .snd) * ddeg E ≤ twistHt E S := by have := deg_le_snd 0 (-E) c; rw [twistHt]; simp at this; linarith
  rw [twistHt_eq h.nonneg] at w
  nlinarith [le_rk_map d', lenAt_le_of_dist .snd h.nonneg d', h.zeros, lenAt_le_of_dist .snd h.nonneg ((dist_comm ..).trans_le d), (hasSize_zero.1 h.size).2]

theorem size_of_twistHt (b : Bdl B) (d : dist B x.1.graph ≤ ε) : HasSize (z⁻¹ * x).1.graph (twistHt (E - E') B) ε := by
  have t := twistHt_relComp (D := E - E') (D' := E' - E) (by simp [h.deg_eq]) b h.inv.bundle_graph₂
  rw [sub_add_sub_cancel, sub_self, twistHt_zero] at t
  exact ⟨_, Class.relComp _ h.inv.bundle_graph₂ b, by linarith [h.inv.twistHt_le], by grw [Auto.graph_mul, dist_relComp, dist_self, zero_add, d]⟩

theorem size_of_zeros (k : HasZeros ε E x) (k' : HasZeros ε E' x⁻¹) : HasSize (z⁻¹ * x).1.graph (6 * ε * ddeg E) ε := by
  obtain ⟨B, b, l, d⟩ := k.size
  refine (h.size_of_twistHt b d).mono ((Base.twistHt_le h.nonneg h.nonneg' B).trans ?_) le_rfl
  have a := lenAt_le_of_dist .snd h.nonneg' (X := B.relSymm) (Y := x⁻¹.1.graph) (ε := ε) (by rw [Auto.graph_inv]; exact (dist_comap_le ..).trans d)
  have c := k'.le
  rw [lenAt_relSymm h.nonneg' b] at a; rw [h.deg_eq] at a c ⊢
  nlinarith [lenAt_le_of_dist .snd h.nonneg d, k.le, (le_rk_map d).trans (rk_map_le ..), divisor_degree_nonneg h.nonneg]

end HasDivisor
end FormsAsCovers.Graph.Base
