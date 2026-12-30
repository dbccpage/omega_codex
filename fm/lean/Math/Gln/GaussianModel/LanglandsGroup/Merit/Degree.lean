import Gln.GaussianModel.LanglandsGroup.Merit.Equation
import Gln.GaussianModel.LanglandsGroup.Merit.Degree.DiagonalLattice

namespace LanglandsGroupTheory.SubspaceFromEquations
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Anchored.Displacement Finset Equiv Degree

variable {L : Lin} [World L]

theorem degree {R n : ℕ} {Q : Partition L (Perm (Fin R))} {U X : L.Sub Unit} {S₀ : Set Site} {S : Fin R → Set Site} {σ δ : ℝ}
    {y : Fin R → Fin n → Bool} {Δ : Fin R → Fin n → Bool → L.Div} {J₀ : L.Div} {θ : Fin R → Fin R → Graph L}
    (q : Q.In Neutral) (qo : Q.In (On S₀)) (u : Neutral U) (uo : On S₀ U)
    (spread : ∀ i, ∃ B B' : Fin R → L.Sub Unit, (∀ j, B j ≤ B' j ∧ B' j ≤ Q.map (· i) j) ∧
      univ.sup B ≤ U ∧ U ≤ univ.sup B' ∧ ∑ j, (rk (B' j) - rk (B j)) ≤ σ)
    (off : ∀ j, Disjoint S₀ (S j)) (apart : Pairwise fun j j' => Disjoint (S j) (S j')) (o : ∀ i j, On (S j) (θ i j))
    (sep : Probe.Separate fun p : Fin R × Fin n × Bool => Δ p.1 p.2.1 p.2.2) (d₀ : ddeg J₀ = 1) (d : ∀ i j, ddeg (∑ l, Δ i l (y j l)) = 1)
    (δ0 : 0 ≤ δ) (eq : ∀ i j, IsEquation (θ i j) J₀ (∑ l, Δ i l (y j l)) (1 + δ)) (x : X = turn (total Q θ) U) :
    Bdl X ∧ ht X + ∑ i, ∑ l, ∑ b, excessLength (Δ i l b) X (Q.map (fun π => y (π i) l) (!b)) ≤ R * rk X + R * σ * δ := by
  choose e graph using fun i j => exists_units (eq i j).chart
  obtain rfl : (fun i j => (e i j).1.graph) = θ := funext₂ graph
  let F (π : Perm (Fin R)) := (List.ofFn fun i => (e i (π i)).1).prod
  have indep := off_prod (Q := Q) (θ := fun i j => (e i j).1) fun i j => qo.off_of_disjoint (off j).symm (o i j)
  let Y := (Degree.diag F).image (parts Q U)
  have box : Y ≤ Sheaf.box Q := Lin.Map.image_le_iff.2 fun v m => Lin.Map.mem_preimage.2 <| Sheaf.mem_box.2 fun π =>
    Laurent.Op.apply_mem (indep π π).symm (Sheaf.mem_box.1 m.1 π)
  obtain rfl : X = Y.map (.total _) := by
    obtain ⟨Ψ, mix⟩ := exists_mixture indep
    have (v) (m : v ∈ parts Q U) : (fun i => Ψ ((Mat.total _).app v i)) = (Mat.total _).app (Degree.diag F v) := by
      simp only [Mat.total_app, map_sum]
      exact funext fun _ => sum_congr rfl fun π _ => mix π _ (Sheaf.mem_box.1 m.1 π)
    rw [x, ← graph_eq_total (fun i j => qo.off_of_disjoint (off j).symm (o i j)) mix, ← map_parts Q (X := U)]
    ext; simp only [Y, Laurent.Op.mem_turn_graph, Lin.Sub.mem_map, Lin.Map.mem_image, exists_exists_and_eq_and]
    exact exists_congr fun v => and_congr_right fun m => (this v m).congr_left
  have neutral : Neutral (parts Q U) := parts_mem Q q u
  have bdl : Bdl Y := image_mem _ (fun π => graph_prod _ ▸ composite_mem _ fun i => (eq ..).bdl) neutral.1
  have inj (v) (m : v ∈ Y) := eq_zero_of_total Q (box m)
  have main := all_slots (c := fun π : Perm (Fin R) => π) (e := fun i j => (e i j).1) (σ := σ) (·.injective) (fun _ _ => Units.isUnit _)
    (fun i j => (eq i j).bdl) o apart d₀ d δ0 (fun i j => (eq i j).le_deg) neutral.1 (fun j => On.compl (parts_mem Q qo uo) (off j).symm)
    (fun i => have ⟨_, _, l, low, high, s⟩ := spread i; (defect_parts_le Q l low high).trans s) (List.nodup_finRange R)
  simp only [← List.ofFn_eq_map, List.sum_ofFn, List.length_finRange, neutral.2, rk_parts] at main
  have height := deg_le_map (D := 0) (E := 0) .untwisted bdl inj
  have remainders := (sum_le_sum fun k _ => excessLength_le_lenAt Q (X := Q.map (fun π => y (π k.1) k.2.1) (!k.2.2)) q box (fun π n => by
    rw [Q.map_apply]; exact le_sup (by simpa [Bool.eq_not_iff])) (sep.nonneg k)).trans (sum_lenAt_le sep fun k π => y (π k.1) k.2.1 = k.2.2)
  simp only [Fintype.sum_prod_type, sum_ite_eq, mem_univ, ite_true] at remainders
  rw [rk_map_eq inj, Lin.Map.rk_image_eq _ _ (injective_diag fun _ => List.prod_isUnit (by simp)), rk_parts]
  rw [deg_zero, deg_zero] at height
  exact ⟨Bdl.map bdl, by unfold deg at main; linarith⟩

end LanglandsGroupTheory.SubspaceFromEquations
