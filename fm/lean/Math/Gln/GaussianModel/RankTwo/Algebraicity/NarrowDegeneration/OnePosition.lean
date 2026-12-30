import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Displacement.Basic
import Gln.GaussianModel.MaassForms.AnchoredMultipliers.OperatorSums

noncomputable section
namespace RankTwoForms.Algebraicity₂.Narrow
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Maass.Anchored Displacement HardSubspace₂ Equiv Finset Function

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {J : Type} [Fintype J] {N : ℕ}

structure Between (W : Partition Ω J) (P : Class Ω) (σ : ℝ) (B B' : J → Ω.Sub Unit) (Y : Ω.Sub Unit) : Prop where
  low_mem (j) : P (B j)
  high_mem (j) : P (B' j)
  le (j) : B j ≤ B' j
  le_event (j) : B' j ≤ W j
  low_le : univ.sup B ≤ Y
  le_high : Y ≤ univ.sup B'
  gap : ∑ j, (rk (B' j) - rk (B j)) ≤ σ

theorem prod_update {M : Type} [Monoid M] {R : ℕ} (x : Fin R → M) (i) (y : M) (c : ∀ j ≠ i, Commute (x j) y) :
    (List.ofFn (update x i y)).prod = y * (List.ofFn (update x i 1)).prod := by
  induction R with
  | zero => exact i.elim0
  | succ R h =>
    cases i using Fin.cases with
    | zero => simp [List.ofFn_succ]
    | succ i =>
      have e y : (fun j : Fin R => update x i.succ y j.succ) = update (fun j => x j.succ) i y := update_comp_eq_of_injective' x (Fin.succ_injective _) i y
      simp only [List.ofFn_succ, List.prod_cons, e, update_of_ne i.succ_ne_zero.symm]
      rw [h _ i fun j n => c _ (by simpa), (c 0 i.succ_ne_zero.symm).left_comm]

theorem exists_position (𝓗 : HardSubspace Ω N) {S : Fin 𝓗.R → Set Site} (off : ∀ j, Disjoint 𝓗.S₀ (S j)) (apart : Pairwise fun j j' => Disjoint (S j) (S j'))
    {θ : Fin 𝓗.R → Fin 𝓗.R → Graph Ω} (h : ∀ i j, IsChart (θ i j) ∧ On (S j) (θ i j)) (i) :
    ∃ B B' Y, Between (𝓗.Q.map (· i)) (On (𝓗.S₀ ∪ ⋃ j, S j)) 𝓗.σ B B' Y ∧ On (𝓗.S₀ ∪ ⋃ j, S j) Y ∧ (∀ j, On (S j)ᶜ (B j) ∧ On (S j)ᶜ (B' j)) ∧
      ∀ G : _ → Graph Ω, (∀ j, IsChart (G j) ∧ On (S j) (G j)) → turn (total 𝓗.Q (update θ i G)) 𝓗.U = turn ((𝓗.Q.map (· i)).mix G) Y := by
  choose u e using fun i j => exists_units (h i j).1
  obtain rfl := funext₂ e
  have o {j} {X : Graph Ω} (x : On (S j) X) : 𝓗.Q.Off X := 𝓗.Q_on.off (On.compl x (off j))
  let r (π : Perm (Fin 𝓗.R)) := (List.ofFn (update (fun k => (u k (π k)).1) i 1)).prod
  have mr {P : Class Ω} π (h : ∀ k ≠ i, P (u k (π k)).1.graph) : r π ∈ unitsIn P := list_prod_mem <| List.forall_mem_ofFn_iff.2 fun k => by
    rw [update_apply]; split; exacts [one_mem _, ⟨Units.isUnit _, h k ‹_›⟩]
  have ro π := mr (P := 𝓗.Q.Off) π fun _ _ => o (h ..).2
  obtain ⟨Ψ, uΨ, mΨ, eΨ⟩ := Anchored.exists_mixture 𝓗.Q (fun π => (ro π).1) fun π => (ro π).2
  let τ := Op.turnEmb uΨ
  have oτ {X : Ω.Sub Unit} (x : On 𝓗.S₀ X) : On (𝓗.S₀ ∪ ⋃ j, S j) (τ X) := turn_mem _
    (eΨ ▸ (𝓗.Q_on.subset Set.subset_union_left).mix fun π => (mr π fun k _ => On.inr (On.mono (h ..).2 (Set.subset_iUnion S _))).2) (On.inl x)
  have idle {X : Ω.Sub Unit} j (x : On 𝓗.S₀ X) (l : X ≤ 𝓗.Q.map (· i) j) : On (S j)ᶜ (τ X) := by
    have m {P : Class Ω} (h : ∀ π, π i = j → r π ∈ unitsIn P) π : (if π i = j then r π else 1) ∈ unitsIn P := by
      split; exacts [h π ‹_›, one_mem _]
    have m' := m fun π _ => ro π
    obtain ⟨f, -, mf, ef⟩ := Anchored.exists_mixture 𝓗.Q (fun π => (m' π).1) fun π => (m' π).2
    have a : 𝓗.Q.map (· i) j ≤ (Ψ - f).ker := by
      rw [Partition.map_apply]
      exact Finset.sup_le fun π n x k => by simp [mΨ π x k, mf π x k, (mem_filter.1 n).2]
    have a x (m : x ∈ X) : (fun k => Ψ (x k)) = fun k => f (x k) := funext fun _ => by simpa [sub_eq_zero] using a (l m)
    have : On (S j)ᶜ f.graph := ef ▸ (𝓗.Q_on.subset (off j).subset_compl_right).mix fun π =>
      (m (fun π e => mr π fun k n => On.compl (h ..).2 (e ▸ apart (π.injective.ne n.symm))) π).2
    convert turn_mem _ this (On.compl x (off j).symm) using 1
    ext y; simp only [τ, Op.turnEmb_apply, Op.mem_turn_graph]
    exact exists_congr fun x => and_congr_right fun m => by rw [a x m]
  obtain ⟨B, B', b, lo, hi, s⟩ := 𝓗.spread i
  refine ⟨fun j => τ (B j), fun j => τ (B' j), τ 𝓗.U, ⟨fun j => oτ (b j).1, fun j => oτ (b j).2.1, fun j => τ.mono (b j).2.2.1,
    fun j => (τ.mono (b j).2.2.2).trans ?_, τ.map_finsetSup _ B ▸ τ.mono lo, τ.map_finsetSup _ B' ▸ τ.mono hi, by simpa only [τ.rk_eq]⟩, oτ 𝓗.U_on,
    fun j => ⟨idle j (b j).1 ((b j).2.2.1.trans (b j).2.2.2), idle j (b j).2.1 (b j).2.2.2⟩, fun G g => ?_⟩
  · rw [Partition.map_apply, τ.map_finsetSup]
    refine sup_mono_fun fun π _ y m => ?_
    obtain ⟨x, n, rfl⟩ := Op.mem_turn_graph.1 m
    convert Op.apply_mem ((ro π).2 π).symm n using 2; exact mΨ π x n
  choose v e using fun j => exists_units (g j).1
  have t (π : Perm (Fin 𝓗.R)) : (composite fun k => update (fun i j => (u i j).1.graph) i G k (π k)) = composite ![G (π i), (r π).graph] := by
    have := congrArg Op.graph (prod_update (fun k => (u k (π k)).1) i (v (π i)) fun k n =>
      (Op.tensor (Op.apart_iff.2 (On.indep (h ..).2 (e _ ▸ (g _).2) (apart (π.injective.ne n))))).1)
    rw [graph_prod, ← mul_one (List.prod _), Op.graph_mul, Op.graph_mul, Op.graph_one, e] at this
    refine (congrArg _ (funext fun k => ?_)).trans this
    by_cases n : k = i <;> simp [n, e]
  have : total 𝓗.Q (update (fun i j => (u i j).1.graph) i G) = ((𝓗.Q.map (· i)).mix G).relComp (Ψ * 1).graph := by
    rw [Op.graph_mul, Op.graph_one, eΨ, ← Partition.mix_comp _ _ fun j => o (g j).2]
    simp only [total, t]
    exact mix_composite fun π => Fin.cases (o (g _).2) (Fin.cases (ro π).2 nofun)
  simp only [this, mul_one, τ, Op.turnEmb_apply, turn_eq_relImage, Lin.Sub.relImage_relComp]

end RankTwoForms.Algebraicity₂.Narrow
