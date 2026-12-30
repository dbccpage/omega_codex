import Gln.GaussianModel.LanglandsGroup.HardSubspaces.Shuffle
import Gln.GaussianModel.LanglandsGroup.HardSubspaces.Subspace
import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.Tables

namespace LanglandsGroupTheory.Hard
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Lin.Sub Maass Maass.HardSubspace₂.Permutations Finset Equiv
open Maass.Anchored (IsChart)
open Maass.Anchored.Displacement (Graph displacement exists_units graph_eq_total)
open scoped BigOperators

variable {L : Lin} [Tensor L] {R T : ℕ} {Q : Partition L (Perm (Fin R))} {U : L.Sub Unit} {S₀ : Set Site} {S P : Fin R → Set Site} {δ : ℝ}

theorem displacement_eq {θ : Fin R → Fin R → (Op L)ˣ} {f} (o : ∀ i j, θ i j ∈ automorphismSubgroup Q.Off) (h : (fun π => (List.ofFn fun i => θ i (π i)).prod, f) ∈ mixtures Q) :
    (displacement Q U fun i j => (θ i j).1.graph) = dist (act f U) U := by
  rw [displacement, ← graph_eq_total (θ := fun i j => (θ i j).1) (Ψ := f.1) o fun π x m => ((h π).2 _ m).trans ?_]; · rfl
  dsimp only; rw [← Units.coeHom_apply, map_list_prod]; simp [Function.comp_def]

theorem expect_displacement_le {α : Type} [Fintype α] {b : ℕ} {φ : Fin R → α → Graph L} (q : Q.In (On S₀)) (u : On S₀ U) (card : Fintype.card α = 2 ^ b)
    (off : ∀ j, Disjoint S₀ (S j)) (apart : Pairwise fun j j' => Disjoint (S j) (S j')) (h : ∀ j a, IsChart (φ j a) ∧ On (S j) (φ j a)) :
    𝔼 c : Fin R → α, displacement Q U (fun i j => φ j (c i)) ≤ 2 * shuffled Q U * b := by
  choose v hv using fun j a => exists_units (h j a).1
  obtain rfl := funext₂ hv
  let E (c : Fin R → α) := (List.ofFn fun j => v j (c j)).prod
  have onE c : E c ∈ automorphismSubgroup (On S₀ᶜ) := list_prod_mem (List.forall_mem_ofFn_iff.2 fun j => On.compl (h ..).2 (off j))
  choose D d using fun c : Fin R → α => exists_mixture (Q := Q) (g := fun π => E (c ∘ π.symm)) fun _ => q.off (onE _)
  have e c : displacement Q U (fun i j => (v j (c i)).1.graph) = 2 * exc (act (D c) U) U := by
    rw [displacement_eq (f := D c) fun i j => q.off (On.compl (h ..).2 (off j)), dist_eq_two_mul_excess, rk_act, add_sub_cancel_right]
    convert d c using 3 with π
    refine List.Perm.prod_eq' ?_ (List.pairwise_ofFn.2 fun i j l => commute_of_mem_auts_of_disjoint (h ..).2 (h ..).2 (apart (π.injective.ne l.ne)))
    convert Perm.ofFn_comp_perm π _; simp
  let Δ : L.Map (Fin R → α) (Fin R → α) := ⟨fun x c => (E c).1 (x c), inter fun c => (E c).1.graph.comap (.prod (.pull fun _ => c) (.pull fun _ => c)),
    fun x y => mem_inter.trans ((forall_congr' fun c => rel_comap_prod.trans (by simp)).trans funext_iff.symm)⟩
  let Y := (mixPull Q fun π (c : Fin R → α) => c ∘ π).image (U.pow _)
  have keep : Δ.image (U.pow _) ≤ U.pow _ := Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 <| mem_pow.2 fun c =>
    keeps_of_indep (On.indep_compl u (onE c)) _ (mem_pow.1 m c)
  have comm c π w : proj Q {π} ((E c).1 w) = (E c).1 (proj Q {π} w) :=
    DFunLike.congr_fun (Op.tensor (Op.apart_iff.2 (On.indep_compl (proj_mem Q q) (onE c)))).1 w
  have sum : ∑ c, exc (act (D c) U) U ≤ exc ((mixPull Q fun π (c : Fin R → α) => c ∘ π.symm).image (Δ.image Y)) (U.pow _) := by
    rw [← excess_pi₂]; refine (excess_mono₃ (fun y m => ?_) fun y => by simp).trans (excess_comap_le₄ (.pull (·, ())) ..)
    choose x m e using fun c => (mem_img (v := y (c, ()))).1 (Lin.Sub.mem_pi.1 m c)
    refine Lin.Map.mem_image.2 ⟨_, Lin.Map.mem_image.2 ⟨_, Lin.Map.mem_image.2 ⟨x, mem_pow.2 m, rfl⟩, rfl⟩, funext fun c => ?_⟩
    have a z c : Δ z c = (E c).1 (z c) := rfl
    simp only [mixPull_apply, a, comm, Hard.proj_sum, Mat.pull_app, ← e, mixture_eq (d c)]; simp [Function.comp_def]
  have : ∑ c, exc (act (D c) U) U ≤ 2 * shuffledLeakRankExcess α Q U id := by
    have := (excess_mono₃ le_rfl keep).trans ((Δ.excess_image_le₄ Y _).trans (shuffleExcessLeak_eq ..).ge)
    rw [two_mul]; exact sum.trans ((excess_image_mixPull_le_add_leak ..).trans (add_le_add this (shuffledLeakRankExcess_symm Q U id)))
  have bits := shuffledLeakRankExcess_le Q U id (Nat.card_eq_fintype_card.trans card)
  rw [Nat.card_fin, Nat.card_eq_fintype_card] at bits
  simp only [e, ← mul_expect]; grw [Fintype.expect_eq_sum_div_card, this, shuffled_eq]; linear_combination 4 * bits

theorem dist_prod_le (s : Stack Q T) {l : List (Op L)ˣ} (c : l.Pairwise Commute) (off : s.P.Off l.prod.1.graph)
    (h : ∀ Δ ∈ l, ‖Δ.1 - 1‖ ≤ δ ∧ ∀ (n : ℤ) t, act (Δ ^ n) (s.F (t + 1)) ≤ s.F t) : dist (act l.prod s.U) s.U ≤ 6 * √(2 * l.length * δ) / T := by
  have : s.overlap 1 - s.overlap l.prod ≤ 2 * l.length * δ := by
    clear off
    induction c with
    | nil => simp
    | cons c _ ih =>
      rw [List.forall_mem_cons] at h; rw [List.prod_cons, List.length_cons, Nat.cast_succ]
      linarith [ih h.2, s.overlap_sub_le (Commute.list_prod_right _ _ c) h.1.2, h.1.1]
  simp only [Stack.overlap, _root_.map_one, RelIso.one_apply] at this
  rw [act_apply, Stack.U, img_mix _ off (s.off ·), s.dist_mix (fun t => img_mem off (s.off t)) s.off]; gcongr
  simp only [total, ← act_apply, dist_eq_two_mul_excess, rk_act, add_sub_cancel_right, ← mul_sum]
  generalize 2 * l.length * δ = e at this ⊢
  have root := sum_excess_le_sqrt T s.anti (fun _ => rk_act ..) rk_le_one this
  have lin : ∑ t ∈ range T, exc (act l.prod (s.F t)) (s.F t) ≤ e := by
    simp only [pairing, ← sum_sub_distrib] at this
    refine (sum_le_sum fun t m => le_trans (by simp [excess_eq_rank_sub_rank_inf₂]) (single_le_sum (fun r _ => sub_nonneg.2 ?_) m)).trans this
    rcases le_total r t with k | k
    · rw [inf_eq_right.2 (antitone_nat_of_succ_le s.anti k)]; exact rk_mono inf_le_right
    · rw [inf_eq_left.2 (antitone_nat_of_succ_le s.anti k)]; exact (rk_mono inf_le_left).trans (rk_act ..).le
  have := Real.mul_self_sqrt ((sum_nonneg fun _ _ => exc_nonneg ..).trans lin)
  rcases le_total 1 √e with k | k <;> nlinarith [e.sqrt_nonneg]

theorem displacement_le (s : Stack Q T) (q : Q.In (On S₀)) (p : s.P.In (On S₀)) (o : ∀ t, On S₀ (s.F t)) (low : ∀ i j, s.Lowers {π | π i = j})
    {θ θ' : Fin R → Fin R → Graph L} (t : Slots S₀ S P) (h : ∀ i j, IsChart (θ i j) ∧ On (S j ∪ P i) (θ i j))
    (h' : ∀ i j, IsChart (θ' i j) ∧ On (S j ∪ P i) (θ' i j)) (near : ∀ i j, dist (θ i j) (θ' i j) ≤ δ) :
    displacement Q s.U θ ≤ displacement Q s.U θ' + 6 * √R / T * √δ := by
  choose u hu using fun i j => exists_units (h i j).1
  choose v hv using fun i j => exists_units (h' i j).1
  obtain rfl := funext₂ hu
  obtain rfl := funext₂ hv
  let ε i j := u i j * (v i j)⁻¹
  have on i j : v i j ∈ automorphismSubgroup (On (S j ∪ P i)) := (h' i j).2
  have on' i j : ε i j ∈ automorphismSubgroup (On (S j ∪ P i)) := mul_mem (h i j).2 (inv_mem (on i j))
  have dS i j : Disjoint (S j ∪ P i) S₀ := ((t.S_off j).union_right (t.P_off i)).symm
  have d (π : Perm (Fin R)) {i j} (n : i ≠ j) : Disjoint (S (π i) ∪ P i) (S (π j) ∪ P j) := by
    simp [t.S_P, (t.S_P ..).symm, t.P_P n, t.S_S (π.injective.ne n)]
  have oQ i j : ε i j ∈ automorphismSubgroup Q.Off := q.off_of_disjoint (dS i j) (on' i j)
  choose Δ k using fun i => exists_mixture (Q := Q) fun π => oQ i (π i)
  choose Θ k' using fun i => exists_mixture (Q := Q) (g := fun π => v i (π i)) fun _ => q.off_of_disjoint (dS ..) (on ..)
  rw [displacement_eq (fun i j => q.off_of_disjoint (dS i j) (on i j)) (mixture_prod k'),
    displacement_eq (f := (List.ofFn Δ).prod * (List.ofFn Θ).prod) fun i j => q.off_of_disjoint (dS i j) (h i j).2]
  swap
  · convert mul_mem (mixture_prod k) (mixture_prod k') using 1; refine Prod.ext (funext fun π => ?_) rfl
    simp only [Prod.fst_mul, Pi.mul_apply]; rw [← prod_ofFn_mul fun i j n => commute_of_mem_auts_of_disjoint (on ..) (on' ..) (d π n)]; simp [ε]
  rw [act_mul]; refine (dist_triangle _ (act (List.ofFn Δ).prod s.U) _).trans (add_le_add (dist_act ..).le ?_)
  refine (dist_prod_le s (δ := δ / 2) (List.pairwise_ofFn.2 fun i j l => Units.ext ?_) ?_ (List.forall_mem_ofFn_iff.2 fun i => ⟨?_, fun n r => ?_⟩)).trans_eq
    (by rw [List.length_ofFn, show 2 * R * (δ / 2) = R * δ by ring, Real.sqrt_mul R.cast_nonneg]; ring)
  · refine (mixture_eq (mul_mem (k i) (k j))).trans (Eq.trans ?_ (mixture_eq (mul_mem (k j) (k i))).symm)
    exact sum_congr rfl fun π _ => congrArg (·.1 * _) (commute_of_mem_auts_of_disjoint (on' i _) (on' j _) (d π l.ne)).eq
  · exact list_prod_mem (S := automorphismSubgroup s.P.Off) (List.forall_mem_ofFn_iff.2 fun i => mixture_mem (k i) s.offQ fun _ => p.off_of_disjoint (dS ..) (on' ..))
  · refine norm_mixture_le (k i) (fun _ => oQ _ _) fun π => ?_
    have l : ‖(u i (π i)).1 - v i (π i)‖ ≤ δ / 2 := by have := near i (π i); rw [Op.dist_graph] at this; linarith
    refine le_trans ?_ ((rk_mono (Op.range_mul_le (y := (v i (π i))⁻¹.1))).trans l); simp [ε, sub_mul]
  · exact mixture_into (c := (· i)) (g := fun π : Perm (Fin R) => ε i (π i) ^ n) (zpow_mem (k i) n) (low i · r) (by simp +contextual) fun _ =>
      keeps_of_indep (On.indep (o r) (zpow_mem (on' ..) n) (dS ..).symm)

end LanglandsGroupTheory.Hard
