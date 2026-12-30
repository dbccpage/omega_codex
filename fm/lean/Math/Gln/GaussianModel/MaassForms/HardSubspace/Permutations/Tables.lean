import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.SecondDifferences

noncomputable section
namespace Maass.HardSubspace₂.Permutations
open GaussianFoundations GaussianFoundations.Laurent Finset Equiv
open scoped BigOperators
variable {K : Lin} {α β : Type*} {C : Class K} {f f' : (Op K)ˣ} {S S' : Set Site} {X Y : K.Sub Unit} {δ : ℝ}

def automorphismSubgroup (C : Class K) : Subgroup (Op K)ˣ where
  __ := (ops C).toSubmonoid.comap (Units.coeHom _)
  inv_mem' {f} h := by
    have : f⁻¹.1.graph = f.1.graph.comap (.pair .snd .fst) := Lin.Sub.rel_ext fun v w => by
      refine Iff.trans (b := f.1.graph.Rel w v) ?_ (by simp [Lin.Sub.Rel])
      simp only [Op.rel_graph]; constructor <;> intro e <;> rw [← e, ← Op.mul_apply] <;> simp
    exact show C f⁻¹.1.graph from this ▸ C.comap h

variable [Tensor K] [Fintype α] {Q : Partition K α} {g : α → (Op K)ˣ}

theorem commute_of_mem_auts_of_disjoint (h : f ∈ automorphismSubgroup (On S)) (k : f' ∈ automorphismSubgroup (On S')) (d : Disjoint S S') : Commute f f' :=
  Units.ext (Op.tensor (Op.apart_iff.2 (On.indep h k d))).1

def mixtures (Q : Partition K α) : Subgroup ((α → (Op K)ˣ) × (Op K)ˣ) where
  carrier := {p | ∀ a, (p.1 a).1 ∈ keeps (Q a) ∧ ∀ v ∈ el (Q a), p.2.1 v = (p.1 a).1 v}
  one_mem' _ := ⟨one_mem _, fun _ _ => rfl⟩
  mul_mem' h k a := ⟨mul_mem (h a).1 (k a).1, fun v m => by simp [(k a).2 v m, (h a).2 _ ((k a).1 v m)]⟩
  inv_mem' {p} h a := by
    have : (p.1 a)⁻¹.1 ∈ keeps (Q a) := act_eq_iff.1 (by nth_rw 1 [← act_eq_iff.2 (h a).1, ← act_mul]; simp)
    refine ⟨this, fun v m => (Op.isUnit_iff_bijective.1 p.2.isUnit).1 (Eq.trans ?_ ((h a).2 _ (this v m)).symm)⟩
    rw [← Op.mul_apply, ← Op.mul_apply]; simp

theorem exists_mixture (h : ∀ a, g a ∈ automorphismSubgroup Q.Off) : ∃ f, (g, f) ∈ mixtures Q := by
  classical
  have e (g : α → (Op K)ˣ) a v (m : v ∈ el (Q a)) : (∑ a, (g a).1 * proj Q {a}) v = (g a).1 v := by simp [proj_apply Q m, apply_ite]
  have i (g : α → (Op K)ˣ) (h : ∀ a, g a ∈ automorphismSubgroup Q.Off) : (∑ a, (g⁻¹ a).1 * proj Q {a}) * ∑ a, (g a).1 * proj Q {a} = 1 :=
    op_ext Q fun a v m => by rw [Op.mul_apply, e g a v m, e _ a _ (keeps_of_indep (f := (g a).1) (h a a).symm v m), ← Op.mul_apply]; simp
  exact ⟨⟨_, _, i g⁻¹ fun a => inv_mem (h a), i g h⟩, fun a => ⟨keeps_of_indep (h a a).symm, e g a⟩⟩

section
variable (h : (g, f) ∈ mixtures Q)
include h

theorem mixture_eq : f.1 = ∑ a, (g a).1 * proj Q {a} := by
  classical exact op_ext Q fun a v m => by simpa [proj_apply Q m, apply_ite] using (h a).2 v m

theorem mixture_mem (q : Q.In C) (k : ∀ a, g a ∈ automorphismSubgroup C) : f ∈ automorphismSubgroup C :=
  show f.1 ∈ ops C from mixture_eq h ▸ sum_mem fun a _ => mul_mem (k a) (proj_mem Q q)

theorem mixture_into [Fintype β] {c : α → β} (p : ∀ b, proj Q (c ⁻¹' {b}) ∈ into X Y) (e : ∀ a b, c a = c b → g a = g b)
    (k : ∀ a, (g a).1 ∈ keeps Y) : act f X ≤ Y := by
  classical
  rw [act_apply, ← mem_into, ← mul_one f.1, ← sum_proj Q c, mul_sum]; refine sum_mem fun b _ => ?_
  obtain ⟨u, m, r⟩ : ∃ u ∈ keeps Y, ∀ a, c a = b → (g a).1 = u := by
    by_cases x : ∃ a, c a = b
    · obtain ⟨a, rfl⟩ := x; exact ⟨_, k a, fun _ r => by rw [e _ _ r]⟩
    · exact ⟨1, one_mem _, by simp_all⟩
  convert mul_mem_into m (p b) using 1
  exact op_ext Q fun a v n => by by_cases x : c a = b <;> simp [proj_apply Q n, x, (h a).2 v n, r]

theorem norm_mixture_le (o : ∀ a, g a ∈ automorphismSubgroup Q.Off) (l : ∀ a, ‖(g a).1 - 1‖ ≤ δ) : ‖f.1 - 1‖ ≤ δ := by
  refine (rk_mono (b := Q.mix fun a => ((g a).1 - 1).range) (le_iff_elements_le.2 fun w m => ?_)).trans ?_
  · obtain ⟨v, rfl⟩ : ∃ v, (f.1 - 1) v = w := Op.mem_range.1 m
    rw [← Op.one_apply (a := v)]; nth_rw 3 [← sum_proj_single Q]; rw [Op.sum_apply, map_sum, Q.mix_unit]
    refine sum_mem fun a _ => le_iff_elements_le.1 (le_sup (f := fun a => ((g a).1 - 1).range ⊓ Q a) (mem_univ a)) ?_
    rw [Op.sub_apply, (h a).2 _ (proj_single_mem Q)]
    exact ⟨Op.mem_range.2 ⟨_, rfl⟩, sub_mem (H := el (Q a)) ((h a).1 _ (proj_single_mem Q)) (proj_single_mem Q)⟩
  · exact (Q.rk_mix fun a => Class.map _ (sub_mem (H := ops Q.Off) (o a) (one_mem _))).trans_le (Q.mean_le fun a _ => l a)

end

theorem mixture_prod {R} {g : Fin R → α → (Op K)ˣ} {f : Fin R → (Op K)ˣ} (h : ∀ i, (g i, f i) ∈ mixtures Q) :
    (fun a => (List.ofFn (g · a)).prod, (List.ofFn f).prod) ∈ mixtures Q := by
  induction R with
  | zero => exact one_mem _
  | succ R ih => simp only [List.ofFn_succ]; exact mul_mem (h 0) (ih fun i => h i.succ)

theorem prod_ofFn_mul {G : Type*} [Monoid G] {R} {f g : Fin R → G} (h : Pairwise fun i j => Commute (g i) (f j)) :
    (List.ofFn fun i => f i * g i).prod = (List.ofFn f).prod * (List.ofFn g).prod := by
  induction R with
  | zero => simp
  | succ R ih =>
    simp only [List.ofFn_succ, List.prod_cons, ih (h.comp_of_injective (Fin.succ_injective _))]
    exact (Commute.list_prod_right _ _ (List.forall_mem_ofFn_iff.2 fun j => h (Fin.succ_ne_zero j).symm)).mul_mul_mul_comm ..

theorem exists_product {R} {S : Fin R → Set Site} {P : Fin R → Partition K α} (d : Pairwise fun i j => Disjoint (S i) (S j))
    (o : ∀ i, (P i).In (On (S i))) : ∃ E : Partition K (Fin R → α), E.In (On (⋃ i, S i)) ∧ ∀ k, rk (E k) = ∏ i, rk (P i (k i)) ∧ ∀ i, E k ≤ P i (k i) := by
  induction R with
  | zero => exact ⟨⟨fun _ => ⊤, by simp, by simp⟩, fun _ => Class.top _, by simp⟩
  | succ R ih =>
    obtain ⟨E, e, h⟩ := ih (d.comp_of_injective (Fin.succ_injective _)) fun i => o i.succ
    let F := (P 0).prod E fun k => (o 0).off_of_disjoint (Set.disjoint_iUnion_left.2 fun i => d (Fin.succ_ne_zero i)) (e k)
    have r k : F.map (Fin.consEquiv fun _ => α) k = F (k 0, Fin.tail k) := by
      rw [map_eq_span, ← Equiv.image_symm_eq_preimage, Set.image_singleton, ← coe_singleton, span_coe, sup_singleton]; rfl
    refine ⟨F.map (Fin.consEquiv fun _ => α), .map (.prod ((o 0).subset (Set.subset_iUnion ..)) (e.subset (Set.iUnion_subset fun _ => Set.subset_iUnion ..))) _,
      fun k => ?_⟩
    rw [r]; unfold F; erw [Partition.rk_prod, (h _).1, Fin.prod_univ_succ]
    exact ⟨rfl, Fin.cases inf_le_left fun i => inf_le_right.trans ((h _).2 i)⟩

variable {R T : ℕ} {μ : Type} [Fintype μ] {π : α → Perm (Fin R)} {B : (Fin R → μ) → K.Sub Unit}

theorem dist_diagonal_le (t : Table K S R μ δ) (q : Q.In (On S)) (x : On S X) (b : ∀ k, On S (B k))
    (splits : ∀ k, SplitsBy Q (fun a => k ∘ (π a).symm) (B k)) {θ : Fin R → Fin R → (Op K)ˣ} (m : ∀ i j, (t.φ j, θ i j) ∈ mixtures (t.part i))
    (h : (fun a => (List.ofFn fun i => θ i (π a i)).prod, f) ∈ mixtures Q) : dist (act f X) X ≤ 2 * 𝔼 k, dist X (B k) := by
  obtain ⟨E, o, e⟩ := exists_product t.P_P t.part_on
  have off {Y : K.Sub Unit} (y : On S Y) : E.Off Y := o.off_of_disjoint (Set.disjoint_iUnion_right.2 t.P_off) y
  have d : dist (E.mix B) X = 𝔼 k, dist X (B k) := by
    rw [E.dist_mix_left (fun k => off (b k)) (off x), Fintype.expect_eq_sum_div_card, sum_div]
    simp [(e _).1, t.rk_part, dist_comm, inv_mul_eq_div]
  suffices act f (E.mix B) = E.mix B by
    linarith [dist_triangle_left (act f X) X (E.mix B), this ▸ dist_act f (E.mix B) X]
  rw [act_eq_iff, mem_keeps, E.mix_unit, img_finsetSup]; refine sup_mono_fun fun k _ => ?_
  let g a := (List.ofFn fun i => t.φ (π a i) (k i)).prod
  have on a : g a ∈ automorphismSubgroup (On (⋃ j, t.S j)) :=
    list_prod_mem (List.forall_mem_ofFn_iff.2 fun i => On.mono (t.φ_on ..) (Set.subset_iUnion ..))
  have dS := Set.disjoint_iUnion_right.2 t.S_off
  obtain ⟨φ, p⟩ := exists_mixture (g := g) fun a => q.off_of_disjoint dS.symm (on a)
  have kB : act φ (B k) ≤ B k := mixture_into p (fun c => splits k {c}) (fun a a' r => ?_) fun a => keeps_of_indep (On.indep (b k) (on a) dS)
  swap
  · refine List.Perm.prod_eq' ?_ (List.pairwise_ofFn.2 fun i j l => commute_of_mem_auts_of_disjoint (t.φ_on ..) (t.φ_on ..) (t.S_S ((π a).injective.ne l.ne)))
    convert Perm.ofFn_comp_perm ((π a).trans (π a').symm) fun i => t.φ (π a' i) (k i) with i
    simpa using congrArg (t.φ (π a i)) (congrFun r (π a i))
  have kE : φ.1 ∈ keeps (E k) := keeps_of_indep <| Indep.symm <| mixture_mem (C := E.Off) p (fun a => off (q a))
    (fun a => o.off_of_disjoint (by simp [t.S_P]) (on a)) k
  refine img_le_iff.2 fun v n => ?_
  suffices f.1 v = φ.1 v from this ▸ ⟨img_le_iff.1 kB v n.1, kE v n.2⟩
  rw [mixture_eq h, mixture_eq p, Op.sum_apply, Op.sum_apply]; refine sum_congr rfl fun a _ => ?_
  exact (mixture_prod (Q := E) (g := fun i k => t.φ (π a i) (k i)) (f := fun i => θ i (π a i)) (fun i k =>
    ⟨keeps_of_indep (On.indep (o k) (t.φ_on ..) (by simp [(t.S_P ..).symm])), fun v n => (m i _ (k i)).2 v (le_iff_elements_le.1 ((e k).2 i) n)⟩) k).2 _
    (keeps_of_indep (proj_mem (C := E.Off) Q (fun a => off (q a)) k).symm v n.2)

theorem Stack.dist_table_le (s : Stack Q T) (t : Table K S R μ δ) (q : Q.In (On S)) (p : s.P.In (On S)) (o : ∀ t, On S (s.F t))
    (b : ∀ k, On S (B k)) (splits : ∀ k, SplitsBy Q (fun a => k ∘ (π a).symm) (B k)) (low : ∀ i j, s.Lowers ((π · i) ⁻¹' {j})) {Ψ : Op K}
    (h : IsMixture Q (fun a => (List.ofFn fun i => (t.θ i (π a i)).1).prod) Ψ) :
    dist (img Ψ s.U) s.U ≤ 2 * 𝔼 k, dist s.U (B k) + (4 * √(2 * R * δ) + 2) / T := by
  choose θ m using fun i j => exists_mixture (g := t.φ j) fun a => (t.part_on i).off_of_disjoint (t.S_P j i) (t.φ_on j a)
  have on i j : θ i j ∈ automorphismSubgroup (On (t.S j ∪ t.P i)) := mixture_mem (m i j) (fun a => On.inr (t.part_on i a)) fun a => On.inl (t.φ_on j a)
  let ε i j := t.θ i j * (θ i j)⁻¹
  have on' i j : ε i j ∈ automorphismSubgroup (On (t.S j ∪ t.P i)) := mul_mem (t.θ_on i j) (inv_mem (on i j))
  have dS i j : Disjoint (t.S j ∪ t.P i) S := ((t.S_off j).union_right (t.P_off i)).symm
  have d a {i j} (n : i ≠ j) : Disjoint (t.S (π a i) ∪ t.P i) (t.S (π a j) ∪ t.P j) := by
    simp [t.S_P, (t.S_P ..).symm, t.P_P n, t.S_S ((π a).injective.ne n)]
  have oQ i j : ε i j ∈ automorphismSubgroup Q.Off := q.off_of_disjoint (dS i j) (on' i j)
  choose Δ k using fun i => exists_mixture fun a => oQ i (π a i)
  choose Θ k' using fun i => exists_mixture (g := fun a => θ i (π a i)) fun a => q.off_of_disjoint (dS ..) (on ..)
  have e : Ψ = ((List.ofFn Δ).prod * (List.ofFn Θ).prod).1 := op_ext Q fun a v n => by
    refine (h a _ n).trans (Eq.trans ?_ ((mul_mem (mixture_prod k) (mixture_prod k') a).2 v n).symm)
    simp only [Prod.fst_mul, Pi.mul_apply]
    rw [← prod_ofFn_mul fun i j n => commute_of_mem_auts_of_disjoint (on ..) (on' ..) (d a n), ← Units.coeHom_apply, map_list_prod]; simp [ε, Function.comp_def]
  rw [e, ← act_apply, act_mul]; refine (dist_triangle _ (act (List.ofFn Δ).prod s.U) _).trans (add_le_add ?_ ?_)
  · rw [dist_act]; exact dist_diagonal_le t q (p.mix (o ·)) b splits m (mixture_prod k')
  refine (s.dist_prod_le (δ := δ) (List.pairwise_ofFn.2 fun i j l => Units.ext ?_) ?_ (List.forall_mem_ofFn_iff.2 fun i => ⟨?_, fun n r => ?_⟩)).trans
    (by rw [List.length_ofFn])
  · refine (mixture_eq (mul_mem (k i) (k j))).trans (Eq.trans ?_ (mixture_eq (mul_mem (k j) (k i))).symm)
    exact sum_congr rfl fun a _ => congrArg (·.1 * _) (commute_of_mem_auts_of_disjoint (on' i _) (on' j _) (d a l.ne)).eq
  · exact list_prod_mem (S := automorphismSubgroup s.P.Off) (List.forall_mem_ofFn_iff.2 fun i => mixture_mem (k i) s.offQ fun a => p.off_of_disjoint (dS ..) (on' ..))
  · refine norm_mixture_le (k i) (fun _ => oQ _ _) fun a => ?_
    obtain ⟨f, x, l⟩ := t.near i (π a i)
    obtain rfl : f = θ i (π a i) := op_ext (t.part i) fun c v n => (x c _ n).trans ((m _ _ c).2 v n).symm
    refine le_trans ?_ ((rk_mono (Op.range_mul_le (y := (θ i (π a i))⁻¹.1))).trans l); simp [ε, sub_mul]
  · exact mixture_into (g := fun a => ε i (π a i) ^ n) (zpow_mem (k i) n) (low i · r) (by simp +contextual) fun a =>
      keeps_of_indep (On.indep (o r) (zpow_mem (on' ..) n) (dS ..).symm)

end Maass.HardSubspace₂.Permutations
