import Gln.GaussianModel.SteinbergForms.Descent.Samples.Product
import Gln.GaussianModel.SteinbergForms.Descent.Samples.Quotient

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Maass SteinbergRankThree.Picard.Slices Angles Angle Angle.Form Filter Topology Finset
open GaussianFoundations.Laurent (Op)

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] [Complete Ω'] [IsRich Ω'] {q h n s d : ℕ} {γ μ r : ℝ} {C : CoinSiteAssignment Ω (Fin q × Coin h n s)}
  {i : Fin q} {H : Set Site}

omit [Tensor Ω] [Complete Ω] [IsRich Ω] in
theorem iso_mem {J : Type} [Preorder J] {A E : Cx Ω J} (e : A.Iso E) (j x) :
    (e.mat.app x ∈ E.cycles 0 j ↔ x ∈ A.cycles 0 j) ∧ (e.mat.app x ∈ E.bounds 0 j ↔ x ∈ A.bounds 0 j) :=
  ⟨⟨fun h => e.symm.map_cycles 0 j ⟨_, h, e.left x⟩, fun h => e.map_cycles 0 j ⟨x, h, rfl⟩⟩, fun h => e.symm.map_bounds 0 j ⟨_, h, e.left x⟩,
    fun h => e.map_bounds 0 j ⟨x, h, rfl⟩⟩

theorem on_corner {I ι : Type} [DecidableEq I] [Finite I] [Finite ι] {C : CoinSiteAssignment Ω I} {S} {X : Ω.Sub ι} (x : C.cls S X) (o : On (H ∪ ⋃ k, C.sites k) X) :
    On (H ∪ ⋃ k ∈ S, C.sites k) X :=
  On.mono (On.inter o (On.iInter fun k : {k // k ∉ S} => ((CoinSiteAssignment.cls_iff _).1 x k).2 k.2)) fun _ => by simp; grind

section
variable {η : ℝ} {Z : Fin q → Set Site} {B : FreeIntComplex} {ω : Fin q → Oper Ω B (Finset (Coin h n s)) (Vertex h n s)} {V : Cx Ω (Finset (Fin q × Coin h n s))}

variable (γ C η Z ω) in
structure Samplers : Prop where
  honest (j : Fin q) : CubeSample γ η (Z j) (C.comap (sect j)) (ω j)
  disjoint (j : Fin q) : Disjoint (Z j) C.all
  pairwise : Pairwise fun i j => Disjoint (Z i) (Z j)

theorem Samplers.map (S : Samplers γ C η Z ω) (j : SitedFieldEmbedding Ω Ω') : Samplers γ (C.map j) η Z fun i => (ω i).map j.toHom :=
  ⟨fun i => (S.honest i).map j, S.disjoint, S.pairwise⟩

theorem Samplers.on_run (S : Samplers γ C η Z ω) (g : V.In (C.within (On (H ∪ ⋃ k, C.sites k)))) {L w} {A : Finset _} {U : Set Site}
    (a : ∀ j ∈ L, ∀ k ∈ used (w j), (j, k) ∈ A) (u : H ⊆ U) (z : ∀ j, Z j ⊆ U) (c : ∀ k ∈ A, C.sites k ⊆ U) : ∀ m, ∀ R ⊆ A, On U ((run ω L V).sub m (R, w)) :=
  chain_mem (fun m R r => On.mono (on_corner (g m R).1 (g m R).2) (Set.union_subset u (Set.iUnion₂_subset fun k i => c k (r i)))) fun j m =>
    ⟨On.mono ((S.honest j).on_sub _) (Set.union_subset (z j) (Set.iUnion₂_subset fun k i => c _ (a j m k (mem_union_right _ i)))),
      fun b => map_subset_iff_subset_preimage.2 fun k i => mem_preimage.2 (a j m k ((S.honest j).corner_subset b _ i))⟩

theorem Samplers.on_every (S : Samplers γ C η Z ω) (g : V.In (C.within (On (H ∪ ⋃ k, C.sites k)))) {U : _ → Set Site} (u : ∀ w, H ⊆ U w)
    (z : ∀ w j, Z j ⊆ U w ∧ ∀ k ∈ used (w j), C.sites (j, k) ⊆ U w) : ((every (.finRange q) ω).act V).In fun w => On (U w) :=
  (everyIso ..).isIn fun m w => S.on_run g (A := {k | k.2 ∈ used (w k.1)}) (by simp +contextual) (u w) (z w · |>.1)
    (fun k i => (z w k.1).2 _ (mem_filter.1 i).2) m ∅ (by simp)

variable (i) in
def others (v : Vertex h n s) (w : {j // j ≠ i} → Vertex h n s) : Finset (Coin h n s) →o Both (Fin q) (Coin h n s) (Vertex h n s) :=
  ⟨fun R => (R.map (sect i), (Equiv.funSplitAt i _).symm (v, w)), fun _ _ l => ⟨map_subset_map.2 l, le_rfl⟩⟩

variable (i ω V) in
theorem splits (v) : Splits (ω i) (run ω ((List.finRange q).erase i) V) (others i v) ((every (.finRange q) ω).act V).dg (Equiv.funSplitAt i _).symm := by
  obtain ⟨e⟩ := chain_erase (T := fun i => lift i (ω i)) (fun _ => lift_commute _ _) (List.nodup_finRange q) (List.mem_finRange i) (V.comap Prod.fst monotone_fst)
  have k (u w) := chain_sub_congr (ω := ω) (L := (List.finRange q).erase i) (X := V.comap Prod.fst monotone_fst) (v := (Equiv.funSplitAt i _).symm (u, w))
    (w := (Equiv.funSplitAt i _).symm (v, w)) (fun _ _ => rfl) (by simp +contextual [(List.nodup_finRange q).mem_erase_iff])
  rw [run]; generalize chain (fun i => lift i (ω i)) ((List.finRange q).erase i) (V.comap Prod.fst monotone_fst) = X at e k
  have e := (isoComap e.symm _ _).trans (everyIso (.finRange q) ω V)
  refine ⟨e.mat, fun y => ⟨_, e.right y⟩, fun u w x => ?_⟩
  have a (m) : ((lift i (ω i)).act X).sub m (∅, (Equiv.funSplitAt i _).symm (u, w)) = ((ω i).act (X.comap _ (others i v w).mono)).sub m u := by
    simp only [Oper.apply, lift_sub, lift_corner, k, empty_sdiff, empty_union, show (Equiv.funSplitAt i _).symm (u, w) i = u by simp]; rfl
  rw [Cx.cycles.eq_1 ((ω i).act _), Cx.bounds.eq_1 ((ω i).act _), ← a, ← a]; exact iso_mem e _ x
end

variable {ν : Type 1} {l : Filter ν} {c η : ν → ℝ} {θ : Fin q → ℝ} {e : Fin q → Finset (Coin h n s) → ℝ} {V : ν → Cx Ω (Finset (Fin q × Coin h n s))}
  {Z : ν → Fin q → Set Site} {B : ν → FreeIntComplex} {ω : ∀ x, Fin q → Oper Ω (B x) (Finset (Coin h n s)) (Vertex h n s)}

theorem Product.isReal (P : Product γ r l c θ e C {i} V) (p : 0 < γ) : IsReal γ (θ i) (C.comap (sect i)) ⊤ l c fun x => single i (V x) := by
  have a := P.pure.bdd (isHeavy_factors_of_pos p).stable
  have b := P.pure.narrow
  simp only [factors, sum_singleton, mass, dev, above, below, h_single p (P.isIn _)] at a b
  replace a : Bdd l c fun x => (base γ (C.comap (sect i))).mass (obj _ (single i (V x))) := a.mono fun x => by
    rw [← mass]; simp [at_add_const _ (isHeavy_vertex_of_pos _ _ _ p).stable]
  refine ⟨fun x => in_top (isIn_single (P.isIn x)), a, a.nil fun ε q => ⟨_, (b.mono fun x => (dev_turned_eq_dev_base p _).ge).mul (M := 2 / min (ε / 20) 1) (by positivity), fun x => ?_⟩⟩
  grw [wobble_le _ _ (η := min (ε / 20) 1) ⟨by positivity, min_le_right ..⟩]; gcongr ?_ * _ + _; exacts [mass_nonneg .., by linarith [min_le_left (ε / 20) 1]]

namespace Product
variable (P : Product γ 1 l c θ e C univ V) (S : Slow γ h s d) (lim : Limits γ θ e) (t : Tendsto η l (𝓝 0)) (u : C.μ = fun _ => μ)
  (o : ∀ x, Samplers γ C (η x) (Z x) (ω x)) (g : ∀ x i, (V x).In fun _ => On (Z x i)ᶜ)
include P S lim t u o g

theorem run {L : List (Fin q)} (nd : L.Nodup) (w) : Product γ (∏ i ∈ L.toFinset, rate γ μ (e i) (w i)) l c θ e (C.drop (L.toFinset ×ˢ univ)) L.toFinsetᶜ
    fun x => (run (ω x) L (V x)).comap (·, w) (monotone_id.prodMk monotone_const) := by
  rw [← one_mul (∏ _ ∈ _, _)]
  exact chain S lim t (o · |>.pairwise) nd (by simp) u (fun i _ x => ⟨(o x).honest i, (o x).disjoint i, g x i⟩) (by rwa [union_compl])

theorem tendsto_every (w) : Tendsto (fun x => ((every (.finRange q) (ω x)).act (V x)).h 0 w / c x) l (𝓝 (∏ i, rate γ μ (e i) (w i))) := by
  have := P.run S lim t u o g (List.nodup_finRange q) w
  rw [List.toFinset_finRange, compl_univ] at this
  simp only [← (everyIso ..).isQuasi.h_eq]; exact this.tendsto

theorem tendsto_total : Tendsto (fun x => ((every (.finRange q) (ω x)).act (V x)).dg.total / c x) l (𝓝 (∏ i, ∑ v, rate γ μ (e i) v)) := by
  rw [Fintype.prod_sum]; exact (tendsto_finsetSum _ fun w _ => P.tendsto_every S lim t u o g w).congr fun _ => (sum_div ..).symm

theorem isReal_gather {W : Set Site} (a : ∀ x, (V x).In fun _ => On Wᶜ) (b : ∀ x, ∀ j ≠ i, Disjoint W (Z x j)) (z : Disjoint W C.all) (v) :
    IsReal γ (θ i) (C.comap (sect i)) (On Wᶜ) l c fun x => gather (Sample.run (ω x) ((List.finRange q).erase i) (V x)) (others i v) fun _ => ⊤ := by
  have m (j) : j ∈ (List.finRange q).erase i ↔ j ≠ i := by simp [(List.nodup_finRange q).mem_erase_iff]
  have R (w) : IsReal γ (θ i) (C.comap (sect i)) ⊤ l c fun x => (Sample.run (ω x) ((List.finRange q).erase i) (V x)).comap _ (others i v w).mono := by
    have := P.run S lim t u o g ((List.nodup_finRange q).erase i) ((Equiv.funSplitAt i _).symm (v, w))
    rw [show ((List.finRange q).erase i).toFinset = {i}ᶜ by ext; simp [m], compl_compl] at this
    rw [show C.comap (sect i) = (C.drop ({i}ᶜ ×ˢ univ)).comap (sect i) by apply coins_ext <;> funext k <;> simp]; exact this.isReal S.pos
  refine ⟨fun x k T => Class.pi _ fun w => Class.inf _ ⟨((R w).isIn x k T).1, ?_⟩ (by simp), (Bdd.sum fun w _ => (R w).bdd).mono fun x => (gauge_mass _).gather (R · |>.isIn x),
    (Nil.sum fun w _ => (R w).nil).mono fun x => (gauge_angleDeviation ..).gather (R · |>.isIn x)⟩
  exact chain_mem (A := univ) (fun k T _ => a x k T) (fun j k => ⟨On.compl (((o x).honest j).on_sub _) ((b x j ((m j).1 k)).union_right
    (z.mono_right (Set.iUnion₂_subset fun _ _ => sites_subset (C := C) _))), by simp⟩) k _ (by simp)

theorem good {W A : Set Site} (cW : W.Countable) (a : ∀ x, (V x).In fun _ => On Wᶜ) (b : ∀ x, ∀ j ≠ i, Disjoint W (Z x j)) (z : Disjoint W C.all) (sub : ∀ x, Z x i ⊆ W)
    (v : Vertex h n s) {β : Type} [Fintype β] (f : β → ℝ) {F : β → Matrix _ _ (Op Ω)} {U₀} (hF : ∀ t, F t ∈ adm U₀)
    (lies : ∀ x {G : Cx Ω _}, G.In ((C.comap (sect i)).within (On Wᶜ)) → ((ω x i).act G).In fun j => On (U₀ j))
    (key : ∃ M ≥ 0, ∀ x {G : Cx Ω _}, G.In ((C.comap (sect i)).within (On Wᶜ)) →
      ∑ t, f t * ((ω x i).act G).dg.rank (F t) ≤ M * (dev (base γ (C.comap (sect i))) (θ i) (obj _ G) + η x * (C.comap (sect i)).size G)) (m : ℕ) {ε} (pε : 0 < ε) :
    ∀ᶠ x in l, ∀ {H} {U : _ →o Set Site} (lo : ((every (.finRange q) (ω x)).act (V x)).dg.LiesOn U) (pos), (V x).In (C.within (On (H ∪ ⋃ k, C.sites k))) →
      (∀ w, H ⊆ U w) → (∀ w j, Z x j ⊆ U w ∧ ∀ k ∈ used (w j), C.sites (j, k) ⊆ U w) → (∀ w, W ∪ (C.comap (sect i)).all ⊆ U w ∪ A) →
        ∀ (a : β → adm U) {α : Type} [Finite α] {X Y : (Dg.quot pos).lin.Sub α} {j k}, (∀ t, (a t).1 = onFactor i (F t)) →
          Depth (Dg.op lo pos '' {C | Ignores i A C.1}) j X → Depth (Dg.op lo pos '' {C | Ignores i A C.1}) k Y → j + k + Nat.card α ≤ m →
            ((every (.finRange q) (ω x)).act (V x)).dg.total * ∑ t, f t * exc (turn (Dg.op lo pos (a t)).graph X) Y ≤ ε * c x := by
  have R := P.isReal_gather S lim t u o g a b z v
  filter_upwards [R.eventually S (fun _ => .off cW) (o · |>.honest i) (fun x _ _ _ h => On.mono h (Set.compl_subset_compl.2 (sub x))) t P.pure.pos (lim i).1
    (lipschitz_sum f hF) (by positivity) lies key (2 * m) pε] with x small H U lo pos iV hH hU hA a α _ X Y j k ha dX dY le
  have app (v w j) : (Equiv.funSplitAt i (Vertex h n s)).symm (v, w) j = if e : j = i then v else w ⟨j, e⟩ := by simp
  have mono : Monotone fun w => (Equiv.funSplitAt i (Vertex h n s)).symm (v, w) := fun _ _ l j => by simp only [app]; split; exacts [le_rfl, l _]
  obtain ⟨G, Q, φ, bG, bQ, eq⟩ := (splits i (ω x) (V x) v).exists_piece (R.isIn x) lo pos (fun F (ig : Ignores ..) => by
    have off (w' w) : On (U w ∪ A)ᶜ (F.1 w' w).graph := Set.compl_union .. ▸ On.inter (F.2 w' w).2 (ig.off w' w)
    refine ⟨.of fun w' w => F.1 ((Equiv.funSplitAt i _).symm (v, w')) ((Equiv.funSplitAt i _).symm (v, w)), ?_, fun w' w => ?_⟩
    · refine acts_of (U := ⟨_, (U.mono.comp mono).union (monotone_const (c := A))⟩) (within_top fun w' w => ⟨fun n => (F.2 ..).1 fun l => n fun j => by
        simpa only [app, dite_eq_right j.2] using l j, off ..⟩) (fun _ _ l _ => ⟨le_rfl, mono l⟩) fun m w R => ?_
      refine (o x).on_run iV (A := {k | k.1 = i ∨ k.2 ∈ used ((Equiv.funSplitAt i _).symm (v, w) k.1)}) (fun _ _ _ m => (mem_filter_univ _).2 (.inr m))
        ((hH _).trans le_sup_left) (fun j => (hU _ j).1.trans le_sup_left) (fun k m => ?_) m _ fun k m => (mem_filter_univ _).2 (.inl (mem_sect.1 m).1)
      obtain rfl | m := (mem_filter_univ _).1 m
      exacts [((sites_subset (C := C.comap (sect k.1)) k.2).trans le_sup_right).trans (hA _), ((hU _ _).2 _ m).trans le_sup_left]
    have a (w' w) : On Wᶜ (F.1 w' w).graph ∧ On (C.comap (sect i)).allᶜ (F.1 w' w).graph := by have := off w' w; have := hA w; constructor <;> sites
    refine ⟨fun _ => ⟨CoinSiteAssignment.cls_of_off _ (a ..).2, (a ..).1⟩, fun _ => On.indep_compl (On.mono (((o x).honest i).on_sub _) (.trans
      (Set.union_subset_union (sub x) (Set.iUnion₂_subset fun _ _ => sites_subset _)) (hA _))) (off ..), fun u' u => ?_⟩
    split_ifs with e; swap; exact ig.zero (by simpa)
    subst e; refine .trans ?_ (ig.update u' (by simp)); refine congrArg₂ F.1 ?_ ?_ <;> funext j <;> by_cases e : j = i <;> simp [e]) dX dY
  simp only [mul_sum, mul_left_comm _ (f _)]
  refine (sum_congr rfl fun t _ => congrArg _ (eq _ (lies x bG.isIn) (hF t) fun v' v w' w => ?_)).trans_le (small φ bG bQ (by omega) (by omega))
  simp +contextual [ha, onFactor, funext_iff]

end Product
end SteinbergForms.Descent.Sample
