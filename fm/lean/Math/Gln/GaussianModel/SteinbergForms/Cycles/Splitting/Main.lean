import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.Parameters
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.NegativeTwistVanishing

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open Minors.Modules (hang on_hang on_D)
seal Finset.inf Finset.sup

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι I J C n : Type} [MulAction G P] [Fintype ι] [Fintype I] [DecidableEq I] [Fintype J]
  [LinearOrder J] [Fintype C] [LinearOrder C] [Finite n] {S : Variety Ω G P} [S.Smooth] {F : S.Ground} {U V : Set Site} {v K : ℝ}
set_option linter.unusedSectionVars false

theorem inf_sup_pi [DecidableEq ι] {Z : ι → Set Site} {E : ι → C → Ω.Sub Unit} [Nonempty C] (d : Pairwise fun i j => Disjoint (Z i) (Z j)) (o : ∀ i a, On (Z i) (E i a))
    (s : Finset ι) : (s.inf fun i => univ.sup (E i)) ≤ univ.sup fun a : ι → C => s.inf fun i => E i (a i) := by
  induction s using cons_induction with
  | empty => simp [sup_const univ_nonempty]
  | cons i s n ih =>
    have k (a : ι → C) := Class.finsetInf (s := s) _ fun j m => On.compl (o j (a j)) (d (ne_of_mem_of_not_mem m n).symm)
    grw [inf_cons, ih, finsetSup_inf fun a => On.indep_compl (o i a) (Class.finsetSup _ fun a _ => k a)]
    refine Finset.sup_le fun c _ => ?_
    rw [inf_comm, finsetSup_inf fun a => (On.indep_compl (o i c) (k a)).symm]
    refine Finset.sup_le fun a _ => le_sup_of_le (mem_univ (Function.update a i c)) ?_
    rw [inf_cons, Function.update_self, inf_comm]
    exact inf_le_inf_left _ (inf_mono_fun fun j m => by rw [Function.update_of_ne (ne_of_mem_of_not_mem m n)])

theorem inside_inf {ψ φ χ : Cell G} : ψ.Inside φ → ψ.Inside χ → ψ.Inside (φ ⊓ χ)
  | ⟨a, p, x⟩, ⟨b, q, y⟩ => ⟨_, lt_min p q, fun _ m =>
    have x := Cell.lower_le_lower le_rfl (min_le_left a b) (x m); have y := Cell.lower_le_lower le_rfl (min_le_right a b) (y m); ⟨x.1, x.2, y.2⟩⟩

theorem Formula.anti {k ε} {X R R' W A B : Ω.Sub Unit} (h : Formula k U X R W A B ε) (l : R' ≤ R) : Formula k U X R' W A B ε :=
  h.imp fun _ ⟨a, b, c⟩ => ⟨a, b, by grw [l, c]⟩

namespace Scene
variable (s : Scene I J F) (e : C ↪ J)

theorem outer_le {t} (h : exc ((s.M.frame 1).space ⊓ Finset.inf t (s.leaf 1 · |>.space)) (t.sup (s.stem 1)) ≤ K * ∏ i ∈ t, (s.leaf 1 i).unit * (s.p.cell (.inl (some i)) 1).area) :
    (∏ i ∈ t, (s.leaf 0 i).unit * (s.p.cell (.inl (some i)) 0).area) * (∏ j, (s.L.frame (.inr (e j)) 0).unit * (s.p.cell (.inr (e j)) 0).area) *
      exc (s.outer e t) (s.factorRelations 1 ⊔ s.outerRelations e t) ≤ K * s.L.weight s.p.cell := by
  have pos (c k) := mul_nonneg (s.L.frame c k).unit_pos.le (s.p.cell c k).area_nonneg
  refine (mul_le_mul_of_nonneg_left ((excess_mono₃ le_rfl le_sup_right).trans ((s.excess_outerRelations e t).trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (s.eqs.prod_pos _).le) (s.fan.prod_pos _).le))) (mul_nonneg (prod_nonneg fun _ _ => pos ..) (prod_nonneg fun _ _ => pos ..))).trans_eq ?_
  have w (j) : s.fan.w j = (s.L.frame (.inr j) 0).unit * (s.p.cell (.inr j) 0).area := by simp [fan, fanOn, flags, Leaves.jets, s.marks]
  rw [weight_eq, ← prod_mul_prod_compl (t.map .some), ← prod_mul_prod_compl (univ.map e)]
  simp only [Finset.prod_map, Function.Embedding.some_apply, w_inl, w, prod_mul_distrib]; ring

theorem relations_le_auxiliarySubspace (δ) : s.innerRelations e univ ∅ ⊔ (univ.sup fun c => s.outer e (univ.erase c)) ≤ s.mergingKernel δ ∧ s.outerRelations e univ ≤ s.mergingKernel δ := by
  simp only [innerRelations, outerRelations, mergingKernel, B_map, sup_empty, sup_bot_eq]
  exact ⟨sup_le_sup (le_sup_of_le_left (le_sup_of_le_right le_sup_left)) (sup_mono_fun fun i _ x h => ⟨h.1.1.1, mem_finsetInf.1 h.1.2 (some i) (by simp)⟩),
    le_sup_of_le_left (sup_le_sup (le_sup_of_le_right le_sup_right) (sup_mono (subset_univ _)))⟩

theorem on_sites_sup_auxiliarySubspace {ε} (g : s.Good ε K) (δ k) : On s.sites (s.factorRelations k ⊔ s.mergingKernel δ) := Class.sup _ (s.on_sites_attachedRelation k) <| On.inr <| Class.sup _ (Class.sup _
  (Class.sup _ (On.inl (Minors.Modules.on_D (s.M.subset_sites 0) (s.M.subset_sites 1))) (g.zone_B _).2) (Class.finsetSup _ fun j _ => On.mono (s.fan.on_one j) (s.flags_sites_subset_factorSites _))) <|
    Class.finsetSup _ fun _ _ => Class.inf _ (On.inl (On.mono (Frame.on_space _) (s.M.subset_sites 1))) (On.mono (s.eqs.on_one _) (s.flags_sites_subset_factorSites _))

end Scene

set_option maxHeartbeats 1000000 in
theorem lifts_of_slight {Y : Sheaf Ω G P ι} {M N : Tuple Ω G P ι} {q c : ℕ} (slim : (Stop.mk Y.toTuple Y.cell).IsSlim F v) (const : F.const Y.rel) (cu : U.Countable)
    (lies : Y.LiesOn U) (dm : Disjoint U M.sites) (dn : Disjoint (U ∪ M.sites) N.sites) (two : 2 ≤ q) (big : v + 1 ≤ q) (pc : 0 < c)
    (wm : ∀ i, M.frame i ∈ F.frames ∧ ∀ a, 1 ≤ (M.frame i).width a) (wn : ∀ i, N.frame i ∈ F.frames ∧ ∀ a, (q + (2 * G.m + 1) * (c * q : ℕ) + 2 : ℝ) ≤ (N.frame i).width a)
    (deep : Slight F v c q fun M σ => σ.coh (hang M Y.toTuple Y.cell) Y.space (Y.space ⊓ Y.rel) (2 * G.m * Fintype.card ι)) : Lifts Y F M N := fun χ₀ inside => by
  have := Classical.decEq ι; have pb := S.bound_pos
  have smaller (i) : ∃ χ ≤ χ₀ i, (Y.cell i).Inside χ ∧ ∀ a, S.bound * χ.peak a ≤ 1 := by
    obtain ⟨χ, h, -, l, -⟩ := (Y.cell i).exists_outside univ_mem (ε := 1 / (2 * S.bound)) (by positivity)
    exact ⟨_, inf_le_left, inside_inf (inside i) h, fun a => by grw [Cell.peak_mono inf_le_right a, l]; field_simp; linarith [slim.peak i a]⟩
  choose χ less inside peak using smaller
  let T (i) : Tuple Ω G P (Fin 2) := ⟨![Y.frame i, M.frame i], have d := dm.mono (lies.frame i) (M.subset_sites i); by simp [Pairwise, Fin.forall_fin_two, d, d.symm]⟩
  filter_upwards [eventually_all.2 fun i => thin_slides (T := T i) (Fin.forall_fin_two.2 ⟨⟨F.subset (slim.mem i), (slim.width i · |>.1)⟩, F.subset (wm i).1, (wm i).2⟩)
    (inside i) (slim.small i) fun a => ⟨slim.peak i a, peak i a⟩, eventually_all.2 fun i => S.thin_fits (F.subset (wm i).1),
    Cell.thin_peak_le (w := fun _ => 1 / (2 * S.bound)) (Width.pos_const.2 (by positivity))] with φ slides fits thin η pos
  choose O o r pr slides using slides
  obtain ⟨V, cv, deep⟩ := deep
  obtain ⟨R, cr, sr⟩ : ∃ R : Set Site, R.Countable ∧ U ∪ M.sites ∪ N.sites ∪ V ⊆ R := ⟨_, ((cu.union M.countable).union N.countable).union cv, le_rfl⟩
  rw [Set.union_subset_iff, Set.union_subset_iff] at sr
  obtain ⟨Z, z, dz⟩ := exists_zones (V := fun _ : ι => ∅) cr (by simp) (by simp) fun _ _ _ => by simp
  obtain ⟨η', pη, s₀⟩ := exists_pos_mul_lt (half_pos pos) (2 * Fintype.card ι)
  choose A _ mem _ δ κ K sa wa pκ setup using fun i => exists_base (T := T i) (ψ := ![Y.cell i, φ]) (cu.union M.countable) ⟨lies.frame i, M.subset_sites i, dm⟩
    (Fin.forall_fin_two.2 ⟨⟨slim.mem i, fits_cell_of_isSlim slim (slim.mem i) (slim.width i · |>.1), slim.peak i⟩, (wm i).1, fits i, fun a => (le_div_iff₀' (by positivity)).1 (thin a)⟩)
    (o i) (pr i) (slides i) (wn i).1 (dn.mono_right (N.subset_sites i)) two (Nat.mul_pos pc (by omega)) (wn i).2 (z i).2.1 ((z i).2.2.mono_left sr.1.1) pη
  have quarter : 0 < η / 4 * ∏ i, κ i := mul_pos (by positivity) (prod_pos fun i _ => pκ i)
  let D := Fintype.card (ι × Fin (2 * G.m))
  obtain ⟨ε₁, p₁, s₁⟩ := exists_pos_mul_lt quarter (Fintype.card (ι → Fin (2 * G.m + 1)) * (D * 2 ^ D) * ∏ i, K i)
  let B : Tuple Ω G P ι := ⟨(A · |>.frame 0), fun i j n => (dz n).mono (((A i).subset_sites 0).trans (sa i)) (((A j).subset_sites 0).trans (sa j))⟩
  have sb (i) : (B.frame i).sites ⊆ Z i := ((A i).subset_sites 0).trans (sa i)
  obtain ⟨m, setup, deep⟩ := ((eventually_all.2 setup).and (deep V le_rfl cv B (Set.disjoint_iUnion_right.2 fun i => (z i).2.2.mono sr.2 (sb i))
    (fun i => ⟨(mem i 0).1, (wa i).imp fun _ => And.imp_left (Set.Icc_subset_Icc_left (le_sub_iff_add_le.2 big) ·)⟩) ε₁ p₁)).exists
  obtain ⟨X⟩ : Nonempty (Pattern Ω (Fin m) (univ : Finset ι)) := inferInstance
  let Λ := Option (Fin (2 * G.m)) ⊕ Fin ((2 * G.m + 1) * m)
  obtain ⟨ε₂, p₂, s₂⟩ := exists_pos_mul_lt quarter
    (Fintype.card (ι → Fin (2 * G.m + 1)) * (D * 2 ^ D * 2 * Fintype.card X.m + Fintype.card ι) * ∏ i, 2 ^ Fintype.card Λ * K i)
  choose u su wu fine using (setup · ε₂ p₂)
  choose w narrow wu using wu
  have off (i) : (u i).L.Off F (V ∪ B.sites) := { (u i).off with
    off c k := ((z i).2.2.mono sr.2 (su ..)).union_left <| Set.disjoint_iUnion_left.2 fun j => by
      obtain rfl | n := eq_or_ne j i; exacts [((u j).off_M.off ..).mono_left ((A j).subset_sites 0), (dz n).mono (sb j) (su ..)] }
  let π (a : ι → Fin (2 * G.m + 1)) (t : ι → Finset (Fin (2 * G.m))) : NegativeTwistData F V B c q m Λ := ⟨(u · |>.L), fun i => (copy G m (a i)).trans .inr,
    fun i => (t i).map (.trans .some .inl), X, off, fun _ _ n _ _ => (dz n).mono (su ..) (su ..),
    fun i x => ⟨by cases x <;> simp [(u i).marks], _, wu i x⟩, fun i => ⟨by simpa using (t i).card_le_univ,
      forall_mem_map.2 fun _ _ _ => (wu ..).trans_le (mod_cast (narrow i).trans (Nat.one_le_cast.2 (by omega)))⟩,
    fun i j => ⟨by simp [Λ], (u i).range _, congrFun (u i).marks _, fun _ => (wu i (.inr _) _).trans (by simp; ring)⟩⟩
  obtain ⟨_, -, good, near, deep⟩ := (Filter.mem_pi (f := fun i => (u i).L.picks F.const)).1
    (eventually_all.2 fun a => eventually_all.2 fun t => deep (π a t))
  let W (i) := (A i).sites ∪ ⋃ x, (u i).L.sites x
  have cw (i) : (W i).Countable := by simp [W, Tuple.countable, Leaves.sites, Frame.countable, -Sum.forall]
  have sw (i) : W i ⊆ Z i := sup_le (sa i) (Set.iUnion_subset fun _ => Set.iUnion₂_subset fun _ _ => su ..)
  obtain ⟨Q, dq, H⟩ := Scalar.exists_pairwise_disjoint (p := fun i Q => Q.Countable ∧ Disjoint (R ∪ ⋃ i, W i) Q ∧ ∃ p ∈ good i, (∀ x, p.spare x ⊆ Q) ∧
      ∃ v, ((u i).scene (p := p) v).Fine (N.frame i) (χ i) (δ i) (κ i) (K i) η' ε₂ ∧ ∃ c : Ω.Sub Unit, zone F.const Q c ∧ rk c = κ i * (u i).L.weight p.cell) fun i E ce => by
    have all := ce.union (cr.union (Set.countable_iUnion cw))
    obtain ⟨p, f, g, v, k⟩ := ((fine i).and (mem_inf_of_left (Eventually.and (near i) ((Leaves.eventually_valid (u i).hang_bare.countable).and (Leaves.eventually_valid all))))).exists
    obtain ⟨c, zc, e⟩ := exists_rk_zone F.rich (not_countable_compl all) (mul_pos (pκ i) (((u i).scene v).flags.prod_pos univ)).le (f v).small
    obtain ⟨Q, l, cq, o⟩ := On.exists_countable zc.2
    have d := Set.disjoint_union_left.1 ((Set.subset_compl_iff_disjoint_left.1 l).union_right (Set.disjoint_iUnion_right.2 k.off))
    have count := cq.union (Set.countable_iUnion k.countable)
    exact ⟨_, count, d.1, count, d.2, p, g, fun x => le_sup_of_le_right (Set.subset_iUnion _ x), v, f v, c, ⟨zc.1, On.inl o⟩, e⟩
  choose cq fresh p chosen spare valid fine a za ra using H
  let s (i) := (u i).scene (valid i)
  let H (i) := (Y.frame i).sites ∪ (M.frame i).sites ∪ (N.frame i).sites ∪ (W i ∪ Q i)
  have dh : Pairwise fun i j => Disjoint (H i) (H j) := fun i j n => by
    have l (i) : (Y.frame i).sites ∪ (M.frame i).sites ∪ (N.frame i).sites ⊆ R :=
      sup_le ((sup_le_sup (lies.frame i) (M.subset_sites i)).trans sr.1.1) ((N.subset_sites i).trans sr.1.2)
    have k (i j) := ((z j).2.2.mono_right (sw j)).union_right ((fresh j).mono_left le_sup_left) |>.mono_left (l i)
    have x (i j) := (fresh j).mono_left (le_sup_of_le_right (Set.subset_iUnion W i))
    refine .union_left (.union_right ?_ (k i j)) ((k j i).symm.union_right ((((dz n).mono (sw i) (sw j)).union_right (x i j)).union_left ((x j i).symm.union_right (dq n))))
    clear * - n dm dn lies
    sites [lies.frame i, lies.frame j, M.subset_sites i, M.subset_sites j, N.subset_sites i, N.subset_sites j, Y.disjoint n, M.disjoint n, N.disjoint n]
  have colour (i x) : (s i).flags.sites x ⊆ H i := le_sup_of_le_right (sup_le_sup (le_sup_of_le_right (Set.subset_iUnion _ x)) (spare i x))
  have sh (i) : (s i).sites ⊆ H i := sup_le ((T i).sites_subset.2 (Fin.forall_fin_two.2 ⟨fun _ h => .inl (.inl (.inl h)), fun _ h => .inl (.inl (.inr h))⟩))
    (sup_le (fun _ h => .inr (.inl (.inl h))) (Set.iUnion_subset (colour i)))
  have sn (i) : (N.frame i).sites ⊆ H i := fun _ h => .inl (.inr h)
  have apart (a t) : (π a t).Apart p := ⟨fun i => { valid i with
    off x := (fresh i).mono (sup_le_sup sr.2 (Set.iUnion_mono fun j => le_sup_of_le_left ((A j).subset_sites 0))) (spare i x) }, fun _ _ n _ _ => (dh n).mono (colour ..) (colour ..)⟩
  have rel := Class.inf _ lies.space lies.rel
  have null := Sheaf.LiesOn.null (Y := { Y with cell := χ₀ }) M id 1 ⟨lies.frame, lies.rel⟩
  have tests (i k) : ((T i).frame k).sites ⊆ (s i).sites ∩ (U ∪ M.sites) := ((T i).subset_sites k).trans (le_inf le_sup_left (s i).sub_T)
  have small (a : ι → Fin (2 * G.m + 1)) (t : ι → Finset (Fin (2 * G.m))) :
      X.cx.coh (Cube.sum fun x => univ.inf fun i => (Y.frame i).space ⊓ (s i).inner (copy G m (a i)) (t i) (X.face x i))
        (Cube.sum fun x => Y.space ⊓ Y.rel ⊔ univ.sup fun i => (s i).factorRelations 0 ⊔ (s i).innerRelations (copy G m (a i)) (t i) (X.face x i)) (· < D) *
          ∏ i, exc ((s i).outer (copy G m (a i)) (t i)) ((s i).factorRelations 1 ⊔ (s i).outerRelations (copy G m (a i)) (t i)) ≤ ε₁ * ∏ i, K i * (u i).L.weight (p i).cell := by
    refine (mul_le_mul_of_nonneg_right (le_of_eq_of_le ?_ (Stage.coh_unit.ge.trans (deep (fun i _ => chosen i) a t (apart a t)))) (prod_nonneg fun _ _ => exc_nonneg ..)).trans ?_
    · rw [show D = 2 * G.m * Fintype.card ι by simp [D, mul_comm]]
      refine congrArg₂ (fun a b => X.cx.coh (Cube.sum a) (Cube.sum b) _) (funext fun x => inf_inf.trans (congrArg _ (inf_congr rfl fun i _ => ?_)))
        (funext fun x => congrArg _ (sup_sup.trans (congrArg _ (sup_congr rfl fun i _ => ?_))))
      · simp only [(apart a t).top_eq, NegativeTwistData.on, π, inf_union, inf_map, Scene.inner, Scene.space_inr, inf_assoc]; rfl
      · simp only [NegativeTwistData.bot, NegativeTwistData.on, π, sup_union, sup_map, Scene.innerRelations, Scene.relation_inr_eq]; rfl
    rw [mul_assoc, ← prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => mul_nonneg (NegativeTwistData.weight_nonneg ..) (exc_nonneg ..)) fun i _ => ?_) p₁.le
    rw [NegativeTwistData.weight, NegativeTwistData.on, prod_union (NegativeTwistData.dis ..), Finset.prod_map, Finset.prod_map]
    exact (s i).outer_le _ ((fine i).outer _)
  have run (a : ι → Fin (2 * G.m + 1)) := ((Factor.formula (U := U) (V := M.sites) (X := Y.space) (fun i => (fine i).good.factor (copy G m (a i)) (fine i).slide) X F.rich
    (fun i j n => (dh n).mono (sh i) (sh j)) (s · |>.countable) cu M.countable
    (fun i => ⟨Class.finsetInf _ fun k _ => On.mono (Frame.on_space _) (tests i k), on_D (tests i 1) (tests i 0)⟩)
    ⟨Class.inf _ (Y.const_space slim.mem) const, On.mono rel (Set.subset_sdiff.2 ⟨le_rfl, dm⟩)⟩ p₂.le
    (fun i _ => inf_le_inf_left _ ((s i).fan.corner_mono (s i).fan.two_le (empty_subset _))) (small a)).mono
      (A' := Y.space ⊓ Y.rel ⊔ univ.sup fun i => (s i).factorRelations 0 ⊔ (s i).mergingKernel (δ i)) (B' := univ.sup fun i => (s i).factorRelations 1 ⊔ (s i).mergingKernel (δ i)) le_rfl
      (sup_le_sup_left (sup_mono_fun fun i _ => (sup_assoc ..).trans_le (sup_le_sup_left ((s i).relations_le_auxiliarySubspace ..).1 _)) _)
      (sup_mono_fun fun i _ => sup_le_sup_left ((s i).relations_le_auxiliarySubspace ..).2 _) le_rfl).anti (R' := { Y with cell := χ₀ }.null M id 1) <| by
    rw [Sheaf.null_id, show (univ.inf fun i => (s i).T.space) = Y.space ⊓ M.space from (inf_congr rfl fun _ _ => inf_two _).trans inf_inf]
    exact sup_le_sup (fun _ h => ⟨h.1, h.1.1, h.2⟩) (sup_mono_fun fun i _ => inf_le_inf_left _ (Frame.D_anti _ _ (less i)))
  have own (i a) := zone_mono (s i).ownSites_subset_sdiff ((fine i).good.zone_cocycles (univ.map (copy G m a)))
  have out (i a) := zone_mono (Set.sdiff_subset_compl ..) (own i a)
  replace own (i a) := On.mono (own i a).2 (Set.sdiff_subset.trans (sh i))
  have all := ((Formula.finsetSup (W := fun a : ι → _ => univ.inf fun i => (s i).cocycles (univ.map (copy G m (a i))))
    F.rich (cu.union M.countable) le_sup_right (On.inl lies.space) null (fun a => Class.finsetInf _ fun i _ => out i (a i)) run univ).mono
    (inf_sup_pi dh own univ) le_rfl le_rfl le_rfl).sends F.rich (cu.union M.countable) le_sup_right (On.inl lies.space) null dh
      (fun i => by simp [H, Frame.countable, cw, cq]) (fun _ => inf_le_right) (On.inl rel) (fun i => Class.finsetSup _ fun a _ => out i a)
      (fun i => ⟨Class.finsetSup _ fun a _ => own i a, On.mono ((s i).on_sites_sup_auxiliarySubspace (fine i).good ..) (sh i), On.mono ((s i).on_sites_sup_auxiliarySubspace (fine i).good ..) (sh i),
        Class.inf _ (On.inr (On.inr (za i).2)) (On.mono (Frame.on_space _) (sn i)), on_D (sn i) ((tests i 0).trans (inf_le_left.trans (sh i))),
        on_D (sn i) ((tests i 1).trans (inf_le_left.trans (sh i)))⟩) fun i => (fine i).sends _
      (zone_mono ((fresh i).mono_left (le_sup_of_le_left (sup_le sr.1.1 ((N.subset_sites i).trans sr.1.2)))).subset_compl_left (za i)) (ra i)
  rw [show (univ.inf fun i => a i ⊓ (N.frame i).space) = univ.inf a ⊓ N.space from inf_inf] at all
  have rank : rk (univ.inf a) = (∏ i, κ i) * ∏ i, (u i).L.weight (p i).cell := by simp only [rk_finset dq (za · |>.2), ra, prod_mul_distrib]
  have weight : 0 < ∏ i, (u i).L.weight (p i).cell := prod_pos fun i _ => (s i).flags.prod_pos univ
  refine ⟨U, univ.inf a, cu, lies, Class.finsetInf _ fun i _ => zone_mono ((fresh i).mono_left (le_sup_of_le_left (sup_le sr.1.1 sr.1.2))).subset_compl_left (za i),
    rank ▸ mul_pos (prod_pos fun i _ => pκ i) weight, all.le ?_⟩
  have := mul_le_mul s₀.le (rk_mono (inf_le_left (a := univ.inf a) (b := N.space))) (rk_nonneg _) (half_pos pos).le
  simp only [prod_mul_distrib, rank, card_univ, Setup.scene] at this s₂ ⊢
  linear_combination this + (s₁.le + s₂.le) * ∏ i, (u i).L.weight (p i).cell

end SteinbergForms.Cycle.Split
