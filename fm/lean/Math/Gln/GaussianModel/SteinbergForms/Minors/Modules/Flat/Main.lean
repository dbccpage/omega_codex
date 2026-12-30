import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.BundleSplitting

noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open SteinbergRankThree.Picard.Modules.Flat (Ops Pieces Deg)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι : Type} [MulAction G P] {S : Variety Ω G P} [Fintype ι] {h l J n : ℕ}
  {R U Q : Set Site} {Y : Sheaf Ω G P ι} {M : Tuple Ω G P ι} {β : ι → Cell G} {α : Cell G} {w d : ι → Width} {ε : ℝ} {t : Test S ι h}

set_option linter.unusedSectionVars false

theorem exact_inf {t : ℕ → Fin h → Ω.Map Unit Unit} {N Z : ℕ → Ω.Sub Unit} {C} (x : Exact t N Z 0) (o : ∀ a i, On Uᶜ (t a i).graph)
    (n : ∀ a, On Uᶜ (N a) ∧ On Uᶜ (Z a)) (c : On U C) : Exact t (N · ⊓ C) Z 0 := exact_iff.2 <|
  (SteinbergRankThree.Picard.Modules.defect_inf_le (fun a _ => o a) (n · |>.1) (n · |>.2) c disjoint_compl_left).trans (mul_nonpos_of_nonpos_of_nonneg x.defect_le (rk_nonneg _))

namespace Tree.Shape
variable {X : Tree S ι l J} (x : X.Shape (t.sites ∪ U) w ε d n) {k : Fin J → ℕ}
include x

theorem width_eq (le : ∀ c, k c ≤ n) (s) : (X.toStarFamily k).width s = fun i a => w i a + #s * ε + (∑ c ∈ s, k c : ℝ) * d i a := by
  ext; simp [StarFamily.width_eq, toStarFamily, StarFamily.of, x.root.width, x.width _ _ (le _), sum_add_distrib, sum_mul, add_assoc]

theorem vol_eq (le : ∀ c, k c ≤ n) (s) : (X.toStarFamily k).vol s = ∏ i, G.vol fun a => w i a + #s * ε + (∑ c ∈ s, k c : ℝ) * d i a := by
  simp only [StarFamily.vol, x.width_eq le]

theorem far (k α) : On (t.sites ∪ U)ᶜ (X.top k) ∧ On (t.sites ∪ U)ᶜ (X.treeDiagonals k α) :=
  StarFamily.on_top _ _ (x.disjoint_sites_toStarFamily _ _).subset_compl_left (fun _ _ => (x.disjoint_sites_toStarFamily _ _).subset_compl_left) _

theorem on (a) : On (t.sites ∪ X.M.sites) (t.bot a ⊔ hang X.M (t.T a) β) :=
  Class.sup _ (On.inl (t.on_bot a)) (on_hang Set.subset_union_right ((t.subset a).trans Set.subset_union_left))

variable (y : Y.LiesOn U) (apart : Disjoint t.sites U) {m : ℕ} (r : X.Resolves α t β m)
include y apart r

theorem maps {a} (i k) (lt : a < h) : (X.pieces Y β t α).Maps (t.op a i) (a, k) (a + 1, k) :=
  have keep {Z} (o : On (t.sites ∪ U)ᶜ Z) := image_le_of_off (t.on_op a i) o (by sites)
  ⟨image_inf_le (image_inf_le (t.maps i lt).1 (keep (x.far k α).1)) (image_le_of_off (t.on_op a i) y.space apart), by
    simp only [pieces, Lin.Map.image_sup]; exact sup_le_sup (sup_le_sup (t.maps i lt).2 (r.diag i lt)) (keep (x.far k α).2)⟩

theorem acts (D) : x.ops.Acts (X.pieces Y β t α) D where
  own i lt _ := x.maps y apart r i _ lt
  netAction_comm {a _ z} i j _ := congr($(t.comm a i j) z)
  leaf_comm {_ k z} c i j _ := congr($((X.twig c).comm (k c) i j) z)
  leaf {a k c} j _ _ _ := by
    have keep {Z} (o : On (t.sites ∪ U ∪ X.rest c) Z) := image_le_of_off ((X.twig c).on_op (k c) j) o ((x.off c).union_left (X.rest_off c)).symm
    obtain ⟨p, q, -⟩ := X.parts α k c 0; obtain ⟨p', q', -⟩ := X.parts α k c 1
    simp only [Pi.single_zero, add_zero] at p q
    simp only [Pieces.Maps, pieces, p, q, p', q']
    refine ⟨image_inf_le (image_inf_le (keep (On.inl (On.inl (t.on_top a)))) (image_inf_le (X.space ..) (keep (On.inr (X.on_rest α k c).1))))
      (keep (On.inl (On.inr y.space))), ?_⟩
    rw [Lin.Map.image_sup]
    exact sup_le_sup (keep (On.mono (x.on a) (Set.union_subset_union Set.subset_union_left Set.subset_union_left)))
      ((Lin.Map.image_sup ..).trans_le (sup_le_sup (X.diag ..) (keep (On.inr (X.on_rest α k c).2))))

theorem exact (le : ∀ c, k c ≤ m) : letI A := X.pieces Y β t α; Exact t.op (A.top ⟨·, k⟩) (A.bot ⟨·, k⟩) 0 ∧ ∀ c, ∀ a ≤ h,
    Exact (fun d => (X.twig c).op (k c + d)) (fun d => A.top (a, k + Pi.single c d)) (fun d => A.bot (a, k + Pi.single c d)) 0 := by
  have o (a k) : On Uᶜ (t.top a ⊓ X.top k) ∧ On Uᶜ (t.bot a ⊔ hang X.M (t.T a) β ⊔ X.treeDiagonals k α) :=
    ⟨by sites [t.on_top a, (x.far k α).1], Class.sup _ (On.mono (x.on a) (by sites [x.root.off])) (On.mono (x.far k α).2 (by sites))⟩
  exact ⟨exact_inf (r.own le) (fun a i => On.mono (t.on_op a i) apart.subset_compl_right) (o · k) y.space, fun c a b =>
    exact_inf (r.leaf c b le) (fun _ _ => On.mono (Net.on_op ..) (by sites [x.off c])) (fun _ => o ..) y.space⟩

end Tree.Shape

variable (S Y w) in
structure Splits : Prop where
  fits (i) : S.Fits (Y.frame i) (Y.cell i)
  one_le (i a) : 1 ≤ w i a
  wide (i a) : (Y.frame i).width a ≤ w i a
  split {M M' : Tuple Ω G P ι} : Disjoint M.sites M'.sites → Y.LiesOn (M.sites ∪ M'.sites)ᶜ →
    (∀ i, M.frame i ∈ S.frames ∧ M'.frame i ∈ S.frames ∧ ∀ a, w i a ≤ (M.frame i).width a ∧ (M.frame i).width a + w i a ≤ (M'.frame i).width a) →
      ∃ v > 0, ∀ ε > 0, ∀ cells, ∃ s : Y.Splitting S.ground v ε cells, s.M = M ∧ s.M' = M'

variable [S.Smooth] [Tight S] (s : Splits S Y (d · · / 2)) (y : Y.LiesOn U) (u : U.Countable) (apart : Disjoint t.sites U) (reg : t.Regular β d)
  (m : Fresh S (t.sites ∪ U) M fun i a => w i a + (2 * G.m * Fintype.card ι + 1 : ℕ) * d i a) (big : ∀ i a, d i a < w i a)
  (diag : ∀ a < h, ∀ i, (t.op a i).image (hang M (t.T a) β) ≤ hang M (t.T (a + 1)) β)
include s y u apart reg m big diag

theorem exists_stage : ∃ l, ∀ n, ∀ δ > 0, letI p := 2 * G.m * Fintype.card ι
    ∃ (X : Tree S ι l (p + 2)) (w' : ι → Width) (ε : ℝ) (x : X.Shape (t.sites ∪ U) w' ε d (n + 1)) (α : Cell G), letI A := X.pieces Y β t α
      X.Resolves α t β (n + 1) ∧ 0 < X.size α ∧ (∀ a, ∀ k ≤ fun _ => n + 1, A.rank (a, k) ≤ 2 * (∏ i, G.vol (w i)) * (1 + ∑ c, (k c : ℝ)) ^ p * X.size α) ∧
      (∀ c, ∃ C q, Flat.Splits x.ops A (rels Y X.M ⊔ A.bot ·) c (11 * (δ * X.size α)) C q) ∧
      defect t.op (t.top · ⊓ Y.space ⊓ M.space) (fun a => rels Y M ⊔ (t.bot a ⊔ hang M (t.T a) β)) / M.unit - δ ≤
        defect t.op (A.top ⟨·, Function.update 1 0 0⟩) (rels Y X.M ⊔ A.bot ⟨·, Function.update 1 0 0⟩) / X.size α := by
  refine reg.tree.imp fun l tree n δ pos => ?_
  generalize hp : 2 * G.m * Fintype.card ι = p at *
  have d0 (i a) : 0 < d i a := by linarith [s.one_le i a]
  have w0 (i a) := (d0 i a).trans (big i a); have c := t.countable.union u
  obtain ⟨ε, e0, wide, near⟩ := ((eventually_all.2 fun i => eventually_all.2 fun a => (Continuous.tendsto' (f := fun ε : ℝ => w i a - (p + 2) * ε) (by fun_prop) 0 _
    (by simp)).eventually_const_le ((half_lt_self (d0 i a)).trans (big i a))).and <| (Set.finite_Iic 1).eventually_all.2 fun (k : Fin (p + 2) → ℕ) _ =>
      (Continuous.tendsto' (f := fun ε : ℝ => (∏ i, G.vol fun a => w i a + (∑ c, k c : ℝ) * d i a) - ∏ i, G.vol fun a => w i a - ε + (∑ c, k c : ℝ) * d i a)
        (by fun_prop) 0 _ (by simp)).eventually_lt_const pos).exists_gt
  obtain ⟨X, x, r⟩ := tree (p + 2) (n + 1) (w · · - (p + 2) * ε) (fun i a => (s.one_le i a).trans (wide i a)) ε e0 _ Set.subset_union_left c
  have fit {L : Tuple Ω G P ι} {v : ι → Width} (m : ∀ i, L.frame i ∈ S.frames) (e : ∀ i, (L.frame i).width = v i) (l : ∀ i a, d i a / 2 ≤ v i a) : Wide S Y L β := fun i =>
    ⟨⟨m i, (reg.fits 0 i).small, (reg.peak i).trans (e i ▸ fun a => (s.one_le i a).trans (l i a))⟩, (s.fits i).of_width_le (m i) (e i ▸ fun a => (s.wide i a).trans (l i a))⟩
  have root := fit X.mem x.root.width wide
  have sides (a) : Sides S (t.sites ∪ U) Y (t.T a) β :=
    ⟨y.mono Set.subset_union_right, (t.subset a).trans Set.subset_union_left, fun i => ⟨reg.fits a i, s.fits i⟩⟩
  have splits (j) : ∀ᶠ α in G.thin, ∃ C q, Flat.Splits x.ops (X.pieces Y β t α) (rels Y X.M ⊔ (X.pieces Y β t α).bot ·) j (11 * (δ * X.size α)) C q := by
    obtain ⟨L, f⟩ := exists_fresh S (w := (d · · / 2)) ((c.union (X.countable j)).union (X.twig j).countable) fun _ _ => half_pos (d0 ..)
    have e := x.width j 1 (by simp); have := f.off; have := (X.twig j).subset 1; have := x.off j
    obtain ⟨v, v0, k⟩ := s.split (M := L) (M' := (X.twig j).T 1) (by sites) (y.mono (by sites)) fun i => ⟨f.mem i, Net.mem .., by simp [f.width, e, e0.le]⟩
    refine Tree.thin_splits j x sides y u apart root (f.off.mono_left Set.subset_union_left) (fit f.mem f.width fun _ _ => le_rfl) (fit (Net.mem _ _) e fun i a => by push_cast; linarith [d0 i a])
      k v0 pos fun k hi z => lt_of_eq_of_lt ?_ (near k hi)
    rw [x.vol_eq, x.vol_eq, ← sum_compl_add_sum {j}]
    · simp [z, card_compl]; congr! 4; ring
    all_goals exact fun c => (hi c).trans (by simp)
  have thin (_ : Fin (p + 2)) (_ : ι) : Tendsto (fun α => α) G.thin G.thin := tendsto_id
  have size (k) (le : k ≤ fun _ => n + 1) := ((X.toStarFamily k).tendsto_top univ thin).eventually_le_const (u := 2 * (∏ i, G.vol (w i)) * (1 + ∑ c, (k c : ℝ)) ^ p) <| by
    have := prod_pos fun i (_ : i ∈ univ) => G.vol_pos (w0 i)
    refine (prod_le_prod₀ (fun i _ => (G.vol_pos ((X.toStarFamily k).width_pos univ i)).le) fun i _ =>
      G.vol_mono (b := (1 + ∑ c, (k c : ℝ)) • w i) ((X.toStarFamily k).width_pos univ i).le fun a => ?_).trans_lt ?_
    · simp [x.width_eq le, one_add_mul]; gcongr; exact (big i a).le
    simp only [G.vol_smul, prod_mul_distrib, prod_const, card_univ, ← pow_mul, hp]
    rw [mul_comm, mul_assoc]; exact lt_two_mul_self (by positivity)
  have on (a) := Class.inf _ (On.inl (t.on_top a)) (On.inr y.space)
  have keep {Z Q} (a i) (o : On Q Z) (d : Disjoint t.sites Q) := image_le_of_off (t.on_op a i) o d
  have rel {L : Tuple Ω G P ι} (d : Disjoint (t.sites ∪ U) L.sites) (a i) :=
    keep a i (on_rels (M := L) (y.mono Set.subset_union_left) Set.subset_union_right) (by sites)
  have eq {Q Z} (q) := defect_inf (Q := Q) (Z := Z) t.comm (On.inl <| t.on_op · ·) on q fun a lt i => image_inf_le (t.maps i lt).1 (keep a i y.space apart)
  obtain ⟨o, e⟩ := eq (Z := fun a => rels Y M ⊔ (t.bot a ⊔ hang M (t.T a) β)) (On.mono M.on_space m.off.subset_compl_left) fun a lt i => by
    simp only [Lin.Map.image_sup]; exact sup_le_sup (rel m.off a i) (sup_le_sup (t.maps i lt).2 (diag a lt i))
  have lim {A} (o) := (X.toStarFamily (Function.update 1 0 0)).tendsto_chains (U := M) (A := A) (v := fun _ => none) (p := fun I : Finset (Fin h) => (sides #I).probe)
    univ thin c (x.disjoint_sites_toStarFamily _) (by
      rw [x.width_eq fun c => by by_cases e : c = 0 <;> simp [e]]
      simpa [Fin.sum_univ_succ (n := p + 1)] using m)
    (fun _ => Bool.rec ⟨(root · |>.2.wide), nofun⟩ ⟨(root · |>.1.wide), nofun⟩) o fun I => (sides #I).on (On.inl (t.on_bot #I))
  have a : On _ (chains h fun a => t.top a ⊓ Y.space) := Class.pi _ fun _ => on _
  replace lim := (lim a).sub ((lim (Class.HasMap.image o a)).const_mul 2)
  simp only [Sides.rel_eq, ← mul_div_assoc, ← sub_div] at lim
  obtain ⟨α, r, pos, size, splits, near⟩ := (r.and_eventually <| ((X.toStarFamily 0).thin_pos univ thin).and <| ((Set.finite_Iic _).eventually_all.2 size).and <|
    (eventually_all.2 splits).and (lim.eventually_const_le (sub_lt_self _ pos))).exists
  simp only [← Tree.size_eq] at pos size near
  refine ⟨X, _, ε, x, α, r, pos, fun a k le => (excess_mono₃ (inf_le_of_left_le inf_le_right) le_sup_right).trans ((div_le_iff₀ pos).1 (size k le)), splits, ?_⟩
  have := (eq (Z := (rels Y X.M ⊔ (X.pieces Y β t α).bot ⟨·, Function.update 1 0 0⟩)) (x.far (Function.update 1 0 0) α).1 fun a lt i =>
    (Lin.Map.image_sup ..).trans_le (sup_le_sup (rel x.root.off a i) (x.maps y apart r i _ lt).2)).2
  simp only [inf_right_comm _ Y.space] at this
  rw [e]; exact near.trans_eq (congrArg (· / _) (.trans (by simp only [Tree.pieces, chains, ← sup_assoc]; rfl) this.symm))

theorem flat [IsAddTorsionFree Ω.M] : defect t.op (t.top · ⊓ Y.space ⊓ M.space) (fun a => rels Y M ⊔ (t.bot a ⊔ hang M (t.T a) β)) ≤ 0 := by
  obtain ⟨l, stage⟩ := exists_stage s y u apart reg m big diag
  choose X w' ε x α r pos size splits near using fun n : ℕ => stage n _ (Nat.one_div_pos_of_nat (n := n))
  have large (k : Fin (2 * G.m * Fintype.card ι + 2) → ℕ) : ∀ᶠ n in hyperfilter ℕ, ∀ c, k c ≤ n + 1 :=
    Nat.hyperfilter_le_atTop (eventually_all.2 fun c => (eventually_ge_atTop (k c)).mono fun _ => Nat.le_succ_of_le)
  have small {η : ℝ} (p : 0 < η) := (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop).eventually_le_const p
  have std : Flat.Standard _ (x · |>.ops) (fun n => (X n).pieces Y β t (α n)) fun n => (X n).size (α n) :=
    ⟨pos, fun D => .of_forall fun n => (x n).acts y apart (r n) D, fun _ => ⟨_, fun k => (large k).mono fun n => size n _ k⟩,
      fun k => (large k).mono fun n l => ((x n).exact y apart (r n) l).1, fun k c b => (large k).mono fun n l => ((x n).exact y apart (r n) l).2 c _ b⟩
  have exact := std.exact (Z := fun n e => rels Y (X n).M ⊔ ((X n).pieces Y β t (α n)).bot e) (fun _ _ => le_sup_right)
    (fun n a lt k i => (Lin.Map.image_sup ..).trans_le (sup_le_sup (image_le_of_off (t.on_op a i) (on_rels (y.mono Set.subset_union_left) Set.subset_union_right)
      (apart.union_right ((x n).root.off.mono_left Set.subset_union_left))) ((x n).maps y apart (r n) i k lt).2))
    (fun η p => (small (η := η / 11) (by positivity)).mono fun n l => by rw [abs_of_pos (pos n)]; linarith [mul_le_mul_of_nonneg_right l (pos n).le]) splits
  refine nonpos_of_mul_nonpos_left (le_of_forall_pos_le_add fun η p => ?_) (inv_pos.2 M.unit_pos)
  obtain ⟨n, a, b⟩ := ((exact _ (half_pos p)).and (small (half_pos p))).exists
  have := (near n).trans ((div_le_iff₀ (pos n)).2 a.defect_le)
  rw [← div_eq_mul_inv]; linarith

end SteinbergForms.Minors.Modules
