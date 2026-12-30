import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.FrameDiagonals
import Gln.GaussianModel.SteinbergForms.Cycles.SplittingTransport
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Algebra.LinearSections

noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] {G : DimGroup} {P ι κ κ' : Type} [MulAction G P] [Fintype ι] [Fintype κ] [Fintype κ'] {R Q U : Set Site}
  {X Z C : Ω.Sub Unit} {f : Ω.Map Unit Unit} {ε v : ℝ}

theorem image_pow_le {f : Ω.Map κ κ'} (i : Indep f.graph X) : f.image (X.pow κ) ≤ X.pow κ' := Lin.Map.image_le_iff.2 fun x m => by
  obtain ⟨z, ⟨g, p⟩, rfl⟩ := (map_inf_pow (f := .fst) i).ge ⟨⟨Sum.elim x (f x), Lin.Map.mem_graph.2 rfl, by simp⟩, m⟩
  have := fun j => Lin.Sub.mem_pow.1 p (.inr j)
  have g := Lin.Map.mem_graph.1 g
  simp_all [Function.comp_def, Lin.Sub.mem_pow]

theorem excess_inf_eq_rank_mul (c : On Qᶜ C) (x : On Q X) (z : On Q Z) : exc (C ⊓ X) Z = rk C * exc X Z := by
  simpa using excess_inf_sup_eq_mul₆ c (Class.bot _) x z disjoint_compl_left

theorem excess_image_sub_le (f g : Ω.Map Unit Unit) (X Z) : exc ((f - g).image X) Z ≤ exc (f.image X) Z + exc (g.image X) Z :=
  (excess_mono₃ (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (sub_mem (le_sup_left (b := g.image X) (Lin.Map.mem_image.2 ⟨x, m, rfl⟩))
    (le_sup_right (a := f.image X) (Lin.Map.mem_image.2 ⟨x, m, rfl⟩)))) le_rfl).trans (excess_sup_le₂ ..)

variable [Complete Ω] {S : Variety Ω G P} {Y : Sheaf Ω G P ι} {M B : Tuple Ω G P ι} {T : ι → Frame Ω G P}

abbrev hangs (T : ι → Frame Ω G P) (Z : Tuple Ω G P ι) (ψ : ι → Cell G) : Ω.Sub Unit := univ.sup fun i => (T i).D (Z.frame i) (ψ i)

def rels (Y : Sheaf Ω G P ι) (M : Tuple Ω G P ι) : Ω.Sub Unit := Y.space ⊓ Y.rel ⊔ hang M Y.toTuple Y.cell

theorem null_le_rels : Y.null M id 1 ≤ rels Y M := Y.null_id M ▸ sup_le_sup (by order) (sup_mono_fun fun _ _ => inf_le_right)

theorem on_rels (y : Y.LiesOn Q) (m : M.sites ⊆ Q) : On Q (rels Y M) := Class.sup _ (Class.inf _ y.space y.rel) (on_hang m y.sites)

theorem inf_rels_le (y : Y.LiesOn M.sitesᶜ) (d : Disjoint R (Y.sites ∪ M.sites)) (t : ∀ i, (T i).sites ⊆ R) (z : On R Z) (α) :
    Y.space ⊓ M.space ⊓ (rels Y M ⊔ (Z ⊔ hangs T M α)) ≤ Y.null M id 1 ⊔ (Z ⊔ univ.sup fun i => Y.space ⊓ M.space ⊓ (T i).D (M.frame i) (α i)) := by
  let F := Y.sum M (Set.subset_compl_iff_disjoint_right.1 y.sites)
  replace d : Disjoint R F.sites := by simpa only [F, Tuple.sum_sites]
  have c : Cuts (factors F) (Y.space ⊓ M.space) := (show F.space = _ from Y.toTuple.sum_space M _) ▸ .finsetInf fun i _ => .frame (factors F) i
  have sum {D : ι → Ω.Sub Unit} (h : ∀ i, Plain (factors F) (D i)) (s : Finset ι) : Y.space ⊓ M.space ⊓ s.sup D = s.sup (Y.space ⊓ M.space ⊓ D ·) := by
    induction s using cons_induction with
    | empty => simp
    | cons i s n e => rw [sup_cons, sup_cons, (c (h i)).2 (.finsetSup fun i _ => h i), e]
  have a : Plain (factors F) (Y.space ⊓ Y.rel) := .of <| Sum.rec (fun i => .inl (inf_le_of_left_le (Y.space_le i))) fun i =>
    .inr (On.mono (Class.inf _ y.space y.rel) (Set.compl_subset_compl.2 (M.subset_sites i)))
  have b (i) := Plain.D (T := F) (A := M.frame i) (B := Y.frame i) (.inl ⟨.inr i, rfl⟩) (.inl ⟨.inl i, rfl⟩) (Y.cell i)
  have e (i) := Plain.D (T := F) (B := M.frame i) (.inr (d.mono_left (t i))) (.inl ⟨.inr i, rfl⟩) (α i)
  have z := Plain.off (T := factors F) z (d.mono_right <| F.subset_sites ·)
  have b' := Plain.finsetSup (s := univ) fun i _ => b i; have e' := Plain.finsetSup (s := univ) fun i _ => e i
  rw [rels, hang, hangs, (c (a.sup b')).2 (z.sup e'), (c a).2 b', (c z).2 e', sum b, sum e, Y.null_id]
  gcongr ?_ ⊔ _ ⊔ (?_ ⊔ _) <;> order

variable [IsRich Ω]

omit [Complete Ω] [IsRich Ω] in
theorem on_prod {X : Ω.Sub κ} {Z : Ω.Sub κ'} : On R (X.prod Z) ↔ On R X ∧ On R Z :=
  ⟨fun o => ⟨by simpa using Class.map _ (f := .fst) o, by simpa using Class.map _ (f := .snd) o⟩, fun h => Class.prod _ h.1 h.2⟩

theorem exists_off {cells} (s : Y.Splitting S.ground v ε cells) (y : Y.LiesOn U) (u : U.Countable) (c : R.Countable)
    (m : Disjoint U (s.M.sites ∪ s.M'.sites)) (d : Disjoint R (U ∪ (s.M.sites ∪ s.M'.sites))) :
    ∃ t : Y.Splitting S.ground v ε cells, t.M = s.M ∧ t.M' = s.M' ∧ On Rᶜ t.p.graph ∧ On (R ∪ U)ᶜ t.φ.graph ∧ On (R ∪ U)ᶜ t.C ∧ On (R ∪ U)ᶜ t.C' := by
  obtain ⟨A, a, o⟩ := exists_on (s.p.graph.prod (s.φ.graph.prod (s.C.prod s.C')))
  simp only [on_prod] at o
  obtain ⟨g, f, e⟩ := exists_perm_disjoint (S := U \ s.sites ∪ (s.M.sites ∪ s.M'.sites)) (A := R ∪ U ∩ s.sites)
    ((u.mono Set.sdiff_subset).union (s.M.countable.union s.M'.countable)) a (c.union (u.mono Set.inter_subset_left)) (by sites)
  have fix {T : Tuple Ω G P ι} (l : T.sites ⊆ s.M.sites ∪ s.M'.sites) : T.move g = T :=
    Tuple.ext (funext fun i => Frame.move_eq_self _ fun x h => f x (.inr (l (T.subset_sites i h))))
  have k {κ : Type} [Finite κ] {X : Ω.Sub κ} (a : On A X) (b : On s.sites X) : On (R ∪ U)ᶜ (perm g X) := On.mono (On.image (On.inter a b) g) <| by
    rintro _ ⟨x, ⟨p, q⟩, rfl⟩ h
    exact e.notMem_of_mem_right ⟨x, p, rfl⟩ (h.imp_right fun h => ⟨h, by_contra fun n => n ((g.injective (f _ (.inl ⟨h, n⟩))).symm ▸ q)⟩)
  have a : (s.move g).M = s.M := fix (by simp); have b : (s.move g).M' = s.M' := fix (by simp)
  generalize s.M = M at a ⊢; generalize s.M' = B at b ⊢
  rw [← (y.inter s.apart).move_eq fun x h => f x (.inl h)]
  exact ⟨s.move g, a, b, by rw [Sheaf.Splitting.move_p, ← Hom.map_graph]; exact On.mono (On.image o.1 g) (by sites),
    by rw [Sheaf.Splitting.move_φ, ← Hom.map_graph]; exact k o.2.1 s.lies.2.2.2, k o.2.2.1 (On.mono s.lies.2.1 Set.sdiff_subset),
    k o.2.2.2 (On.mono s.lies.2.2.1 Set.sdiff_subset)⟩

theorem exists_section_off (c : Q.Countable) {f : Ω.Map Unit κ} (o : On Qᶜ f.graph) (x : On Qᶜ X) :
    ∃ s : Ω.Map κ Unit, On Qᶜ s.graph ∧ s.range ≤ X ∧ ∀ y ∈ f.image X, f (s y) = y := by
  obtain ⟨s, l, e⟩ := SteinbergRankThree.Picard.Modules.Flat.exists_section f X ⊥
  obtain ⟨A, a, on⟩ := exists_on s.graph
  obtain ⟨B, sub, b, k⟩ := On.exists_countable (Class.prod _ o x)
  obtain ⟨g, fix, d⟩ := exists_perm_disjoint b a c (Set.subset_compl_iff_disjoint_left.1 sub)
  rw [on_prod] at k
  have p : (perm g).onMap f = f := Lin.Map.graph_injective (by rw [← Hom.map_graph]; exact On.fixed k.1 fix)
  refine ⟨(perm g).onMap s, by rw [← Hom.map_graph]; exact On.mono (On.image on g) d.subset_compl_left,
    by simpa [Lin.Map.range, On.fixed k.2 fix] using (perm g).mono l, fun y m => ?_⟩
  have : (1 - f.comp ((perm g).onMap s)).image (f.image X) ≤ ⊥ := by simpa [p, On.fixed k.2 fix] using (perm g).mono e
  exact (sub_eq_zero.1 (mem_bot.1 (this (Lin.Map.mem_image.2 ⟨y, m, rfl⟩)))).symm

theorem exists_cancel (c : Q.Countable) (o : On Qᶜ C) (p : 0 < rk C) (l : R ⊆ Q) (r : On Rᶜ f.graph) : ∃ g : Ω.Map Unit Unit, On Rᶜ g.graph ∧
    ∀ ⦃X Z⦄, On Q X → On Q Z → exc (g.image X) Z ≤ exc (f.image (C ⊓ X)) Z / rk C ∧ exc ((1 - g).image X) Z ≤ exc ((1 - f).image (C ⊓ X)) Z / rk C := by
  obtain ⟨A, a, on⟩ := exists_on f.graph
  obtain ⟨B, sub, b, k⟩ := On.exists_countable o
  obtain ⟨e, -, d⟩ := (rich_top : (⊤ : SubField Ω).Rich).exists_cancel auxiliaryOperator_top trivial (Copying.rk_pos.1 p).bot_lt b (Class.bot _) k (c.union a)
  have ψ : On Qᶜ e.ψ.graph := by sites [e.on_ψ]
  obtain ⟨s, os, -, inv⟩ := exists_section_off c ψ (Class.top _)
  replace inv (x) : s (e.ψ x) = x := sub_eq_zero.1 (mem_bot.1 (e.injective.le (by simp [inv _ (Lin.Map.mem_image.2 ⟨x, mem_top, rfl⟩)])))
  let g (f : Ω.Map Unit Unit) := s.comp (.comp (.ofMat (.pull (·, ()))) ((f.right (Fin e.n)).comp (.comp (.ofMat (.pull Prod.fst)) e.ψ)))
  have app (f x) : g f x = s fun i => f (fun _ => e.ψ x i) () := by simp [g]
  have key {f : Ω.Map Unit Unit} (on : On A f.graph) ⦃X Z⦄ (x : On Q X) (z : On Q Z) : exc ((g f).image X) Z ≤ exc (f.image (C ⊓ X)) Z / rk C := by
    refine (excess_mono₃ (c := s.image ((e.Q ⊓ f.image (C ⊓ X)).pow _)) (Lin.Map.image_le_iff.2 fun y m => ?_)
      (by simpa using image_pow_le (On.indep_compl z os).symm)).trans ((s.excess_image_le₄ ..).trans ?_)
    · refine Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨_, Lin.Sub.mem_pow.2 fun i => ?_, (app ..).symm⟩)
      have a := Lin.Sub.mem_pow.1 ((le_sup_left.trans e.range.le) (Lin.Map.mem_image.2 ⟨y, mem_top, rfl⟩)) i
      rw [bot_sup_eq] at a
      exact ⟨image_le_of_off on e.on_Q (by sites) (Lin.Map.mem_image.2 ⟨_, a.2, rfl⟩), Lin.Map.mem_image.2
        ⟨_, ⟨a.1, Lin.Sub.mem_pow.1 (image_pow_le (On.indep_compl x ψ).symm (Lin.Map.mem_image.2 ⟨y, by simpa, rfl⟩)) i⟩, rfl⟩⟩
    have := e.scale
    rw [excess_pow, excess_inf_eq_rank_mul (Q := e.newᶜ) (by sites [e.on_Q]) (by sites) (by sites), le_div_iff₀ p]
    simp only [rk_bot, sub_zero, Nat.card_fin] at this ⊢; linear_combination exc (f.image (C ⊓ X)) Z * this
  refine ⟨g f, ?_, fun X Z x z => ⟨key on x z, ?_⟩⟩
  · have l := Set.compl_subset_compl.2 l
    exact Class.HasMap.comp (On.mono os l) (.comp (.ofMat _) (.comp (Class.HasMap.right r) (.comp (.ofMat _) (On.mono ψ l))))
  rw [show 1 - g f = g (1 - f) from DFunLike.ext _ _ fun x => (congr($((inv x).symm) - $(app f x)).trans (map_sub s ..).symm).trans (app (1 - f) x).symm]
  exact key (Class.HasMap.sub .one on) x z

section
variable {cells} {δ η : ℝ} (s : Y.Splitting S.ground v δ cells) (y : Y.LiesOn U) (m : Disjoint U (s.M.sites ∪ s.M'.sites))
  (d : Disjoint R (U ∪ (s.M.sites ∪ s.M'.sites))) (t : ∀ i, (T i).sites ⊆ R) (far : On Rᶜ (s.φ - s.p).graph) (o₀ : On (R ∪ U ∪ s.M.sites)ᶜ s.C) {α : ι → Cell G}
include y m d t far o₀

theorem excess_edge_le (oC : On (R ∪ s.M'.sites)ᶜ s.C') {i} (fit : S.Fits (s.M.frame i) (α i) ∧ S.Fits (s.M'.frame i) (α i))
    {b : Finset {p : P × Cell G × Cell G // InGraphs (α i) p.2.1 p.2.2 ∧ p.2.2.supp ⊆ S.nhd ∧ p.2.2.peak ≤ (α i).peak}} (all : ∀ p ∈ b, p.1.2.2 ∈ cells)
    (near : exc ((T i).space ⊓ (s.M'.frame i).space ⊓ b.inf fun p => (T i).box (s.M'.frame i) p.1.1 p.1.2.1 p.1.2.2)
      ((T i).D (s.M'.frame i) (α i)) ≤ η) :
    exc ((s.φ - s.p).image (s.C ⊓ (Y.space ⊓ s.M.space ⊓ (T i).D (s.M.frame i) (α i)))) ((T i).D (s.M'.frame i) (α i)) ≤
      #b * (δ * (rk s.C' * s.M'.unit) + δ * (Y.unit * (rk s.C' * s.M'.unit))) + rk s.C' * η := by
  have oY := y.space
  have onto : (s.φ - s.p).image (s.C ⊓ s.M.space ⊓ Y.space) ≤ s.C' ⊓ s.M'.space := Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 <|
    sub_mem (s.onto.le (Lin.Map.mem_image.2 ⟨x, m.1, rfl⟩))
      ((s.into.trans (inf_le_inf_left _ ((Y.null_le ..).trans inf_le_right))) (Lin.Map.mem_image.2 ⟨x, m, rfl⟩))
  obtain ⟨N, oN, e, -⟩ := s.M.exists_rest i
  have a := t i; have := s.M.subset_sites i; have := s.M'.subset_sites i; have := rk_nonneg s.C'
  grw [← near, ← excess_inf_eq_rank_mul (Q := (T i).sites ∪ (s.M'.frame i).sites) (by sites)
    (Class.inf _ (Class.inf _ (On.inl (Frame.on_space _)) (On.inr (Frame.on_space _))) (Class.finsetInf _ fun _ _ => Frame.on_box ..)) (Frame.on_D ..),
    ← inf_assoc s.C']
  refine (excess_triangle₄ ..).trans (add_le_add (excess_finsetInf_le₁₁ ?_ fun ⟨⟨x, A, C⟩, g, small, l⟩ mem => ?_) le_rfl)
  · refine (Lin.Map.image_mono _ ?_).trans ((image_inf_le onto (image_le_of_off far (On.mono (T i).on_space a) disjoint_compl_left)).trans ?_)
    exacts [by grw [Frame.D_le_left]; order, by grw [s.M'.space_le i]; order]
  have k {V} (f : S.Fits V (α i)) : S.Fits V C := ⟨f.mem, small, (smul_le_smul_of_nonneg_left l S.bound_pos.le).trans f.wide⟩
  replace mem := all _ mem
  refine (excess_mono₃ (Lin.Map.image_mono _ (by grw [Frame.D_le_box _ _ x g]; order)) le_rfl).trans <|
    (image_box_le (N := s.C ⊓ N ⊓ Y.space) (T := s.M.frame i) (by sites) (by sites)
      ((Lin.Map.image_mono _ (by order)).trans (onto.trans (inf_le_of_right_le (s.M'.space_le i)))) x A C).trans <| (excess_image_sub_le ..).trans <|
    add_le_add ((excess_mono₃ (Lin.Map.image_mono _ ?_) le_rfl).trans (s.local_φ i x C mem (k fit.1) (k fit.2)))
      ((excess_mono₃ (Lin.Map.image_mono _ ?_) le_rfl).trans (s.local_p i x C mem (k fit.1) (k fit.2)))
  all_goals have := (s.M.frame i).K_le x C; order

theorem excess_le_rank_mul_excess_of_splitting (x : X ≤ Y.space) (oX : On (R ∪ U) X) (oZ : On R Z) {r : ι → ℝ}
    (edge : ∀ i, exc ((s.φ - s.p).image (s.C ⊓ (Y.space ⊓ s.M.space ⊓ (T i).D (s.M.frame i) (α i)))) ((T i).D (s.M'.frame i) (α i)) ≤ r i) :
    exc ((s.φ - s.p).image (s.C ⊓ (s.M.space ⊓ X))) (Z ⊔ hangs T s.M' α) ≤
      rk s.C * exc (s.M.space ⊓ X) (rels Y s.M ⊔ (Z ⊔ hangs T s.M α)) + (δ * (Y.unit * (rk s.C' * s.M'.unit)) + ∑ i, r i) := by
  have oM := s.M.on_space; have oY := y.space
  let Q := R ∪ U ∪ s.M.sites
  have o₁ : On Q (Y.null s.M id 1) := On.mono (y.null ..) (by unfold Q; sites)
  have o₂ : On Q Z := On.inl (On.inl oZ)
  have o₃ (i) (_ : i ∈ univ) : On Q (Y.space ⊓ s.M.space ⊓ (T i).D (s.M.frame i) (α i)) := by
    unfold Q; sites [(T i).on_D (s.M.frame i) (α i), t i, s.M.subset_sites i]
  have o₄ := Class.finsetSup _ o₃
  have ind {X : Ω.Sub Unit} (o : On Q X) := (On.indep_compl o o₀).symm
  have a := (excess_le_add_inf₂ (le_inf (inf_le_of_right_le x) inf_le_left) ..).trans_eq
    (congrArg _ (excess_eq_zero₂.2 (inf_rels_le (M := s.M) (y.mono (by sites)) (by sites [y.sites]) t oZ α)))
  replace a := (excess_inf_le₂ _ s.C _).trans <| add_le_add (excess_eq_zero₂.2 inf_le_left).le <|
    (excess_inf_eq_rank_mul o₀ (Class.inf _ (On.inr oM) (On.inl oX)) (Class.sup _ o₁ (Class.sup _ o₂ o₄))).trans_le (mul_le_mul_of_nonneg_left a (rk_nonneg _))
  refine (excess_triangle₄ ..).trans ((add_le_add (((s.φ - s.p).excess_image_le₄ ..).trans a) (le_trans ?_ (add_le_add s.fixes (sum_le_sum (s := univ) fun i _ => edge i)))).trans (by simp))
  · have e := inf_pow_finsetSup fun i m => ind (o₃ i m)
    simp only [Lin.Sub.pow_unit] at e
    rw [(ind o₁).inf_sup (ind (Class.sup _ o₂ o₄)), (ind o₂).inf_sup (ind o₄), e, Lin.Map.image_sup, Lin.Map.image_sup]
    refine (excess_sup_le₂ ..).trans (add_le_add (excess_le_rk₂ ..) ?_)
    grw [excess_sup_sup, excess_eq_zero₂.2 ((Lin.Map.image_mono _ inf_le_right).trans (image_le_of_off far oZ disjoint_compl_left)), zero_add,
      SteinbergRankThree.Picard.Modules.Flat.excess_image_sup_le_sum]
    exact sum_le_sum fun i _ => excess_mono₃ le_rfl (le_sup_of_le (mem_univ i) le_rfl)

end

theorem exists_lift' (split : ∀ ε > 0, ∀ cells, ∃ s : Y.Splitting S.ground v ε cells, s.M = M ∧ s.M' = B) (y : Y.LiesOn U) (u : U.Countable)
    (c : R.Countable) (m : Disjoint U (M.sites ∪ B.sites)) (d : Disjoint R (U ∪ (M.sites ∪ B.sites))) (t : ∀ i, (T i).sites ⊆ R) {α : ι → Cell G}
    (fit : ∀ i, S.Fits (M.frame i) (α i) ∧ S.Fits (B.frame i) (α i)) (p : 0 < ε) :
    ∃ q : Ω.Map Unit Unit, On Rᶜ q.graph ∧ (1 - q).image (B.space ⊓ Y.space) ≤ Y.null B id 1 ∧ ∀ X ≤ Y.space, On (R ∪ U) X → ∀ Z, On R Z →
      exc (q.image (B.space ⊓ X)) (Z ⊔ hangs T B α) ≤ v * B.unit / M.unit * exc (M.space ⊓ X) (rels Y M ⊔ (Z ⊔ hangs T M α)) + ε := by
  classical
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt (half_pos p) (Fintype.card ι)
  choose b near using fun i => exists_small_boxes (Z := T i) (T := B.frame i) (by sites [t i, B.subset_sites i]) (α i) S.nhd_mem η0
  obtain ⟨δ, δ0, tiny⟩ := exists_pos_mul_lt (half_pos p) ((∑ i, #(b i) : ℝ) * ((1 + Y.unit) * B.unit) + Y.unit * B.unit)
  obtain ⟨s, rfl, rfl, op, oφ, oC, oC'⟩ : ∃ s : Y.Splitting S.ground v δ (univ.sup fun i => (b i).image (·.1.2.2)), s.M = M ∧ s.M' = B ∧
      On Rᶜ s.p.graph ∧ On (R ∪ U)ᶜ s.φ.graph ∧ On (R ∪ U)ᶜ s.C ∧ On (R ∪ U)ᶜ s.C' := by
    obtain ⟨s, rfl, rfl⟩ := split δ δ0 (univ.sup fun i => (b i).image (·.1.2.2)); exact exists_off s y u c m d
  obtain ⟨-, lC, lC', -⟩ := s.lies
  have oM := s.M.on_space; have oB := s.M'.on_space; have oY := y.space
  obtain ⟨σ, oσ, range, inv⟩ := exists_section_off (X := s.C ⊓ s.M.space) (c.union u) oφ (by sites)
  have into {X x} (o : On (R ∪ U) X) (m : x ∈ X) : σ x ∈ s.C ⊓ s.M.space ⊓ X :=
    ⟨range (Lin.Map.mem_image.2 ⟨x, mem_top, rfl⟩), image_le_of_off oσ o disjoint_compl_left (Lin.Map.mem_image.2 ⟨x, m, rfl⟩)⟩
  obtain ⟨g, og, h⟩ := exists_cancel (C := s.C') (f := s.p.comp σ) ((c.union u).union s.M'.countable) (by sites) s.pos (by sites)
    (Class.HasMap.comp op (On.mono oσ (by sites)))
  refine ⟨1 - g, Class.HasMap.sub .one og, ?_, fun X x oX Z oZ => ?_⟩
  · rw [sub_sub_cancel, ← excess_eq_zero₂]
    refine (exc_nonneg ..).antisymm' ((h (by sites) (On.mono (y.null ..) (by sites))).1.trans ?_)
    rw [excess_eq_zero₂.2 ((Lin.Map.image_le_iff (f := s.p.comp σ)).2 fun x (m : x ∈ s.C' ⊓ (s.M'.space ⊓ Y.space)) =>
      Lin.Map.mem_preimage.2 (s.into (Lin.Map.mem_image.2 ⟨_, into (On.inr oY) m.2.2, rfl⟩)).2), zero_div]
  refine (h (by sites) (Class.sup _ (by sites) (Class.finsetSup _ fun i _ => on_D ((t i).trans (by sites)) ((s.M'.subset_sites i).trans (by sites))))).2.trans ((div_le_iff₀ s.pos).2 ?_)
  refine le_trans (excess_mono₃ (c := (s.φ - s.p).image (s.C ⊓ (s.M.space ⊓ X))) (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 <| Lin.Map.mem_image.2
    ⟨_, (inf_assoc s.C _ X).le (into oX m.2.2), congrArg (· - s.p (σ x)) (inv x (s.onto.ge ⟨m.1, m.2.1⟩))⟩) le_rfl) ?_
  have far := Class.HasMap.sub (On.mono oφ (Set.compl_subset_compl.2 Set.subset_union_left)) op
  have o₀ : On (R ∪ U ∪ s.M.sites)ᶜ s.C := by sites
  refine (excess_le_rank_mul_excess_of_splitting s y m d t far o₀ x oX oZ fun i => excess_edge_le s y m d t far o₀ (by sites) (fit i)
    (fun _ mem => Finset.mem_sup.2 ⟨i, mem_univ i, mem_image_of_mem _ mem⟩) (near i)).trans ?_
  have k : rk s.C ≤ v * s.M'.unit / s.M.unit * rk s.C' := by rw [div_mul_eq_mul_div, le_div_iff₀ s.M.unit_pos]; linarith [s.rk_le]
  simp only [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
  linarith [mul_lt_mul_of_pos_right small s.pos, mul_lt_mul_of_pos_right tiny s.pos,
    mul_le_mul_of_nonneg_right k (exc_nonneg (s.M.space ⊓ X) (rels Y s.M ⊔ (Z ⊔ hangs T s.M α)))]

theorem exists_lift {T : Tuple Ω G P ι}
    (split : ∀ ε > 0, ∀ cells, ∃ s : Y.Splitting S.ground v ε cells, s.M = M ∧ s.M' = B) (y : Y.LiesOn U) (u : U.Countable)
    (c : R.Countable) (m : Disjoint U (M.sites ∪ B.sites)) (d : Disjoint R (U ∪ (M.sites ∪ B.sites))) (t : T.sites ⊆ R) {α : ι → Cell G}
    (fit : ∀ i, S.Fits (M.frame i) (α i) ∧ S.Fits (B.frame i) (α i)) (p : 0 < ε) :
    ∃ q : Ω.Map Unit Unit, On Rᶜ q.graph ∧ (1 - q).image (B.space ⊓ Y.space) ≤ Y.null B id 1 ∧ ∀ X ≤ Y.space, On (R ∪ U) X → ∀ Z, On R Z →
      exc (q.image (B.space ⊓ X)) (Z ⊔ hang T B α) ≤ v * B.unit / M.unit * exc (M.space ⊓ X) (rels Y M ⊔ (Z ⊔ hang T M α)) + ε :=
  exists_lift' split y u c m d (T.subset_sites · |>.trans t) fit p

end SteinbergForms.Minors.Modules
