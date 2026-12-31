import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators
import Gln.GaussianModel.MaassForms.RichFields.Complement

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub

variable {K : Lin} [Tensor K] {a b : Type} [Finite a] [Finite b] {t : ℝ}

theorem exists_perm_into {S : Set Site} (s : S.Countable) {R} (r : R.Countable) (off : Disjoint R S) :
    ∃ U, Disjoint R U ∧ U.Countable ∧ ∀ T : Set Site, T.Countable →
    ∃ g : Equiv.Perm Site, (∀ x ∈ S, g x = x) ∧ g '' T ⊆ U := by
  classical
  let e := Infinite.natEmbedding Site
  obtain ⟨h, d⟩ := Site.exists_disjoint (Set.countable_range e) (s.union r)
  obtain ⟨d, d'⟩ := Set.disjoint_union_left.1 d
  refine ⟨S ∪ h '' Set.range e, off.union_right d', s.union ((Set.countable_range e).image _), fun T t => ?_⟩
  obtain ⟨i, j⟩ := Set.countable_iff_exists_injOn.1 (s.union t)
  have n k : h (e k) ∉ S := Set.disjoint_right.1 d (by simp)
  obtain ⟨g, k⟩ := Site.exists_extend (s.union t) (f := fun x => if x ∈ S then x else h (e (i x))) fun x u y v r => by
    dsimp only at r; split_ifs at r
    exacts [r, (n _ (r ▸ ‹x ∈ S›)).elim, (n _ (r ▸ ‹y ∈ S›)).elim, j u v (by simpa using r)]
  refine ⟨g, fun x m => by simp [k x (.inl m), m], Set.image_subset_iff.2 fun x m => ?_⟩
  rw [Set.mem_preimage, k x (.inr m)]; split <;> simp [*]

def along (f : K.Map b a) (X : K.Sub a) : K.Sub (a ⊕ b) := f.graph.relSymm ⊔ X.map .inl

omit [Tensor K] in
theorem along_eq (f : K.Map b a) (X) : along f X = (Lin.Map.ofMat .fst - f.comp (.ofMat .snd)).preimage X := by
  refine le_antisymm (sup_le (fun x h => ?_) (map_le_iff.2 fun x h => ?_)) fun x h => ?_
  · simp_all [relSymm, Lin.Map.mem_graph]
  · simpa [← Pi.zero_def] using h
  · refine mem_sup.2 ⟨Sum.elim (f (x ∘ .inr)) (x ∘ .inr), by simp [relSymm, Lin.Map.mem_graph]; rfl, _, mem_map.2 ⟨_, Lin.Map.mem_preimage.1 h, rfl⟩, ?_⟩
    ext (i | i) <;> simp [Function.comp_def]

theorem rk_relSymm (R : K.Sub (a ⊕ b)) : rk R.relSymm = rk R :=
  Eq.trans (congrArg rk (by ext x; simp [relSymm]; congr! with i; cases i <;> rfl)) (rk_reindex (.sumComm a b) R)

theorem rk_along_le (f : K.Map b a) (X) : rk (along f X) ≤ Nat.card b + rk X := by
  grw [along, rk_sup_le, rk_relSymm, rk_map_le, f.rk_graph]

theorem excess_graph_eq_rank_image (g : K.Map a b) (R : K.Sub (a ⊕ b)) : exc R g.graph = rk ((g.comp (.ofMat .fst) - Lin.Map.ofMat .snd).image R) := by
  have e : (g.comp (.ofMat .fst) - Lin.Map.ofMat .snd).ker = g.graph := by ext; simp [Lin.Map.mem_graph, sub_eq_zero]
  have k := (g.comp (.ofMat .fst) - Lin.Map.ofMat .snd).rk_exact R
  rw [e] at k; rw [excess_eq_rank_sub_rank_inf₂]; linarith

theorem rk_le_dist_along (f : K.Map b a) (g : K.Map a b) (X) : rk ((g.comp f - 1).range ⊔ g.image X) ≤ dist g.graph (along f X) := by
  rw [dist_comm]; refine le_trans ?_ (excess_le_dist₂ ..)
  rw [excess_graph_eq_rank_image]; apply rk_mono; refine sup_le (Lin.Map.image_le_iff.2 fun z _ => ?_) (Lin.Map.image_le_iff.2 fun x h => ?_)
  · exact Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨Sum.elim (f z) z, by simp [along_eq], by simp⟩)
  · exact Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨Sum.elim x 0, by simpa [along_eq, ← Pi.zero_def], by simp [← Pi.zero_def]⟩)

theorem exists_graph_inf [Complete K] [IsRich K] (R : K.Sub (a ⊕ b)) : ∃ g : K.Map a b, rk (R.map .fst) ≤ rk (g.graph ⊓ R) := by
  obtain ⟨D, -, l, z, -, r⟩ := rich_top.exists_compl_in (X := ker .fst) (N := R) auxiliaryOperator_top trivial
  obtain ⟨G, -, i, c⟩ := rich_top.exists_common_compl_ge (Y := fun _ : Unit => ker .fst) (fun _ => auxiliaryOperator_top) (fun _ _ => rfl) trivial fun _ => z
  refine ⟨.ofGraph G (top_le_iff.1 fun x _ => ?_) (le_bot_iff.1 fun y h => ?_), ?_⟩
  · obtain ⟨u, h, v, k, e⟩ := mem_sup.1 ((c ()).sup_eq_top.ge (mem_top (x := Sum.elim x 0)))
    have := congrArg Mat.fst.app e
    rw [_root_.map_add, show Mat.fst.app u = 0 from h, zero_add] at this; exact ⟨v, k, this.trans (by simp)⟩
  · simpa [funext_iff] using (c ()).inf_eq_bot.le (mem_inf.2 ⟨by simp [funext_iff], h⟩)
  · rw [Lin.Map.graph_ofGraph]; linarith [rk_mono (le_inf i l), excess_eq_rank_sub_rank_inf₂ R (ker .fst), rk_exact .fst R]

variable [ValuedField K]

theorem exists_trim (R : K.Sub (a ⊕ b)) : ∃ g : K.Map a b, g.act (ball 0) ≤ ball 0 ∧ rk (fib ((lat R).map .fst)) ≤ rk (g.graph ⊓ R) := by
  obtain ⟨h, r⟩ := exists_graph_inf (red R)
  obtain ⟨X, -, l, x⟩ := exists_red_between (A := ⊥) (B := R) (F := h.graph ⊓ red R) bot_le (by simp) inf_le_right
  obtain ⟨G, i, -, e⟩ := exists_red_between (A := X) (F := h.graph) le_top (x ▸ inf_le_left) (by simp)
  refine ⟨.ofGraph G (eq_of_le_of_red_le le_top (le_trans (by simp [e]) (red.toLax.map_le G _)))
    (eq_of_le_of_red_le bot_le ((red.toLax.comap_le G _).trans (by simp [e]))).symm, act_le_ball (a' := h) (by simpa [Reduction.ValuationRanks.Valuations.HasValue] using e) le_rfl, ?_⟩
  rw [fib_map _ (lat_le_ball _), fib_lat, Lin.Map.graph_ofGraph]
  exact r.trans (by simpa [← x] using rk_mono (le_inf i l))

theorem exists_along (f : K.Map b a) (X : K.Sub a) (p : 0 < t) : ∃ g : K.Map a b, g.act (ball 0) ≤ ball (-t) ∧
    dist g.graph (along f X) ≤ 2 / t * len (ball 0) (f.act (ball 0) ⊔ ball t ⊔ sub X) + (rk X + Nat.card b - Nat.card a) := by
  obtain ⟨g, i, r⟩ := exists_trim (along (f.comp (scalarMap (-t))) X)
  refine ⟨(scalarMap (-t)).comp g, by simpa using twist_le_twist (le_refl (-t)) i, ?_⟩
  have e (f : K.Map b a) (g : K.Map a b) : rk (g.graph ⊓ along f X) = rk ((1 - f.comp g).preimage X) := by
    rw [← rk_map_eq (f := .fst) fun x h z => by
      have := Lin.Map.mem_graph.1 h.1
      simp only [Mat.pull_app] at z; rw [z, map_zero] at this; ext (i | i); exacts [congrFun z i, (congrFun this i).symm]]
    congr 1; ext x; rw [mem_map_fst]; simp [along_eq]; simp [Lin.Sub.Rel]
  have l : twist (-t) (f.act (ball 0) ⊔ sub X) ⊓ ball 0 ≤ (lat (along (f.comp (scalarMap (-t))) X)).map .fst := fun x h => by
    rw [Hom.map_sup, twist_sub, ← act_twist, ← act_scalarMap, ← act_comp] at h
    generalize f.comp (scalarMap (-t)) = f at h
    obtain ⟨_, u, v, k, rfl⟩ := mem_sup.1 h.1
    obtain ⟨z, m, rfl⟩ := (mem_act _).1 u
    exact ⟨Sum.elim (sub.onMap f z + v) z, ⟨by rw [along_eq, ← preact_sub]; exact (mem_preact _).2 (by simpa [Pi.sub_def] using k),
      (ball_prod 0).le (mem_prod.2 ⟨h.2, m⟩)⟩, by simp; rfl⟩
  have k := (rk_mono (fib.mono l)).trans r
  have n := le_len_sup_twist (ball 0) (f.act (ball 0) ⊔ sub X) p.le
  rw [twist_ball, add_zero, gens_ball, lead, sup_right_comm, ← le_div_iff₀' p] at n
  rw [fib_inf_ball, e] at k
  rw [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, e, Lin.Map.rk_graph]
  change _ ≤ rk ((1 - f.comp ((scalarMap (-t)).comp g)).preimage X) at k
  linear_combination 2 * n + 2 * k + rk_along_le f X

theorem exists_along_on {S : Set Site} (s : S.Countable) {R} (r : R.Countable) (off : Disjoint R S) :
    ∃ U, Disjoint R U ∧ U.Countable ∧ ∀ {K : Lin} [Tensor K] [ValuedField K] (f : K.Map b a) (X : K.Sub a),
    On S f.graph → On S X → ∀ t > 0, ∃ g : K.Map a b, On U g.graph ∧ g.act (ball 0) ≤ ball (-t) ∧
      dist g.graph (along f X) ≤ 2 / t * len (ball 0) (f.act (ball 0) ⊔ ball t ⊔ sub X) + (rk X + Nat.card b - Nat.card a) := by
  obtain ⟨U, l, c, h⟩ := exists_perm_into s r off
  refine ⟨U, l, c, fun f X o x t p => ?_⟩
  obtain ⟨g, i, d⟩ := exists_along f X p
  obtain ⟨T, k, n⟩ := exists_on g.graph
  obtain ⟨σ, e, m⟩ := h T k
  have a : On S (along f X) := Class.sup _ (Class.comap _ o) (Class.map _ x)
  refine ⟨(perm σ).onMap g, by simpa using On.mono (On.image n σ) m, by simpa [move_act] using (move σ).mono i, d.trans_eq' ?_⟩
  conv_rhs => rw [← On.fixed a e, ← Hom.map_graph]
  simp [-Hom.map_graph]

theorem len_ball_le (M : K.Mod a) (p : 0 ≤ t) : len (ball 0) (M ⊔ ball t) ≤ t * (Nat.card a - rk (fib M)) := by
  simpa using len_sup_twist_le (ball 0) M p

theorem len_sub_le (M Z : K.Mod a) (A B : K.Sub a) (p : 0 ≤ t) (l : twist t M ≤ Z) : len M (Z ⊔ sub A) ≤ len M (Z ⊔ sub B) + t * exc B A := by
  have w : M ≲ Z := ⟨t, l⟩
  have h := len_mono_right M (show Z ⊔ sub B ≤ Z ⊔ sub A ⊔ sub B by order)
  have k := len_split (sub B) (le_sup_right : Z ⊔ sub A ≤ M ⊔ (Z ⊔ sub A))
  rw [len_sup, len_sup_of_le le_sup_left] at k
  set N := (M ⊔ (Z ⊔ sub A)) ⊓ sub B
  have i : twist t N ≤ Z ⊔ sub A := ((twist t).mono inf_le_left).trans (by rw [Hom.map_sup]; exact sup_le (le_sup_of_le_left l) (twist_le _ p))
  have := len_sup_twist_le N (Z ⊔ sub A) p
  rw [sup_eq_left.2 i] at this
  suffices gens N (Z ⊔ sub A) ≤ exc B A by nlinarith
  obtain ⟨D, -, d⟩ := rich_top.exists_isCompl (X := A) auxiliaryOperator_top
  have r : (projAlong d.symm).ker = A := by simp
  calc _ ≤ gens N (sub A) := gens_anti _ le_sup_right
    _ = gens ((projAlong d.symm).act N) ⊥ := gens_eq_of_len fun t _ => by rw [bot_sup_eq, ← act_twist, len_act_act _ N (twist t N), r, sup_comm]
    _ ≤ rk ((projAlong d.symm).image B) := (gens_le_rk ..).trans (by rw [span_act]; gcongr; exact span_le_iff.2 inf_le_right)
    _ = _ := by rw [excess_eq_rank_sub_rank_inf₂, ← (projAlong d.symm).rk_exact B, r]; ring

end SteinbergForms.Canonical
