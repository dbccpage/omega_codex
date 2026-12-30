import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.SquareFunctions
import Gln.GaussianModel.FormsAsCovers.Period.Places.Transfer
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.CountableFamily

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Lin.Sub Grand Grand.Variety Powers FormsAsCovers.Near.Diagonal

section
variable {Λ : Lin} [Tensor Λ] [Complete Λ] [Products Λ] (K : Type) [OpField K] [Consts K (Op Λ)] [Serves K (Op Λ)]

theorem exists_range_compl (X : Λ.Sub Unit) : ∃ c : K, IsCompl X (emb K (Op Λ) c).range := by
  obtain ⟨e, -, rfl, -⟩ := Op.exists_proj (exists_isCompl X).choose_spec
  obtain ⟨c, l, u⟩ := exists_isUnit_add (K := K) e
  have top : e.range ⊔ (emb K (Op Λ) c).range = ⊤ := top_unique (le_trans (by rw [← Op.range_one, ← u.mul_val_inv]; exact Op.range_mul_le) Op.range_add_le)
  have := rk_sup_add_inf e.range (emb K (Op Λ) c).range
  refine ⟨c, .of_eq (rk_eq_zero.1 (le_antisymm ?_ (rk_nonneg _))) top⟩
  simp [top] at this; linarith

theorem exists_near_graph (X : Λ.Sub (Unit ⊕ Unit)) (y : Op Λ) : ∃ (c d : K) (x : Op Λ),
    x.graph = X ⊓ (emb K (Op Λ) d).range.comap .snd ⊔ (emb K (Op Λ) c).range.comap .fst ⊓ (⊥ : Λ.Sub Unit).comap .snd ∧ dist x.graph X ≤ 2 * dist X y.graph := by
  obtain ⟨⟨c, a⟩, d, b⟩ := And.intro (exists_range_compl K (X.map .fst)) (exists_range_compl K (X.comap .inr))
  refine ⟨c, d, ?_⟩
  generalize (emb K (Op Λ) c).range = A, (emb K (Op Λ) d).range = B at *
  have sup {R S : Λ.Sub (Unit ⊕ Unit)} {x y} : (R ⊔ S).Rel x y ↔ ∃ u v, R.Rel u v ∧ S.Rel (x - u) (y - v) :=
    ⟨fun h => let ⟨p, a, q, b, e⟩ := mem_sup.1 h; ⟨_, _, mem_iff_rel.1 a, mem_iff_rel.1 (eq_sub_of_add_eq' e ▸ b)⟩, fun ⟨_, _, a, b⟩ => mem_sup.2 ⟨_, a, _, b, by ext (_ | _) <;> simp⟩⟩
  have ind {R : Λ.Sub (Unit ⊕ Unit)} {y} : y ∈ R.comap .inr ↔ R.Rel 0 y := by rw [mem_comap, mem_iff_rel]; simp [Pi.zero_def]
  obtain ⟨x, e⟩ := (Op.exists_graph (Γ := X ⊓ B.comap .snd ⊔ A.comap .fst ⊓ (⊥ : Λ.Sub Unit).comap .snd)).2 ⟨top_unique fun x m => by
    obtain ⟨p, k, q, n, rfl⟩ := mem_sup.1 (a.sup_eq_top.ge m)
    obtain ⟨y, r⟩ := mem_map_fst.1 k
    obtain ⟨u, i, v, j, rfl⟩ := mem_sup.1 (b.sup_eq_top.ge (show y ∈ _ from mem_top))
    exact mem_map_fst.2 ⟨v, sup.2 ⟨p, v, rel_inf.2 ⟨by simpa using r.sub (ind.1 i), rel_comap_snd.2 j⟩, rel_inf.2 ⟨rel_comap_fst.2 (by simpa), rel_comap_snd.2 (by simp)⟩⟩⟩,
    bot_unique fun y m => by
      simp only [ind, sup, rel_inf, rel_comap_snd, rel_comap_fst, mem_bot, sub_eq_zero, zero_sub, neg_mem_iff] at m
      obtain ⟨u, _, ⟨r, m⟩, n, rfl⟩ := m
      obtain rfl := mem_bot.1 (a.inf_eq_bot.le (mem_inf.2 ⟨mem_map_fst.2 ⟨_, r⟩, n⟩))
      exact b.inf_eq_bot.le (mem_inf.2 ⟨ind.2 r, m⟩)⟩
  obtain ⟨total, single⟩ := Op.exists_graph.1 ⟨y, rfl⟩
  have p : dist A ⊥ ≤ dist X y.graph := by nth_rw 1 [← top_inf_eq A]; grw [← a.inf_eq_bot, dist_inf_inf, ← total, dist_map_le, dist_self, add_zero, dist_comm]
  have q : dist B ⊤ ≤ dist X y.graph := by nth_rw 1 [← bot_sup_eq B]; grw [← b.sup_eq_top, dist_sup_sup, ← single, dist_comap_le, dist_self, add_zero, dist_comm]
  refine ⟨x, e, ?_⟩
  conv_lhs => rw [show X = X ⊓ (⊤ : Λ.Sub Unit).comap .snd ⊔ (⊥ : Λ.Sub Unit).comap .fst ⊓ (⊥ : Λ.Sub Unit).comap .snd from rel_ext fun _ _ => by
    simp only [sup, rel_inf, rel_comap_snd, rel_comap_fst, mem_bot, sub_eq_zero]; simp]
  grw [e, dist_sup_sup, dist_inf_inf, dist_inf_inf, dist_self, dist_self, dist_comap_le, dist_comap_le]; linarith

end

variable {L : Lin} [World L] [Arith L] (F : CoverField L) [h : Closed.IsCover F]

theorem dense_finite_height : Dense {y : Op F.lin | Bdl (F.incl y.graph)} := fun y => Metric.mem_closure_iff.2 fun ε p => by
  obtain ⟨X, b, near⟩ : ∃ X, Bdl (F.incl X) ∧ dist y.graph X < ε / 3 := by
    obtain ⟨Z, N, rfl⟩ := h.out
    obtain ⟨X, ⟨m, b⟩, l⟩ := Period.Fast.exists_subbundle_dist_lt₂ (N := N) ((CoverField.of N).field.incl_mem y.graph) (div_pos p three_pos)
    obtain ⟨X, rfl⟩ := (CoverField.of N).field.exists_incl m
    exact ⟨X, b, by simpa using l⟩
  obtain ⟨c, d, x, e, l⟩ := exists_near_graph (Op F.consts.lin) X y
  have const (c) : Bdl (F.incl (emb (Op F.consts.lin) (Op F.lin) c).range) := by
    obtain ⟨C, -, e⟩ : F.consts (c.map F.consts.incl.toHom).range := by rw [Op.range_map]; exact F.consts.incl_mem _
    exact (congrArg (Bdl <| F.incl ·) e).mp (by simpa using Neutral.bdl ((Integers.constants L).incl_mem C))
  refine ⟨x, ?_, ?_⟩
  · let P : Class F.lin := Bdl.preimage F.incl.toHom
    change P x.graph
    rw [e]; exact P.sup (P.inf b (P.comap (const d))) (P.inf (P.comap (const c)) (P.comap P.bot))
  linarith [Op.dist_graph_eq (x := y) (y := x), dist_nonneg (x := y) (y := x), dist_triangle_right y.graph x.graph X, dist_comm X y.graph]

variable {F} in
theorem eventually_fixes (𝓣 : F.Two) (s : Op F.Sq) : ∀ᶠ B in large 𝓣, Fixes B.2 s := eventually_fixes_of (dense_finite_height F) s

end FormsAsCovers.Summit.Prime.Yoneda
