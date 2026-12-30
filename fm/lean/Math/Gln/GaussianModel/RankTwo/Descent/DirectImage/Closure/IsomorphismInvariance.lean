import Gln.GaussianModel.RankTwo.Descent.Frames.Embeddings
import Gln.GaussianModel.MaassForms.Variety.Degree.SystemHeight
import Gln.GaussianModel.MaassForms.Variety.Hull.Family
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.Foundations.Slopes.Packing

namespace RankTwoForms.Descent.Image
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Sys
open GaussianFoundations.Laurent (Op)
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {X Y : Sys Ω} {N N' A : Ω.Sub Unit} {Θ R : Ω.Sub (Unit ⊕ Unit)} {Λ : ℝ}

theorem isPacking_iff_iso : IsPacking Θ ↔ GraphIso Θ ⊥ ⊤ ⊥ ⊤ := by
  refine ⟨fun p => ?_, fun h => Op.isPacking_iff.2 ⟨⟨⊤, by simp [h.source]⟩, h.target, h.slack, h.kernel⟩⟩
  obtain ⟨-, a, b, c⟩ := Op.isPacking_iff.1 p
  exact ⟨(Op.exists_graph.1 ((Op.exists_unit p).imp fun _ => And.right)).1, c, a, b⟩

theorem turn_eq_relImage (p : IsPacking Θ) (N : Ω.Sub Unit) : turn Θ N = Θ.relImage N := by
  obtain ⟨θ, -, rfl⟩ := Op.exists_unit p
  ext; simp [Op.mem_turn_graph, funext_iff, Unique.forall_iff]

theorem exists_turn [Complete Ω] [IsRich Ω] (i : GraphIso R ⊥ N ⊥ N') : ∃ Θ, IsPacking Θ ∧ R ≤ Θ := by
  obtain ⟨C, -, c⟩ := rich_top.exists_isCompl (auxiliaryOperator_top (X := N))
  obtain ⟨C', -, c'⟩ := rich_top.exists_isCompl (auxiliaryOperator_top (X := N'))
  obtain ⟨D, -, j⟩ := rich_top.exists_graphIso (E := C) (F := C') trivial trivial trivial trivial bot_le bot_le
    (by linarith [i.rk_sub, rk_add_of_isCompl c, rk_add_of_isCompl c'])
  have {x y} (h : (R ⊔ D).Rel x y) : x = 0 ↔ y = 0 := by
    obtain ⟨a, m, b, n, e⟩ := Lin.Sub.mem_sup.1 h
    obtain ⟨rfl, rfl⟩ : a ∘ .inl + b ∘ .inl = x ∧ a ∘ .inr + b ∘ .inr = y := ⟨congr($e ∘ .inl), congr($e ∘ .inr)⟩
    rw [← Sum.elim_comp_inl_inr a] at m; rw [← Sum.elim_comp_inl_inr b] at n
    have z {N C : Ω.Sub Unit} (c : IsCompl N C) {x y} (p : x ∈ N) (q : y ∈ C) (e : x + y = 0) : x = 0 ∧ y = 0 := by
      have : x = 0 := Lin.Sub.mem_bot.1 (c.inf_eq_bot.le ⟨p, show x ∈ C from eq_neg_of_add_eq_zero_left e ▸ neg_mem q⟩)
      exact ⟨this, by simpa [this] using e⟩
    refine ⟨fun e => ?_, fun e => ?_⟩
    · obtain ⟨p, q⟩ := z c (i.mem_source.2 ⟨_, m⟩) (j.mem_source.2 ⟨_, n⟩) e
      rw [p] at m; rw [q] at n
      rw [Lin.Sub.mem_bot.1 (i.mem_slack.2 m), Lin.Sub.mem_bot.1 (j.mem_slack.2 n), add_zero]
    · obtain ⟨p, q⟩ := z c' (i.mem_target.2 ⟨_, m⟩) (j.mem_target.2 ⟨_, n⟩) e
      rw [p] at m; rw [q] at n
      rw [Lin.Sub.mem_bot.1 (i.mem_kernel.2 m), Lin.Sub.mem_bot.1 (j.mem_kernel.2 n), add_zero]
  exact ⟨R ⊔ D, isPacking_iff_iso.2 ⟨by rw [Lin.Sub.map_sup, i.source, j.source, c.sup_eq_top],
    bot_unique fun _ m => Lin.Sub.mem_bot.2 ((this (mem_comap_inl.1 m)).2 rfl), by rw [Lin.Sub.map_sup, i.target, j.target, c'.sup_eq_top],
    bot_unique fun _ m => Lin.Sub.mem_bot.2 ((this (mem_comap_inr.1 m)).1 rfl)⟩, le_sup_left⟩

theorem turn_of_le (i : GraphIso R ⊥ N ⊥ N') (p : IsPacking Θ) (l : R ≤ Θ) (a : A ≤ N) : turn Θ A = R.relImage A := by
  refine (eq_of_le_of_rk_le ?_ (by simp [i.rk_relImage, inf_of_le_left a, rk_turn p])).symm
  rw [turn_eq_relImage p]
  exact fun _ m => mem_relImage.2 ((mem_relImage.1 m).imp fun _ h => ⟨h.1, l h.2⟩)

theorem turns_symm (h : Turns k X Y) : Turns k Y X := by
  obtain ⟨Θ, N, A, t, p, rfl, rfl⟩ := h
  have i := isPacking_iff_iso.1 p
  have q := isPacking_iff_iso.2 i.symm
  exact turns_sys_iff.2 ⟨_, Class.relSymm _ t, q, by simp [turn_eq_relImage, p, q, i.relPreimage_relImage]⟩

theorem turns_covers (h : Turns k X Y) : Covers k 0 X Y := fun M _ _ l => by simpa using (h.mul_right M).hull_le l

theorem turns_over (h : Turns k X Y) (l : k ≤ F) (x : X.Over k F) : Y.Over k F := by
  obtain ⟨Θ, N, A, t, p, rfl, rfl⟩ := h
  rw [over_sys] at x ⊢
  exact ⟨k.pack (k.packAlong t) (k.left x.1), F.pack (F.packAlong (l t)) (F.left x.2.1), by simpa only [← turnEmb_apply p, Emb.excess_hom_eq] using x.2.2⟩

theorem turns_tilt (h : Turns k X Y) (H : Height k F) (x : X.Over k F) (l : 0 ≤ Λ) : H.tilt Y Λ = H.tilt X Λ := by
  suffices ∀ {X Y}, Turns k X Y → X.Over k F → H.tilt Y Λ ≤ H.tilt X Λ from (this h x).antisymm (this (turns_symm h) (turns_over h H.le x))
  intro X Y h x
  have y := turns_over h H.le x
  obtain ⟨Θ, N, A, t, p, rfl, rfl⟩ := h
  rw [over_sys] at x y
  have i := isPacking_iff_iso.1 p
  have m := H.le t
  have q : IsPacking (H.emb Θ) := isPacking_iff_iso.2 <| by
    constructor <;> simp [-PHom.map_map, -PHom.map_comap, ← PHom.map_map _ _ m, ← PHom.map_comap _ _ m, i.source, i.kernel, i.target, i.slack]
  have e {N : Ω.Sub Unit} (n : F N) : H.emb (turn Θ N) = turnEmb q (H.emb N) := by
    rw [turnEmb_apply, turn_eq_relImage p, turn_eq_relImage q, PHom.map_relImage _ m n]
  rw [H.tilt_sys (H.le x.1) x.2.1, H.tilt_sys (H.le y.1) y.2.1, e (H.le x.1), e x.2.1, ← Hom.map_inf, ← turnEmb_apply p, ← turnEmb_apply p, Emb.excess_hom_eq]
  refine div_le_div_of_nonneg_right (le_tiltHt fun B b => ?_) (exc_nonneg ..)
  have z : turnEmb q B = pack (H.emb Θ) B := by rw [turnEmb_apply, turn_eq_relImage q]; ext; simp [mem_pack, Lin.Sub.Rel]
  have o : packBase (H.emb Θ) = ⊤ := eq_of_le_of_rk_le le_top (by simp [q.rk_base])
  refine (tiltHt_le (B := turnEmb q B) l (z ▸ Class.pack _ (H.neutral t).1 b) _).trans ?_
  rw [Emb.dist_eq, z, q.packs.ht_pack_of_le (H.neutral t) b (by simp [o])]

theorem turns_rational {V : Variety Ω (Fin 2)} {X Y : ℕ → Sys Ω} (h : ∀ n, Turns V.const (X n) (Y n)) (x : V.family.Rational X) :
    V.family.Rational Y ∧ V.family.deg Y = V.family.deg X := by
  have (i) (Λ : ℕ) : V.family.tilt Y i Λ = V.family.tilt X i Λ :=
    congrArg lim (Filter.map_congr (x.over.mono fun n o => congrArg (· / _) (turns_tilt (h n) _ o (by simp))))
  exact ⟨⟨x.over.mono fun n => turns_over (h n) V.le, by simpa only [this] using x.bdd⟩, by ext; simp only [Varieties.deg, this]⟩

end RankTwoForms.Descent.Image
