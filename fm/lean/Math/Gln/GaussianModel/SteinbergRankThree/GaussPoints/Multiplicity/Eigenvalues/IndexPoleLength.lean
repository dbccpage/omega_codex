import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.Defs
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.SubspaceValue
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace SteinbergRankThree.Gauss.MatrixValuedPoint
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField RankTwoForms.Eigen
open scoped ENNReal

variable {ι κ : Type} [Finite ι] [Finite κ] {E : Lin} [Tensor E] [ValuedField E] {R S : Set Site} {N A I K : E.Sub Unit} {θ : ℝ}

theorem cut_le (p : 0 < θ) (l : K ≤ N) : cutLat θ N K ≤ lat N := sup_le (lat_mono l) (by simpa using twist_le_twist p.le (le_refl (lat N)))

theorem le_cut : twist θ (lat N) ≤ cutLat θ N K := le_sup_right

theorem cut_within (p : 0 < θ) (l : I ≤ N) : cutLat θ N I ≲ twist θ (cutLat θ N K) ⊔ sub A :=
  ⟨θ + θ, le_sup_of_le_left (by grw [← twist_twist, cut_le p l, le_cut])⟩

theorem len_cut (p : 0 < θ) (a : A ≤ N) (i : I ≤ N) (k : K ≤ N) :
    len (cutLat θ N I) (twist θ (cutLat θ N K) ⊔ sub A) = θ * (exc N A - (excMod θ K A - excMod θ I A)) := by
  have key {I} (i : I ≤ N) : len (cutLat θ N I) (twist θ (cutLat θ N K) ⊔ sub A) =
      θ * excMod θ I A + len (twist θ (lat N)) (twist θ (cutLat θ N K) ⊔ sub A) := by
    rw [len_eq_of_le_left le_cut _ (cut_within p i), ← sup_assoc, sup_eq_left.2 (twist_le_twist le_rfl (cut_le p k)), cutLat, len_sup_of_le le_sup_left,
      mul_excMod _ _ p, ← len_inf_of_le (Z := sub A ⊔ ball θ) (lat_le_sub_iff.2 i), sup_inf_assoc_of_le _ (by simpa), twist_lat, inf_comm, sup_comm]
  have w := within_ball ((cut_le p k).trans (lat_le_ball _)) 0
  have h := len_twist_eq_freeRk (cutLat θ N K ⊔ sub A) p.le
  rw [freeRk_sup_sub _ _ w, (twist θ).map_sup, twist_sub, len_sup_of_le le_sup_right, key k, show span (cutLat θ N K) = N by simpa [cutLat]] at h
  linarith [key i]

theorem fullLen_preact (u : E.Map ι κ) {Z} (w : u.act (ball 0) ≲ Z) : fullLen (ball 0) (u.submodulePreimage Z) = .ofReal (len (u.act (ball 0)) Z) := by
  obtain ⟨t, l⟩ := w
  rw [← act_twist, act_le_iff] at l
  have w : ball 0 ≲ u.submodulePreimage Z := ⟨t, l⟩
  have k : sub u.ker ≤ u.submodulePreimage Z := (preact_sub u ⊥).ge.trans (preact_mono u (by simp))
  rw [← len_inf', inf_comm, ← act_inf_preact, len_act_act _ _ _, len_congr_right (Z := u.submodulePreimage Z) (by order)]
  refine le_antisymm (iSup₂_le fun θ _ => ENNReal.ofReal_le_ofReal (len_mono_right _ le_sup_left)) ?_
  simpa only [sup_eq_left.2 ((twist_le_twist (le_max_left t 1) le_rfl).trans l)] using le_fullLen (ball 0) (u.submodulePreimage Z) (θ := max t 1) (by simp)

theorem poleLen_eq (a : E.Map ι κ) : poleLen a.graph = fullLen (ball 0) (a.submodulePreimage (ball 0)) := by
  rw [poleLen_eq_fullLen, ← fullLen_inf _ (a.submodulePreimage _)]; congr 1; ext; rw [mem_lat_graph_fst, mem_inf, mem_preact, and_comm]

theorem exists_bases (c : R.Countable) (p : 0 < θ) (i : I ≤ N) (k : K ≤ N) (oN : On Rᶜ N) (oI : On Rᶜ I) (oK : On Rᶜ K) :
    ∃ u v : E.Map Unit Unit, On Rᶜ u.graph ∧ On Rᶜ v.graph ∧ poleLen u.graph ≠ ∞ ∧ poleLen v.graph ≠ ∞ ∧
      u.act (ball 0) = cutLat θ N I ∧ v.submodulePreimage (ball 0) ⊓ sub N = twist θ (cutLat θ N K) := by
  have w {I} (i : I ≤ N) := within_ball ((cut_le p i).trans (lat_le_ball _)) 0
  have := w k
  obtain ⟨u, -, a, o⟩ := exists_act_lat_off (M := cutLat θ N I) c (by unfold cutLat; sites) (w i)
  obtain ⟨D, j, d, -, -, e⟩ := exists_proj c oN
  obtain ⟨v, b, a', o'⟩ := exists_act_lat_off (M := twist θ (cutLat θ N K) ⊔ ball (θ + θ)) c (by unfold cutLat; sites)
  rw [show span (cutLat θ N I) = N by simpa [cutLat], ← e, ← act_comp] at a
  have h : (v.inv b).submodulePreimage (ball 0) = twist θ (cutLat θ N K) ⊔ ball (θ + θ) := by
    rw [← a', preact_eq_relPreimage, act_eq_relImage, Lin.Map.graph_inv]; ext; simp
  refine ⟨_, v.inv b, Class.HasMap.comp o (hasMap_projAlong j oN d), by rw [Lin.Map.graph_inv]; exact Class.relSymm _ o', poleLen_of_within (a ▸ w i),
    poleLen_of_within ⟨θ + θ, by rw [← act_ball, act_le_iff, h]; exact le_sup_right⟩, a, ?_⟩
  rw [h, sup_inf_assoc_of_le _ (twist_le_sub.2 ((cut_le p k).trans (lat_le_sub _))), sup_eq_left, inf_comm, ← twist_lat, ← twist_twist]
  exact twist_le_twist le_rfl le_cut

theorem push_pack (z : Eigenvalue E R) {Ψ : E.Sub (ι ⊕ Unit)} {X : E.Sub ι} (c : S.Countable) (l : R ⊆ S) (p : IsPacking Ψ) (q : IsPacking (red Ψ))
    (x : On S X) (o : On Sᶜ Ψ) : push z.hom (pack Ψ X) = pack (z.emb Ψ) (push z.hom X) := by
  have r {L : Lin} [Tensor L] {Ψ : L.Sub (ι ⊕ Unit)} (p : IsPacking Ψ) : rk (Ψ.map .fst) = 1 := by
    rw [p.packs.map_fst, ← p.packs.unpack_top, p.packs.rk_unpack]; simp
  obtain ⟨ψ, e⟩ : ∃ ψ : E.Map Unit ι, ψ.graph = Ψ.relSymm := ⟨_, Lin.Map.graph_ofGraph _
    (top_unique fun y _ => let ⟨x, m⟩ := p.packs.target y; mem_map_fst.2 ⟨x, rel_relSymm.2 m⟩)
    (bot_unique fun x m => mem_bot.2 ((p.packs.zero_iff (rel_relSymm.1 (mem_comap_inr.1 m))).2 rfl))⟩
  have mem {L : Lin} (j : Hom E L) {v w} : Sum.elim v w ∈ j Ψ ↔ j.onMap ψ w = v := by
    rw [← Lin.Map.rel_graph, ← Hom.map_graph, e, j.map_relSymm]; exact rel_relSymm.symm
  have mem' {v w} : Sum.elim v w ∈ Ψ ↔ ψ w = v := by rw [← Lin.Map.rel_graph, e]; exact rel_relSymm.symm
  have rψ : z.hom.Rel ψ _ := z.off (by rw [e]; exact Class.relSymm _ (On.mono o (by grind))) (by
    rw [e, poleLen_eq_zero.2 (top_unique fun y _ => ?_)]; simp
    obtain ⟨x, m⟩ := q.packs.target y
    exact mem_map_fst.2 ⟨x, by simpa [Lin.Sub.Rel] using red.le_comap (f := .pair .snd .fst) (Y := Ψ.relSymm) (fun v m => by simpa [relSymm, Lin.Sub.Rel] using mem_iff_rel.1 m) m⟩)
  have b := Class.packBase _ o
  obtain ⟨D, i, d, t, -⟩ := exists_proj c b
  have zero : poleLen (Ψ ⊔ (D.pow ι).prod ⊥) = 0 := by
    have f : (red Ψ).map .fst = red (Ψ.map .fst) := eq_of_le_of_rk_le (map_le_iff.2 (red.le_comap (map_le_iff.1 le_rfl))) (by rw [red.rk_eq, r p, r q])
    rw [poleLen_eq_zero, eq_top_iff]
    grw [← show red Ψ ⊔ red ((D.pow ι).prod ⊥) ≤ red (Ψ ⊔ (D.pow ι).prod ⊥) from sup_le (red.mono le_sup_left) (red.mono le_sup_right)]
    simp [Lin.Sub.map_sup, f, p.packs.map_fst, ← pow_sup, t]
  obtain ⟨φ, g⟩ := exists_graph_of_poleLen (zero ▸ ENNReal.zero_ne_top) (by
    have h : rk Ψ = 1 := by simpa using (congrArg rk e).symm
    have := r p
    rw [p.packs.map_fst, rk_pow] at this
    grw [rk_sup_le]; simp only [rk_prod, rk_pow, rk_bot, h]
    linear_combination (Nat.card ι : ℝ) * (by simpa using rk_add_of_isCompl i : rk (packBase Ψ) + rk D = 1) - this)
  have rφ : z.hom.Rel φ _ := z.off (by rw [g]; exact On.mono (S := Sᶜ) (by sites) (by grind)) (by simp [g, zero])
  have inv : φ.comp ψ = 1 := Lin.Map.ext fun w => (Lin.Map.rel_graph (f := φ)).1 (g ▸ (le_sup_left : Ψ ≤ _) (mem'.2 rfl))
  ext w
  simp only [mem_pack, mem z.emb.toHom, exists_eq_right']
  refine ⟨apply_mem_push rψ fun w m => by simpa [mem_pack, mem'] using m, fun m => ?_⟩
  convert apply_mem_push (Z' := pack Ψ X) rφ (fun v m => ?_) m using 1
  · exact (by simpa using congrArg (z.emb.onMap · w) inv.symm)
  have s := inf_pow_sup (On.indep x b disjoint_compl_right) (On.indep x d disjoint_compl_right)
  obtain ⟨u, a, u', n, rfl⟩ := mem_sup.1 (s.le (by simpa [i.sup_eq_top] using m))
  obtain ⟨w, h⟩ := (p.packs.source u).2 (mem_inf.1 a).2
  rw [show φ (u + u') = w from Lin.Map.rel_graph.1 (g ▸ mem_sup.2 ⟨_, h, Sum.elim u' 0, by simpa using (mem_inf.1 n).2, by ext (_ | _) <;> simp⟩)]
  exact mem_pack.2 ⟨u, (mem_inf.1 a).1, h⟩

end SteinbergRankThree.Gauss.MatrixValuedPoint
