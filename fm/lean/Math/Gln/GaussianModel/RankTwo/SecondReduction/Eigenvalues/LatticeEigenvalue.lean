import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.LatticeField
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.CommonSites
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.FibreEigenvalue
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.PointExtension

noncomputable section
namespace RankTwoForms.Eigen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Equiv Topology GaussianFoundations.Nullstellensatz
open scoped ENNReal NNReal

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {R : Set Site}

theorem exists_integral_range (c : R.Countable) {X : K.Sub ι} (o : On Rᶜ X) : ∃ a : K.Map ι ι, On Rᶜ a.graph ∧ poleLen a.graph = 0 ∧ a.range = X := by
  obtain ⟨C, -, i⟩ := exists_const_isCompl (red X)
  obtain ⟨G, le, e⟩ := exists_red_le (F := (projAlong i).graph) (B := X.comap .snd) fun v m => by
    rw [red.map_comap_snd]; simp [← Lin.Map.mem_graph.1 m]
  have z : poleLen G = 0 := poleLen_eq_zero.2 (by simp [e])
  obtain ⟨a, rfl⟩ := exists_graph_of_poleLen (X := G) (by simp [z]) (by rw [← red.rk_eq, e, Lin.Map.rk_graph])
  have r : a.range = X := eq_of_le_of_red_le (graph_map_snd a ▸ map_le_iff.2 le) (by simpa [image_projAlong] using red.image_le e ⊤)
  obtain ⟨g, f, o⟩ := exists_perm_off c o a.graph
  exact ⟨(perm g).onMap a, by rwa [← Hom.map_graph], by simpa, by simpa [f] using congr(perm g $r)⟩

theorem rk_sup_eq_comap {L : Lin} [Ranked L] (X Y : L.Sub ι) : rk (X ⊔ Y) = rk X + rk Y - rk ((X.prod Y).comap (.pair 1 1 : Mat ι _)) := by
  rw [show (X.prod Y).comap (.pair 1 1 : Mat ι _) = X ⊓ Y by ext; simp]; linarith [rk_sup_add_inf X Y]

namespace Space

def Swapped (x : Space K R) (a : x.Ω.Map ι κ) : Prop := ∃ S : Set Site, S.Countable ∧ On (R ∪ S) a.graph ∧ ∀ ε > 0,
  ∃ (u : K.Map κ κ) (v : K.Map ι ι) (m : x.Ω.Map ι κ), On Rᶜ u.graph ∧ On Rᶜ v.graph ∧ x.ring.Mem m ∧ On (R ∪ Sᶜ) m.graph ∧
    rk (a - (x.emb.onMap u).comp (m.comp (x.emb.onMap v))).range < ε

set_option maxHeartbeats 600000 in
theorem Extreme.exists_eigenvalue {x : Space K R} (h : x.Extreme) (inf : R.Infinite) (c : R.Countable) {J : Type} {ι κ : J → Type} [∀ j, Finite (ι j)]
    [∀ j, Finite (κ j)] {a : ∀ j, K.Map (ι j) (κ j)} {a' : ∀ j, x.Ω.Map (ι j) (κ j)} (r : ∀ j, x.hom.Rel (a j) (a' j)) (fin : ∀ j, poleLen (a' j).graph ≠ ∞)
    (swap : ∀ j, x.Swapped (a' j)) {w δ : J → ℝ≥0} (w0 : ∀ j, w j ≠ 0) (δ0 : ∀ j, 0 < δ j) {C : ℝ≥0∞} (top : C ≠ ∞)
    (sum : ∑' j, w j * (poleLen (a' j).graph + δ j * Nat.card (ι j)) ≤ C) :
    ∃ (y : Eigenvalue K R) (b : ∀ j, y.Ω.Map (ι j) (κ j)), (∀ j, y.hom.Rel (a j) (b j)) ∧ (∀ j, rk (b j).range ≤ rk (a' j).range) ∧
      ∑' j, w j * poleLen (b j).graph ≤ C := by
  obtain ⟨F, N, _, _, _, y, b, tens, ranks, bperm, bon⟩ := exists_hidden_field c red x.ring.expr x.expr_perm (h.rk_tens inf c)
  have off ⦃ι : Type⦄ [Finite ι] ⦃X : K.Sub ι⦄ (o : On Rᶜ X) : x.ring.expr (x.emb X) := by
    obtain ⟨a, k, z, rfl⟩ := exists_integral_range c o
    simpa using Class.HasMap.image (x.ring.graph_mem ⟨⟨_, x.off k (by simp [z])⟩, by simp [tame, z]⟩) (Class.top _)
  obtain ⟨j, ej⟩ := exists_fEmb_of_off c (b.comp (x.emb.toPartialRankEmbedding (On Rᶜ)) off) (fun o => bon (off o) (On.inr (x.emb.on o)))
    fun o f => (congrArg (b ·) (x.emb.map_perm ..)).trans (bperm (off o) f)
  replace ej {ι : Type} [Finite ι] {X : K.Sub ι} (o : On Rᶜ X) : b (x.emb X) = j X := (ej o).symm
  obtain ⟨Ω, _, _, z, mean, le, sup⟩ := exists_eigenpoint tens (fun p : J × ℕ => w p.1 * δ p.1) (fun p => .inr)
    fun p => (b (a' p.1).graph).comap .fst ⊓ divided (j (scalarGraph (p.2 * δ p.1))) .fst
  have base : Over j z := by
    have k : Over j y := fun {ι} _ X Y => by
      obtain ⟨g, o⟩ := exists_on_compl c (X.prod Y)
      have := ranks (.pair 1 1 : Mat ι _) (off o)
      simp only [ej o, ← x.isScalingEmbedding₂.res_red, j.map_perm, y.map_perm, red.map_perm, ← Hom.map_comap, Emb.rk_eq] at this
      simpa [rk_sup_eq_comap] using this
    intro ι _ X Y
    obtain ⟨U, u⟩ := red_surjective (red X ⊔ red Y); obtain ⟨V, v⟩ := red_surjective (red X ⊓ red Y)
    rw [← sup (U := j U) (V := j V) (y.eq_of_ge (sup_le (k.le (by simp [u])) (k.le (by simp [u]))) (by simp [k X Y, ← u]))
      (y.eq_of_le (le_inf (k.le (by simp [v])) (k.le (by simp [v]))) (by simp [k.rk_inf, ← v])), ← u]; simp
  obtain ⟨V, p, ep, tests⟩ := base.exists_ext
  let Q : Class x.Ω := ⟨fun X => x.ring.expr X ∧ Constants.old j.range (b X), ⟨Class.top _, by simpa using Class.top _⟩,
    fun h k => ⟨Class.inf _ h.1 k.1, by simpa [h.1, k.1] using Class.inf _ h.2 k.2⟩, fun h => ⟨Class.map _ h.1, by simpa [h.1] using Class.map _ h.2⟩,
    fun h => ⟨Class.comap _ h.1, by simpa [h.1] using Class.comap _ h.2⟩⟩
  let q : PSpec Q V.Ω := ⟨fun X => p (b X), fun h => (p.rk_eq h.2).trans (b.rk_eq h.1), fun h k l => p.le_comap h.2 k.2 (by
    simpa [k.1] using b.mono h.1 (Class.comap _ k.1) l)⟩
  have pos {L N : Lin} [Tensor L] [Sited N] {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] (j : SitedFieldEmbedding K L) (z : Galois.Point L N)
    (X : L.Sub (ι ⊕ κ)) (s) : 0 ≤ Nat.card ι - count j z s .fst X := sub_nonneg.2 (rk_le_card _)
  have old {ι κ : Type} [Finite ι] [Finite κ] {X : x.Ω.Sub (ι ⊕ κ)} (m : x.ring.expr X) : (Antitone fun s => Nat.card ι - count j y s .fst (b X)) ∧
      poleLen X = area fun s => Nat.card ι - count j y s .fst (b X) := by
    have e s : count j y s .fst (b X) = count (.id _) red s .fst X := by
      have o := on_scalarGraph (K := K) Rᶜ s
      have k := off (divided_mem o (.fst : Mat (ι ⊕ κ) ι))
      rw [count, count, SitedFieldEmbedding.id_apply, ← x.scalar, ← map_divided, ← map_divided, ← ranks _ (Class.inf _ (Class.comap _ m) k),
        b.map_inf (Class.comap _ m) k, b.map_comap _ m, ej (divided_mem o _)]
    have mono : Monotone (count (.id _) red · .fst X) := by simpa only [count_of] using (Prevaluation.of x.Ω).monotone_count .fst X
    simp only [e]
    exact ⟨fun _ _ l => sub_le_sub_left (mono l) _, poleLen_eq_area mono fun _ => test_eq_count _ _⟩
  have new {ι κ : Type} [Finite ι] [Finite κ] {X : x.Ω.Sub (ι ⊕ κ)} (m : Q X) : (Antitone fun s => Nat.card ι - count j z s .fst (b X)) ∧
      poleLen (q X) = area fun s => Nat.card ι - count j z s .fst (b X) :=
    have t := tests .fst m.2; ⟨fun _ _ l => sub_le_sub_left (t.1 l) _, poleLen_eq_area t.1 t.2⟩
  have mem i : Q (a' i).graph := by
    have m := x.ring.graph_mem ⟨⟨_, r i⟩, fin i⟩
    obtain ⟨S, s, o, near⟩ := swap i
    refine ⟨m, Constants.baseConstant_of_on_of_follows s (bon m o) ((Constants.follows_closed.closure_le.2 le_rfl) (Class.closure_iff.2 fun ε e => ?_))⟩
    obtain ⟨u, v, n, ou, ov, k, o, l⟩ := near _ (half_pos e)
    replace k : x.ring.expr.HasMap n := x.ring.graph_mem k
    have const {ι : Type} [Finite ι] {u : K.Map ι ι} (o : On Rᶜ u.graph) :
        x.ring.expr.HasMap (x.emb.onMap u) ∧ (Constants.Follows j.range S).HasMap (b.onMap (x.emb.onMap u)) := by
      have m : x.ring.expr.HasMap (x.emb.onMap u) := by rw [Class.HasMap, ← Hom.map_graph]; exact off o
      exact ⟨m, Constants.follows_of_mem (by rw [b.graph_onMap m, ← Hom.map_graph, ej o]; exact j.range_self _)⟩
    have all := (const ou).1.comp (k.comp (const ov).1)
    refine ⟨_, ?_, (b.dist_eq m all).trans_lt (by rw [Lin.Map.dist_graph]; linarith)⟩
    rw [← b.graph_onMap all, b.onMap_comp (const ou).1 (k.comp (const ov).1), b.onMap_comp k (const ov).1]
    exact (const ou).2.comp (.comp (Constants.follows_of_on (b.graph_onMap k ▸ bon k o)) (const ov).2)
  have total : ∑' i, w i * poleLen (q (a' i).graph) ≤ C := by
    simp only [coranks, ENNReal.tsum_prod', ENNReal.coe_mul, mul_assoc, ENNReal.tsum_mul_left (a := (w _ : ℝ≥0∞))] at mean
    refine le_trans ?_ (mean.trans (le_trans ?_ sum)) <;> gcongr ∑' i, _ * ?_ with i
    · exact (new (mem i)).2.trans_le (area_le_tsum (new (mem i)).1 (pos _ _ _) (δ0 i))
    · refine (tsum_le_area (old (mem i).1).1 (pos _ _ _) (δ0 i)).trans (add_le_add (old (mem i).1).2.ge ?_)
      gcongr; simp [count]
  choose v e using fun i => exists_graph_of_poleLen (X := q (a' i).graph)
    (fun e => top (by simpa [e, w0] using (ENNReal.le_tsum i).trans total)) (by rw [q.rk_eq (mem i), Lin.Map.rk_graph])
  refine ⟨⟨⟨V, x.hom.trans (.ofPSpec q), ?_, ?_, ?_⟩, ?_⟩, v, fun i => ⟨_, r i, mem i, (e i).symm⟩, fun i => ?_, by simpa only [e] using total⟩
  · rintro _ _ _ _ a v g f ⟨a', r, m, e⟩
    refine ⟨_, x.map_perm f r, show Q _ ∧ p (b _) = _ from ?_⟩
    rw [← Hom.map_graph, ← Hom.map_graph, ← e, bperm m.1 f]
    exact ⟨⟨x.expr_perm f m.1, bperm m.1 f ▸ SubField.perm_mem _ g m.2⟩, p.map_perm g m.2⟩
  · refine fun o t => ⟨_, x.off o t, show Q _ ∧ p (b _) = _ from ?_⟩
    rw [← Hom.map_graph, ← Hom.map_graph, ej o]
    exact ⟨⟨off o, ej o ▸ Constants.le_baseConstantPart (j.range_self _)⟩, ep _⟩
  · rintro ι _ _ _ a v ⟨a', r, m, e⟩ t
    replace t := x.integral r t
    rw [(old m.1).2, area_eq_zero (old m.1).1 (pos _ _ _)] at t
    rw [← e, (new m).2, area_eq_zero (new m).1 (pos _ _ _)]
    intro s k
    rw [count, top_unique ((z.map_top).ge.trans (le (le_top.trans (eq_of_le_of_rk_le le_top (rk_top.trans (sub_eq_zero.1 (t s k))).le).ge)))]; simp
  · rintro _ _ _ _ a v S ⟨a', r, m, e⟩ o
    exact e ▸ p.on m.2 (bon m.1 (x.on_hom c r o))
  · rw [← graph_map_snd, ← graph_map_snd, e, ← q.rk_eq (Q.map (mem i))]; exact rk_mono (q.map_le _ (mem i))

end Space
end RankTwoForms.Eigen
