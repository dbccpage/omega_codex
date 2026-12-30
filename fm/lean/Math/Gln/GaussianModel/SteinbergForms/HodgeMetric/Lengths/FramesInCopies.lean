import Gln.GaussianModel.SteinbergForms.Variety.Copies
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.FactorwiseInequality

noncomputable section

namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Lin.Sub

variable {K : Lin} [Tensor K] {P κ : Type} [Finite κ] {G : DimGroup} [MulAction G P] {A U : Set Site} {R X Z : K.Sub κ} {N : K.Sub Unit}

variable (A R) in
structure MultipliedEmbedding where
  sites : Set Site
  Q : K.Sub Unit
  map : K.Map κ Unit
  countable : sites.Countable
  disjoint : Disjoint A sites
  on_Q : On sites Q
  on_map : On (A ∪ sites) map.graph
  pos : 0 < rk Q
  inj : R ⊓ Q.pow κ ⊓ map.ker = ⊥

theorem exists_packer [Complete K] [IsRich K] (R : K.Sub κ) (a : A.Countable) (u : U.Countable) : ∃ p : MultipliedEmbedding A R, Disjoint U p.sites := by
  obtain ⟨t, pos, l⟩ := exists_pos_mul_lt one_pos (Nat.card κ + 1 : ℝ)
  have := mul_nonneg (Nat.cast_nonneg (Nat.card κ)) pos.le
  obtain ⟨Q, -, -, -, q⟩ := (rich_top (Ω := K)).exists_between (ι := Unit) (t := t) trivial trivial (bot_le (a := ⊤)) (by simpa [rk_bot] using pos.le) (by simp; linarith)
  obtain ⟨f, -, -, e⟩ := rich_top.exists_general_map (Y := fun _ : Unit => Q.pow κ) (F := (⊤ : K.Sub Unit)) (fun _ => auxiliaryOperator_top) trivial
  obtain ⟨S, s, o, o'⟩ := Site.exists_large ((eventually_on Q).and (eventually_on f.graph))
  obtain ⟨g, d⟩ := Site.exists_disjoint s (a.union u)
  have z : Q.pow κ ⊓ f.ker = ⊥ := rk_eq_zero.1 (by linarith [f.rk_exact (Q.pow κ), (e ()).trans (min_eq_left (by simp [q]; linarith))])
  refine ⟨⟨g '' S, perm g Q, (perm g).onMap f, s.image g, d.mono_left (by simp), On.image o g, On.inr (by simpa using On.image o' g), by simpa [q], ?_⟩,
    d.mono_left (by simp)⟩
  have := congr(perm g $z)
  simp only [Hom.map_inf, Hom.map_preimage, Lax.map_bot, Lax.map_pow] at this
  rw [inf_assoc, this, inf_bot_eq]

namespace MultipliedEmbedding

variable (p : MultipliedEmbedding A R)

def app (X : K.Sub κ) : K.Sub Unit := p.map.image (X ⊓ p.Q.pow κ)

@[gcongr] theorem mono (l : X ≤ Z) : p.app X ≤ p.app Z := by unfold app; gcongr

@[simp] theorem app_bot : p.app ⊥ = ⊥ := by simp [app]

theorem dist_le (X Z) : dist (p.app X) (p.app Z) ≤ dist X Z := by grw [app, app, Lin.Map.dist_image_le, dist_inf_inf, dist_self, add_zero]

theorem continuous : Continuous p.app := (LipschitzWith.mk_one p.dist_le).continuous

theorem on_app (o : On (A ∪ U) X) : On (A ∪ p.sites ∪ U) (p.app X) :=
  Class.HasMap.image (On.inl p.on_map) (by have := p.on_Q; sites)

theorem rk_eq_inf (l : X ≤ R) : rk (p.app X) = rk (X ⊓ p.Q.pow κ) := by
  rw [← p.map.rk_exact (X ⊓ _), bot_unique (p.inj.le.trans' (by gcongr) : X ⊓ p.Q.pow κ ⊓ p.map.ker ≤ ⊥), rk_bot, zero_add, app]

theorem rk_app (l : X ≤ R) (o : On p.sitesᶜ X) : rk (p.app X) = rk X * rk p.Q := (p.rk_eq_inf l).trans (rk_inf_pow (On.indep_compl p.on_Q o).symm)

theorem app_inf (l : X ≤ R) (k : Z ≤ R) : p.app (X ⊓ Z) = p.app X ⊓ p.app Z := (le_inf (p.mono inf_le_left) (p.mono inf_le_right)).antisymm fun _ ⟨a, b⟩ => by
  obtain ⟨x, m, rfl⟩ := Lin.Map.mem_image.1 a
  obtain ⟨z, n, e⟩ := Lin.Map.mem_image.1 b
  obtain rfl : z = x := sub_eq_zero.1 (Lin.Sub.mem_bot.1 (p.inj.le ⟨sub_mem (S := K.Sub κ) (H := R ⊓ _) ⟨k n.1, n.2⟩ ⟨l m.1, m.2⟩, by simp [e]⟩))
  exact Lin.Map.mem_image.2 ⟨z, ⟨⟨m.1, n.1⟩, m.2⟩, rfl⟩

theorem app_sup (o : On p.sitesᶜ X) (q : On p.sitesᶜ Z) : p.app (X ⊔ Z) = p.app X ⊔ p.app Z := by
  simp only [app, sup_inf_pow (On.indep_compl p.on_Q o).symm (On.indep_compl p.on_Q q).symm, Lin.Map.image_sup]

theorem excess_app (l : X ≤ R) (k : Z ≤ R) (o : On p.sitesᶜ X) (q : On p.sitesᶜ Z) : exc (p.app X) (p.app Z) = exc X Z * rk p.Q := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← p.app_inf l k, p.rk_app l o, p.rk_app (inf_le_of_left_le l) (Class.inf _ o q), sub_mul]

theorem dist_app (l : X ≤ R) (k : Z ≤ R) (o : On p.sitesᶜ X) (q : On p.sitesᶜ Z) : dist (p.app X) (p.app Z) = dist X Z * rk p.Q := by
  rw [dist_eq_excess_add_excess, dist_eq_excess_add_excess, p.excess_app l k o q, p.excess_app k l q o, add_mul]

theorem le_iff (l : X ≤ R) (k : Z ≤ R) (o : On p.sitesᶜ X) (q : On p.sitesᶜ Z) : p.app X ≤ p.app Z ↔ X ≤ Z := by
  rw [← excess_eq_zero₂, p.excess_app l k o q, mul_eq_zero_iff_right p.pos.ne', excess_eq_zero₂]

theorem app_inf_pow (o : On (A ∪ U) X) (n : On (A ∪ p.sites ∪ U)ᶜ N) : p.app (X ⊓ N.pow κ) = p.app X ⊓ N := by
  have := p.on_Q; have := p.on_map
  rw [app, inf_right_comm, Twigs.image_inf_pow (by sites) (by sites), Twigs.pow_unit, app]

end MultipliedEmbedding

variable (R U) in
structure Carries (M : Frame K G P) (f : K.Sub Unit → K.Sub κ) : Prop where
  disjoint : Disjoint U M.sites
  out : ∃ (ι : Type) (_ : Finite ι) (W : K.Sub ι) (Θ : _), On (U ∪ M.sites)ᶜ W ∧ On Uᶜ Θ ∧ GraphIso Θ ⊥ (W ⊓ M.space.pow ι) ⊥ R ∧
    (fun X => Θ.relImage (W ⊓ X.pow ι)) = f

end SteinbergForms.Cover
