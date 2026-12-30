import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.ThinStarFrame
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.BundleSplitting
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.TranslationAction

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Variety
open GaussianFoundations.Laurent (Op)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι J : Type} [MulAction G P] [Fintype ι] [DecidableEq ι] [Fintype J] {S : Variety Ω G P}
  {F : S.Ground}

theorem Stage.Extends.splits {X : Stage G ι} {S' : Variety (FieldUltrapower X.𝒰 Ω) G (ℕ → P)} {F' : S'.Ground} (e : X.Extends (fun _ => F) F') {R : X.Roots} (𝒜 : R.Forms)
    (Y : Sheaf Ω G P ι) (Y' v) (b : Y.IsBundle F v) (lim : Sheaf.IsLim (fun _ => Y) Y') (m : ∀ a, Y'.frame a ∈ F'.frames) : (e.toOver.formsOn 𝒜).Splits Y' v := by
  intro U L y on w d hy o
  obtain ⟨V, c, lies⟩ := Y.exists_liesOn
  replace lies := lies.inter (V := U) ⟨fun j => ((lim.frame j).sites 0).trans (on.frame j), by simpa [lim.rel] using on.rel⟩
  have n (j) := F.subset (b.within.mem j)
  obtain ⟨p, h⟩ := 𝒜.splits (Y := fun i => Y.map ((e.ext i).toHom F) b.within.mem) (w := v)
    (fun i => (b.map _ (e.ext i).bound_eq fun j => by simpa [(e.ext i).nhd_eq] using (b.fits j).small).mono ⟨(e.const i).le, (e.mem i).image_subset⟩ (by simp))
    (c.mono Set.inter_subset_left) (fun i => ⟨fun j => ((e.ext i).sites_eq (n j)).trans_subset (lies.frame j), ((e.ext i).emb.on_iff ..).2 lies.rel⟩) w
    (d.mono_left Set.inter_subset_right) hy (On.mono o (by simp))
  have eq (o : Option ι) : Stage.parts (fun i => Y.map ((e.ext i).toHom F) b.within.mem) (fun i => (Y.map ((e.ext i).toHom F) b.within.mem).cell) o =
      e.emb Y'.space ⊓ o.elim (e.emb Y'.rel) fun j => e.toOver.kernel j (Y'.frame j) (Y'.cell j) := by
    rw [Stage.parts, ultralimit_inf]; congr 1
    · rw [show Y'.space = ulim X.𝒰 fun _ => Y.space by simp [Tuple.space, (lim.frame _).space], e.embUltralimit]; simp
    rcases o with _ | j
    · rw [Option.elim, lim.rel, e.embUltralimit]; rfl
    rw [Option.elim, e.kernel_eq (m j) (fun _ => b.within.mem j) (lim.frame j), ← lim.cell 0]; simp [part, Sheaf.map]
  simp only [eq] at h
  refine ⟨p, fun o => ⟨(h o).1, (h o).2.1⟩, fun z k => funext fun _ => (sub_eq_zero.1 (Op.mem_ker.1 ((?_ : _ ≤ (y - ∑ o, p o).ker) k))).symm⟩
  exact sup_le (h none).2.2 (Finset.sup_le fun j _ => (h j).2.2)

def Lift.toExtends {E : ℕ → Lin} [∀ i, Tensor (E i)] [∀ i, Complete (E i)] {Z : ℕ → Type} [∀ i, MulAction G (Z i)] {V : ∀ i, Variety (E i) G (Z i)} {𝒰}
    {V' : Variety (FieldUltraproduct 𝒰 E) G (∀ i, Z i)} {F : ∀ i, (V i).Ground} {F' : V'.Ground} (l : ∀ i, Lift ι (F i)) (h : Ground.IsLim F F') (free) :
    (stage (l · |>.vars) (𝒰 := 𝒰) free).Extends F F' :=
  ⟨(l · |>.ext), .uprod 𝒰 (l · |>.ext.emb), h, fun i => congr($((l i).eq.symm).const), fun i _ m => (congr($((l i).eq).frames)).ge ⟨_, m, rfl⟩, fun _ => SitedFieldEmbedding.uprod_ultralimit ..⟩

theorem Lift.nonempty_merge (l : Lift ι F) {T M : Frame Ω G P} {L : J → _} {α cells ε} (f : S.IsFamily (Option.elim' T L)) (n : M ∈ S.frames)
    (m : l.vars.toGround.Merge (l.ext.frame T) (l.ext.frame <| L ·) α (l.ext.frame M) cells ε) : Nonempty (F.Merge T L α M cells ε) := by
  rw [l.eq] at m
  obtain ⟨_, _, θ, ⟨⟨C, c, rfl⟩, ⟨C', c', rfl⟩, Γ, k, e⟩, off, pos, unit, onto, ties, ker, kernels⟩ := m
  obtain ⟨g, rfl, rfl⟩ : ∃ g : Ω.Map Unit Unit, g.graph = Γ ∧ l.ext.emb.onMap g = θ := by
    obtain ⟨x, rfl, -⟩ := exists_mat (P := ⊤) (g := θ) trivial
    have h {K : Lin} (x : Matrix Unit Unit (Op K)) : (mat x).graph = (x () ()).graph := rel_ext (by simp [Laurent.unit_fun_eq])
    obtain ⟨y, rfl, -⟩ := exists_push _ (e.trans (h x))
    exact ⟨asMap y, h _, Lin.Map.graph_injective (by rwa [← Hom.map_graph, h])⟩
  have t : T ∈ S.frames := f.mem none
  have u (j) : L j ∈ S.frames := f.mem j
  have e₁ : Stars.spaces (l.ext.frame <| L ·) = l.ext.emb (Stars.spaces L) := by simp [Stars.spaces, l.ext.space_eq (u _)]
  have e₂ : Stars.starRelations (l.ext.frame T) (l.ext.frame <| L ·) α = l.ext.emb (Stars.starRelations T L α) := by
    simp [Stars.starRelations, fun j => l.ext.D_eq t (u j) (f.sites (Option.some_ne_none j).symm)]
  have e₃ (j) : Option.elim' (l.ext.frame T) (l.ext.frame <| L ·) j = l.ext.frame (Option.elim' T L j) := by cases j <;> rfl
  replace kernels (j x) := kernels j (l.ext.pt x)
  simp only [e₁, e₂, e₃, l.ext.space_eq, l.ext.unit_eq, l.ext.sites_eq, l.ext.K_eq, l.ext.fits_iff, t, u, n, f.mem, Stars.jets, ← Hom.map_inf, ← Hom.map_image,
    Lin.Map.ker, ← Lax.map_bot l.ext.emb.toLax (ι := Unit), ← Hom.map_preimage, Emb.rk_eq, Emb.excess_hom_eq, Emb.dist_eq, Emb.eq_iff, SitedFieldEmbedding.on_iff]
    at off pos unit onto ties ker kernels
  exact ⟨C, C', g, ⟨c, c', k⟩, off, pos, unit, onto, ties, ker, kernels⟩

theorem nearIso [S.Smooth] (v : S.Var) {T M} (t : T ∈ v.frames) (m : M ∈ v.frames) (w : T.width = M.width) (ψ : J → Cell G) (f : ∀ i, S.Fits T (ψ i)) {ε} (p : 0 < ε) :
    NearIso v.const ε T.space (fun i => T.K v.pt (ψ i)) M.space fun i => M.K v.pt (ψ i) := fun R r => by
  classical
  obtain ⟨α, ⟨C, C', θ, c, _, pos, unit, onto, _, _, near⟩, o, o'⟩ := (thin_merge (.single v) (T := T) (L := Empty.elim) ⟨Option.rec (v.subset t) nofun, by simp [Pairwise, Option.forall]⟩
    (Option.rec t nofun) m (by simp [w]) ((T.countable.union M.countable).union r) (Option.rec (show T.sites ⊆ _ by sites) nofun) (by sites) (.image ψ .univ)
    (mul_pos p (G.vol_pos T.width_pos))).exists
  replace near (i) := near none v.pt (ψ i) (by simp) (f i)
  simp only [Stars.spaces, Stars.jets, Finset.univ_eq_empty, Finset.inf_empty, Finset.prod_empty, inf_top_eq, mul_one, Option.elim', inf_comm C, inf_comm C'] at unit onto near o o'
  have a : rk (T.space ⊓ C) = G.vol T.width * (rk C' * M.unit) := by rw [Indep.rk_inf (by sites [T.on_space]), T.rk_space, ← unit]; ring
  have b : rk (M.space ⊓ C') = rk (T.space ⊓ C) := by rw [a, Indep.rk_inf (by sites [M.on_space]), M.rk_space, w]; ring
  have im (Z) : (θ.graph ⊓ (T.space ⊓ C).comap .fst).relImage Z = θ.image (T.space ⊓ C ⊓ Z) := by ext; simp; grind
  rw [← onto, θ.rk_image, excess_eq_rank_sub_rank_inf₂, sub_eq_self, rk_eq_zero] at b
  refine ⟨C, C', θ.graph ⊓ (T.space ⊓ C).comap .fst, c.1, c.2.1, Class.inf _ c.2.2 (Class.comap _ (Class.inf _ (v.const_space t) c.1)), by sites, by sites,
    mt rk_eq_zero.2 (left_ne_zero_of_mul (unit ▸ (mul_pos pos M.unit_pos).ne')), mt rk_eq_zero.2 pos.ne',
    ⟨by ext; rw [mem_map_fst]; simp, b ▸ by ext; rw [mem_comap_inl]; simp; tauto, by rwa [← relImage_top, im, inf_top_eq], by rw [← relImage_bot, im]; simp⟩, fun i => ?_⟩
  rw [im, a, ← mul_assoc]
  convert near i using 3; order

end SteinbergForms.Twigs
