import Gln.GaussianModel.SteinbergForms.Variety.FunctionField.Types
noncomputable section
namespace SteinbergForms.Variety
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Generation Cell

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : DimGroup} {P P' : Type} [MulAction G P] [MulAction G P']
  {ι : Type} [Finite ι] {S : Variety Ω G P} {S' : Variety Ω' G P'} {F : S.Ground} {F' : S'.Ground} {τ : Scaling G}

namespace Ground.Hom
variable (f : F.Hom F' τ)

theorem fits_frame {T ψ} (m : T ∈ F.frames) (s : (ψ : Cell G).supp ⊆ τ.aut ⁻¹' S'.nhd) (w : S'.bound • ψ.peak ≤ T.width) :
    S'.Fits (f.frame T) (τ.app ψ) :=
  ⟨F'.subset (f.mem m), by rwa [τ.supp_app, Set.image_subset_iff], by
    rw [τ.peak_app, f.width_eq m, ← mul_smul_comm]; exact mul_le_mul_of_nonneg_left w τ.scale_pos.le⟩

theorem iSup_excess_block {T : ι → Frame Ω G P} {ψ : ι → Cell G} (m : ∀ i, T i ∈ F.frames) (a : ∀ i, S.Fits (T i) (ψ i))
    (b : ∀ i, S'.Fits (f.frame (T i)) (τ.app (ψ i))) {X} (c : F.const X) :
    ⨆ x, exc (Frame.block (fun i => f.frame (T i)) (fun i => τ.app (ψ i)) x) (f.emb X) = ⨆ x, exc (Frame.block T ψ x) X := by
  obtain ⟨C, h⟩ := S.abs_diagonals a
  obtain ⟨C', h'⟩ := S'.abs_diagonals b
  obtain ⟨U, u, o⟩ := exists_on X
  refine dist_le_zero.1 (ge_of_tendsto (tendsto_id.const_div_atTop (C' / τ.scale.least + C)) ?_)
  filter_upwards [eventually_gt_atTop 0, eventually_all.2 fun i => eventually_ge_atTop ‖S.bound • (ψ i).peak‖] with r p wide
  obtain ⟨W, w, q, d⟩ := F.exists_frame_off (w := fun _ => r) (u.union (Set.countable_iUnion fun i => (T i).countable)) fun _ => p
  have z : (τ.scale * W.width).least = τ.scale.least * r := q ▸ (min_mul_of_nonneg _ _ p.le).symm
  obtain rfl : W.width.least = r := by simp [q]
  rw [Set.disjoint_union_right, Set.disjoint_iUnion_right] at d
  have fits (i) : S.Fits W (ψ i) := ⟨F.subset w, (a i).small, Width.le_of_norm_le (wide i)⟩
  have k (i) := F.const_D w (m i) (d.2 i) (fits i) (a i)
  have e : (f.frame W).diagonals (fun i => f.frame (T i)) (fun i => τ.app (ψ i)) = f.emb (W.diagonals T ψ) :=
    ((f.emb.map_pi k).trans (congrArg _ (funext fun i => f.map_D w (m i) (d.2 i) (fits i) (a i)))).symm
  have h' := h' _ (F'.subset (f.mem w)) (fun i => by rw [f.sites_eq w, f.sites_eq (m i)]; exact d.2 i) (f.emb X)
    (f.sites_eq w ▸ f.emb.on c (On.compl o d.1))
  rw [e, f.emb.exc_apply_apply (X := W.diagonals T ψ) (Class.pi _ k) c, ← f.map_space w, f.emb.rk_eq (F.const_space w), f.width_eq w, z, ← div_div] at h'
  exact (dist_triangle_left ..).trans ((add_le_add h' (h W (F.subset w) d.2 X (On.compl o d.1))).trans_eq (add_div ..).symm)

end Ground.Hom

theorem Var.exists_hom (v : S.Var) (v' : S'.Var) {τ} (f : v.toGround.Hom v'.toGround τ) : ∃ σ : PartialFieldEmb v.field Ω',
    (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, v.const X → σ X = f.emb X) ∧
      ∀ T ∈ v.frames, ∀ ψ, σ (T.K v.pt ψ) = (f.frame T).K v'.pt (τ.app ψ) := by
  have n : τ.aut ⁻¹' S'.nhd ∈ 𝓝 1 := (map_continuous τ.aut).tendsto' 1 1 (map_one _) S'.nhd_mem
  have s : SameType f.emb (fun p : v.Tiny (τ.aut ⁻¹' S'.nhd) S'.bound => p.T.K v.pt p.ψ) fun p => (f.frame p.T).K v'.pt (τ.app p.ψ) :=
    .of_pi fun n p g X c => by
      have m (a) := v.move_mem (g a).mem (p a)
      have a (a) := (g a).fits.move (p a)
      have b (a) := f.fits_frame (m a) (g a).small (g a).wide
      have e {X} (c : v.const X) := ((v'.generic.excess_block_eq_iSup (f.mem <| m ·) b (f.const c)).trans (f.iSup_excess_block m a b c)).trans
        (v.generic.excess_block_eq_iSup m a c).symm
      have x := e c
      have y := e v.const.toClass.bot
      rw [f.emb.map_bot, excess_bot₂, excess_bot₂] at y
      simp only [excess_eq_rank_sub_rank_inf₂, Frame.block, f.frame_move (g _).mem, Frame.move_K] at x y
      linarith
  obtain ⟨σ, const, gen⟩ : ∃ σ : PartialFieldEmb v.field Ω', (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, v.const X → σ X = f.emb X) ∧
      ∀ p : v.Tiny (τ.aut ⁻¹' S'.nhd) S'.bound, σ (p.T.K v.pt p.ψ) = (f.frame p.T).K v'.pt (τ.app p.ψ) :=
    ⟨s.extend.restrict (v.field_eq_tiny n _).le, s.extend_const, s.extend_gen⟩
  refine ⟨σ, const, fun T m ψ => ?_⟩
  refine cell_induction (p := fun ψ => σ (T.K v.pt ψ) = (f.frame T).K v'.pt (τ.app ψ))
    (inter_mem S.nhd_mem n) (fun ψ φ a b => ?_) fun g ψ small _ => ?_
  · rw [τ.app_sup, Frame.K_sup, Frame.K_sup, ← a, ← b]; exact σ.map_inf (v.field_K m _) (v.field_K m _)
  rw [τ.app_translate, ← Frame.translate_K, ← Frame.translate_K, ← f.frame_translate m]
  have m := v.translate_mem m g
  generalize T.translate g = T at m
  rw [Set.subset_inter_iff] at small
  obtain ⟨W, w, fits, wide, d⟩ := v.exists_fits_off T.countable small.1 ‖S'.bound • ψ.peak‖
  replace wide := Width.le_of_norm_le wide
  obtain ⟨g, k, -⟩ := exists_copies (ℕ × ℕ) T.countable W.countable Set.countable_empty d.symm
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨α, ⟨h, h'⟩, a, b⟩ := (((dist_core (v.subset m) fits k (half_pos e)).and (τ.tendsto_app_thin.eventually (dist_core (v'.subset (f.mem m))
    (f.fits_frame w small.2 wide) (g := g) (by rwa [f.sites_eq m, f.sites_eq w]) (half_pos e)))).and
      ((S.thin_fits (v.subset m)).and (S.thin_fits fits.mem))).exists
  obtain ⟨n, h, h'⟩ := (h.and h').exists
  have c := v.const_D m w d.symm a b
  have t := v.const_space m
  have i := v.field.inf (v.const_le t) (v.field_K w ψ)
  have z := v.field.toClass.sup (v.const_le c) i
  refine (dist_triangle_right ..).trans ((add_le_add (le_of_eq_of_le ?_ (h v.pt).le) (h' v'.pt).le).trans_eq (add_halves ε))
  rw [← σ.dist_eq (v.field_K m ψ) (core_mem z n), map_core σ z, σ.map_sup (v.const_le c) i, σ.map_inf (v.const_le t) (v.field_K w ψ), const c,
    const t, gen ⟨W, ψ, w, fits, small.2, wide⟩, f.map_D m w d.symm a b, f.map_space m, ← f.map_space w, f.emb.rk_eq (v.const_space w)]

end SteinbergForms.Variety
