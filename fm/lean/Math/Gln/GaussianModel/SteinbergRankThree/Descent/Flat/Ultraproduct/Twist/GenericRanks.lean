import Gln.GaussianModel.SteinbergRankThree.Surface.Variety.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.GroundFieldEmbeddings
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Generation SteinbergRankThree.Frame

variable {Ω Ω' Ω'' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] [Tensor Ω''] [Complete Ω''] {G : HaarGroup} {P P' P'' ι : Type}
  [MulAction G P] [MulAction G P'] [MulAction G P''] [Finite ι] {S : Surface Ω G P} {S' : Surface Ω' G P'} {S'' : Surface Ω'' G P''}
  (v : S.Var) (v' : S'.Var) (v'' : S''.Var) {T : ι → Frame Ω G P} {ψ : ι → Profile G} {W : Frame Ω G P}

theorem dist_rk_diagonals (m : ∀ i, T i ∈ v.frames) (f : ∀ i, S.Fits (T i) (ψ i)) (w : W ∈ S.frames) (d : ∀ i, Disjoint W.sites (T i).sites)
    {X} (c : v.const X) (o : On W.sitesᶜ X) : dist (rk (block T ψ v.pt ⊓ X)) (rk (W.diagonals T ψ ⊓ X) / rk W.space) ≤
      rk (block T ψ v.pt) - rk (W.diagonals T ψ) / rk W.space := by
  have l := v.rk_block_inf_le m (fun i => (f i).toWide) c
  have a : ShareLe W.sites (W.diagonals T ψ ⊔ X) ⊥ (rk (block T ψ v.pt ⊔ X)) := .of_forall_pos fun δ q => by
    obtain ⟨β, z, h⟩ := (thin_ne_zero.and (thin_shareLe T ψ q)).exists
    rw [← S.iInf_K_eq_bot w z]
    exact .iInf (add_nonneg (rk_nonneg _) q.le) fun x => (h W d X o x).2.mono <| by
      linarith [l x, rk_sup_add_inf (block T ψ x) X, rk_sup_add_inf (block T ψ v.pt) X, S.rk_block_eq f x v.pt]
  have b : rk (W.diagonals T ψ) + rk X * rk W.space = rk ((W.diagonals T ψ ⊔ X) ⊓ W.space.pow _) + rk (W.diagonals T ψ ⊓ X) := by
    have s := W.diagonals_le_space T ψ
    rw [← rk_inf_pow (On.indep_compl W.on_space o).symm, ← rk_sup_add_inf, sup_inf_assoc_of_le _ s, ← inf_assoc, inf_right_comm, inf_eq_left.2 s]
  obtain ⟨_, h⟩ := S.rk_diagonals_inf fun i => (f i).toWide
  rw [Real.dist_eq, abs_of_nonneg ((h W w d X o).1.trans (sub_le_sub_right (ciInf_le ⟨_, Set.forall_mem_range.2 l⟩ v.pt) _)),
    ← mul_le_mul_iff_left₀ W.rk_pos]
  simp only [sub_mul, div_mul_cancel₀ _ W.rk_pos.ne']
  linarith [a.rk_le W.on_space, congr($(rk_sup_add_inf (block T ψ v.pt) X) * rk W.space)]

theorem dist_rk_hom {τ} (f : v.toGround.Hom v'.toGround τ) (m : ∀ i, T i ∈ v.frames) (a : ∀ i, S.Fits (T i) (ψ i))
    (b : ∀ i, S'.Fits (f.frame (T i)) (τ.app (ψ i))) (w : W ∈ v.frames) (fits : ∀ i, S.Fits W (ψ i)) (d : ∀ i, Disjoint W.sites (T i).sites)
    {X} (c : v'.const X) (o : On W.sitesᶜ X) :
    dist (rk (block (fun i => f.frame (T i)) (fun i => τ.app (ψ i)) v'.pt ⊓ X)) (rk (f.emb (W.diagonals T ψ) ⊓ X) / rk W.space) ≤
      rk (block T ψ v.pt) - rk (W.diagonals T ψ) / rk W.space := by
  obtain ⟨σ, -, s⟩ := v.exists_hom v' f
  have k (i) := v.const_D w (m i) (d i) (fits i) (a i)
  have u (i) := v.field_K (m i) (ψ i)
  have e : (f.frame W).diagonals (fun i => f.frame (T i)) (fun i => τ.app (ψ i)) = f.emb (W.diagonals T ψ) :=
    ((f.emb.map_pi k).trans (congrArg _ (funext fun i => f.map_D w (m i) (d i) (fits i) (a i)))).symm
  have h := v'.dist_rk_diagonals (f.mem <| m ·) b (v'.subset (f.mem w)) (fun i => by rw [f.sites_eq w, f.sites_eq (m i)]; exact d i) c (f.sites_eq w ▸ o)
  rw [e, ← f.map_space w, f.emb.rk_eq (v.const_space w), f.emb.rk_eq (X := W.diagonals T ψ) (Class.pi _ k)] at h
  refine h.trans_eq (congrArg (· - _) (.trans ?_ (σ.rk_eq (Class.pi _ u))))
  exact congrArg rk ((σ.map_pi u).trans (congrArg _ (funext fun i => s _ (m i) _))).symm

theorem exists_corank_le (a : ∀ i, S.Fits (T i) (ψ i)) {U : Set Site} (u : U.Countable) {ε : ℝ} (p : 0 < ε) : ∃ W ∈ v.frames, (∀ i, S.Fits W (ψ i)) ∧
    (Disjoint W.sites U ∧ ∀ i, Disjoint W.sites (T i).sites) ∧ rk (block T ψ v.pt) - rk (W.diagonals T ψ) / rk W.space ≤ ε := by
  obtain ⟨C, h⟩ := S.exists_le_rk_diagonals a
  obtain ⟨_, p, wide, l⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun i => eventually_ge_atTop (S.bound * (ψ i).peak)).and
    ((tendsto_id.const_div_atTop C).eventually_le_const p))).exists
  obtain ⟨W, w, rfl, d⟩ := v.exists_frame_off (u.union (Set.countable_iUnion fun i => (T i).countable)) p
  rw [Set.disjoint_union_right, Set.disjoint_iUnion_right] at d
  exact ⟨W, w, fun i => ⟨v.subset w, (a i).small, wide i⟩, d, (sub_le_comm.1 ((le_div_iff₀ W.rk_pos).2 (h W (v.subset w) d.2 _))).trans l⟩

variable {𝒰 : Ultrafilter ℕ} {τ : ℕ → Scaling G} (f : v.toGround.Hom v'.toGround) (g : ∀ n, v.toGround.Hom v''.toGround (τ n))
  (bound : S'.bound = S.bound) (nhd : S'.nhd = S.nhd) (fits : ∀ n, ∀ T ∈ v.frames, ∀ ψ, S.Fits T ψ → S''.Fits ((g n).frame T) ((τ n).app ψ))
  (σ : PartialFieldEmb v'.const (FieldUltrapower 𝒰 Ω'')) (const : σ.range ≤ v''.const.upow 𝒰)
  (comm : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, v.const X → σ (f.emb X) = ulim 𝒰 fun n => (g n).emb X)
include bound nhd fits const comm

theorem rk_ultralimit_block (m : ∀ i, T i ∈ v.frames) (a : ∀ i, S.Fits (T i) (ψ i)) {X} (c : v'.const X) :
    rk (ulim 𝒰 (fun n => block (fun i => (g n).frame (T i)) (fun i => (τ n).app (ψ i)) v''.pt) ⊓ σ X) =
      rk (block (fun i => f.frame (T i)) ψ v'.pt ⊓ X) := by
  obtain ⟨Y, _, y, e⟩ := const (σ.range_self c)
  obtain ⟨U, u, o⟩ := exists_on X
  obtain ⟨U', u', o'⟩ := HasLim.exists_on Y
  refine eq_of_forall_dist_le fun ε p => ?_
  obtain ⟨W, w, b, ⟨s, d⟩, l⟩ := v.exists_corank_le a (u.union u') (half_pos p)
  rw [Set.disjoint_union_right] at s
  have k : v.const (W.diagonals T ψ) := Class.pi _ fun i => v.const_D w (m i) (d i) (b i) (a i)
  have h := v.dist_rk_hom v' f m a (fun i => f.fits_frame (m i) (nhd ▸ (a i).small) (bound ▸ (a i).wide)) w b d c (On.compl o s.1)
  have h' := le_of_tendsto' ((tendsto_rk_ultralimit 𝒰 _).dist ((tendsto_rk_ultralimit 𝒰 _).div_const _)) fun n =>
    v.dist_rk_hom v'' (g n) m a (fun i => fits n _ (m i) _ (a i)) w b d (y n) (On.compl (o' n) s.2)
  simp only [Scaling.one_app] at h
  rw [ultralimit_inf, ultralimit_inf, e, ← comm k, ← σ.map_inf (f.const k) c, σ.rk_eq (v'.const.inf (f.const k) c)] at h'
  exact (dist_triangle_right ..).trans ((add_le_add (h'.trans l) (h.trans l)).trans_eq (add_halves ε))

theorem exists_ultralimit_embedding (onto : v'.frames = f.frame '' v.frames) : ∃ t : PartialFieldEmb v'.field (FieldUltrapower 𝒰 Ω''),
    (∀ {ι : Type} [Finite ι] {X : Ω'.Sub ι}, v'.const X → t X = σ X) ∧
      ∀ T ∈ v.frames, ∀ ψ, t ((f.frame T).K v'.pt ψ) = ulim 𝒰 fun n => ((g n).frame T).K v''.pt ((τ n).app ψ) := by
  have s : SameType σ (fun p : v.Tiny .univ 0 => (f.frame p.T).K v'.pt p.ψ) fun p => ulim 𝒰 fun n => ((g n).frame p.T).K v''.pt ((τ n).app p.ψ) :=
    .of_pi fun n p q X c => by
      simpa only [block, Ground.Hom.frame_move _ (q _).mem, move_K, ultralimit_pi, ultralimit_perm] using
        v.rk_ultralimit_block v' v'' f g bound nhd fits σ const comm (fun a => v.move_mem (q a).mem (p a)) (fun a => (q a).fits.move (p a)) c
  let tiny {T ψ} (m : T ∈ v.frames) (a : S.Fits T ψ) : v.Tiny .univ 0 := ⟨T, ψ, m, a, Set.subset_univ _, by simpa using T.width_pos.le⟩
  let t := s.extend.restrict <| v'.field_le_of_fits (SubField.le_adjoin ..) univ_mem fun _ w ψ a _ => by
    obtain ⟨T, m, rfl⟩ := onto.le w
    exact v'.const.adjoin_self (fun p : v.Tiny .univ 0 => (f.frame p.T).K v'.pt p.ψ)
      (tiny m ⟨v.subset m, nhd ▸ a.small, by simpa [bound, f.width_eq m] using a.wide⟩)
  choose ρ r k using fun n => v.exists_hom v'' (g n)
  let φ := Map.ofHom f bound.le
  let u : PartialFieldEmb v.field (FieldUltrapower 𝒰 Ω'') := ⟨t.toPartialRankEmbedding.comp φ.emb.toPartialRankEmbedding fun _ _ _ => φ.field, fun g _ c =>
    (congrArg _ (φ.emb.map_perm g c)).trans (t.map_perm g (φ.field c))⟩
  have e {T} (m : T ∈ v.frames) (ψ) : u (T.K v.pt ψ) = PartialFieldEmb.ulim 𝒰 ρ (T.K v.pt ψ) ↔
      t ((f.frame T).K v'.pt ψ) = ulim 𝒰 fun n => ((g n).frame T).K v''.pt ((τ n).app ψ) := by
    change t (φ.emb _) = _ ↔ _
    simp only [φ, Map.ofHom_K _ _ m, Scaling.one_app, PartialFieldEmb.ultralimit_apply, k _ T m]
  have l : v.field ≤ u.equalizer (.ulim 𝒰 ρ) := v.field_le_of_fits
    (fun _ _ X c => PartialFieldEmb.equalizer_apply.2 ⟨⟨v.const_le c, v.const_le c⟩,
      (congrArg _ (Map.ofHom_const f _ c)).trans ((s.extend_const (f.const c)).trans (by simp only [comm c, PartialFieldEmb.ultralimit_apply, r _ c]))⟩) univ_mem
    fun T m ψ a _ => PartialFieldEmb.equalizer_apply.2 ⟨⟨v.field_K m ψ, v.field_K m ψ⟩, (e m ψ).2 (s.extend_gen (tiny m a))⟩
  exact ⟨t, s.extend_const, fun T m ψ => (e m ψ).1 (PartialFieldEmb.equalizer_apply.1 (l (v.field_K m ψ))).2⟩

end SteinbergRankThree.Surface.Var
