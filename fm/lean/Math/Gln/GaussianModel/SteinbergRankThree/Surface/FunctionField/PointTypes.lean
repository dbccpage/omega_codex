import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField.ThickKernels
import Gln.GaussianModel.SteinbergRankThree.Surface.GenericRank
import Gln.GaussianModel.MaassForms.RichFields.CauchyCriterion
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ] {x y : P} {V : Set G}

namespace Generation
variable {I : Type*} {k : SubField Ω} {l : Filter P} {B : P → I → Ω.Sub Unit} {A : I → Ω.Sub Unit}

theorem tracks_pi {X : ι → Ω.Sub κ} {Y : P → ι → Ω.Sub κ} (h : ∀ a, Tracks l (fun _ => .refl k) B A (Y · a) (X a)) :
    Tracks l (fun _ => .refl k) B A (fun y => Lin.Sub.pi (Y y)) (Lin.Sub.pi X) := Tracks.finsetInf (fun a => (h a).comap _) _

theorem tendsToType_of_excess (h : ∀ (n : ℕ) (p : Fin n → Equiv.Perm Site) (g : Fin n → I) (X), k X →
    Tendsto (fun y => exc (Lin.Sub.pi fun a => perm (p a) (B y (g a))) X) l (𝓝 (exc (Lin.Sub.pi fun a => perm (p a) (A (g a))) X))) :
    TendsToType l (fun _ => .refl k) B A := fun α _ p g K c => by
  obtain ⟨n, r, e, s⟩ := exists_sigma_eq_pi α Unit
  have q (X : Ω.Sub _) : rk (X.reindex e ⊓ K) = exc X ⊥ - exc X (K.reindex e.symm) := by
    rw [excess_bot₂, excess_eq_rank_sub_rank_inf₂, sub_sub_cancel, ← rk_reindex e (X ⊓ _)]; congr 1; ext; simp
  simp only [blockOf, s, PartialFieldEmb.refl_apply, q]
  exact (h n _ _ _ k.toClass.bot).sub (h n _ _ _ (k.toClass.reindex c))

theorem excess_comap₇ (f : Mat ι κ) (X : Ω.Sub ι) (Y : Ω.Sub κ) : exc X (Y.comap f) = exc (X.map f) Y := by
  have := rk_exact f (X ⊓ Y.comap f)
  rw [Lin.Sub.map_inf_comap, inf_assoc, inf_eq_right.2 (Lin.Sub.comap_mono f bot_le)] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f X]

theorem le_sup_of_specialises {A' : I → Ω.Sub Unit} (z : Specialises (.refl k) A A') (a b) (i : Indep (A a) (A b)) (j : Indep (A' a) (A' b))
    {X} (c : k X) (o : X ≤ A a ⊔ A b) : X ≤ A' a ⊔ A' b := by
  have e (A B : Ω.Sub Unit) : rk (A.prod B ⊓ X.comap (.fst + .snd)) = rk (A ⊓ B) + rk X - exc X (A ⊔ B) := by
    have := excess_comap₇ (.fst + .snd) (A.prod B) X
    rw [← Lin.Sub.sup_eq_map, excess_swap₂ X, excess_eq_rank_sub_rank_inf₂, rk_prod] at this; linarith [rk_sup_add_inf A B]
  have := z.le_prod 1 1 a b (k.comap (f := .fst + .snd) c)
  simp only [perm_one, PartialFieldEmb.refl_apply, e, i.rk_inf, j.rk_inf, z.rk_eq, excess_eq_zero₂.2 o] at this
  exact excess_eq_zero₂.1 (le_antisymm (by linarith) (exc_nonneg ..))

end Generation

namespace Surface
open Generation
variable [Complete Ω] {S : Surface Ω G P} {F F' : S.Ground}

namespace Ground

variable (F) in
structure Tiny (V : Set G) (b : ℝ) where
  T : Frame Ω G P
  ψ : Profile G
  mem : T ∈ F.frames
  fits : S.Fits T ψ
  small : tsupport ψ ⊆ V
  wide : b * ψ.peak ≤ T.width

theorem GroundLe.adjoin_eq_tiny (l : F.GroundLe F') (v : V ∈ 𝓝 1) (b x) : F'.adjoin x = F'.const.adjoin fun p : F.Tiny V b => p.T.K x p.ψ :=
  (F'.adjoin_le.2 ⟨SubField.le_adjoin _ _, fun _ => (stable_mem (SubField.le_adjoin _ _) x).kernel l v b fun W m ψ f s w =>
    SubField.adjoin_self _ (fun p : F.Tiny V b => p.T.K x p.ψ) ⟨W, ψ, m, f, s, w⟩⟩).antisymm
    (SubField.adjoin_le.2 ⟨F'.const_le_adjoin x, fun p => F'.adjoin_K (l.frames p.mem) x _⟩)

theorem GroundLe.adjoin_eq (l : F.GroundLe F') (x) : F'.adjoin x = F'.const ⊔ F.adjoin x := by
  rw [l.adjoin_eq_tiny univ_mem 0, (GroundLe.refl F).adjoin_eq_tiny univ_mem 0, SubField.sup_adjoin, sup_eq_left.2 l.const]

theorem Rational.mono (h : F.Rational x) (l : F.GroundLe F') : F'.Rational x :=
  (F'.adjoin_le.1 (by rw [l.adjoin_eq, h.adjoin_eq, sup_eq_left.2 l.const])).2

theorem GroundLe.tracks_block (l : F.GroundLe F') (t : Filter P) {T : ι → Frame Ω G P} (m : ∀ i, T i ∈ F'.frames) (ψ x) :
    Tracks t (fun _ => .refl F'.const) (fun y (p : F.Tiny .univ 0) => p.T.K y p.ψ) (fun p => p.T.K x p.ψ) (Frame.block T ψ) (Frame.block T ψ x) :=
  tracks_pi fun i => (stable_tracks F'.const t (fun y (p : F.Tiny .univ 0) => p.T.K y p.ψ) x).kernel l univ_mem 0
    (fun W m ψ f s w => Tracks.gen (B := fun y (p : F.Tiny .univ 0) => p.T.K y p.ψ) ⟨W, ψ, m, f, s, w⟩) (m i) _

theorem Generic.excess_block_eq_iSup (h : F.Generic x) {T : ι → Frame Ω G P} {ψ : ι → Profile G} (m : ∀ i, T i ∈ F.frames) (f : ∀ i, S.Fits (T i) (ψ i)) {X}
    (c : F.const X) : exc (Frame.block T ψ x) X = ⨆ y, exc (Frame.block T ψ y) X := tendsto_nhds_unique (h ι T ψ X m c) (S.tendsto_excess₂ f X)

theorem Generic.excess_block_le (h : F.Generic x) {T : ι → Frame Ω G P} {ψ : ι → Profile G} (m : ∀ i, T i ∈ F.frames) (f : ∀ i, S.Fits (T i) (ψ i))
    {X} (c : F.const X) (y) : exc (Frame.block T ψ y) X ≤ exc (Frame.block T ψ x) X :=
  h.excess_block_eq_iSup m f c ▸ le_ciSup ⟨_, Set.forall_mem_range.2 fun _ => (excess_le_rk₂ ..).trans (rk_le_card _)⟩ y

theorem GroundLe.generic_of_fits (l : F.GroundLe F') (h : ∀ (n : ℕ) (T : Fin n → Frame Ω G P) (ψ : Fin n → Profile G) (X),
    (∀ i, T i ∈ F.frames ∧ S.Fits (T i) (ψ i)) → F'.const X → ∀ y, exc (Frame.block T ψ y) X ≤ exc (Frame.block T ψ x) X) : F'.Generic x := by
  have t : TendsToType S.generic (fun _ => .refl F'.const) (fun y (p : F.Tiny .univ 0) => p.T.K y p.ψ) fun p => p.T.K x p.ψ :=
    tendsToType_of_excess fun n p g X c => by
      have t := S.tendsto_excess₂ (fun a => (g a).fits.move (p a)) X
      have le := h n _ _ X (fun a => ⟨F.move_mem (g a).mem _, (g a).fits.move (p a)⟩) c
      have : Nonempty P := ⟨x⟩
      rwa [(ciSup_le le).antisymm (le_ciSup ⟨_, Set.forall_mem_range.2 le⟩ x)] at t
  exact fun ι _ T ψ X m c => (t.tendsto_rk ((l.tracks_block _ m ψ x).sup (.const c))).sub_const _

theorem generic_iff : F.Generic x ↔ ∀ (n : ℕ) (T : Fin n → Frame Ω G P) (ψ : Fin n → Profile G) (X),
    (∀ i, T i ∈ F.frames ∧ S.Fits (T i) (ψ i)) → F.const X → ∀ y, exc (Frame.block T ψ y) X ≤ exc (Frame.block T ψ x) X :=
  ⟨fun h _ _ _ _ m => h.excess_block_le (m · |>.1) (m · |>.2), (GroundLe.refl F).generic_of_fits⟩

theorem GroundLe.generic_iff (l : F.GroundLe F') : F'.Generic x ↔ (F.enlarge _ l.const F'.rich).Generic x :=
  ⟨fun h => h.anti ⟨le_rfl, l.frames⟩, fun h => l.generic_of_fits (Ground.generic_iff.1 h)⟩

theorem Generic.smul (h : F.Generic x) (g : G) : F.Generic (g • x) := fun ι _ T ψ X m c => by
  simpa [Function.comp_def, Frame.block, ← Frame.K_smul] using (h ι T (fun i => (ψ i).about g) X m c).comp (S.tendsto_smul_generic g⁻¹)

end Ground

theorem exists_tendsto_excess [IsRich Ω] {T : ι → Frame Ω G P} (m : ∀ i, T i ∈ S.frames) (ψ X) :
    ∃ r, Tendsto (fun x => exc (Frame.block T ψ x) X) S.generic (𝓝 r) := exists_tendsto_of_near fun ε p => by
  obtain ⟨e, -, h⟩ := (Ground.GroundLe.refl S.ground).tracks_block S.generic m ψ S.nonempty.some _ (half_pos p)
  obtain ⟨r, t⟩ := S.exists_tendsto_eval (T := fun p : Equiv.Perm Site × S.ground.Tiny .univ 0 => p.2.T.move p.1) (ψ := fun p => p.2.ψ) e
    (fun a => ((e.g a).2.fits.move _).toWide) X
  refine ⟨r, (h.and (Metric.tendsto_nhds.1 t _ (half_pos p))).mono fun y ⟨a, b⟩ => ?_⟩
  have (A B : Ω.Sub (ι × Unit)) : dist (exc A X) (exc B X) ≤ dist A B := abs_sub_le_iff.2
    ⟨by linarith [excess_triangle₄ A B X, excess_le_dist₂ A B], by linarith [excess_triangle₄ B A X, excess_le_dist₂ B A, dist_comm A B]⟩
  exact (dist_triangle ..).trans_lt ((add_lt_add ((this _ _).trans_lt a) b).trans_eq (add_halves ε))

namespace Var
variable (v : S.Var) {U : Level G} {N : SubField Ω} {A : Ω.Sub ι}

theorem tendsToType : TendsToType S.generic (fun _ => .refl v.const) v.kernels (v.kernels v.pt) := tendsToType_of_excess fun _ p g X =>
  v.generic _ (fun a => (g a).1.1.move (p a)) _ X fun a => v.move_mem (g a).1.2 _

theorem field_eq_tiny (n : V ∈ 𝓝 1) (b) : v.field = v.const.adjoin fun p : v.Tiny V b => p.T.K v.pt p.ψ :=
  (Ground.GroundLe.refl _).adjoin_eq_tiny n b _

theorem fieldAt_le_of_fits (c : v.const ≤ N) (u : S.nhd ∈ 𝓝ˢ (U : Set G)) (n : V ∈ 𝓝ˢ (U : Set G))
    (h : ∀ T ∈ v.frames, ∀ ψ, S.Fits T ψ → U.Fixes ψ → tsupport ψ ⊆ V → N (T.K v.pt ψ)) : v.fieldAt U ≤ N :=
  v.fieldAt_le.2 ⟨c, fun _ m _ => (stable_mem c v.pt).level (.refl _) u n 0 (fun W m ψ f i s _ => h W m ψ f i s) m⟩

theorem field_le_of_fits (c : v.const ≤ N) (n : V ∈ 𝓝 (1 : G)) (h : ∀ T ∈ v.frames, ∀ ψ, S.Fits T ψ → tsupport ψ ⊆ V → N (T.K v.pt ψ)) :
    v.field ≤ N := v.field_eq_tiny n 0 ▸ SubField.adjoin_le.2 ⟨c, fun p => h _ p.mem _ p.fits p.small⟩

theorem fieldAt_eq_sup (l : v.toGround.GroundLe F) (g : F.Generic v.pt) (u : S.nhd ∈ 𝓝ˢ (U : Set G)) : fieldAt ⟨F, _, g⟩ U = F.const ⊔ v.fieldAt U :=
  ((fieldAt_le ⟨F, _, g⟩ (N := F.const ⊔ v.fieldAt U)).2 ⟨le_sup_left, fun _ m _ => (stable_mem le_sup_left v.pt).level l u u 0
    (fun _ m _ _ i _ _ => SubField.sup_right (v.fieldAt_K m i)) m⟩).antisymm (sup_le (const_le_fieldAt ⟨F, _, g⟩ U)
      (v.fieldAt_le.2 ⟨l.const.trans (const_le_fieldAt ⟨F, _, g⟩ U), fun _ m _ => fieldAt_K ⟨F, _, g⟩ (l.frames m)⟩))

theorem exists_expr_fits (a : v.field A) (n : V ∈ 𝓝 (1 : G)) {ε : ℝ} (p : 0 < ε) : ∃ (n : ℕ) (T : Fin n → Frame Ω G P)
    (ψ : Fin n → Profile G) (R : Ω.Sub (Fin n × Unit ⊕ ι)), (∀ i, T i ∈ v.frames ∧ S.Fits (T i) (ψ i) ∧ tsupport (ψ i) ⊆ V) ∧ v.const R ∧
      dist A (R.relImage (Frame.block T ψ v.pt)) < ε :=
  let ⟨n, g, q, R, c, d⟩ := SubField.exists_expr_pi ((v.field_eq_tiny n 0).le a) p
  ⟨n, fun i => (q i).T.move (g i), fun i => (q i).ψ, R, fun i => ⟨v.move_mem (q i).mem _, (q i).fits.move _, (q i).small⟩, c, d⟩

theorem rk_block_inf_le {T : ι → Frame Ω G P} {ψ : ι → Profile G} (m : ∀ i, T i ∈ v.frames) (w : ∀ i, S.Wide (T i) (ψ i)) {X} (c : v.const X)
    (y) : rk (Frame.block T ψ v.pt ⊓ X) ≤ rk (Frame.block T ψ y ⊓ X) :=
  (tendsto_nhds_unique (v.tendsToType.tendsto_rk ((tracks_pi fun i => v.values_K (m i) (ψ i)).inf (v.values_const c)))
    (S.tendsto_rk_inf w X)).trans_le (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => rk_nonneg _⟩ y)

theorem specialises {I : Type*} {T : I → Frame Ω G P} {ψ : I → Profile G} (m : ∀ i, T i ∈ v.frames) (f : ∀ i, S.Fits (T i) (ψ i)) (y) :
    Specialises (.refl v.const) (fun i => (T i).K v.pt (ψ i)) fun i => (T i).K y (ψ i) :=
  .of_pi (fun i => by simp only [S.rk_K (f i)]) fun _ p g _ c =>
    v.rk_block_inf_le (fun a => v.move_mem (m (g a)) (p a)) (fun a => ((f (g a)).move _).toWide) c y

theorem sameType (h : v.Generic y) : SameType (.refl v.const) (v.kernels v.pt) (v.kernels y) := fun _ _ p g K c =>
  tendsto_nhds_unique (tendsToType ⟨_, y, h⟩ p g K c) (v.tendsToType p g K c)

theorem exists_emb (h : v.Generic y) : ∃ σ : PartialFieldEmb v.field Ω, (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, v.const X → σ X = X) ∧
    ∀ T ∈ v.frames, ∀ ψ, σ (T.K v.pt ψ) = T.K y ψ :=
  ⟨(v.sameType h).extend, (v.sameType h).extend_const, fun T m ψ => (v.sameType h).extend_gen (⟨T, m⟩, ψ)⟩

theorem le_K_sup_K {T T' A B} (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (w : S.Wide T A) (w' : S.Wide T' B) {X}
    (c : v.const X) (y) : X ≤ T.K v.pt A ⊔ T'.K v.pt B → X ≤ T.K y A ⊔ T'.K y B := by
  have i (x A B) : Indep (T.K x A) (T'.K x B) := On.indep (T.on_K ..) (T'.on_K ..) d
  have n : S.nhd ∈ 𝓝ˢ ((⊥ : Level G) : Set G) := (nhdsSet_singleton (x := (1 : G))).le S.nhd_mem
  have s {X X' Q : Ω.Sub Unit} (a : Indep X Q) (b : Indep X' Q) : X ⊓ X' ⊔ Q = (X ⊔ Q) ⊓ (X' ⊔ Q) := by simpa using inf_sup_pow a b
  have fits {T A φ} {g : G} (w : S.Wide T A) (s : tsupport (φ : Profile G) ⊆ S.nhd) (l : g • φ ≤ A) : S.Fits (T.translate g) φ :=
    ⟨S.translate_mem w.mem g, s, (mul_le_mul_of_nonneg_left (by simpa using Divisor.peak_mono l) S.bound_pos.le).trans w.wide⟩
  refine profile_induction (p := fun A => X ≤ T.K v.pt A ⊔ T'.K v.pt B → X ≤ T.K y A ⊔ T'.K y B) n (fun _ _ a b => ?_) (fun g φ _ a l => ?_)
    Level.bot_fixes
  · rw [T.K_sup, T.K_sup, s (i ..) (i ..), s (i ..) (i ..), le_inf_iff, le_inf_iff]; exact And.imp a b
  refine profile_induction (p := fun B => X ≤ T.K v.pt (g • φ) ⊔ T'.K v.pt B → X ≤ T.K y (g • φ) ⊔ T'.K y B) n (fun _ _ => ?_)
    (fun h χ _ b k o => ?_) Level.bot_fixes
  · simp only [sup_comm (T.K v.pt (g • φ)), sup_comm (T.K y (g • φ))]
    rw [T'.K_sup, T'.K_sup, s (i ..).symm (i ..).symm, s (i ..).symm (i ..).symm, le_inf_iff, le_inf_iff]; exact And.imp
  have z := v.specialises (T := fun b => cond b (T'.translate h) (T.translate g)) (ψ := fun b => cond b χ φ)
    (Bool.forall_bool.2 ⟨v.translate_mem m g, v.translate_mem m' h⟩) (Bool.forall_bool.2 ⟨fits w a l, fits w' b k⟩) y
  exact le_sup_of_specialises z false true (i v.pt (g • φ) (h • χ)) (i y (g • φ) (h • χ)) c o

theorem le_D_iff {T T' ψ} (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (f : S.Fits T ψ) (f' : S.Fits T' ψ) {X}
    (c : v.const X) : X ≤ T.D T' ψ ↔ ∀ A B, InGraphs ψ A B → X ≤ T.box T' v.pt A B := by
  refine ⟨fun h => (Frame.le_D.1 h).2 _, fun h => ?_⟩
  have l := (h 0 0 (by simp [InGraphs])).trans (T.box_le ..)
  have e (x A B) : T.box T' x A B = (T.K x A ⊔ T'.K x B) ⊓ (T.space ⊓ T'.space) := by
    rw [← inf_assoc, sup_inf_assoc_of_le _ (T.K_le ..), sup_comm, sup_inf_assoc_of_le _ (inf_le_of_left_le (T'.K_le ..)), sup_comm,
      inf_comm _ T.space, Frame.box]
  refine Frame.le_D.2 ⟨l, fun y A B i => ?_⟩
  rw [e]; refine le_inf ?_ l
  obtain rfl | a := eq_or_ne A 0
  · exact le_sup_of_le_left ((T.K_zero y).symm ▸ l.trans inf_le_left)
  obtain rfl | b := eq_or_ne B 0
  · exact le_sup_of_le_right ((T'.K_zero y).symm ▸ l.trans inf_le_right)
  have peak {ψ A B : Profile G} (i : InGraphs ψ A B) (a : A ≠ 0) : S.bound * B.peak ≤ S.bound * ψ.peak := by
    obtain ⟨u, a⟩ := DFunLike.ne_iff.1 a
    refine mul_le_mul_of_nonneg_left (Divisor.peak_le.2 fun w => (le_or_gt (B w) 0).elim (·.trans ψ.peak_nonneg) fun b => ?_) S.bound_pos.le
    linarith [i u w (Divisor.apply_pos.2 a) b, A.nonneg u, ψ.le_peak (w * u⁻¹)]
  exact v.le_K_sup_K m m' d ⟨f.mem, (peak (inGraphs_star.2 i) b).trans (by simpa using f.wide)⟩ ⟨f'.mem, (peak i a).trans f'.wide⟩ c y
    (((h A B i).trans_eq (e ..)).trans inf_le_left)

end Var
end Surface
end SteinbergRankThree
