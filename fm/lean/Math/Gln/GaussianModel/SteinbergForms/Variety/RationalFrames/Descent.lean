import Gln.GaussianModel.SteinbergForms.Variety.RationalFrames.Restriction
import Gln.GaussianModel.SteinbergForms.Variety.Extension.Embeddings
import Gln.GaussianModel.SteinbergForms.Variety.Extension.ChangeOfConstants
noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω Ω₀ : Lin} [Tensor Ω] [Tensor Ω₀] {G : DimGroup} {P ι : Type} [MulAction G P] [Finite ι] {Q : SubMulAction G P} {j : SitedFieldEmbedding Ω₀ Ω}
  {T T' : Frame Ω G P} {U U' : Frame Ω₀ G Q} {ψ : Cell G}

theorem Frame.exists_map_eq [Complete Ω₀] (T : Frame Ω G P) (s : j.range T.space) (k : ∀ x ψ, j.range (T.K x ψ)) : ∃ U : Frame Ω₀ G P, U.map j = T := by
  have r {X : Ω.Sub Unit} (h : j.range X) : ∃ Y, j Y = X := h.imp fun _ => And.right
  obtain ⟨X, a⟩ := r s
  choose K b using fun x ψ => r (k x ψ)
  exact ⟨⟨X, K, _, _, _, T.width_pos, T.unit_pos, T.countable, j.on_iff.1 (a ▸ T.on_space), fun x ψ => j.on_iff.1 (b x ψ ▸ T.on_K x ψ),
    by rw [← j.rk_eq, a, T.rk_space], fun x => j.eq_iff.1 (by rw [a, b, T.K_zero]),
    fun x _ _ => j.eq_iff.1 (by rw [j.map_inf, b, b, b, T.K_sup]), fun _ _ _ => j.eq_iff.1 (by rw [b, b, T.K_smul]),
    fun x _ _ l => by rw [← j.excess_hom_eq, b, b]; exact T.exc_le x l⟩, Frame.ext a (funext₂ b) rfl rfl rfl⟩

variable (j U T) in
structure Frame.Under : Prop where
  eq : U.map j = T.restrict Q

namespace Frame.Under

theorem block {T : ι → Frame Ω G P} {U : ι → Frame Ω₀ G Q} (h : ∀ i, Under j (T i) (U i)) (ψ x) : j (block U ψ x) = block T ψ x.1 := by
  have (i) (ψ) : j ((U i).K x ψ) = (T i).K x ψ := congr($((h i).eq).K x ψ)
  simp [Frame.block, this]

variable (h : Under j T U)
include h

theorem space : j U.space = T.space := congr($(h.eq).space)
theorem K (x ψ) : j (U.K x ψ) = T.K x ψ := congr($(h.eq).K x ψ)
theorem width : U.width = T.width := congr($(h.eq).width)
theorem sites : U.sites = T.sites := congr($(h.eq).sites)
theorem translate (g) : Under j (T.translate g) (U.translate g) := ⟨congr($(h.eq).translate g)⟩
theorem move (g) : Under j (T.move g) (U.move g) := ⟨(map_move ..).trans congr($(h.eq).move g)⟩
theorem unique (k : Under j T U') : U = U' := map_injective j (h.eq.trans k.eq.symm)

end Frame.Under

namespace Variety
variable [Complete Ω] [Complete Ω₀] {S : Variety Ω G P} {S₀ : Variety Ω₀ G Q} {F : S.Ground}

structure Under (j : SitedFieldEmbedding Ω₀ Ω) (S₀ : Variety Ω₀ G Q) (F : S.Ground) : Prop where
  bound_eq : S₀.bound = S.bound
  nhd_eq : S₀.nhd = S.nhd
  dense : ∃ᶠ x in S.generic, x ∈ Q
  const_le : F.const ≤ j.range
  up {U : _} : U ∈ S₀.frames → ∃ T ∈ F.frames, Frame.Under j T U
  down {T : _} : T ∈ F.frames → ∃ U ∈ S₀.frames, Frame.Under j T U

theorem Ground.exists_under [IsRich Ω] (j : SitedFieldEmbedding Ω₀ Ω) (q : ∃ᶠ x in S.generic, x ∈ Q)
    (l : ∀ x ∈ Q, F.adjoin x ≤ j.range) : ∃ S₀ : Variety Ω₀ G Q, Under j S₀ F := by
  have k : F.const ≤ j.range := have ⟨x, m⟩ := q.exists; (F.const_le_adjoin x).trans (l x m)
  have d {T} (m : T ∈ F.frames) := (T.restrict Q).exists_map_eq (k (F.const_space m)) fun x ψ => l x x.2 (F.adjoin_K m x ψ)
  obtain ⟨S₁, a, b, e⟩ := F.exists_restrict q
  obtain ⟨S₀, a', b', f⟩ := S₁.exists_transfer j (.id _) (Set.image_preimage_eq_of_subset (e.trans_subset (Set.image_subset_iff.2 fun _ => d))).symm
  replace f := f.trans (Set.image_id _)
  rw [e] at f
  exact ⟨S₀, a'.trans a, b'.trans b, q, k, fun m => have ⟨T, m, e⟩ := f.le m; ⟨T, m, ⟨e.symm⟩⟩,
    fun m => have ⟨U, e⟩ := d m; ⟨U, f.ge ⟨_, m, e.symm⟩, ⟨e⟩⟩⟩

namespace Under
variable (h : Under j S₀ F)
include h

theorem fits_iff (m : T ∈ F.frames) (n : U ∈ S₀.frames) (u : Frame.Under j T U) : S₀.Fits U ψ ↔ S.Fits T ψ :=
  ⟨fun f => ⟨F.subset m, h.nhd_eq ▸ f.small, h.bound_eq ▸ u.width ▸ f.wide⟩, fun f => ⟨n, h.nhd_eq ▸ f.small, h.bound_eq ▸ u.width ▸ f.wide⟩⟩

theorem comap_generic : S.generic.comap ((↑) : Q → P) ≤ S₀.generic := by
  conv_rhs => unfold generic
  simp only [le_iInf_iff, le_principal_iff]
  intro n U ψ f X ε p
  choose T m u using fun i => h.up (f i).mem
  refine ⟨_, mem_iInf_of_mem n <| mem_iInf_of_mem T <| mem_iInf_of_mem ψ <| mem_iInf_of_mem (fun i => (h.fits_iff (m i) (f i).mem (u i)).1 (f i)) <|
    mem_iInf_of_mem (j X) <| mem_iInf_of_mem ε <| mem_iInf_of_mem p (mem_principal_self _), fun x k y => ?_⟩
  simpa only [← Frame.Under.block u, Emb.excess_hom_eq] using k y

theorem frequently {p : Q → Prop} (k : ∃ᶠ x in S.generic, ∃ y : Q, y.1 = x ∧ p y) : ∃ᶠ y in S₀.generic, p y :=
  (frequently_comap.2 k).filter_mono h.comap_generic

variable [IsRich Ω]

theorem D (u : Frame.Under j T U) (u' : Frame.Under j T' U') (f : S.Fits T ψ) (f' : S.Fits T' ψ) (d : Disjoint T.sites T'.sites) :
    j (U.D U' ψ) = T.D T' ψ := by
  rw [← Frame.D_map, u.eq, u'.eq, D_restrict h.dense f f' d]

@[simps const frames] def ground : S₀.Ground where
  const := F.const.preimage j
  frames := S₀.frames
  rich := .of_image j <| by
    convert F.rich
    exact le_antisymm ((SubField.gc j).l_u_le _) fun _ _ X c => by obtain ⟨Y, -, rfl⟩ := h.const_le c; exact ⟨Y, c, rfl⟩
  subset := le_rfl
  exists_frame := S₀.exists_frame
  translate_mem := S₀.translate_mem
  move_mem := S₀.move_mem
  const_space n := have ⟨_, m, u⟩ := h.up n; SubField.preimage_apply.2 (u.space ▸ F.const_space m)
  const_D n n' d f f' := by
    obtain ⟨T, m, u⟩ := h.up n; obtain ⟨T', m', u'⟩ := h.up n'
    rw [h.fits_iff m n u] at f; rw [h.fits_iff m' n' u'] at f'; rw [u.sites, u'.sites] at d
    rw [SubField.preimage_apply, h.D u u' f f' d]; exact F.const_D m m' d f f'

theorem exists_up : ∃ f : h.ground.Hom F, f.emb = j.toPartialFieldEmb _ ∧ ∀ U ∈ S₀.frames, Frame.Under j (f.frame U) U := by
  have : Nonempty (Frame Ω G P) := (F.exists_frame Width.pos_one).nonempty
  choose! T m u using @h.up
  have e {U T'} (n : U ∈ S₀.frames) (k : T' ∈ F.frames) (v : Frame.Under j T' U) : @T U = T' :=
    restrict_injOn h.dense (F.subset (m n)) (F.subset k) ((u n).eq.symm.trans v.eq)
  exact ⟨⟨j.toPartialFieldEmb _, @T, id, m, fun n => by simp [(u n).width], fun n => (u n).sites.symm,
    fun n g => e (S₀.translate_mem n g) (F.translate_mem (m n) g) ((u n).translate g),
    fun n g => e (S₀.move_mem n g) (F.move_mem (m n) g) ((u n).move g), fun n => (u n).space,
    fun n n' d f f' => by
      rw [Scaling.one_app]
      exact h.D (u n) (u n') ((h.fits_iff (m n) n (u n)).1 f) ((h.fits_iff (m n') n' (u n')).1 f') ((u n).sites ▸ (u n').sites ▸ d)⟩, rfl, fun _ => u⟩

theorem exists_down : ∃ f : F.Hom h.ground, (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, F.const X → j (f.emb X) = X) ∧
    ∀ T ∈ F.frames, Frame.Under j T (f.frame T) := by
  have : Nonempty (Frame Ω₀ G Q) := (S₀.exists_frame Width.pos_one).nonempty
  choose! U n u using @h.down
  have e {ι : Type} [Finite ι] {X : Ω.Sub ι} (c : F.const X) : j (j.invOn.restrict h.const_le X) = X := j.apply_invOn (h.const_le c)
  exact ⟨⟨j.invOn.restrict h.const_le, @U, fun c => SubField.preimage_apply.2 ((e c).symm ▸ c), n, fun m => by simp [(u m).width], fun m => (u m).sites,
    fun m g => (u (F.translate_mem m g)).unique ((u m).translate g), fun m g => (u (F.move_mem m g)).unique ((u m).move g),
    fun m => j.eq_iff.1 ((e (F.const_space m)).trans (u m).space.symm),
    fun m m' d f f' => j.eq_iff.1 (by rw [e (F.const_D m m' d f f'), Scaling.one_app, h.D (u m) (u m') f f' d])⟩, e, fun _ => u⟩

theorem exists_hom {τ} (f : F.Hom F τ) : ∃ f₀ : h.ground.Hom h.ground τ,
    (∀ {ι : Type} [Finite ι] {X : Ω₀.Sub ι}, F.const (j X) → j (f₀.emb X) = f.emb (j X)) ∧
      ∀ U ∈ S₀.frames, ∃ T ∈ F.frames, Frame.Under j T U ∧ Frame.Under j (f.frame T) (f₀.frame U) := by
  obtain ⟨a, e, u⟩ := h.exists_up
  obtain ⟨b, k, d⟩ := h.exists_down
  refine ⟨b.comp (f.comp a h.bound_eq.ge (mul_one τ).symm) h.bound_eq.ge (one_mul τ).symm, fun c => ?_,
    fun U n => ⟨_, a.mem n, u U n, d _ (f.mem (a.mem n))⟩⟩
  rw [Ground.Hom.comp_emb, Ground.Hom.comp_emb, e]; exact k (f.const c)

theorem generic {x : Q} (g : F.Generic x) : h.ground.Generic x := Ground.generic_iff.2 fun n U ψ X f c y => by
  choose T m u using fun i => h.up (f i).1
  simpa only [← Frame.Under.block u, Emb.excess_hom_eq] using
    g.excess_block_le m (fun i => (h.fits_iff (m i) (f i).1 (u i)).1 (f i).2) (X := j X) c y

theorem adjoin_eq_top {x : Q} (l : j.range ≤ F.adjoin x) : h.ground.adjoin x = ⊤ := by
  have : F.adjoin x ≤ (h.ground.adjoin x).image j := F.adjoin_le.2
    ⟨fun _ _ X c => by obtain ⟨Y, -, rfl⟩ := h.const_le c; exact ⟨Y, h.ground.const_le_adjoin x c, rfl⟩,
      fun T m ψ => have ⟨U, n, u⟩ := h.down m; ⟨_, h.ground.adjoin_K n x ψ, u.K x ψ⟩⟩
  exact top_unique fun _ _ X _ => by simpa using this (l (j.range_self X))

end Under
end Variety
end SteinbergForms
