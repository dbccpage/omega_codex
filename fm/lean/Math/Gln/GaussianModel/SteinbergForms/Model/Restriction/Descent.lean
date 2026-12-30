import Gln.GaussianModel.SteinbergForms.Model.Restriction.Variety
import Gln.GaussianModel.SteinbergForms.Variety.Faithful

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass

variable {K Ω : Lin} [Tensor K] [Tensor Ω] {H G : DimGroup} {P₀ P : Type} [MulAction G P₀] [MulAction G P]

namespace OpenHom
variable (f : OpenHom H G)

theorem frame_injective : Function.Injective (f.frame (Ω := Ω) (P := P)) := fun T U e => by
  refine Frame.ext congr(($e).space) (funext₂ fun x ψ => ?_) congr(($e).width) congr(($e).unit) congr(($e).sites)
  obtain ⟨s, c⟩ := ψ.isCompact_supp.elim_finite_subcover (fun g : G => (· * g⁻¹) ⁻¹' Set.range f) (fun _ => f.isOpenEmbedding.2.preimage (continuous_mul_const _))
    fun g _ => Set.mem_iUnion.2 ⟨g, 1, by simp⟩
  have k : ψ = s.sup fun g => (f.push (f.pull (ψ.about g⁻¹))).about g := Cell.ext fun u a => by
    simp only [Cell.mem_finsetSup, Cell.mem_about, mem_push, mem_pull]
    refine ⟨fun m => ?_, fun ⟨g, _, v, m, e⟩ => by simpa [e] using m⟩
    obtain ⟨g, i, v, e⟩ := Set.mem_iUnion₂.1 (c (Cell.mem_supp m))
    exact ⟨g, i, v, by simpa [e], e⟩
  have (x : P) (ψ : Cell H) : T.K x (f.push ψ) = U.K x (f.push ψ) := congr(($e).K (f.pt.symm x) ψ)
  rw [k]; simp only [Frame.K_finsetSup, ← Frame.K_smul, this, show T.space = U.space from congr(($e).space)]

theorem frame_isCopy {T U : Frame Ω G P} (h : T.IsCopy U) : (f.frame T).IsCopy (f.frame U) :=
  ⟨h.width, fun n x ψ => h.near n (fun i => f.pt (x i)) fun i => f.push (ψ i)⟩

variable [Complete K] [Complete Ω] {S₀ : Variety K G P₀} {S : Variety Ω G P}

theorem exists_ext (e : S₀.Ext S) (n₀ n) : ∃ e' : (f.variety S₀ n₀).Ext (f.variety S n), e'.emb = e.emb ∧ ∀ T, e'.frame (f.frame T) = f.frame (e.frame T) := by
  have : Nonempty (Frame K G P₀) := (S₀.exists_frame Width.pos_one).nonempty
  obtain ⟨r, h⟩ := (f.frame_injective (Ω := K) (P := P₀)).hasLeftInverse
  refine ⟨⟨e.emb, ⟨fun x => f.pt.symm (e.pt (f.pt x)), fun g x => map_smul e.pt (f g) (f.pt x)⟩, fun T => f.frame (e.frame (r T)), e.bound_eq,
    congrArg (f ⁻¹' ·) e.nhd_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, fun T => congrArg (fun T => f.frame (e.frame T)) (h T)⟩
  iterate 7 (rintro _ ⟨T, m, rfl⟩; rw [h]; rotate_left)
  · rintro _ _ ⟨T, m, rfl⟩ ⟨U, k, rfl⟩ d ψ; rw [h, h, frame_D, frame_D, e.D_eq m k d]
  exacts [⟨_, e.mem m, rfl⟩, e.width_eq m, e.sites_eq m, fun g => by rw [frame_translate, h, frame_translate, e.frame_translate m],
    fun g => congrArg f.frame ((congrArg e.frame (h (T.move g))).trans (e.frame_move m g)), e.space_eq m, fun _ _ => e.K_eq m ..]

end OpenHom

namespace Variety.Ext.Faithful
variable [Complete K] [Complete Ω] [IsRich Ω] {S₀ S₁ : Variety K G P₀} {S : Variety Ω G P} {e : S₀.Ext S} {v : S.Var} {T : Frame Ω G P} (h : e.Faithful v)
include h

theorem exists_copy (full : ∀ W ∈ S₀.frames, ∀ U, W.IsCopy U → U ∈ S₁.frames) (m : T ∈ S.full.frames) (a : v.Defines T) (c : v.const T.space) :
    ∃ U ∈ S₁.frames, e.Restricts T U := by
  obtain ⟨U, r⟩ := exists_restricts (h.const_eq.le c) fun ψ x => h.const_eq.le (h.const_K m a c ψ x)
  obtain ⟨_, m, k⟩ := m
  obtain ⟨W, n, rfl⟩ := h.frames_eq.le m
  exact ⟨U, full W n U (h.isCopy (k.relabel (r.width.trans (k.width.trans (e.width_eq n))) (e.space_eq n).symm r.space
    fun x ψ => ⟨e.pt x, ψ, (e.K_eq n x ψ).symm, r.K x ψ⟩)), r⟩

theorem exists_hom_copies [IsRich K] {Ω' : Lin} [Tensor Ω'] [Complete Ω'] {P' : Type} [MulAction G P'] {S' : Variety Ω' G P'} {F : S'.Ground}
    (full : ∀ W ∈ S₀.frames, ∀ U, W.IsCopy U → U ∈ S₁.frames) (f : F.Hom S.full.ground) (b : S'.bound = S.bound) (n : S'.nhd = S.nhd) (l : f.emb.range ≤ v.const)
    (a : ∀ T ∈ F.frames, v.Defines (f.frame T)) : ∃ g : F.Hom S₁.ground,
      (∀ {ι : Type} [Finite ι] {X : Ω'.Sub ι}, F.const X → e.emb (g.emb X) = f.emb X) ∧ ∀ T ∈ F.frames, e.Restricts (f.frame T) (g.frame T) := by
  have : Nonempty (Frame K G P₀) := (S₀.exists_frame Width.pos_one).nonempty
  have c {ι : Type} [Finite ι] {X : Ω'.Sub ι} (c : F.const X) := h.const_eq.le (l (f.emb.range_self c))
  choose! U mem r using fun T (m : T ∈ F.frames) => h.exists_copy full (f.mem m) (a T m) (f.map_space m ▸ h.const_eq.ge (c (F.const_space m)))
  let j : PartialFieldEmb F.const K := ⟨e.emb.invOn.toPartialRankEmbedding.comp f.emb.toPartialRankEmbedding fun _ _ _ => c, fun g _ x =>
    (congrArg _ (f.emb.map_perm g x)).trans (e.emb.invOn.map_perm g (c x))⟩
  have i {ι : Type} [Finite ι] {X : Ω'.Sub ι} (x : F.const X) : e.emb (j X) = f.emb X := e.emb.apply_invOn (c x)
  have fits {T ψ} (m : T ∈ F.frames) (k : S'.Fits T ψ) : S.full.Fits (f.frame T) ψ :=
    ⟨f.mem m, k.small.trans n.le, by simpa [f.width_eq m, b] using k.wide⟩
  refine ⟨⟨j, U, fun _ => trivial, mem _, fun m => (r _ m).width.trans (f.width_eq m), fun m => (r _ m).sites.trans (f.sites_eq m),
    fun m g => (r _ (F.translate_mem m g)).unique (f.frame_translate m g ▸ (r _ m).translate g),
    fun m g => (r _ (F.move_mem m g)).unique (f.frame_move m g ▸ (r _ m).move g),
    fun m => e.emb.eq_iff.1 (by rw [i (F.const_space m), f.map_space m, (r _ m).space]), fun m m' d k k' => e.emb.eq_iff.1 ?_⟩, i, r⟩
  have x := F.const_D m m' d k k'
  have y := f.map_D m m' d k k'
  rw [Scaling.one_app] at y ⊢
  rw [i x, y, (r _ m).D (r _ m') (fits m k) (fits m' k') ((f.disjoint m m').2 d) (y ▸ c x)]

end Variety.Ext.Faithful
end SteinbergForms
