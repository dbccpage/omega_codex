import Gln.GaussianModel.SteinbergRankThree.Surface.RationalFrames.RationalityCriterion
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.GroundFieldEmbeddings
noncomputable section
namespace SteinbergRankThree.Surface.Ext
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] {G : HaarGroup} {P₀ P : Type} [MulAction G P₀] [MulAction G P]
  {S₀ : Surface K G P₀} {S : Surface Ω G P} (e : S₀.Ext S) {v : S.Var} {T T' : Frame Ω G P} {U U' : Frame K G P₀} {ψ : Profile G}

variable (T U) in
structure Restricts : Prop where
  width : U.width = T.width
  sites : U.sites = T.sites
  space : e.emb U.space = T.space
  K (x ψ) : e.emb (U.K x ψ) = T.K (e.pt x) ψ

variable (v) in
structure Faithful : Prop where
  const_eq : v.const = e.emb.range
  frames_eq : S.frames = e.frame '' S₀.frames
  isCopy {U U' : Frame K G P₀} : (U.map e.emb).IsCopy (U'.map e.emb) → U.IsCopy U'

abbrev _root_.SteinbergRankThree.Surface.Var.Defines (v : S.Var) (T : Frame Ω G P) : Prop := ∀ ψ, v.Values (T.K v.pt ψ) (T.K · ψ)

variable {e}

theorem exists_restricts (s : e.emb.range T.space) (k : ∀ ψ x, e.emb.range (T.K (e.pt x) ψ)) : ∃ U, e.Restricts T U := by
  obtain ⟨X, -, a : e.emb X = _⟩ := s
  obtain ⟨Y, b⟩ : ∃ Y : P₀ → Profile G → K.Sub Unit, ∀ x ψ, e.emb (Y x ψ) = T.K (e.pt x) ψ := ⟨_, fun x ψ => e.emb.apply_invOn (k ψ x)⟩
  exact ⟨⟨X, Y, _, _, _, T.width_pos, T.unit_pos, T.countable, e.emb.on_iff.1 (a ▸ T.on_space), fun x ψ => e.emb.on_iff.1 (b x ψ ▸ T.on_K _ ψ),
    by rw [← e.emb.rk_eq, a, T.rk_space], fun x => e.emb.eq_iff.1 (by rw [a, b, T.K_zero]),
    fun x _ _ => e.emb.eq_iff.1 (by rw [e.emb.map_inf, b, b, b, T.K_sup]), fun _ _ _ => e.emb.eq_iff.1 (by rw [b, b, map_smul, T.K_smul]),
    fun x _ _ l => by rw [← e.emb.excess_hom_eq, b, b]; exact T.exc_le _ l⟩, rfl, rfl, a, b⟩

namespace Restricts
variable (h : e.Restricts T U)
include h

theorem translate (g) : e.Restricts (T.translate g) (U.translate g) := ⟨h.width, h.sites, h.space, fun _ _ => h.K ..⟩

theorem move (g) : e.Restricts (T.move g) (U.move g) := ⟨h.width, by simp [h.sites], by simp [← h.space], by simp [← h.K]⟩

theorem unique (k : e.Restricts T U') : U = U' := by
  have s := e.emb.eq_iff.1 (h.space.trans k.space.symm)
  have w := h.width.trans k.width.symm
  exact Frame.ext s (funext₂ fun _ _ => e.emb.eq_iff.1 ((h.K ..).trans (k.K ..).symm)) w
    (by simpa [s, w, U'.rk_space, U'.width_pos.ne'] using U.rk_space.symm) (h.sites.trans k.sites.symm)

theorem D [IsRich Ω] (k : e.Restricts T' U') (f : S.full.Fits T ψ) (f' : S.full.Fits T' ψ) (d : Disjoint T.sites T'.sites)
    (c : e.emb.range (T.D T' ψ)) : e.emb (U.D U' ψ) = T.D T' ψ := by
  have box (x A B) : e.emb (U.box U' x A B) = T.box T' (e.pt x) A B := by simp [Frame.box, h.K, k.K, h.space, k.space]
  obtain ⟨X, -, c : e.emb X = _⟩ := c
  refine (le_D_of_dense (l := S₀.generic.map e.pt) ((ofFull S).comp e).tendsto_generic f f' d fun A B i ε p => eventually_map.2 (.of_forall fun x => ?_)).antisymm
    (c ▸ e.emb.mono (Frame.le_D.2 ⟨e.emb.le_iff.1 ?_, fun x A B i => e.emb.le_iff.1 ?_⟩))
  · exact (excess_eq_zero₂.2 (box x A B ▸ e.emb.mono (U.D_le_box U' x i))).trans_le p.le
  · rw [c, e.emb.map_inf, h.space, k.space]; exact inf_le_left
  · rw [c, box]; exact T.D_le_box T' _ i

end Restricts

namespace Faithful
variable [IsRich Ω] (h : e.Faithful v)
include h

theorem nearlyIn {A : Ω.Sub Unit} {Y} (a : v.Values A Y) : NearlyIn v.const (S₀.generic.map e.pt) Y := fun ε p => by
  obtain ⟨n, T, ψ, R, m, c, -, d⟩ := v.exists_expr_values a p
  refine eventually_map.2 ((e.tendsto_generic.eventually d).mono fun x d => ⟨_, v.const.toClass.relImage c (v.const.toClass.pi fun i => ?_), d.le⟩)
  obtain ⟨U, u, r⟩ := h.frames_eq.le (m i).2.mem
  rw [← r, e.K_eq u]; exact h.const_eq.ge (e.emb.range_self _)

theorem const_D (a : v.Defines T) (b : v.Defines T') (f : S.full.Fits T ψ) (f' : S.full.Fits T' ψ) (d : Disjoint T.sites T'.sites) :
    v.const (T.D T' ψ) :=
  D_mem_of_nearlyIn (l := S₀.generic.map e.pt) ((ofFull S).comp e).tendsto_generic f f' d fun A B _ => by
    simpa only [Frame.K_zero, Frame.box] using h.nearlyIn (((a A).inf (b 0)).sup ((a 0).inf (b B)))

theorem const_K (m : T ∈ S.full.frames) (a : v.Defines T) (c : v.const T.space) : ∀ ψ x, v.const (T.K (e.pt x) ψ) := by
  refine cell_induction univ_mem S.nhd_mem (by simp [T.K_zero, c]) (fun _ _ a b x => T.K_sup .. ▸ v.const.inf (a x) (b x)) fun ψ u s _ x => ?_
  obtain ⟨W, n, f, -, d⟩ := v.exists_fits_off T.countable s 0
  obtain ⟨g, k, -⟩ := exists_copies (ℕ × ℕ) T.countable W.countable Set.countable_empty d.symm
  have f' : S.full.Fits W ψ := (ofFull S).fits f
  rw [← T.K_smul, ← map_smul]
  refine (v.const.closed _).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨α, near, o, o'⟩ := ((Generation.dist_core m f' k p).and ((S.full.thin_fits m).and (S.full.thin_fits f'.mem))).exists
  obtain ⟨i, near⟩ := near.exists
  refine ⟨_, Generation.core_mem (v.const.toClass.sup (h.const_D a (v.values_K n) o o' d.symm) (v.const.inf c ?_)) i, near _⟩
  obtain ⟨U, u, rfl⟩ := h.frames_eq.le f.mem
  rw [e.K_eq u]; exact h.const_eq.ge (e.emb.range_self _)

theorem exists_frame (full : S₀.IsFull) (m : T ∈ S.full.frames) (a : v.Defines T) (c : v.const T.space) : ∃ U ∈ S₀.frames, e.Restricts T U := by
  obtain ⟨U, r⟩ := exists_restricts (h.const_eq.le c) fun ψ x => h.const_eq.le (h.const_K m a c ψ x)
  obtain ⟨_, m, k⟩ := m
  obtain ⟨W, n, rfl⟩ := h.frames_eq.le m
  exact ⟨U, full W n U (h.isCopy (k.relabel (r.width.trans (k.width.trans (e.width_eq n))) (e.space_eq n).symm r.space
    fun x ψ => ⟨e.pt x, ψ, (e.K_eq n x ψ).symm, r.K x ψ⟩)), r⟩

theorem exists_hom [IsRich K] {Ω' : Lin} [Tensor Ω'] [Complete Ω'] {P' : Type} [MulAction G P'] {S' : Surface Ω' G P'} {F : S'.Ground}
    (full : S₀.IsFull) (f : F.Hom S.full.ground) (b : S'.bound = S.bound) (n : S'.nhd = S.nhd) (l : f.emb.range ≤ v.const)
    (a : ∀ T ∈ F.frames, v.Defines (f.frame T)) : ∃ g : F.Hom S₀.ground,
      (∀ {ι : Type} [Finite ι] {X : Ω'.Sub ι}, F.const X → e.emb (g.emb X) = f.emb X) ∧ ∀ T ∈ F.frames, e.Restricts (f.frame T) (g.frame T) := by
  have : Nonempty (Frame K G P₀) := (S₀.exists_frame one_pos).nonempty
  have c {ι : Type} [Finite ι] {X : Ω'.Sub ι} (c : F.const X) := h.const_eq.le (l (f.emb.range_self c))
  choose! U mem r using fun T (m : T ∈ F.frames) => h.exists_frame full (f.mem m) (a T m) (f.map_space m ▸ h.const_eq.ge (c (F.const_space m)))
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

end Faithful
end SteinbergRankThree.Surface.Ext
