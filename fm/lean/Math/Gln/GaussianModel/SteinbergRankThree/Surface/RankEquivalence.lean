import Gln.GaussianModel.SteinbergRankThree.Surface.RankEquivalence.EqualRanks
import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Ideals
import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Transport
namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Maass Finset SteinbergRankThree.Frame

variable {Ω Ω' Ω'' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] [Tensor Ω''] [Complete Ω''] {G : HaarGroup} {P P' P'' A : Type}
  [MulAction G P] [MulAction G P'] [MulAction G P''] {x : A → P} {y : A → P'} {z : A → P''} {S : Surface Ω G P} {S' : Surface Ω' G P'}
  {S'' : Surface Ω'' G P''} {F : S.Ground} {F' : S'.Ground}

structure LikeAt (S' : Surface Ω' G P') (S : Surface Ω G P) (y : A → P') (x : A → P) : Prop where
  bound_eq : S'.bound = S.bound
  nhd_eq : S'.nhd = S.nhd
  exists_mirror {I : Type} [Fintype I] (U : I → Frame Ω' G P') : (∀ i, U i ∈ S'.frames) → (Pairwise fun i j => Disjoint (U i).sites (U j).sites) →
    ∃ T, (∀ i, T i ∈ S.frames) ∧ Mirror S.bound x y T U

abbrev Like (S' : Surface Ω' G P') (S : Surface Ω G P) : Prop := S'.LikeAt S Empty.elim Empty.elim

namespace LikeAt

theorem refl (S : Surface Ω G P) (x : A → P) : S.LikeAt S x x := ⟨rfl, rfl, fun T m d => ⟨T, m, .refl d⟩⟩

theorem trans (k : S''.LikeAt S' z y) (h : S'.LikeAt S y x) : S''.LikeAt S z x := by
  refine ⟨k.bound_eq.trans h.bound_eq, k.nhd_eq.trans h.nhd_eq, fun V m d => ?_⟩
  obtain ⟨U, m, q⟩ := k.exists_mirror V m d
  obtain ⟨T, m, p⟩ := h.exists_mirror U m q.sites
  exact ⟨T, m, p.trans (h.bound_eq ▸ q)⟩

theorem comp (h : S'.LikeAt S y x) {A' : Type} (c : A' → A) : S'.LikeAt S (y ∘ c) (x ∘ c) :=
  ⟨h.bound_eq, h.nhd_eq, fun U m d => (h.exists_mirror U m d).imp fun _ => .imp_right (·.comp c)⟩

theorem like (h : S'.LikeAt S y x) : S'.Like S := by unfold Like; convert h.comp Empty.elim

end LikeAt

theorem Like.refl (S : Surface Ω G P) : S.Like S := LikeAt.refl ..
theorem Like.trans (k : S''.Like S') (h : S'.Like S) : S''.Like S := LikeAt.trans k h

namespace Ground.Hom
variable (f : F.Hom F') (b : S'.bound = S.bound) (n : S'.nhd = S.nhd)
include b n

theorem target_likeAt (l : S'.frames ⊆ f.frame '' F.frames) (r : ∀ a, F.Rational (x a))
    (k : ∀ a, ∀ T ∈ F.frames, ∀ ψ, f.emb (T.K (x a) ψ) = (f.frame T).K (y a) ψ) : S'.LikeAt S y x := by
  refine ⟨b, n, fun U u d => ?_⟩
  choose T m e using fun i => l (u i)
  obtain rfl := funext e
  exact ⟨T, fun i => F.subset (m i), .of_hom f r k m (by simpa only [f.sites_eq (m _)] using d)⟩

theorem source_likeAt (l : S.frames ⊆ F.frames) (r : ∀ a, F.Rational (x a))
    (k : ∀ a, ∀ T ∈ F.frames, ∀ ψ, f.emb (T.K (x a) ψ) = (f.frame T).K (y a) ψ) : S.LikeAt S' x y := by
  refine ⟨b.symm, n.symm, fun T m d => ?_⟩
  replace m i := l (m i)
  exact ⟨_, fun i => F'.subset (f.mem (m i)), b ▸ (Mirror.of_hom f r k m d).symm (by simpa only [f.sites_eq (m _)])⟩

theorem target_like (l : S'.frames ⊆ f.frame '' F.frames) : S'.Like S := f.target_likeAt b n l (·.elim) (·.elim)

include f in
theorem source_like (l : S.frames ⊆ F.frames) : S.Like S' := f.source_likeAt b n l (·.elim) (·.elim)

end Ground.Hom

section
variable [IsRich Ω] (e : S.Ext S')

theorem Ext.target_likeAt (l : S'.frames ⊆ e.frame '' S.frames) (x : A → P) : S'.LikeAt S (e.pt ∘ x) x :=
  (e.toHom S.ground).target_likeAt e.bound_eq e.nhd_eq l (fun _ _ _ _ => trivial) fun _ _ m _ => (e.K_eq m ..).symm

theorem Ext.source_likeAt (x : A → P) : S.LikeAt S' x (e.pt ∘ x) :=
  (e.toHom S.ground).source_likeAt e.bound_eq e.nhd_eq le_rfl (fun _ _ _ _ => trivial) fun _ _ m _ => (e.K_eq m ..).symm

theorem Ext.target_like (l : S'.frames ⊆ e.frame '' S.frames) : S'.Like S := (e.target_likeAt l id).like
theorem Ext.source_like (e : S.Ext S') : S.Like S' := (e.source_likeAt id).like

variable (S)

theorem full_likeAt (x : A → P) : S.full.LikeAt S x x :=
  ⟨rfl, rfl, fun _ m d => (S.exists_originals m d Set.countable_empty (by simp)).imp fun _ => .imp_right .of_copies⟩

theorem full_like : S.full.Like S := S.full_likeAt _
theorem like_full : S.Like S.full := (Ext.ofFull S).source_like

end

namespace LikeAt
open CoordinateGeneration

theorem passes (h : S'.LikeAt S y x) : Passes S.frames S'.frames .univ S.bound := fun U m d => by
  obtain ⟨T, m, k⟩ := h.exists_mirror U m d
  have p {X Y} (a : Alike T U .univ S.bound X Y) : Parallel S.bound x y T U X Y :=
    a.rec .space (fun i j _ _ w n => .D n (w i) (w j)) (fun _ _ => .inf) fun _ _ => .sup
  exact ⟨T, fun i => ⟨m i, (k.width i).symm⟩, k.sites, fun a b _ l => k.le l (by simpa [joint]) (p a) (p b)⟩

theorem ideals (h : S'.LikeAt S y x) : S.Ideals → S'.Ideals := Passes.ideals h.passes Filter.univ_mem S.bound_pos.le

theorem isolates (h : S'.LikeAt S y x) {m j a E w} {t : Fin m → Test G} (k : Isolates t S.frames (x a) E j w)
    (l : ∀ s > (0 : ℝ), ∀ i, S.bound * (s • (t i).profile).peak ≤ s * w ∧ S.bound * (s • (t i).profile).peak ≤ s * (t i).width) :
    Isolates t S'.frames (y a) E j w := isolates_iff.2 fun s p U m d e c => by
  obtain ⟨T, m, r⟩ := h.exists_mirror U m d
  refine r.le (isolates_iff.1 k s p T m r.sites (by simpa only [r.width]) (by rwa [r.width])) (Lin.Sub.pow_mono ?_) ?_ ?_
  · exact inf_le_left.trans fun _ => by simp +contextual [Option.forall]
  all_goals parallel_expr <;> rw [Divisor.peak_about]
  exacts [(l s p _).1.trans c, (l s p _).2.trans (e (.inr _)).ge]

theorem hasUniformTests_of_likeAt [MulAction G A] {x : A →[G] P} {y : A →[G] P'} (h : S'.LikeAt S y x) {H} (k : HasUniformTests S.frames H (Set.range x)) :
    HasUniformTests S'.frames H (Set.range y) := fun W => by
  obtain ⟨m, t, E, w, C, b, c, l, k⟩ := k.wide S.bound W
  refine ⟨m, t, E, w, C, b, c, Set.forall_mem_range.2 fun a => (k _ ⟨a, rfl⟩).imp fun _ => .imp_right fun k => ?_⟩
  rw [← map_smul] at k ⊢
  exact h.isolates k l

end LikeAt
end SteinbergRankThree.Surface
