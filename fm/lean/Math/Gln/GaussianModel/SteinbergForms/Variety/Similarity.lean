import Gln.GaussianModel.SteinbergForms.Variety.Similarity.ExactRankLimits
import Gln.GaussianModel.SteinbergForms.Variety.Similarity.LimitAxioms
import Gln.GaussianModel.SteinbergForms.Variety.Extension.Embeddings
import Gln.GaussianModel.SteinbergForms.Variety.Extension.Basic

namespace SteinbergForms.Variety

open GaussianFoundations GaussianFoundations.Galois Maass Finset SteinbergForms.Frame

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : DimGroup} {P P' A : Type} [MulAction G P] [MulAction G P'] {x : A → P}
  {y : A → P'} {S : Variety Ω G P} {S' : Variety Ω' G P'} {F : S.Ground} {F' : S'.Ground}

namespace Ground.Hom

variable (f : F.Hom F') (b : S'.bound = S.bound) (n : S'.nhd = S.nhd)

private theorem linked_D {T T' ψ} (m : T ∈ F.frames) (m' : T' ∈ F.frames) (d : Disjoint T.sites T'.sites) (w : S.bound • Cell.peak ψ ≤ T.width)
    (w' : S.bound • ψ.peak ≤ T'.width) : Linked (.refl _) f.emb (T.D T' ψ) ((f.frame T).D (f.frame T') ψ) := by
  simpa [Linked] using f.map_D_wide m m' d ⟨F.subset m, w⟩ ⟨F.subset m', w'⟩

include b n

theorem target_likeAt (l : S'.frames ⊆ f.frame '' F.frames) (r : ∀ a, F.Rational (x a))
    (k : ∀ a, ∀ T ∈ F.frames, ∀ ψ, f.emb (T.K (x a) ψ) = (f.frame T).K (y a) ψ) : S'.LikeAt S y x := by
  refine ⟨fun {_ _ U} u => ?_⟩
  choose T m e using fun i => l (u.mem i)
  obtain rfl := funext e
  have t : S.IsFamily T := ⟨fun i => F.subset (m i), by simpa only [f.sites_eq (m _)] using u.sites⟩
  obtain ⟨M, p⟩ := Frames.exists_mirror_of_linked (U := fun i => f.frame (T i)) (.refl _) f.emb b n Width.pos_one t (by simp [f.width_eq (m _)])
    (fun i => ⟨_, F.const_space (m i), rfl, f.map_space (m i)⟩) fun d => by simpa [b, f.width_eq (m _)] using f.linked_D (m _) (m _) (t.sites d)
  exact ⟨_, M, fun a => p _ _ fun i ψ => ⟨_, r a _ (m i) ψ, by simp, k a _ (m i) ψ⟩⟩

theorem source_likeAt (l : S.frames ⊆ F.frames) (r : ∀ a, F.Rational (x a))
    (k : ∀ a, ∀ T ∈ F.frames, ∀ ψ, f.emb (T.K (x a) ψ) = (f.frame T).K (y a) ψ) : S.LikeAt S' x y := by
  refine ⟨fun {_ _ T} t => ?_⟩
  have m (i) := l (t.mem i)
  have u : S'.IsFamily fun i => f.frame (T i) := ⟨fun i => F'.subset (f.mem (m i)), by simpa only [f.sites_eq (m _)] using t.sites⟩
  obtain ⟨M, p⟩ := Frames.exists_mirror_of_linked (U := T) f.emb (.refl _) b.symm n.symm Width.pos_one u (by simp [f.width_eq (m _)])
    (fun i => ⟨_, F.const_space (m i), f.map_space (m i), rfl⟩) fun d w w' => by simpa using (f.linked_D (m _) (m _) (t.sites d) w w').symm
  exact ⟨_, M, fun a => p _ _ fun i ψ => ⟨_, r a _ (m i) ψ, by simpa using k a _ (m i) ψ, rfl⟩⟩

theorem target_like (l : S'.frames ⊆ f.frame '' F.frames) : S'.Like S := f.target_likeAt b n l (·.elim) (·.elim)

include f in
theorem source_like (l : S.frames ⊆ F.frames) : S.Like S' := f.source_likeAt b n l (·.elim) (·.elim)

end Ground.Hom

variable (e : S.Ext S')

theorem Ext.limitOf (l : S'.frames ⊆ e.frame '' S.frames) {all} (o : all → Function.Surjective e.pt := by exact False.elim) : S'.LimitOf S e.pt all :=
  .of_linked (.refl ⊤) (e.emb.toPartialFieldEmb ⊤) e.bound_eq e.nhd_eq Width.pos_one o id l
    (fun T m => ⟨m, by simp [Linked, e.width_eq m, e.sites_eq m, e.K_eq m]⟩) fun T m T' m' d => by simp [Linked, e.D_eq m m' d]

theorem Ext.target_likeAt (l : S'.frames ⊆ e.frame '' S.frames) (x : A → P) : S'.LikeAt S (e.pt ∘ x) x := (e.limitOf l False.elim).likeAt x

theorem Ext.target_like (l : S'.frames ⊆ e.frame '' S.frames) : S'.Like S := (e.target_likeAt l id).like

variable [IsRich Ω]

theorem Ext.source_likeAt (x : A → P) : S.LikeAt S' x (e.pt ∘ x) :=
  (e.toHom S.ground).source_likeAt e.bound_eq e.nhd_eq le_rfl (fun _ _ _ _ => trivial) fun _ _ m _ => (e.K_eq m ..).symm

theorem Ext.source_like (e : S.Ext S') : S.Like S' := (e.source_likeAt id).like

theorem like_full (S : Variety Ω G P) : S.Like S.full := (Ext.ofFull S).source_like

end SteinbergForms.Variety
