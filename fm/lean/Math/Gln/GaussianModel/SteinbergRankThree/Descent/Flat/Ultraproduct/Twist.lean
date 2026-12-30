import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Ultraproduct.Twist.GenericRanks
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Defs

namespace SteinbergRankThree.Descent.Base.Flow
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter

variable {G : HaarGroup} {A : Base G} {F : A.Over}

theorem exists_twisted_base (Φ : A.Flow) (F : A.Over) (s : ℝ) : ∃ e : SitedFieldEmbedding A.k F.k, e.range = F.base.range ∧
    ∀ (ι : Type) [Finite ι] (X : A.k.Sub ι), F.const (e X) = F.ground.emb ((Φ.hom s).emb (A.const X)) := by
  have c ⦃ι : Type⦄ [Finite ι] (X : A.k.Sub ι) := A.const_eq.ge (A.const.range_self X)
  have r ⦃ι : Type⦄ [Finite ι] (X : A.k.Sub ι) := A.const_eq.le ((Φ.hom s).const (c X))
  let j := A.const.invOn.after ((Φ.hom s).emb.after A.const c) r
  have e {ι : Type} [Finite ι] (X : A.k.Sub ι) : A.const (j X) = (Φ.hom s).emb (A.const X) := A.const.apply_invOn (r X)
  refine ⟨F.base.comp j, le_antisymm ((SitedFieldEmbedding.range_le _).2 fun _ _ _ => F.base.range_self _) ?_, fun _ _ X => by rw [← e, F.ground_const]; rfl⟩
  rintro _ _ _ ⟨Y, -, rfl⟩
  obtain ⟨_, x, h⟩ := Φ.onto s (c Y)
  obtain ⟨X, -, rfl⟩ := A.const_eq.le x
  exact ⟨X, trivial, congr(F.base $(A.const.eq_iff.1 ((e X).trans h)))⟩

theorem nonempty_twist (Φ : A.Flow) (𝓕 : Family F.V) : Nonempty (Twist F 𝓕) := by
  let f (n) := Φ.hom (𝓕.unit n).log
  have u (n) := Real.exp_log (𝓕.unit_pos n)
  choose e r h using fun n => Φ.exists_twisted_base F (𝓕.unit n).log
  let L := F.twisted 𝓕.𝒰 e
  let σ := (L.const.transfer (F.const.upow 𝓕.𝒰)).restrict L.const_eq.le
  have s {ι : Type} [Finite ι] (X : ℕ → F.k.Sub ι) : σ (L.const (ulim 𝓕.𝒰 X)) = ulim 𝓕.𝒰 fun n => F.const (X n) :=
    (L.const.transfer_apply _).trans (SitedFieldEmbedding.uprod_ultralimit ..)
  obtain ⟨t, c, k⟩ := A.v.exists_ultralimit_embedding L.v F.v L.ground (fun n => F.ground.comp (f n) le_rfl (one_mul _).symm) L.bound_eq L.nhd_eq
    (fun n T m ψ a => Surface.Ground.Hom.fits_frame _ m (F.nhd_eq ▸ a.small) (F.bound_eq ▸ a.wide)) σ
    (σ.range_le.2 fun _ _ _ c => by
      obtain ⟨X, -, rfl⟩ := L.const_eq.le c
      obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
      exact ⟨_, inferInstance, fun n => F.const_eq.ge (F.const.range_self _), (s X).symm⟩)
    (fun c => by
      obtain ⟨X, -, rfl⟩ := A.const_eq.le c
      exact congr(σ $((L.ground_const X).trans congr(L.const $(SitedFieldEmbedding.uprod_udiag (𝒰 := 𝓕.𝒰) e X)))).trans
        ((s _).trans (congrArg _ (funext fun n => h n _ X)))) L.frames_eq
  exact ⟨e, r, fun n => (f n).frame, fun n => (f n).mem, fun n m => by rw [(f n).width_eq m, Scaling.exp_scale, u], fun n => (f n).sites_eq,
    fun n m => by rw [← (f n).map_space m, (f n).emb.rk_eq (A.v.const_space m)], t, fun X => (c (L.const_eq.ge (L.const.range_self _))).trans (s X),
    fun ψ m => by simpa only [Scaling.exp_app, u, Surface.Ground.Hom.comp_frame] using k _ m ψ⟩

end SteinbergRankThree.Descent.Base.Flow
