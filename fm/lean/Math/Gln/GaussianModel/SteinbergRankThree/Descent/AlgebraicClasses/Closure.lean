import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.BoundedMultiplicity
import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.BlindConjugateInFlatAmalgam
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.Main

namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Hodge Filter
open scoped RealInnerProductSpace

variable [Datum] {A : Base 𝔾} {B K M N : A.Over}

theorem Kind.Bounded.of_hom {T : A.Kind} (h : T.Bounded M) (m : K.Hom M) : T.Bounded K := h.imp fun n h N j flat => by
  obtain ⟨E, _, _, _, l, r, comm, k⟩ := exists_amalgam flat m.emb
  let g : N.Hom (M.map r) := ⟨l, show _ = r.comp M.base by rw [← j.comm, ← m.comm]; exact congrArg (·.comp K.base) comm⟩
  exact ((g.cl.toLinearMap.restrict fun _ => T.cl_mem g).rank_le_of_injective fun _ _ e => Subtype.ext (g.injective (congrArg Subtype.val e))).trans
    (h _ (M.toMap r) k)

theorem Ruling.blinds (R : B.Ruling) (f : B.Hom M) (cl : SeparablyClosed M.k) (j : M.Hom N) (flat : FlatExt j.emb) : Blinds M N := fun C τ => by
  obtain ⟨S, b⟩ : ∃ S, R.surf.IsChange S f.emb := ⟨_, (R.ground.toMap f.emb).change⟩
  obtain ⟨U, u⟩ : ∃ U, S.IsChange U j.emb := ⟨_, (RankTwoForms.Ground.toMap ⟨_, S⟩ j.emb).change⟩
  obtain ⟨T, t⟩ : ∃ T, S.IsChange T τ.emb := ⟨_, (RankTwoForms.Ground.toMap ⟨_, S⟩ τ.emb).change⟩
  obtain ⟨p, k, blind⟩ := blind_exists_flat_pair_inner_eq_zero (K := ⟨_, S⟩) (N := ⟨_, U⟩) (M := ⟨_, T⟩) ⟨_, u⟩ (RankTwoForms.Ground.id _) ⟨_, t⟩ flat cl
  let g := C.toMap p.right.emb
  have comm : p.left.emb.comp j.emb = p.right.emb.comp τ.emb := congrArg (·.emb) p.comm
  let l : N.Hom (C.map p.right.emb) := ⟨p.left.emb, show _ = p.right.emb.comp C.base by rw [← j.comm, ← τ.comm]; exact congrArg (·.comp M.base) comm⟩
  refine ⟨_, g, l, k, fun Δ y d z _ => ?_⟩
  have u' : R.surf.IsChange U (j.comp f).emb := b.trans u
  have t' : R.surf.IsChange T (τ.comp f).emb := b.trans t
  have c : R.surf.IsChange p.Ω.S (g.comp (τ.comp f)).emb := t'.trans p.right.change
  obtain ⟨zero, true⟩ := R.same_isTrue (τ.comp f) t' d
  have orth (V) : ⟪t.prim V, ((R.same _ t').cl Δ).2⟫ = 0 := by
    obtain ⟨a, e⟩ := (R.same f b).cl.surjective (0, V)
    have o : τ.cl a ⬝ Δ = 0 := by rw [dot_comm, ← τ.proj_dot, z]; simp
    rw [← (R.same _ t').dot_cl, R.same_cl f b t t' rfl, e] at o
    simpa [RankTwoForms.Surf.dot, zero] using o
  rw [← (R.same _ c).dot_cl, R.same_cl _ t' (g := g) p.right.change c rfl,
    R.same_cl _ u' (g := l) p.left.change c (Over.Hom.ext (congrArg (·.comp f.emb) comm))]
  simpa [RankTwoForms.Surf.dot, zero, RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality.Pair.inner] using! blind _ true orth ((R.same _ u').cl y).2

theorem Kind.Bounded.closed {T : A.Kind} {Φ : A.Flow} (h : T.Bounded M) (pointed : Φ.Pointed) (cl : SeparablyClosed M.k) (m : K.Hom M)
    (j : K.Hom N) (flat : FlatExt j.emb) (n : T.space N ≠ ⊥) : T.space M ≠ ⊥ := by
  obtain ⟨I, 𝒰, B, _, ⟨f, -⟩, ⟨R⟩⟩ := pointed.exists_ruling
  obtain ⟨E, _, _, _, l, r, comm, k⟩ := exists_amalgam flat ((M.diag 𝒰).comp m).emb
  refine h.ne_bot (blinds_ultrapower 𝒰) ((h.flat (M.diag 𝒰) (flatExt_udiag _ 𝒰)).ne_bot
    (R.blinds ((M.incl.upow 𝒰).comp f) (separablyClosed_ultrapower 𝒰 cl) ((M.upow 𝒰).toMap r) k) (T.ne_bot ⟨l, ?_⟩ n))
  show _ = r.comp ((udiag 𝒰 M.k).comp M.base)
  rw [← j.comm, ← m.comm]; exact congrArg (·.comp K.base) comm

end SteinbergRankThree.Descent.Base
