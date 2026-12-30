import Gln.GaussianModel.LanglandsGroup.Tangent.Embedding
import Gln.GaussianModel.LanglandsGroup.Tangent.Closure
import Gln.GaussianModel.LanglandsGroup.Tangent.Flat
import Gln.GaussianModel.LanglandsGroup.Group.Main

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology
open Maass.Legs (CoverPoint)

variable {L L' : Lin} [World L] [World L'] [Integers.Large L] [Integers.Large L'] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {Z Z' : GaussianFoundations.Flow}
  {N : Cover Θ Z} {N' : Cover Θ' Z'}

theorem KeepsFlow.isMorphism {j : PartialFieldEmb N.field L'} (h : KeepsFlow Θ Θ' j) (le : j.range ≤ N'.field) {f : Z' →ₜ* Z}
    (pos : ∀ u, Z.pos (f u) = Z'.pos u) (act : ∀ {ι : Type} [Finite ι] (u) {X : L.Sub ι}, N.field X → N'.act u (j X) = j (N.act (f u) X)) :
    IsMorphism N' N f := by
  obtain ⟨s, t, ne⟩ := Θ.exists_ne
  have apart := (ThetaPeriods.unramified Θ' (h.mem (Θ.mem s)) (h.mem (Θ.mem t))).eventually
    (lt_mem_nhds (dist_pos.2 (mt (j.eq_iff (N.le (Θ.mem s)) (N.le (Θ.mem t))).1 ne)))
  refine .of_exists pos ((exists_of_likely ((likely_isFrobenius N').and apart)).mono ?_)
  rintro p ⟨v, ⟨⟨u, period, log⟩, frob⟩, apart⟩
  let y : CoverPoint N (Places.Fib v) := GaussianFoundations.PPoint.comp (CoverPoint.place N' v) (.ofPEmb j.toPartialRankEmbedding N.act.constants_le j.map_perm)
    (fun _ _ _ => h.const) fun _ _ X m => le ⟨X, m, rfl⟩
  refine ⟨u, frob u period log, .of_ne ((pos u).trans log) y (fun ι _ X m => ?_) (s := s) (t := t) (dist_pos.1 apart)⟩
  exact (congrArg (Places.val v ·) (act u m)).symm.trans (period ι _ (le ⟨X, m, rfl⟩))

variable (N) in
theorem KeepsFlow.exists_morphism {τ : PartialFieldEmb Θ.field L'} (h : KeepsFlow Θ Θ' τ) (abs : IsAbsolute N') : ∃ f, IsMorphism N' N f :=
  have ⟨_, k, le⟩ := h.exists_extend N abs
  have ⟨f, pos, act⟩ := k.exists_hom le
  ⟨f, k.isMorphism le pos act⟩

instance constantsDecide : ConstantsDecide where
  out {L L' _ _ _ _ Θ Θ' Z Z' N N'} e le _ abs := by
    obtain ⟨L₁, _, _, φ, τ, keeps, h, -⟩ := exists_keepsFlow Θ Θ' e le
    obtain ⟨N₁, enlarges⟩ := exists_enlarges N' keeps
    obtain ⟨f, morphism⟩ := h.exists_morphism N (enlarges.isAbsolute keeps abs)
    exact ⟨_, morphism.comp (IsMorphism.symm (e := .refl Z') enlarges.isMorphism)⟩

end LanglandsGroupTheory
