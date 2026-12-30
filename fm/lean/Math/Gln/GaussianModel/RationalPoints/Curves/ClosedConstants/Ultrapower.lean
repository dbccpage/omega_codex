import Gln.GaussianModel.RationalPoints.Curves.Defs
import Gln.GaussianModel.Foundations.Limit.Main
import Gln.GaussianModel.Foundations.Nullstellensatz.Hensel.Main
import Gln.GaussianModel.Foundations.Nullstellensatz.Imaginaries.SeparablyClosed

noncomputable section
namespace GaussianFoundations.Points
open Filter Topology Galois Nullstellensatz

theorem solvesCocycles_range {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] (r : Rich K) (m : SitedFieldEmbedding K Ω) :
    m.range.SolvesCocycles ↔ SeparablyClosed K := by
  refine ((Theory.out Ω).isClosure_self (r.image m)).symm.trans ⟨fun c E gal ι _ X => ?_, fun h => Imaginaries.isClosure_range r h m⟩
  obtain ⟨i, inv⟩ := E.j.exists_inverse
  obtain ⟨τ, l, e⟩ := c.embeds gal.top (r.image E.j) (m.compPartialFieldEmb i) fun _ _ _ ⟨_, _, e⟩ => ⟨_, trivial, e⟩
  obtain ⟨-, Y, -, y⟩ := l (X := X) trivial
  exact ⟨Y, (τ.eq_iff trivial trivial).1 ((e (E.j.range_self Y)).trans ((congrArg (m ·) (inv Y)).trans y))⟩

variable {L L' : Lin} [World L] [World L'] (Λ : Limit.Power L L')

theorem exists_ultrapower {F : SubField L} (n : F.toClass ≤ Neutral) {Ω : Lin} [Tensor Ω] [Complete Ω]
    (U : SitedUltraproduct (hyperfilter ℕ) (fun _ => F.lin) Ω) [U.Termwise] : ∃ m : SitedFieldEmbedding Ω L', m.range.toClass = Λ.cls fun _ => F.toClass := by
  have ex (ι : Type) [Finite ι] (Y : Ω.Sub ι) : ∃ Y', ∀ X, Families.supported _ X → U.lim X = Y → Λ.To (fun i => F.incl (X i)) Y' := by
    obtain ⟨X, s, rfl⟩ := U.surjective Y
    obtain ⟨Y, t⟩ := ModelUltralimit.exists_lim ⟨Λ.1, Nat.hyperfilter_le_atTop⟩ (X := fun i => F.incl (X i))
      (.of_ht_le (C := 0) (.of_forall fun i => by simpa using neutral_iff_le.1 (n (F.incl_mem (X i)))))
    exact ⟨Y, fun X' s' e => t.congr_dist (by simpa [e] using U.tendsto_dist s' s)⟩
  choose m t using ex
  refine ⟨⟨⟨.mk' (m _) (fun X Y => ?_) (fun f X => ?_) fun f X => ?_, fun X => ?_⟩, fun g X => ?_⟩, le_antisymm ?_ ?_⟩
  iterate 5 obtain ⟨X, s, rfl⟩ := U.surjective X; have k := t _ _ X s rfl; rotate_left
  · rintro ι _ _ ⟨Y, -, rfl⟩
    obtain ⟨X, s, e⟩ := U.surjective Y
    exact ⟨_, t _ _ X s e, fun _ => F.incl_mem _⟩
  · rintro ι _ Y ⟨X, k, f⟩
    choose X' e using fun i => F.exists_incl (f i)
    exact ⟨U.lim X', trivial, (t _ _ X' (exists_on_family X') rfl).unique (by simpa only [e] using k)⟩
  · obtain ⟨Y, s', rfl⟩ := U.surjective Y
    exact (t _ _ _ (Families.inf _ s s') (U.lim_inf s s')).unique (by simpa using k.inf (t _ _ Y s' rfl))
  · exact (t _ _ _ (Families.map _ s) (U.lim_map f s)).unique (by simpa using k.map f)
  · exact (t _ _ _ (Families.comap _ s) (U.lim_comap f s)).unique (by simpa using k.comap f)
  · exact tendsto_nhds_unique k.tendsto_rk (by simpa using U.tendsto_rk s)
  · exact (t _ _ _ (exists_on_family _) (UltraOn.Termwise.out g s).symm).unique (by simp only [SitedFieldEmbedding.map_perm]; exact Λ.to_perm g k)

theorem solvesCocycles_strict {C : Constants L} (s : C.HasSwaps) (h : C.SolvesCocycles) : (Λ.cls fun _ => C.toClass).SolvesCocycles := by
  let F : SubField L := ⟨C.toClass, C.ample.closed, C.ample.perm⟩
  have r : Rich F.lin := .of_image F.incl (show F.incl.range.Rich from F.range_incl.symm ▸ .of_hasSwaps (k := F) C.ample.packing s le_rfl)
  have := Unbounded.of_le_atTop Nat.hyperfilter_le_atTop
  obtain ⟨Ω, _, _, U, _⟩ := exists_fUltra (hyperfilter ℕ) fun _ => F.lin
  obtain ⟨m, e⟩ := exists_ultrapower Λ (F := F) (fun _ _ _ => C.neutral) U
  exact (congrArg _ e).mp ((solvesCocycles_range (U.rich fun _ => r) m).2 (theorem89Closed _ _ (fun _ => r) Ω U fun _ =>
    (solvesCocycles_range r F.incl).1 (F.range_incl.symm ▸ h)))

end GaussianFoundations.Points
