import Gln.GaussianModel.RankTwo.BaseField.Existence.IdeleClassCodeMembership
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.FaithfulCode
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.MarkedLine.Main
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.LocalSolutions.Main
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.Marks.Main

noncomputable section
open RayClassTheory
namespace LanglandsGroupTheory.AnyScale
open GaussianFoundations GaussianFoundations.Theta GaussianFoundations.Motives Maass Filter Topology Finset Module
open GaussianFoundations.Ideles hiding Class
variable {K : Type} [Field K] [NumberField K] {L L' : Lin} [World L] [World L'] {N : ℕ} {C : ℝ}

theorem eventually_isTheta (𝓜 : LargeMatrices K L) (H : Marks.HasCharges L C) (n : N ≠ 0) : ∀ᶠ c in atTop,
    ∀ {𝒰} {L' : Lin} [World L'] (Λ : ModelUltralimit 𝒰 (fun _ => L) c L') (D : PrimeDivisors L' (Spot K)), (∀ n p, Λ.term n (D.div p) = c n • 𝓜.div p) →
      ∃ M A, IsTheta D M A ∧ ∀ u, A u = A 1 → u ∈ U K N := by
  obtain ⟨_, B⟩ := exists_bubbles 𝓜
  have := Marks.marksSeparate 𝓜 B H
  let q := toQuotient (U K N) isCompact_U.isClosed fun _ => pos_of_U
  obtain ⟨V, v, lie⟩ := q.lie n (by simp [q])
  obtain ⟨u₀, zero⟩ := Theta.exists_class K
  have v := mem_interior_iff_mem_nhds.2 ((map_continuous q.map).tendsto' 1 1 (map_one _) v)
  choose O o H using fun u (m : u ∈ insert u₀ ({u | pos u = 0} \ interior (q.map ⁻¹' V))) =>
    AnyScale.exists_theta B (u := u) (m.elim (· ▸ zero.1) And.left) (m.elim (· ▸ zero.2) fun h e => h.2 (e ▸ v))
  obtain ⟨T, cover⟩ := ((Ideles.isCompact_ker.diff isOpen_interior).insert u₀).elim_nhds_subcover' O o
  filter_upwards [eventually_all.2 fun u : T => H _ u.1.2] with c H 𝒰 L' _ Λ D term
  choose M A h ne using fun u => H u Λ D term
  have apart {u} (m : u ∈ insert u₀ ({u | pos u = 0} \ interior (q.map ⁻¹' V))) : Nonempty T ∧ Theta.avg (A · u) ≠ Theta.avg (A · 1) := by
    obtain ⟨i, t, m⟩ := Set.mem_iUnion₂.1 (cover m)
    refine ⟨⟨i, t⟩, fun e => ne ⟨i, t⟩ u m ?_⟩
    rw [← dist_eq_zero, dist_avg, expect_eq_zero_iff_of_nonneg fun _ _ => dist_nonneg] at e
    exact dist_eq_zero.1 (e _ (mem_univ _))
  obtain ⟨_, ne⟩ := apart (.inl rfl)
  obtain ⟨Z, q', A, -, -, faith, -, eq⟩ := (IsTheta.avg h).exists_code (.refl _) ⟨_, _, ne⟩
  have := q'.isMulCommutative
  refine ⟨_, _, IsTheta.avg h, fun u k => toQuotient_eq_one.1 <|
    (lie (q'.map.toMonoidHom.ker.map q.map.toMonoidHom) ?_).le ⟨u, (faith.injective (by rwa [← eq, ← eq] at k)).trans (map_one q'.map), rfl⟩⟩
  rintro _ ⟨u, (k : q'.map u = 1), rfl⟩
  by_contra n
  exact (apart (u := u) (.inr ⟨(q'.pos_map u).symm.trans (k ▸ Z.pos_one), fun m => n (interior_subset m :)⟩)).2 (by rw [← eq, ← eq, k, map_one])

end LanglandsGroupTheory.AnyScale
