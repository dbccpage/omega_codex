import Gln.GaussianModel.Foundations.Theta.FaithfulCodes
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.Limit

noncomputable section
open GaussianFoundations GaussianFoundations.Theta
namespace LanglandsGroupTheory.AnyScale
open Finset Filter Topology
open Ideles hiding Class
open scoped BigOperators
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {Z : Flow} {P : Type} {N : ℕ}

namespace IsTheta
variable {D : PrimeDivisors L (Spot K)}

variable {A : Ideles.Class K → L.Sub Unit} (h : IsTheta D N A)
include h

end IsTheta

variable [∀ (L : Lin) [World L], Reductions L] {𝓜 : LargeMatrices K L} [Lines 𝓜] [PrimeFacts K] [MarksSeparate 𝓜] {C : ℝ}

theorem exists_faithful (B : Bubbles 𝓜 C) (n : N ≠ 0) (e : P ≃ DegOne K) : ∀ᶠ c in atTop,
    ∀ {𝒰} {L' : Lin} [World L'] (Λ : ModelUltralimit 𝒰 (fun _ => L) c L'), ∃ (Z : Flow) (q : Onto K Z) (A : Code L' (primes q e)),
      Z.Lie ∧ A.Lipschitz ∧ A.Faithful ∧ (∀ n p, Λ.term n (A.div p) = c n • 𝓜.div (some (e p).1)) ∧ ∀ u, q.map u = 1 → u ∈ U K N := by
  let q := toQuotient (U K N) isCompact_U.isClosed fun _ => pos_of_U
  obtain ⟨V, v, lie⟩ := q.lie n (by simp [q])
  obtain ⟨u₀, zero⟩ := exists_class K
  have v := mem_interior_iff_mem_nhds.2 ((map_continuous q.map).tendsto' 1 1 (map_one _) v)
  choose O o H using fun u (m : u ∈ insert u₀ ({u | pos u = 0} \ interior (q.map ⁻¹' V))) =>
    exists_theta B (u := u) (m.elim (· ▸ zero.1) And.left) (m.elim (· ▸ zero.2) fun h e => h.2 (e ▸ v))
  obtain ⟨T, cover⟩ := ((Ideles.isCompact_ker.diff isOpen_interior).insert u₀).elim_nhds_subcover' O o
  filter_upwards [eventually_all.2 fun u : T => H _ u.1.2] with c H 𝒰 L' _ Λ
  obtain ⟨D, term⟩ := exists_primeDivisors Λ 𝓜.toPrimeDivisors
  choose M A h ne using fun u => H u Λ D term
  have apart {u} (m : u ∈ insert u₀ ({u | pos u = 0} \ interior (q.map ⁻¹' V))) : Nonempty T ∧ avg (A · u) ≠ avg (A · 1) := by
    obtain ⟨i, t, m⟩ := Set.mem_iUnion₂.1 (cover m)
    refine ⟨⟨i, t⟩, fun e => ne ⟨i, t⟩ u m ?_⟩
    rw [← dist_eq_zero, dist_avg, expect_eq_zero_iff_of_nonneg fun _ _ => dist_nonneg] at e
    exact dist_eq_zero.1 (e _ (mem_univ _))
  obtain ⟨_, ne⟩ := apart (.inl rfl)
  obtain ⟨Z, q', A, lie', lip, faith, div, eq⟩ := (IsTheta.avg h).exists_code e ⟨_, _, ne⟩
  refine ⟨Z, q', A, lie', lip, faith, fun n p => by rw [div, term], fun u k => toQuotient_eq_one.1 <|
    (lie (q'.map.toMonoidHom.ker.map q.map.toMonoidHom) ?_).le ⟨u, k, rfl⟩⟩
  rintro _ ⟨u, (k : q'.map u = 1), rfl⟩
  by_contra n
  exact (apart (u := u) (.inr ⟨(q'.pos_map u).symm.trans (k ▸ Z.pos_one), fun m => n (interior_subset m :)⟩)).2 (by rw [← eq, ← eq, k, map_one])

end LanglandsGroupTheory.AnyScale
