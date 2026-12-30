import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.UnitsWithoutHeights
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Inclusions
import Gln.GaussianModel.AllRanks.Volume.SystemEnlargement

noncomputable section

namespace FormsAsCovers.Blur.Thick.Ladder
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Volume Filter Topology
open Submodule (span subset_span)
open scoped Pointwise

variable {K F E : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] {𝓒 : Counter K F late} {W N : ℕ → Finset F} {v ε : ℝ}

theorem eventually_frac [Serves K F] (w : 𝓒.HasMult W v) (pos : 0 < v) (one : 1 ≤ W) (p : 0 < ε) : ∀ᶠ N in 𝓒.small, ∃ (g : ℕ → 𝔖) (M : _), 𝓒.Sub M (g • W) ∧ Apt N M ∧
    ∀ᶠ n in late, ∃ σ ∈ sp K (M n), IsUnit σ ∧ ∀ s ∈ N n, s ⫫ σ ∧ ∃ x ∈ sp K (M n), ‖σ * s - x‖ ≤ ε := by
  obtain ⟨θ, θ0, move⟩ := exists_move (K := K) (F := F) (𝒰 := late) p
  filter_upwards [Powers.Vol.one_le_small, (𝓒.tendsto_small.1 tendsto_id).2 W (v + v) (by positivity) (θ / 4) (by positivity)] with N o near
  obtain ⟨g, a⟩ := exists_separatedFamilies_smul W N
  replace near := near g⁻¹ (by simpa using a.copy g⁻¹)
  rw [← 𝓒.tail_copy (by positivity) g, copy_mul', smul_inv_smul, id] at near
  have w' : 𝓒.HasMult (g • W) v := fun Λ z => by rw [𝓒.tail_copy z, w Λ z]
  obtain ⟨P, κ, o', null, reads⟩ := 𝓒.bases (Set.countable_range ![g • W, N * g • W ⊔ g • W, N])
  replace reads i := (reads _ ⟨i, rfl⟩).1
  have b : Apt N P := (reads 2).apart
  refine ⟨g, g • W * P, .of_base o' null (reads 0).apart, (a.mul b.symm).symm, (move 𝓒 N _ _ P κ v v w' w' pos ((one_le_copy one g).trans (le_mul_of_one o' _))
    (by simp [a.symm, b]) (reads 0) (reads 0) (reads 1) ?_).mono fun n ⟨σ, m, u, sep, y, l, le⟩ => ⟨σ, m, u, fun s k => ?_⟩⟩
  · rw [← a.commute.eq, sup_eq_left.2 (le_mul_of_one o _)]
    nlinarith [w (v + v) (by positivity), min_le_left v (v + v), mul_pos θ0 pos]
  have ap := sep s k σ (by simp)
  obtain ⟨x, i, _, ⟨z, rfl⟩, e⟩ := Submodule.mem_sup.1 (le (subset_span (Finset.mul_mem_mul k (Finset.mem_singleton_self σ))))
  exact ⟨ap, x, i, by rw [← (OpField.tensor ap).1, ← e, add_sub_cancel_left]; exact (rank_mul_le_left ..).trans l⟩

structure Rungs (𝓜 : Monos E 𝓒) (P : Set E) (d : ℕ) : Prop where
  convex : Convex ℚ P
  zero : 0 ∈ P
  digits : ∃ s : Finset E, ↑s + P = (2 : ℚ) • P
  fills {t : ℚ} : 0 < t → ∃ W, 1 ≤ W ∧ 𝓜.Fills W (t • P) ∧ 𝓒.HasMult W (t ^ d)
  agree {ψ a} : 𝓜.Mono ψ a → Powers.Vol.Agree 𝓒 a a

namespace Rungs
variable {𝓜 : Monos E 𝓒} {P : Set E} {d : ℕ} (R : Rungs 𝓜 P d) {s t u : ℚ} {a : ℕ → F}
include R

theorem smul_mono (z : 0 ≤ s) (l : s ≤ t) : s • P ⊆ t • P := by
  rw [← add_sub_cancel s t, R.convex.add_smul z (sub_nonneg.2 l)]; exact Set.subset_add_left _ (Set.zero_mem_smul_set R.zero)

theorem mono (h : 𝓜.Below N (s • P)) (z : 0 ≤ s) (l : s ≤ t) : 𝓜.Below N (t • P) := h.mono (R.smul_mono z l)

theorem one (t : ℚ) : 𝓜.Below 1 (t • P) := Monos.Fills.one.below.mono (Set.zero_subset.2 (Set.zero_mem_smul_set R.zero))

theorem mul (h : 𝓜.Below (single a) (s • P)) (k : 𝓜.Below N (t • P)) (z : 0 ≤ s) (p : 0 < t) (l : s + t ≤ u) : 𝓜.Below (single a * N) (u • P) := by
  obtain ⟨W, -, f, -⟩ := R.fills p
  obtain ⟨g, ap⟩ := exists_separatedFamilies_smul W (single a)
  refine R.mono ?_ (by positivity) l
  rw [R.convex.add_smul z p.le]; exact (h.mul (f.copy g).below ap.symm).of_sub ((k.sub (f.copy g).above).single_mul a)

theorem exists_net : ∃ s : Finset E, ↑s ⊆ P ∧ P = s + (4⁻¹ : ℚ) • P := by
  classical
  obtain ⟨s, e⟩ := R.digits
  have h (c : ℚ) : c • P = (c / 2) • (s : Set E) + (c / 2) • P := by rw [← smul_add, e, smul_smul, div_mul_cancel₀ _ two_ne_zero]
  have k : P = ↑((1 / 2 : ℚ) • s + (4⁻¹ : ℚ) • s) + (4⁻¹ : ℚ) • P := by
    conv_lhs => rw [← one_smul ℚ P, h, h (1 / 2)]
    norm_num [add_assoc]
  exact ⟨_, (Set.subset_add_left _ (Set.zero_mem_smul_set R.zero)).trans k.ge, k⟩

theorem exists_tame [Serves K F] {ψ U} (h : 𝓜.Mono ψ U) (p : 0 < ε) (z : 0 < t) :
    ∃ (a : F) (τ σ : ℕ → F), IsUnit τ ∧ 𝓜.Below (single τ) (t • P) ∧ 𝓜.Below (single σ) (t • P) ∧ ∀ᶠ n in late, ‖τ n * U n - σ n * a‖ ≤ ε := by
  obtain ⟨W, o, f, w⟩ := R.fills z
  obtain ⟨V, k, e, e'⟩ := 𝓜.inv h
  obtain ⟨c, null, eq⟩ := (R.agree k).left
  obtain ⟨m, g, M, sub, -, frac⟩ := (null.small.eventually (eventually_frac w (by positivity) o p)).exists
  have ex (n : ℕ) : ∃ τ σ : F, IsUnit τ ∧ ((∃ σ ∈ sp K (M n), IsUnit σ ∧ ∀ s ∈ (1 ⊔ single (c m)) n, s ⫫ σ ∧ ∃ x ∈ sp K (M n), ‖σ * s - x‖ ≤ ε) →
      τ ∈ sp K (M n) ∧ σ ∈ sp K (M n) ∧ ‖τ * c m n - σ‖ ≤ ε) := by
    refine (em _).elim (fun h => ?_) fun h => ⟨1, 0, isUnit_one, (absurd · h)⟩
    obtain ⟨τ, i, u, h⟩ := h
    obtain ⟨-, σ, h⟩ := h (c m n) (by simp)
    exact ⟨τ, σ, u, fun _ => ⟨i, h⟩⟩
  choose τ σ unit spec using ex
  replace spec := frac.mono spec
  have low {x : ℕ → F} (h : ∀ᶠ n in late, x n ∈ sp K (M n)) := ((f.below.copy g).of_sub sub).of_sub (W' := single x) (.of_span (h.mono fun n h => finsetSpan_le.2 (by simpa using h)))
  refine ⟨U m, τ, σ, Pi.isUnit_iff.2 unit, low (spec.mono fun _ h => h.1), low (spec.mono fun _ h => h.2.1), spec.mono fun n h => le_trans ?_ ((rank_mul_le_left _ (U m)).trans h.2.2)⟩
  have : c m n = U n * V m := by rw [← show V n * c m n = V m from congrFun₂ eq m n, ← mul_assoc, show U n * V n = 1 from congrFun e n, one_mul]
  rw [sub_mul, this, mul_assoc, mul_assoc, show V m * U m = 1 from congrFun e' m, mul_one]

theorem exists_common [Serves K F] (p : 0 < ε) (S : Finset E) (z : 0 < t) : ∃ τ : ℕ → F, IsUnit τ ∧ 𝓜.Below (single τ) (t • P) ∧
    ∀ ψ ∈ S, ∃ (a : F) (U σ : ℕ → F), 𝓜.Mono ψ U ∧ 𝓜.Below (single σ) (t • P) ∧ ∀ᶠ n in late, ‖τ n * U n - σ n * a‖ ≤ ε := by
  induction S using Finset.cons_induction generalizing t with
  | empty => exact ⟨1, isUnit_one, by simpa using R.one t, by simp⟩
  | cons ψ S _ ih =>
    have h := half_pos z
    obtain ⟨τ, u, b, rest⟩ := ih h
    obtain ⟨U, m⟩ := 𝓜.exists_mono ψ
    obtain ⟨a, τ', σ, u', b', c, near⟩ := R.exists_tame m p h
    obtain ⟨g, ap⟩ := exists_apart_copy τ' τ
    have copy {x : ℕ → F} (k : 𝓜.Below (single x) ((t / 2) • P)) : 𝓜.Below (single (g • x)) ((t / 2) • P) := by simpa only [copy_single] using! k.copy fun _ => g
    have mul {x y : ℕ → F} (k : 𝓜.Below (single x) ((t / 2) • P)) (l : 𝓜.Below (single y) ((t / 2) • P)) : 𝓜.Below (single (x * y)) (t • P) :=
      map_mul (single (F := F)) x y ▸ R.mul k l h.le h (add_halves t).le
    have le {x y z w : F} (c : F) (k : ‖x * y - z * w‖ ≤ ε) : ‖c * x * y - c * z * w‖ ≤ ε := by rw [mul_assoc, mul_assoc, ← mul_sub]; exact (rank_mul_le_right ..).trans k
    refine ⟨τ * g • τ', u.mul (u'.map (MulDistribMulAction.toMonoidHom _ g)), mul b (copy b'), (Finset.forall_mem_cons ..).2
      ⟨⟨g • a, g • U, τ * g • σ, 𝓜.copy m fun _ => g, mul b (copy c), near.mono fun n l => le _ (by simpa [← smul_mul', ← smul_sub] using l)⟩, fun χ k => ?_⟩⟩
    obtain ⟨a, U, σ, m, c, near⟩ := rest χ k
    exact ⟨a, U, _, m, mul (copy b') c, near.mono fun n l => by rw [Pi.mul_apply, (OpField.tensor ((ap.apply n).symm.apply n)).1]; exact le _ l⟩

theorem hasMult (p : 0 < t) (f : 𝓜.Fills W (t • P)) : 𝓒.HasMult W (t ^ d) :=
  let ⟨_, _, k, m⟩ := R.fills p; m.congr (f.sub k subset_rfl).le (k.sub f subset_rfl).le

end Rungs
end FormsAsCovers.Blur.Thick.Ladder
