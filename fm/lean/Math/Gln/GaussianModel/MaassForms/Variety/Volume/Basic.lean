import Gln.GaussianModel.MaassForms.Variety.Cut.Main
import Gln.GaussianModel.MaassForms.Variety.StableHull.Basic

namespace Maass.Varieties.Volume
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Y Z : ∀ n, Sys (Ω n)} {s s' : Finset ι} {ξ η ξ' η' ρ : 𝓕.Cl} {c Λ Λ' ζ : ℝ}

def Below (s : Finset ι) (ξ η : 𝓕.Cl) : Prop := ∃ a : ι → ℝ, (∀ j, 0 ≤ a j) ∧ (∀ j ∈ s, a j = 0) ∧ ξ ≤ η + ∑ j, a j • 𝓕.ruling j

theorem Below.of_le (h : ξ ≤ η) : Below s ξ η := ⟨0, by simpa⟩
theorem Below.rfl : Below s ξ ξ := .of_le le_rfl
theorem Below.mono (h : Below s ξ η) (l : s' ⊆ s) : Below s' ξ η := h.imp fun _ h => ⟨h.1, fun j m => h.2.1 j (l m), h.2.2⟩

theorem Below.add (h : Below s ξ η) (h' : Below s ξ' η') : Below s (ξ + ξ') (η + η') := by
  obtain ⟨a, p, z, l⟩ := h
  obtain ⟨a', p', z', l'⟩ := h'
  refine ⟨a + a', fun j => add_nonneg (p j) (p' j), fun j m => by simp [z j m, z' j m], (add_le_add l l').trans_eq ?_⟩
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel

theorem Below.congr (h : Below s ξ η) (e : η - ξ = η' - ξ') : Below s ξ' η' :=
  h.imp fun _ h => ⟨h.1, h.2.1, by rw [← sub_nonneg, add_sub_right_comm, ← e, ← add_sub_right_comm, sub_nonneg]; exact h.2.2⟩

theorem Below.trans (h : Below s ξ η) (h' : Below s η ρ) : Below s ξ ρ := (h.add h').congr (by abel)

theorem Below.smul (h : Below s ξ η) (c0 : 0 ≤ c) : Below s (c • ξ) (c • η) := by
  obtain ⟨a, p, z, l⟩ := h
  exact ⟨c • a, fun j => mul_nonneg c0 (p j), fun j m => by simp [z j m], by simpa [Finset.smul_sum, mul_smul] using smul_le_smul_of_nonneg_left l c0⟩

theorem nef_ample (h : Nef ξ) (p : 0 ≤ c) : Nef (ξ + c • 𝓕.rulings) := h.add (.smul p 𝓕.nef_rulings)

variable [DecidableEq ι]

theorem below_rulings {a : ι → ℝ} (p : ∀ i, 0 ≤ a i) (z : 0 ≤ ζ) (h : ∀ i ∈ s, a i ≤ ζ) : Below s (∑ i, a i • 𝓕.ruling i) (ζ • 𝓕.rulings) := by
  refine ⟨fun i => if i ∈ s then 0 else a i, by grind, by grind, ?_⟩
  simp only [rulings, Finset.smul_sum, ← Finset.sum_add_distrib, ← add_smul]
  exact Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_right (by grind) (𝓕.nef_ruling i).nonneg

theorem exists_split (s) (x : 𝓕.Rational X) (l : 0 ≤ Λ) (z : 0 < ζ) : ∃ (K Q : _) (σ : ℝ), 𝓕.Rational K ∧ 𝓕.Rational Q ∧ 0 ≤ σ ∧ σ ≤ 1 ∧
    Below s (σ • 𝓕.cls K + (1 - σ) • 𝓕.cls Q) (𝓕.cls X + ζ • 𝓕.rulings) ∧ σ * (Λ - 𝓕.hullOver s K Λ) ≤ ζ ∧ ∀ u, 0 ≤ u →
      (1 - σ) * (u - 𝓕.hullOver s Q u) ≤ u - 𝓕.hullOver s X u ∧ 𝓕.hullOver s X u ≤ σ * 𝓕.hullOver s K u + (1 - σ) * Λ := by
  obtain ⟨T, free, near⟩ := ((eventually_width_le_of_mem s z).and ((tendsto_hullOver s x.over l).eventually_lt_const (lt_add_of_pos_right _ z))).exists
  obtain ⟨K, σ, k⟩ := T.exists_minimises s x.over l
  obtain ⟨C, h⟩ := Filter.skolem.1 k.isSub
  obtain ⟨N, h⟩ := Filter.skolem.1 h
  obtain ⟨A, h⟩ := Filter.skolem.1 h
  have e : ∀ᶠ n in 𝓕.𝒰, (T.sys * X) n = sys (N n) (A n) := h.mono fun _ h => h.2.2.2.symm
  have f : ∀ᶠ n in 𝓕.𝒰, K n = sys (C n) (A n) := h.mono fun _ h => h.2.2.1.symm
  have c : ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (C n) ∧ C n ≤ N n := h.mono fun _ h => ⟨h.1, h.2.1⟩
  have r := (T.rational.mul x).congr e
  have share : Tendsto (fun n => exc (C n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ) := k.share.congr' (h.mono fun _ h => by simp only [← h.2.2, Sys.rank_sys])
  have rest : Tendsto (fun n => exc (N n) (A n ⊔ C n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 (1 - σ)) := (share.const_sub 1).congr' <| by
    filter_upwards [c, r.over] with n c o
    rw [one_sub_div (Sys.over_sys.1 o).2.2.ne']
    simp only [exc, sup_comm (A n), ← sup_assoc, sup_eq_left.2 c.2]; ring
  have s0 := ge_of_tendsto' share fun n => div_nonneg (exc_nonneg ..) (exc_nonneg ..)
  have s1 := ge_of_tendsto' rest fun n => div_nonneg (exc_nonneg ..) (exc_nonneg ..)
  have junk {σ : ℝ} {K} (p : 0 ≤ σ) (h : 0 < σ → 𝓕.Rational K) : ∃ K', 𝓕.Rational K' ∧ σ • 𝓕.cls K' = σ • 𝓕.cls K ∧
      ∀ u, σ * 𝓕.hullOver s K' u = σ * 𝓕.hullOver s K u := by
    obtain rfl | p := p.eq_or_lt
    exacts [⟨1, by simp⟩, ⟨K, h p, by simp⟩]
  obtain ⟨K', k', a, b⟩ := junk s0 (r.pieces c share).1
  obtain ⟨Q, q, a', b'⟩ := junk s1 fun p => (r.pieces c share).2.1 (sub_pos.1 p)
  rw [← hullOver_congr f] at b
  refine ⟨K', Q, σ, k', q, s0, sub_nonneg.1 s1, ?_, by linarith [b Λ, k.deficit_le x.over l], fun u p => ⟨?_, by linarith [b u, k.deficit_add_le x.over l p]⟩⟩
  · rw [a, a']
    refine (Below.of_le (cls_pieces r c share)).trans ?_
    rw [← cls_congr e, cls_mul T.rational x, T.box.cls_eq]
    exact (below_rulings (fun i => (T.width_pos i).le) z.le free).congr (by abel)
  · have := hullOver_quotient (s := s) r.over (c.mono fun n c => (𝓕.term n).le c.1) rest p
    rw [← hullOver_congr e, mul_comm T.sys] at this
    linarith [b' u, hullOver_le_mul (s := s) x.over T.over p]

end
end Maass.Varieties.Volume
