import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Mixtures
import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Composites
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section

namespace SteinbergRankThree.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Hodge Hodge.Variety Finset

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {X Y X' Y' : Sys Ω} {N A B C : Ω.Sub Unit} {Λ : ℝ}

variable (V) in
structure Tame (X : Sys Ω) : Prop where
  source : V.const X.source
  kernel : V.field X.kernel
  finite : 0 < X.rank → V.Finite X

theorem tame_sys : Tame V (sys N A) ↔ V.const N ∧ V.field A ∧ (0 < exc N A → V.Finite (sys N A)) :=
  ⟨fun ⟨a, b, c⟩ => by simpa using And.intro a (And.intro b c), fun ⟨a, b, c⟩ => ⟨by simpa, by simpa, by simpa⟩⟩

theorem tame (x : V.Finite X) : Tame V X := ⟨x.over.source, x.over.kernel, fun _ => x⟩

theorem rawHull_submodular₂ (k : SubField Ω) (l : 0 ≤ Λ) (N A B : Ω.Sub Unit) (M : Sys Ω) :
    (sys N (A ⊔ B) * M).raw k Λ + (sys N (A ⊓ B) * M).raw k Λ ≤ (sys N A * M).raw k Λ + (sys N B * M).raw k Λ := by
  obtain ⟨W, K, S, n, a, b, -, w, o, rfl⟩ := M.exists_apart₄ N A B B
  rw [sys_mul n a w o, sys_mul n b w o, sys_mul n (Class.sup _ a b) w o, sys_mul n (Class.inf _ a b) w o]
  have e := inf_sup_pow (On.indep_compl a o) (On.indep_compl b o)
  rw [show K.pow Unit = K by ext; simp] at e
  simpa only [Sys.raw_sys_eq_unnormalisedHull, e, sup_idem, inf_idem, ← sup_sup_distrib_right] using unnormalisedHull_submodular (k := k) l (N ⊓ W) (A ⊔ K) (N ⊓ W) (B ⊔ K)

variable [Complete Ω]

theorem chern_nonneg (X : Sys Ω) : 0 ≤ V.chern X := smul_nonneg X.rank_nonneg (nef_cls X).nonneg

namespace Tame

theorem of_into (y : Tame V Y) (i : Into V.const 0 (sys N A) Y) (n : V.const N) (a : V.field A) (e : exc N A = Y.rank) :
    Tame V (sys N A) ∧ V.chern (sys N A) ≤ V.chern Y := by
  obtain z | p := (exc_nonneg N A).eq_or_lt
  · simp [tame_sys, chern, ← e, ← z, n, a]
  have x := Sys.over_sys.2 ⟨n, a, p⟩
  have f := y.finite (e ▸ p)
  have c := i.covers V.polarised_const_rich x f.over
  exact ⟨tame (f.of_covers x c), by simpa only [chern, Sys.rank_sys, e] using smul_le_smul_of_nonneg_left (cls_le_of_covers f c) Y.rank_nonneg⟩

theorem congr (x : Tame V (sys N A)) (b : V.field B) (e : N ⊓ B = N ⊓ A) : Tame V (sys N B) ∧ V.chern (sys N B) ≤ V.chern (sys N A) :=
  x.of_into (into_congr e) (tame_sys.1 x).1 b (by simp only [Sys.rank_sys, excess_eq_rank_sub_rank_inf₂, e])

theorem mul (x : Tame V X) (y : V.Finite Y) : Tame V (X * Y) ∧ V.chern (X * Y) = Y.rank • (V.chern X + X.rank • V.cls Y) := by
  obtain z | p := X.rank_nonneg.eq_or_lt
  · refine ⟨⟨Sys.source_mem_mul x.source y.over.source, ?_, by simp [← z]⟩, by simp [chern, ← z]⟩
    obtain ⟨N, A, M, B, S, -, n, a, m, b, rfl, rfl⟩ := Sys.exists_pair X Y
    rw [sys_mul n a m b, Sys.kernel_mem_sys]
    exact Class.sup _ (tame_sys.1 x).2.1 (Sys.over_sys.1 y.over).2.1
  exact ⟨tame ((x.finite p).mul y), by rw [chern, chern, cls_mul (x.finite p) y, Sys.rank_mul]; module⟩

theorem chain (x : Tame V (sys N A)) (c : V.const C) (l : C ≤ N) :
    Tame V (sys C A) ∧ Tame V (sys N (A ⊔ C)) ∧ V.chern (sys C A) + V.chern (sys N (A ⊔ C)) ≤ V.chern (sys N A) := by
  have ⟨n, a, f⟩ := tame_sys.1 x
  have l₁ : exc C A ≤ exc N A := excess_mono₃ l le_rfl
  have l₂ : exc N (A ⊔ C) ≤ exc N A := excess_mono₃ le_rfl le_sup_left
  refine ⟨tame_sys.2 ⟨c, a, fun p => (f (p.trans_le l₁)).sub c l p⟩,
    tame_sys.2 ⟨n, Class.sup _ a (V.le c), fun p => (f (p.trans_le l₂)).quot c l p⟩, ?_⟩
  obtain z | p := (exc_nonneg N A).eq_or_lt
  · rw [← z] at l₁ l₂
    simp [chern, ← z, l₁.antisymm (exc_nonneg ..), l₂.antisymm (exc_nonneg ..)]
  exact chern_add_le (f p) c l

theorem sub (x : Tame V (sys N A)) (c : V.const C) (l : C ≤ N) : Tame V (sys C A) ∧ V.chern (sys C A) ≤ V.chern (sys N A) :=
  let ⟨a, _, h⟩ := x.chain c l; ⟨a, (le_add_of_nonneg_right (chern_nonneg _)).trans h⟩

theorem quot (x : Tame V (sys N A)) (c : V.const C) (l : C ≤ N) : Tame V (sys N (A ⊔ C)) ∧ V.chern (sys N (A ⊔ C)) ≤ V.chern (sys N A) :=
  let ⟨_, a, h⟩ := x.chain c l; ⟨a, (le_add_of_nonneg_left (chern_nonneg _)).trans h⟩

theorem exists_cover (x : Tame V X) : ∃ Z, V.Finite Z ∧ ∀ Y M : Sys Ω, V.Finite Y → M.Over V.const ⊤ → ∀ Λ, 0 ≤ Λ →
    X.rank * (X * M).hull V.const Λ ≤ X.rank * (Z * Y * M).hull V.const Λ := by
  obtain z | p := X.rank_nonneg.eq_or_lt
  · exact ⟨1, .one, by simp [← z]⟩
  exact ⟨X, x.finite p, fun Y M y m Λ l => by simpa [p] using Sys.covers_mul V.polarised_const_rich (x.finite p).over y.over M m Λ l⟩

theorem of_le (x : Tame V X) (y : Tame V Y) (n : V.const N) (a : V.field A) (z : V.const Y'.source) (e : exc N A + Y'.rank = X.rank + Y.rank)
    (h : ∀ M : Sys Ω, M.Over V.const ⊤ → ∀ Λ, 0 ≤ Λ → exc N A * (sys N A * M).hull V.const Λ + Y'.rank * (Y' * M).hull V.const Λ ≤
      X.rank * (X * M).hull V.const Λ + Y.rank * (Y * M).hull V.const Λ) : Tame V (sys N A) := by
  refine tame_sys.2 ⟨n, a, fun p => ?_⟩
  have o := Sys.over_sys.2 ⟨n, a, p⟩
  obtain ⟨Z, f, hx⟩ := x.exists_cover
  obtain ⟨Z', f', hy⟩ := y.exists_cover
  have r := add_pos_of_pos_of_nonneg p Y'.rank_nonneg
  have s0 := div_pos p r
  have s1 := (div_le_one r).2 (le_add_of_nonneg_right Y'.rank_nonneg)
  have c := covers_pow_of_share V.polarised_const_rich (f.mul f').over.top o.top s0.le s1 fun M m Λ l => by
    have : Y'.rank * M.hull V.const Λ ≤ Y'.rank * (Y' * M).hull V.const Λ := by
      obtain z | q := Y'.rank_nonneg.eq_or_lt
      · simp [← z]
      exact mul_le_mul_of_nonneg_left (mul_comm M Y' ▸ Sys.hull_le_mul (F := ⊤) V.polarised_const_rich m.source ⟨z, trivial, q⟩ l) q.le
    have hy := hy Z M f m Λ l
    rw [mul_comm Z'] at hy
    field_simp
    linear_combination this + h M m Λ l + hx Z' M f' m Λ l + hy - (Z * Z' * M).hull V.const Λ * e
  generalize exc N A / (exc N A + Y'.rank) = σ at *
  obtain ⟨j, l⟩ := exists_pow_lt_of_lt_one (half_pos one_pos) (show 1 - σ / 2 < 1 by linarith)
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2 * (1 - σ / 2) ^ j) (mul_nonneg two_pos.le (pow_nonneg (by linarith) _)) (by linarith)
  refine ⟨o, fun ε e => (((f.mul f').pow j).covered _ (half_pos e)).imp fun C h => ?_⟩
  filter_upwards [h, t.eventually_le_const (half_pos e)] with n ⟨G, g, h⟩ t
  rw [← pow_mul] at h; rw [mul_pow, ← pow_mul] at t
  exact ⟨G, g, (h.trans (c _ n)).mono (by linarith)⟩

theorem sup_inf (x : Tame V (sys N A)) (y : Tame V (sys N B)) (e : exc N (A ⊔ B) + exc N (A ⊓ B) = exc N A + exc N B) :
    Tame V (sys N (A ⊔ B)) ∧ Tame V (sys N (A ⊓ B)) ∧
      V.chern (sys N (A ⊔ B)) + V.chern (sys N (A ⊓ B)) ≤ V.chern (sys N A) + V.chern (sys N B) := by
  have ⟨n, a, _⟩ := tame_sys.1 x
  have b := (tame_sys.1 y).2.1
  have h (M : Sys Ω) (m : M.Over V.const ⊤) (Λ) (l : 0 ≤ Λ) : exc N (A ⊔ B) * (sys N (A ⊔ B) * M).hull V.const Λ +
      exc N (A ⊓ B) * (sys N (A ⊓ B) * M).hull V.const Λ ≤ exc N A * (sys N A * M).hull V.const Λ + exc N B * (sys N B * M).hull V.const Λ := by
    simpa only [Sys.excess_mul_hull_mul n m l, add_div] using div_le_div_of_nonneg_right (rawHull_submodular₂ V.const l N A B M) m.pos.le
  have s := x.of_le (Y' := sys N (A ⊓ B)) y n (Class.sup _ a b) (by simpa) (by simpa) (by simpa using h)
  have i := x.of_le (Y' := sys N (A ⊔ B)) y n (Class.inf _ a b) (by simpa) (by simpa [add_comm] using e) (by simpa [add_comm] using h)
  refine ⟨s, i, sub_nonneg.1 <| (sum_cls_nonneg (c := ![exc N A, exc N B, -exc N (A ⊔ B), -exc N (A ⊓ B)])
    (Y := ![sys N A, sys N B, sys N (A ⊔ B), sys N (A ⊓ B)]) ?_ ?_ fun M m Λ p => ?_).trans_eq (by simp [Fin.sum_univ_four, chern]; abel)⟩
  · have f {A} (x : Tame V (sys N A)) (z : exc N A ≠ 0) := (tame_sys.1 x).2.2 ((exc_nonneg ..).lt_of_ne' z)
    intro a z; fin_cases a
    exacts [f x z, f y z, f s (neg_ne_zero.1 z), f i (neg_ne_zero.1 z)]
  · simp [Fin.sum_univ_four]; linarith
  · simp [Fin.sum_univ_four]; linarith [h M m Λ p]

end Tame
end SteinbergRankThree.Twisted
