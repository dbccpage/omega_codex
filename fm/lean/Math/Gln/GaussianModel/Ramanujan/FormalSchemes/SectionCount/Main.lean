import Gln.GaussianModel.Ramanujan.FormalSchemes.SectionCount.FormalRows
import Gln.GaussianModel.Ramanujan.FormalSchemes.SectionCount.RowsAsKernel

namespace RamanujanBound.Formal.Space
open Filter RamanujanBound.Formal.Count
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {𝔛 : Space k p} {R : Type} [Ring R] [Algebra k R]

private theorem taylor_formal {n : ℤ} {f : 𝔛.O ⊤} (m : f ∈ 𝔛.deg ⊤ n) (r : R) : (fun y => 𝔛.taylor y f • .C r) ∈ formal (triv 𝔛 R) n :=
  (Submodule.mem_iInf _).2 fun _ => (Submodule.mem_iInf _).2 fun _ => hom_triv.2 (.tmul (mod_germ (.taylor m)) r)

private theorem eq_zero_of_deep {n : ℤ} {N : ℕ} (d : Deep (triv 𝔛 k) n N) {f : 𝔛.O ⊤} (m : f ∈ 𝔛.deg ⊤ n) (z : ∀ y, 𝔛.taylor y f ∈ fil 𝔛 N y) : f = 0 :=
  𝔛.eq_zero_of_taylor (Classical.arbitrary _) m <| by
    have : 𝔛.scalar k _ * _ = _ := congrFun (d.eq_zero (taylor_formal m 1) (null_smul z fun _ => .C 1)) (Classical.arbitrary _)
    simpa using this

theorem exists_sum {n : ℤ} {F : 𝔛.Z → 𝔛.SeriesOver R} (h : ∀ x, 𝔛.IsGermOver n x F) : ∃ (m : ℕ) (c : Fin m → R) (f : Fin m → 𝔛.O ⊤),
    (∀ i, f i ∈ 𝔛.deg ⊤ n) ∧ ∀ x, F x = ∑ i, .C (c i) * 𝔛.scalar R (𝔛.taylor x (f i)) := by
  have reg (x N) := reg_of_isGermOver (x := x) (.of_forall h) N
  choose f m e using fun i => 𝔛.exists_taylor_eq fun x => 𝔛.isGerm_of_forall (U := ⊤) (x := x) (fun N x _ => (reg x N).1 i) trivial
  obtain ⟨N, d⟩ := (eventually_deep (triv 𝔛 R) n).exists
  obtain ⟨s, z⟩ := eventually_expand (K := .univ) fun x _ => (reg x N).mono (pow_le_fil N)
  have := d.eq_zero (sub_mem (mem_formal.2 (isRow_iff.2 fun N x => hom_triv.2 (reg x N))) (sum_mem (t := s) fun i _ => taylor_formal (m i) (base k R i)))
    fun y => by simpa [e] using z y trivial
  refine ⟨s.card, fun i => base k R (s.equivFin.symm i), fun i => f (s.equivFin.symm i), fun _ => m _, fun x => ?_⟩
  rw [sub_eq_zero.1 this, Finset.sum_apply, ← s.sum_coe_sort, ← s.equivFin.symm.sum_comp]
  exact Finset.sum_congr rfl fun _ _ => (scalar_comm ..).eq

variable (𝔛)

instance (n : ℤ) : FiniteDimensional k (𝔛.deg ⊤ n) := by
  obtain ⟨N, d⟩ := (eventually_deep (triv 𝔛 k) n).exists
  rw [← dim_ne_top_iff, ← (𝔛.deg ⊤ n).map_id, ← rel_ker]
  exact ne_top_of_le_ne_top (rel_sec_ne_top 𝔛 N n)
    (rel_le_of_comap (.pi fun y => (𝔛.taylor y).toLinearMap) (fun _ m _ => mod_germ (.taylor m)) fun _ => eq_zero_of_deep d)

theorem eventually_deg_eq_bot : ∀ᶠ n in atBot, 𝔛.deg ⊤ n = ⊥ :=
  (eventually_deep_zero (triv 𝔛 k)).mono fun _ d => eq_bot_iff.2 fun _ m => eq_zero_of_deep d m fun _ => fil_zero.ge trivial

noncomputable def jets (S : Finset 𝔛.Z) (N : ℕ) : 𝔛.O ⊤ →ₗ[k] S → (Fin 𝔛.d → Fin N) → k :=
  .pi fun x => .pi fun α => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)) ∘ₗ (𝔛.taylor x).toLinearMap

theorem count (S : Finset 𝔛.Z) : ∃ a C : ℕ, ∀ N l : ℕ, 0 < N → a * N ≤ l →
    S.card * N ^ 𝔛.d ≤ Module.finrank k ((𝔛.deg ⊤ l).map (𝔛.jets S N)) + C * l ^ (𝔛.d - 1) := by
  obtain ⟨a, C, h⟩ := exists_count (triv 𝔛 k) S
  refine ⟨a, C, fun N l pos le => ?_⟩
  have := (rel_anti (Q := (𝔛.deg ⊤ l).map (𝔛.jets S N)) ?_).trans (h N l pos le)
  · rw [rel, Submodule.map_top, Submodule.range_mkQ, dim_top, dim_eq_finrank] at this
    norm_cast at this
    have e := ((𝔛.deg ⊤ l).map (𝔛.jets S N)).finrank_quotient_add_finrank
    simp [Module.finrank_pi_fintype] at e
    omega
  rintro _ - ⟨F, m, rfl⟩
  obtain ⟨m, c, f, i, e⟩ := exists_sum (F := F) (n := l) fun x => by simpa using mem_formal.1 m x
  exact ⟨∑ i, c i • f i, sum_mem fun _ _ => Submodule.smul_mem _ _ (i _), funext₂ fun x α => by simp [jets, jetsOver, e]⟩

variable {𝔛} [IsRankRing R] (𝒱 : 𝔛.LocalSystem R)

theorem LocalSystem.exists_generators (n : ℤ) : ∃ (m : ℕ) (G : Fin m → 𝔛.Z → 𝔛.SeriesOver R),
    (∀ i, 𝒱.IsRow n (G i)) ∧ ∀ F, 𝒱.IsRow n F → ∃ c : Fin m → R, ∀ x, F x = ∑ i, .C (c i) * G i x := by
  obtain ⟨N, d, big⟩ := ((eventually_deep 𝒱 n).and (eventually_ge_atTop (𝔛.c + 1))).exists
  obtain ⟨A, le, fg, all⟩ := exists_fg_glob 𝒱 N n big
  obtain ⟨m, g, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  choose G mem z using fun i => d.exists_lift (le (Submodule.subset_span ⟨i, rfl⟩))
  refine ⟨m, G, fun i => mem_formal.1 (mem i), fun F h => ?_⟩
  rw [← mem_formal] at h
  obtain ⟨_, i, e⟩ := all F ((Submodule.mem_iInf _).1 h N)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 i
  have := d.eq_zero (sub_mem (sum_mem (t := .univ) fun i _ => Submodule.smul_mem _ (c i) (mem i)) h)
    (by simpa [smul_sub] using add_mem (sum_mem (t := .univ) fun i _ => Submodule.smul_mem _ (c i) (z i)) e)
  exact ⟨c, fun x => by simp [← sub_eq_zero.1 this, MvPowerSeries.smul_eq_C_mul]⟩

theorem LocalSystem.eq_zero_of_forall_mul (x : 𝔛.Z) {c : R} (h : ∃ᶠ n : ℕ in atTop, ∀ F, 𝒱.IsRow n F → F x * .C c = 0) : c = 0 := by
  let _ := IsRankRing.toRankRing R
  by_contra z
  obtain ⟨a, C, count⟩ := exists_count 𝒱 {x}
  obtain ⟨K, big⟩ := ENNReal.exists_nat_mul_gt (a := dim R (R ∙ c)) (b := C * (2 * (a + 1)) ^ (𝔛.d - 1))
    (by simpa [dim_span_singleton] using RankRing.isRank.pos z) (by finiteness)
  obtain ⟨l, le, h⟩ := frequently_atTop.1 h ((K + 1) * (a + 1))
  obtain ⟨N, lt, lo, hi⟩ : ∃ N, K < N ∧ (a + 1) * N ≤ l ∧ l < (a + 1) * (N + 1) :=
    ⟨_, (Nat.le_div_iff_mul_le a.succ_pos).2 le, Nat.mul_div_le .., Nat.lt_mul_div_succ _ a.succ_pos⟩
  let π := ((LinearMap.toSpanSingleton R R c).rangeRestrict.compLeft (Fin 𝔛.d → Fin N)).compLeft ({x} : Finset 𝔛.Z)
  have := (rel_anti (Q := π.ker) ?_).trans (count N l (by omega) (by nlinarith))
  · rw [rel_ker, Submodule.map_top, π.range_eq_top.2 (LinearMap.surjective_rangeRestrict _).comp_left.comp_left, dim_top, ← LinearMap.span_singleton_eq_range] at this
    refine big.not_ge ((ENNReal.mul_le_mul_iff_right (a := N ^ (𝔛.d - 1)) (pow_ne_zero _ (by simp; omega)) (by finiteness)).1 ?_)
    calc _ ≤ (N : ENNReal) ^ (𝔛.d - 1) * (N * dim R (R ∙ c)) := by gcongr
      _ ≤ C * l ^ (𝔛.d - 1) := by rw [← mul_assoc, pow_sub_one_mul (by have := 𝔛.two_le; have := 𝔛.d_eq; omega)]; simpa using this
      _ ≤ C * (2 * (a + 1) * N : ℕ) ^ (𝔛.d - 1) := by gcongr; nlinarith
      _ = _ := by push_cast; rw [mul_pow _ (N : ENNReal)]; ring
  rintro _ - ⟨F, m, rfl⟩
  refine funext₂ fun y α => Subtype.ext ?_
  simpa [π, jetsOver, Finset.mem_singleton.1 y.2] using
    congrArg (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ))) (h F (mem_formal.1 m))

end RamanujanBound.Formal.Space
