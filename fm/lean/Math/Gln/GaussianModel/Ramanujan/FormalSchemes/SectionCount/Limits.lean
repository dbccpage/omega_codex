import Gln.GaussianModel.Ramanujan.FormalSchemes.SectionCount.FreeFactorisation

namespace RamanujanBound.Formal.Count
open TopologicalSpace Filter Topology Space IsLocalRing
open MvPowerSeries (C)
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {𝔛 : Space k p} {R : Type} [Ring R] [Algebra k R]
  {𝔞 𝔟 : 𝔛.Z → Ideal 𝔛.Series} {n : ℤ} {x : 𝔛.Z} {N : ℕ} {F G : Over 𝔛 R} {𝒰 𝒱 : 𝔛.LocalSystem R} {t : 𝔛.SeriesOver R} {J : Ideal 𝔛.Series}
local notation "𝔪" => maximalIdeal 𝔛.Series

theorem mem_nul_pow_iff_coeff_eq_zero : t ∈ idealWithCoefficients R (𝔪 ^ N) ↔ ∀ α, α.degree < N → t.coeff α = 0 := by
  simp only [mem_nul_iff_slice_mem, mem_maximalIdeal_pow, coeff_slice]
  exact ⟨fun h α l => (base k R).forall_coord_eq_zero_iff.1 (h · α l), by simp +contextual⟩

theorem le_order_iff : N ≤ t.order ↔ t ∈ idealWithCoefficients R (𝔪 ^ N) :=
  ⟨fun h => mem_nul_pow_iff_coeff_eq_zero.2 fun _ l => MvPowerSeries.coeff_of_lt_order ((Nat.cast_lt.2 l).trans_le h), fun h => MvPowerSeries.nat_le_order (mem_nul_pow_iff_coeff_eq_zero.1 h)⟩

theorem pow_le_maximal : 𝔛.idealAt x ^ N ≤ 𝔪 ^ N :=
  Ideal.pow_right_mono (I := 𝔛.idealAt x) (J := 𝔪) (fun φ m u => isUnit_iff.1 u (constantCoeff_eq (x := x) (ψ := 0) ((sub_zero φ).symm ▸ m))) N

theorem mem_nul_of_forall_sup_pow (h : ∀ N, t ∈ idealWithCoefficients R (J ⊔ 𝔪 ^ N)) : t ∈ idealWithCoefficients R J := mem_nul_iff_slice_mem.2 fun i => Ideal.Quotient.eq_zero_iff_mem.1 <|
  (Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := _ ⧸ J) 𝔪 (maximalIdeal.isMaximal _).ne_top).le <| (Submodule.mem_iInf _).2 fun N => by
    simpa [sup_comm] using mem_nul_iff_slice_mem.1 (h N) i

theorem Reg.of_sums (h : F ∈ 𝔛.sums R n x) : Reg 𝔞 x n F := by
  refine AddSubmonoid.closure_induction ?_ .zero (fun _ _ _ _ => .add) h
  rintro _ ⟨r, f, h, rfl⟩
  simpa only [smul_eq_scalar, (scalar_comm ..).eq] using Reg.tmul (mod_germ h) r

theorem Reg.exists_sums (h : Reg 𝔞 x n F) : ∃ G ∈ 𝔛.sums R n x, ∀ᶠ y in 𝓝 x, F y - G y ∈ idealWithCoefficients R (𝔞 y) := by
  obtain ⟨s, v⟩ := h.expand
  choose g m e using h.1
  refine ⟨∑ i ∈ s, fun y => g i y • C (base k R i), sum_mem fun i _ => AddSubmonoid.subset_closure
    ⟨base k R i, _, m i, funext fun y => (scalar_comm (g i y) _).eq⟩, ?_⟩
  filter_upwards [v, s.eventually_all.2 fun i _ => e i] with y v e
  simpa [sub_smul] using sub_mem v (sum_mem fun i j => Submodule.smul_mem_smul (e i j) (Submodule.mem_top (x := C (base k R i))))

theorem hom_lift (𝔞) (h : F ∈ hom 𝒰 𝒱 𝔟 x n) : ∃ G ∈ hom 𝒰 𝒱 𝔞 x n, F - G ∈ null R 𝔟 := by
  classical
  obtain ⟨G, m, e⟩ := Reg.exists_sums h
  refine ⟨fun y => if twist 𝒰 𝒱 x F y - G y ∈ idealWithCoefficients R (𝔟 y) then C (𝒰.move x y)⁻¹.val * (G y * C (𝒱.move x y).val) else F y,
    (Reg.of_sums m).congr (e.mono fun y e => by rw [twist, ite_eq_left e]; simp [mul_assoc, ← map_mul]), fun y => ?_⟩
  rw [Pi.sub_apply]
  split_ifs with v
  · simpa [twist, sub_mul, mul_sub, mul_assoc, ← map_mul] using mul_mem_nul_left (mul_mem_nul_right v (C (𝒱.move x y).val)) (C (𝒰.move x y)⁻¹.val)
  · simp

theorem reg_of_isGermOver (h : ∀ᶠ y in 𝓝 x, 𝔛.IsGermOver n y F) (N : ℕ) : Reg (𝔛.idealAt ^ N) x n F := by
  obtain ⟨m, o⟩ := 𝔛.exists_order N
  obtain ⟨G, g, e⟩ := h.self_of_nhds m
  refine (Reg.of_sums g).congr ?_
  filter_upwards [h, e.eventually_nhds, (Reg.of_sums (𝔞 := ⊥) g).eventually] with y h e g
  refine mem_nul_of_forall_sup_pow fun K => ?_
  obtain ⟨H, g', e'⟩ := h (max m K)
  rw [← sub_add_sub_cancel' (H y), idealWithCoefficients, Submodule.sup_smul]
  refine Submodule.add_mem_sup (mem_nul_iff_slice_mem.2 fun i => ?_) (le_order_iff.1 (e'.self_of_nhds.trans' (Nat.mono_cast le_sup_right)))
  obtain ⟨f, a, z⟩ := sub_mem ((Reg.of_sums g').1 i) (g.1 i)
  have z : ∀ᶠ z in 𝓝 y, f z = slice 𝔛 i (H z - G z) := z.mono fun _ h => by simpa [sub_eq_zero] using h
  refine z.self_of_nhds ▸ o n y f a ?_
  filter_upwards [z, e, e'] with _ z e e'
  have := sub_mem (le_order_iff.1 e) (le_order_iff.1 (e'.trans' (Nat.mono_cast le_sup_left)))
  rw [sub_sub_sub_cancel_left] at this
  exact z ▸ MvPowerSeries.nat_le_order (mem_maximalIdeal_pow.1 (mem_nul_iff_slice_mem.1 this i))

theorem exists_sum_on_chart {U : Opens 𝔛.Z} (c : 𝔛.IsChart U) (h : ∀ x ∈ U, 𝔛.IsGermOver n x F) (N : ℕ) : ∃ (s : Finset _) (f : _ → 𝔛.O U),
    (∀ i, f i ∈ 𝔛.deg U n) ∧ ∀ y (h : y ∈ U), F y - ∑ i ∈ s, C (base k R i) * 𝔛.scalar R (𝔛.series h (f i)) ∈ idealWithCoefficients R (𝔛.idealAt y ^ N) := by
  have r (x) (i : x ∈ U) := reg_of_isGermOver ((U.2.eventually_mem i).mono h) N
  obtain ⟨s, v⟩ := eventually_expand (K := (U : Set 𝔛.Z)) r
  choose f m e using fun i => 𝔛.exists_of_isGermMod c (N := N) fun x j => (r x j).1 i
  refine ⟨s, f, m, fun y j => ?_⟩
  simp only [← (scalar_comm ..).eq, ← smul_eq_scalar]
  simpa [sub_smul] using sub_mem (v y j) (sum_mem (t := s) fun i _ => Submodule.smul_mem_smul (e i y j) (Submodule.mem_top (x := C (base k R i))))

theorem isRow_iff : 𝒱.IsRow n F ↔ ∀ (N : ℕ) x, F ∈ rows 𝒱 (𝔛.idealAt ^ N) n x := by
  refine ⟨fun h N x => reg_of_isGermOver ((𝒱.move_mul x).mono fun y e => ?_) N, fun h x N => ?_⟩
  · exact ((h y).mul (.const (𝒱.move x y)⁻¹.val) (add_zero n)).congr (e.mono fun z e => by simp [twist, ← e, mul_assoc])
  · obtain ⟨G, m, e⟩ := Reg.exists_sums (h N x)
    exact ⟨G, m, e.mono fun y e => le_order_iff.2 (Submodule.smul_mono_left (pow_le_maximal (x := y)) (by simpa [twist, idealWithCoefficients] using e))⟩

theorem exists_limit {J : ℕ → Ideal 𝔛.Series} (anti : Antitone J) (small : ∀ N, ∃ i, J i ≤ 𝔪 ^ N) {u : ℕ → 𝔛.SeriesOver R}
    (h : ∀ i, u (i + 1) - u i ∈ idealWithCoefficients R (J i)) : ∃ t, ∀ i, t - u i ∈ idealWithCoefficients R (J i) := by
  have far {i j} (l : i ≤ j) : u j - u i ∈ idealWithCoefficients R (J i) := by
    induction j, l using Nat.le_induction with
    | base => simp
    | succ j l a => simpa using (idealWithCoefficients R (J i)).add_mem (Submodule.smul_mono_left (anti l) (h j)) a
  choose m le using small
  have eq {N j α} (l : m N ≤ j) (d : α.degree < N) : (u j).coeff α = (u (m N)).coeff α :=
    sub_eq_zero.1 (mem_nul_pow_iff_coeff_eq_zero.1 (Submodule.smul_mono_left (le N) (far l)) α d)
  obtain ⟨t, e⟩ : ∃ t : 𝔛.SeriesOver R, ∀ α, t.coeff α = (u (m (α.degree + 1))).coeff α := ⟨fun α => (u (m (α.degree + 1))).coeff α, fun _ => rfl⟩
  refine ⟨t, fun i => mem_nul_of_forall_sup_pow fun N => ?_⟩
  rw [← sub_add_sub_cancel' (u (max i (m N))), idealWithCoefficients, Submodule.sup_smul]
  refine Submodule.add_mem_sup (far le_sup_left) (mem_nul_pow_iff_coeff_eq_zero.2 fun α d => ?_)
  rw [map_sub, e, eq le_sup_right d, ← eq (le_max_left _ (m N)) α.degree.lt_succ_self, eq le_sup_right d, sub_self]

end RamanujanBound.Formal.Count
