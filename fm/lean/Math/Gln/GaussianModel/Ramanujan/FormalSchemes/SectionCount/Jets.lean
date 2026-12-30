import Gln.GaussianModel.Ramanujan.FormalSchemes.SectionCount.ScalarSections

namespace RamanujanBound.Formal.Count
open TopologicalSpace Filter Topology Space IsLocalRing
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {𝔛 : Space k p}
local notation "𝔪" => maximalIdeal 𝔛.Series

theorem mem_maximal {φ : 𝔛.Series} : φ ∈ 𝔪 ↔ φ.constantCoeff = 0 := by simp [isUnit_iff]

theorem exists_jets_at {e : ℕ} {b : ∀ U, 𝔛.O U} {x : 𝔛.Z} (fam : 𝔛.IsFamily e b) (pos : 0 < e) (c : 𝔛.IsChart (𝔛.support b)) (i : x ∈ 𝔛.support b) :
    ∃ a : ℕ, ∀ (N : ℕ) (l : ℤ), a * N ≤ l → ∀ φ, ∃ f ∈ sec 𝔛.idealAt l, f x - φ ∈ 𝔪 ^ N := by
  classical
  have un := (isUnit_taylorSeriesFamily fam).2 i
  have ext (n : ℤ) (φ) : ∀ᶠ m : ℕ in atTop, ∃ f ∈ sec 𝔛.idealAt (m * e + n), ∃ ψ, f x = taylorSeriesFamily 𝔛 b x ^ m * ψ ∧ ψ - φ ∈ 𝔪 ^ 2 := by
    obtain ⟨a, ma, s⟩ := 𝔛.exists_series c i n φ 2
    filter_upwards [𝔛.eventually_extend fam c ma] with m ⟨g, hg, z⟩
    have z := Ideal.mem_map_of_mem (𝔛.series i) z
    rw [𝔛.map_ideal_series c, map_sub, map_mul, map_pow] at z
    have z := SModEq.sub_mem.1 ((((SModEq.sub_mem.2 (series_sub_taylorSeriesFamily fam c i)).symm.pow m).mul .rfl).trans
      ((SModEq.sub_mem.2 z).trans (SModEq.sub_mem.2 (series_sub_taylorSeriesFamily hg c i))))
    refine ⟨taylorSeriesFamily 𝔛 g + Pi.single x (taylorSeriesFamily 𝔛 b x ^ m * 𝔛.series i a - taylorSeriesFamily 𝔛 g x), add_mem (taylorSeriesFamily_mem hg) fun _ => ⟨_, .zero, .of_forall fun y => ?_⟩,
      𝔛.series i a, by simp, mem_maximalIdeal_pow.2 (by simpa [sub_eq_zero] using s)⟩
    by_cases h : y = x
    · rw [h, Pi.single_eq_same]; exact sub_mem (zero_mem _) z
    · simp [h]
  obtain ⟨t, top⟩ := (𝔪).fg_of_isNoetherianRing
  obtain ⟨m, h⟩ := eventually_atTop.1 (((Finset.range e).eventually_all.2 fun n _ => ext n 1).and (t.eventually_all.2 fun φ _ => ext 0 φ))
  have one (l : ℤ) (le : m * e ≤ l) (φ) : ∃ f ∈ sec 𝔛.idealAt l, f x - φ ∈ 𝔪 := by
    lift l to ℕ using le.trans' (by positivity)
    obtain ⟨f, mf, ψ, eq, z⟩ := (h (l / e) ((Nat.le_div_iff_mul_le pos).2 (mod_cast le))).1 (l % e) (by simpa using l.mod_lt pos)
    have z := mem_maximal.1 (Ideal.pow_le_self two_ne_zero z)
    have : (f x).constantCoeff ≠ 0 := isUnit_iff.1 (eq ▸ (un.pow _).mul (isUnit_iff.2 fun d => by simp [d] at z))
    exact ⟨(φ.constantCoeff / (f x).constantCoeff) • f, Submodule.smul_mem _ _ (by rw [← l.div_add_mod' e]; exact mf), mem_maximal.2 (by simp [this])⟩
  have gen : 𝔪 ≤ Ideal.span {φ | φ ∈ 𝔪 ∧ ∃ f ∈ sec 𝔛.idealAt (m * e), f x = φ} := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot ⟨t, top⟩ (maximalIdeal_le_jacobson _) (top.ge.trans (Ideal.span_le.2 fun φ j => ?_))
    obtain ⟨f, mf, ψ, eq, z⟩ := (h m le_rfl).2 φ j
    have : ψ ∈ 𝔪 := sub_add_cancel ψ φ ▸ add_mem (Ideal.pow_le_self two_ne_zero z) (top ▸ Ideal.subset_span j)
    exact sub_sub_cancel ψ φ ▸ Submodule.sub_mem_sup ((Ideal.unit_mul_mem_iff_mem _ (un.pow m)).1
      (Ideal.subset_span ⟨Ideal.mul_mem_left _ _ this, f, mf, eq⟩)) (by rwa [pow_two] at z)
  refine ⟨m * e, fun N => ?_⟩
  induction N with
  | zero => exact fun _ _ _ => ⟨0, by simp⟩
  | succ N ih =>
    intro l le φ
    push_cast at le ih
    obtain ⟨f, mf, z⟩ := one l (by linarith [show (0 : ℤ) ≤ m * e * N by positivity]) φ
    obtain ⟨n, a, v, eq⟩ := Submodule.mem_span_set'.1 (gen z)
    choose mv g mg eg using fun i => (v i).2
    choose h mh eh using fun i => ih (l - m * e) (by linarith) (a i)
    refine ⟨f - ∑ i, h i * g i, sub_mem mf (sum_mem fun i _ => sec_mul (mh i) (mg i)), ?_⟩
    rw [pow_succ]
    convert neg_mem (sum_mem (t := .univ) fun i _ => Ideal.mul_mem_mul (eh i) (mv i)) using 1
    simp only [smul_eq_mul] at eq
    simp [sub_mul, eq, eg]; ring

theorem exists_jets (S : Finset 𝔛.Z) :
    ∃ a : ℕ, ∀ (N : ℕ) (l : ℤ), a * N ≤ l → ∀ φ : Fn 𝔛, ∃ f ∈ sec 𝔛.idealAt l, ∀ x ∈ S, f x - φ x ∈ 𝔪 ^ N := by
  classical
  have (x : 𝔛.Z) : ∃ a : ℕ, ∀ (N : ℕ) (l : ℤ), a * N ≤ l → ∀ φ, ∃ f ∈ sec 𝔛.idealAt l, ∀ y ∈ S, f y - (if y = x then φ else 0) ∈ 𝔪 ^ N := by
    obtain ⟨e, m, b, pos, fam, c, s, cov⟩ := 𝔛.exists_cover (P := fun U => x ∈ U → ∀ y ∈ U, y ∉ S.erase x) fun y =>
      if h : y = x then ⟨⟨_, (S.erase x).isClosed.isOpen_compl⟩, by simp [h], fun _ _ h => h⟩ else ⟨⟨{x}ᶜ, isOpen_compl_singleton⟩, h, (· rfl |>.elim)⟩
    obtain ⟨i, j⟩ := cov x
    obtain ⟨⟨U, out, sub⟩, a, h⟩ := And.intro (s i) (exists_jets_at (fam i) pos (c i) j)
    refine ⟨a + e, fun N l le φ => ?_⟩
    obtain ⟨φ, rfl⟩ := (((isUnit_taylorSeriesFamily (fam i)).2 j).pow N).dvd (a := φ)
    obtain ⟨f, mf, z⟩ := h N (l - N * e) (by push_cast at le; linarith) φ
    refine ⟨_, sec_mul (sec_pow (taylorSeriesFamily_mem (fam i)) N rfl) mf, fun y m => ?_⟩
    split_ifs with d
    · simpa [d, mul_sub] using Ideal.mul_mem_left _ (taylorSeriesFamily 𝔛 (b i) x ^ N) z
    · rw [sub_zero]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (I := 𝔪) (fun u => out (sub j) y (sub ((isUnit_taylorSeriesFamily (fam i)).1 u)) (by simp [d, m])) N)
  choose a h using this
  refine ⟨S.sup a, fun N l le φ => ?_⟩
  choose! f m z using fun x (i : x ∈ S) => h x N l (le.trans' (by gcongr; exact Finset.le_sup i)) (φ x)
  exact ⟨_, sum_mem m, fun y i => by simpa [i] using sum_mem fun x j => z x j y i⟩

end RamanujanBound.Formal.Count
