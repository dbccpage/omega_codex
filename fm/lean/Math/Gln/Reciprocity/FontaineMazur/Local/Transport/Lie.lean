import Gln.Reciprocity.FontaineMazur.Local.Tower
import Gln.ForMathlib.Lie.CompactGroups.Structure.Theorems

noncomputable section

open Set Function

namespace FontaineMazurTheory.Local.Tower

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} (T : Tower K Ω G)

theorem exists_radius_lift : ∃ r > 0, ∀ h, T.lieDist h 1 < r → ∃ j, T.rep j = 1 ∧ T.gal j = T.gal h := by
  have isOpen := Science.CompactGroups.isOpen_connectedComponentOfOne (QuotientGroup.lift T.rep.ker T.rep le_rfl)
    ((QuotientGroup.isQuotientMap_mk _).continuous_iff.2 T.continuous_rep)
    ((injective_iff_map_eq_one _).2 (QuotientGroup.mk_surjective.forall.2 fun k h => (QuotientGroup.eq_one_iff k).2 h))
  obtain ⟨r, pos, far⟩ := (isOpen.preimage QuotientGroup.continuous_mk).isClosed_compl.isCompact.exists_forall_le'
    (f := fun h => T.lieDist h 1) (a := 0) (by fun_prop) fun h out => (T.lieDist_nonneg h 1).lt_of_ne' fun e => out <| by
      rw [T.lieDist_eq_zero, map_one] at e
      rw [mem_preimage, (QuotientGroup.eq_one_iff (N := T.rep.ker) h).2 e]
      exact Subgroup.one_mem _
  refine ⟨r, pos, fun h lt => ?_⟩
  have mem := not_not.1 (mt (far h) lt.not_ge)
  let H : ClosedSubgroup Gal(Ω/ℚ) :=
    ⟨T.rep.ker.map T.gal, ((isClosed_singleton.preimage T.continuous_rep).isCompact.image T.continuous_gal).isClosed⟩
  show T.gal h ∈ H.toSubgroup
  rw [ProfiniteGrp.closedSubgroup_eq_sInf_open H, Subgroup.mem_sInf]
  rintro U ⟨hU, le⟩
  let V : OpenSubgroup (K ⧸ T.rep.ker) :=
    ⟨(U.comap T.gal).map (QuotientGroup.mk' _), QuotientGroup.isOpenMap_coe _ (hU.preimage T.continuous_gal)⟩
  obtain ⟨k, hk, e⟩ := V.isClopen.connectedComponent_subset V.one_mem mem
  simpa using U.mul_mem hk (le ⟨_, QuotientGroup.eq.1 e, rfl⟩)

theorem exists_lie_net : ∃ c : ℝ, 0 < c ∧ ∀ {X : Type} (S : Set X) (f : X → K) {r : ℝ}, 0 < r → r ≤ 1 →
    ∃ s : Finset X, ↑s ⊆ S ∧ s.card ≤ (c / r) ^ T.rank ^ 2 ∧ ∀ x ∈ S, ∃ y ∈ s, T.lieDist (f x) (f y) < r := by
  classical
  obtain ⟨b, b0, bound⟩ := (isCompact_range T.continuous_vector).isBounded.exists_pos_norm_le
  refine ⟨2 * b * (T.rank + 1) + 1, by positivity, fun {X} S f r r0 r1 => ?_⟩
  obtain ⟨η, η0, rfl⟩ : ∃ η : ℝ, 0 < η ∧ (T.rank + 1) * η = r := ⟨r / (T.rank + 1), by positivity, by field_simp⟩
  let a x i := (SheetGroup.vector T.rep (f x) i + b) / η
  have range x i : 0 ≤ a x i ∧ a x i ≤ 2 * b / η := by
    have := abs_le.1 ((PiLp.norm_apply_le (SheetGroup.vector T.rep (f x)) i).trans (bound _ ⟨_, rfl⟩))
    exact ⟨div_nonneg (by linarith) η0.le, div_le_div_of_nonneg_right (by linarith) η0.le⟩
  let cell (x : S) i : Fin (⌊2 * b / η⌋₊ + 1) := ⟨⌊a x i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (range x i).2)⟩
  refine ⟨Finset.univ.image fun c : Set.range cell => (rangeSplitting cell c).1, fun x hx => ?_, ?_,
    fun x hx => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨_, ⟨x, hx⟩, rfl⟩), ?_⟩⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    exact Subtype.prop _
  · grw [Finset.card_image_le, Finset.card_univ, Fintype.card_subtype_le]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← sq]
    push_cast
    gcongr
    grw [Nat.floor_le (by positivity), add_div]
    exact add_le_add (le_of_eq (by field_simp)) ((one_le_div r0).2 r1)
  have same := apply_rangeSplitting cell ⟨_, ⟨x, hx⟩, rfl⟩
  generalize rangeSplitting cell _ = y at same
  have near i : dist (SheetGroup.vector T.rep (f x) i) (SheetGroup.vector T.rep (f y) i) ≤ η := by
    have e : (⌊a y i⌋₊ : ℝ) = ⌊a x i⌋₊ := congrArg (fun c => ((c i).1 : ℝ)) same
    have : |a x i - a y i| ≤ 1 := abs_le.2 <| by
      constructor <;> linarith [Nat.floor_le (range x i).1, Nat.floor_le (range y i).1,
        Nat.lt_floor_add_one (a x i), Nat.lt_floor_add_one (a y i)]
    simpa only [a, ← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos η0, div_le_one η0, Real.dist_eq] using this
  rw [lieDist, EuclideanSpace.dist_eq, Real.sqrt_lt' r0]
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (near i) 2).trans_lt ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← sq, mul_pow]
  push_cast
  gcongr
  linarith

end FontaineMazurTheory.Local.Tower
