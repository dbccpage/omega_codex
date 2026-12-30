import Gln.Motives.AbelianVarieties.Shtukas.Positivity.ActionOnLeadingDigits
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Limits
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAllPlaces
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Lemmas
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.GaloisLevels
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology Fibre Index MeasureTheory
variable [NoisesExist] [StateTheory] [HeightAverageLaws] {W : HeightedPlaceSystem} {I : Index} {m : Motive}

theorem exists_bounded_span {κ : Type} {k : ℕ} (a : κ → Fin k → ℝ) (bdd : ∀ j l, |a j l| ≤ 2) :
    ∃ (t : Finset κ) (C : ℕ), ∀ j, ∃ b : t → ℝ, (∀ q, |b q| ≤ C) ∧ ∀ l, ∑ q, b q * a q l = a j l := by
  classical
  obtain ⟨u, sub, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℝ) (Set.range a)).1 (IsNoetherian.noetherian _)
  obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.1 (Set.image_univ ▸ sub)
  let L := Fintype.linearCombination ℝ fun q : t => a q
  obtain ⟨C, h0, hC⟩ := (LinearMap.toContinuousLinearMap L.rangeRestrict).exists_preimage_norm_le L.surjective_rangeRestrict
  refine ⟨t, ⌈C * 2⌉₊, fun j => ?_⟩
  obtain ⟨b, hb, le⟩ := hC ⟨a j, by
    rw [Fintype.range_linearCombination]
    exact Submodule.span_mono (by simp [Set.subset_def]) (e.le (Submodule.subset_span ⟨j, rfl⟩))⟩
  refine ⟨b, fun q => (norm_le_pi_norm b q).trans (le.trans (.trans ?_ (Nat.le_ceil _))), fun l => ?_⟩
  · exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg zero_le_two).2 (bdd j)) h0.le
  · simpa [L, Fintype.linearCombination_apply] using congrFun (congrArg Subtype.val hb) l

namespace Flags.Basic
variable {D : Flags W I m} {p τ : ℕ} (h : D.Basic p) {s s' : I → ℝ} {φ ψ : W.Fibre I}
include h

theorem eq_of_finer (hs : ∀ i, 0 < s i) (hs' : ∀ i, 0 < s' i) (τ4 : τ ≤ 4 * D.top) (f : φ.Finer ψ)
    (e : φ.N (D.P s τ) = φ.N (D.P s' τ)) : ψ.N (D.P s τ) = ψ.N (D.P s' τ) := by
  have a (φ) := (h.state hs τ4 φ).1
  have b (φ) := (h.state hs' τ4 φ).1
  have := (a φ).finite
  exact le_antisymm (((a ψ).N_le_iff (b ψ)).2 (f.mor (((a φ).N_le_iff (b φ)).1 e.le)))
    (((b ψ).N_le_iff (a ψ)).2 (f.mor (((b φ).N_le_iff (a φ)).1 e.ge)))

theorem fixed_of_dense {Q : ℝ} (hQ : 1 < Q) (hs : ∀ i, 0 < s i) (le : ∀ i, Q * s i ≤ s' i) (τ4 : τ ≤ 4 * D.top)
    {g : I → GalQ} {A : AddSubgroup (φ.E D.X)}
    (k : ∀ (N : ℕ) (r : Fin N) (j : I → ℕ), (∀ i, 1 ≤ j i) → ∀ y, φ.hom (D.conj g) (φ.hom D.y₂ y) = φ.hom D.y₂ y →
      (y ∈ φ.N (D.P (fun i => Q ^ j i * (Q ^ (r / N : ℝ) * s i)) τ) ↔ y ∈ A))
    (y) (e : φ.hom (D.conj g) (φ.hom D.y₂ y) = φ.hom D.y₂ y) : y ∈ φ.N (D.P s' τ) ↔ y ∈ A := by
  have Q0 : 0 < Q := by linarith
  have hs' (i) : 0 < s' i := (mul_pos Q0 (hs i)).trans_le (le i)
  let G (i) := (D.conj g i).comp (D.y₂ i) - D.y₂ i
  have mem (y) : y ∈ (φ.hom G).ker ↔ φ.hom (D.conj g) (φ.hom D.y₂ y) = φ.hom D.y₂ y := by
    rw [AddMonoidHom.mem_ker, hom_sub, sub_eq_zero, hom_hom]
  suffices φ.N (D.P s' τ) ⊓ (φ.hom G).ker = A ⊓ (φ.hom G).ker by
    simpa only [AddSubgroup.mem_inf, mem, e, and_true] using SetLike.ext_iff.1 this y
  refine Limits.inf_ker_eq (h.state hs' τ4 φ).1 G fun η hη => ?_
  obtain ⟨C, lip⟩ := h.lipschitz τ4
  obtain ⟨N, N0, hN⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat (|C| * Real.log Q)).eventually_le_const hη)).exists
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  let u (i) := Real.logb Q (s' i / s i)
  have u1 (i) : 1 ≤ u i := (Real.le_logb_iff_rpow_le hQ (div_pos (hs' i) (hs i))).2 (by simpa [le_div_iff₀ (hs i)] using le i)
  let n (i) := ⌊u i * N⌋₊
  obtain ⟨r, hr⟩ : ∃ r : Fin N, ∀ᶠ i in I.𝒰, n i % N = r :=
    Ultrafilter.eventually_exists_iff.1 (.of_forall fun i => ⟨⟨_, Nat.mod_lt (n i) N0⟩, rfl⟩)
  have pos (i) : 0 < Q ^ (n i / N) * (Q ^ (r / N : ℝ) * s i) := by have := hs i; positivity
  refine ⟨_, (h.state pos τ4 φ).1, ?_, SetLike.ext fun y => and_congr_left fun e => k N r _ (fun i =>
    Nat.div_pos (Nat.le_floor (le_mul_of_one_le_left N0'.le (u1 i))) N0) y ((mem y).1 e)⟩
  filter_upwards [lip _ _ hs' pos, hr] with i lip hr
  refine lip.trans (mul_le_mul_of_nonneg_right (.trans ?_ hN) (Real.sqrt_nonneg _))
  have L := Real.log_pos hQ
  have dm : (N : ℝ) * (n i / N : ℕ) + r = n i := by exact_mod_cast hr ▸ Nat.div_add_mod (n i) N
  have : Real.log (s' i / (Q ^ (n i / N) * (Q ^ (r / N : ℝ) * s i))) = (u i * N - n i) * (Real.log Q / N) := by
    have := hs i
    simp only [u, Real.logb]
    rw [Real.log_div (hs' i).ne' (pos i).ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) this.ne', Real.log_pow, Real.log_rpow Q0, Real.log_div (hs' i).ne' this.ne', ← dm]
    field_simp
    ring
  have f₁ : n i ≤ u i * N := Nat.floor_le (by have := u1 i; positivity)
  have f₂ : u i * N < n i + 1 := Nat.lt_floor_add_one _
  rw [this, mul_div_assoc]
  refine mul_le_mul (le_abs_self C) ?_ (abs_nonneg _) (abs_nonneg _)
  rw [abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
  exact mul_le_of_le_one_left (by positivity) (by linarith)

theorem low {δ : I → ℝ} (hδ : ∀ i, 0 < δ i) (hs : ∀ i, 0 < s i) {b : ℝ} (hb : I.HasSize (fun i => s i / δ i) b)
    (le : D.a ≤ b) (lo : 2 * D.a + 3 ≤ τ) (hi : τ ≤ D.top) : D.At p fun ω => ∀ j f,
      (∀ᶠ i in I.𝒰, ∀ b, D.conj (fun i => W.frob (ω i)) i (D.y₂ i (f i b)) = D.y₂ i (f i b)) →
      let φ := W.fibre I ω fun i => δ i * I.U i ^ 20
      φ.Mor (D.T j) (D.P s τ) f →
      (∀ u : ℚ, 0 < u → (W.fibre I ω 0).Mor (D.T j) (D.P (fun i => u * δ i * √(D.x i)) τ) f) ∧
      (φ.N (D.T j)).map (φ.hom f) ≤ φ.N (D.P δ τ) ⊔ φ.N (D.Lo δ τ) := by
  have τ3 : τ ≤ 3 * D.top := by omega
  have τ4 : τ ≤ 4 * D.top := by omega
  have U (i) : 0 < I.U i := by linarith [I.one_le i]
  have x0 := D.x_pos
  have hΔ (i) : 0 < δ i * I.U i ^ 20 := mul_pos (hδ i) (pow_pos (U i) _)
  have sU := I.hasSize_U.pow₀ 20
  let Δ (u : {u : ℚ // 0 < u}) (i) : ℝ := u.1 * δ i / √(D.x i)
  have u0 (u : {u : ℚ // 0 < u}) : (0 : ℝ) < u.1 := by exact_mod_cast u.2
  have pos (u i) : 0 < Δ u i := div_pos (mul_pos (u0 u) (hδ i)) (Real.sqrt_pos.2 (x0 i))
  have mul (u) : Δ u * D.x = fun i => u.1 * δ i * √(D.x i) := funext fun i => by
    simp only [Δ, Pi.mul_apply]; rw [div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]
  have n : D.Near δ ((fun i => δ i * I.U i ^ 20) * D.x) := .of_size hδ (fun i => mul_pos (hΔ i) (x0 i))
    ((D.size_x.mul₀ sU).cast (fun i => by have := hδ i; simp only [Pi.mul_apply]; field_simp) rfl) (by positivity) le_rfl
  filter_upwards [h.fixed_at hs hΔ (sub_nonneg.2 le) (((hb.div D.size_x).div₀ sU).cast (fun i => by ring) rfl) τ3,
    h.joint (.refl hδ) n lo τ3,
    h.graph_at hδ hΔ (sU.inv₀.cast (fun i => by have := hδ i; field_simp) rfl).moderate,
    nearly_forall fun u => h.fixed_at (b := b - D.a / 2) hs (pos u) (by linarith [D.one_le_a])
      (((hb.div D.size_x.sqrt).div₀ (.const (u0 u))).cast (fun i => by rw [← Pi.mul_apply, mul]; ring) rfl) τ3]
    with ω a c g d o j f fix
  intro φ mor
  have st (φ) := (h.state hs τ4 φ).1
  have := (st φ).finite
  have fx (ψ : W.Fibre I) (w) : ψ.hom (D.conj fun i => W.frob (ω i)) (ψ.hom D.y₂ (ψ.hom f w)) = ψ.hom D.y₂ (ψ.hom f w) := by
    simp only [hom_hom]
    exact DFunLike.congr_fun (hom_congr (fix.mono fun i e => AddMonoidHom.ext e)) _
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [← mul ⟨u, hu⟩]
    refine (W.fibre_finer ω (Δ := Δ ⟨u, hu⟩) 0 le_rfl (by simp)).mor ?_
    have fin : φ.Finer (W.fibre I ω (Δ ⟨u, hu⟩)) := W.fibre_finer ω u (u0 ⟨u, hu⟩).le <| by
      filter_upwards [(D.size_x.tendsto_atTop (by linarith [D.one_le_a])).eventually_ge_atTop 1] with i x1
      exact (div_le_self (mul_pos (u0 ⟨u, hu⟩) (hδ i)).le (Real.one_le_sqrt.2 x1)).trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (hδ i).le (one_le_pow₀ (I.one_le i))) (u0 ⟨u, hu⟩).le)
    exact ((h.state_T j _).mor_iff (h.state (fun i => mul_pos (pos _ i) (x0 i)) τ4 _).1).2 fun w hw =>
      (d ⟨u, hu⟩ o _ (fx _ w)).1 (((h.state_T j _).mor_iff (st _)).1 (fin.mor mor) w hw)
  · rintro _ ⟨w, hw, rfl⟩
    exact (c o _ (g o τ τ3)).2 (AddSubgroup.mem_sup_left
      ((a o _ (fx _ w)).1 (((h.state_T j _).mor_iff (st _)).1 mor w hw)))

theorem exists_constant (per : D.Periodic p) (μ : Measure W.Place) [IsProbabilityMeasure μ]
    (hμ : ∀ P, D.At p P → ∀ᶠ ω in I.nearly fun _ => μ, P ω) (hp : 1 < p) :
    ∃ δ : I → ℝ, (∀ i, 0 < δ i) ∧ ∃ᶠ ω in I.nearly fun _ => μ, D.Constant δ ω := by
  obtain ⟨f, c, B, Θ, hf, hc, orth, per⟩ := per
  have top := D.le_top
  have one (i : I) : 0 < (1 : I → ℝ) i := one_pos
  have U (i) : 0 < I.U i := by linarith [I.one_le i]
  have st (τ : {τ // τ ≤ 4 * D.top}) (φ) := (h.state one τ.2 φ).1
  have := (st ⟨0, by omega⟩ (W.generic I)).finite
  obtain ⟨δ₁, p₁, e₁⟩ := Limits.exists_depth μ _ fun τ => st τ _
  obtain ⟨δ₂, p₂, e₂⟩ := Limits.exists_depth μ _ fun q : ℕ × _ => (h.state_T q.1 _).oplus (st q.2 _)
  simp only [pow_mul (p : ℝ)] at per
  have hQ : (1 : ℝ) < p ^ f := one_lt_pow₀ (by exact_mod_cast hp) (by omega)
  generalize (p : ℝ) ^ f = Q at per hQ
  have Q0 : 0 < Q := by linarith
  choose J J1 hJ using fun i => ((eventually_ge_atTop 1).and ((tendsto_pow_atTop_atTop_of_one_lt hQ).inv_tendsto_atTop
    |>.eventually_le_const (lt_min (p₁ i) (p₂ i)))).exists
  let s (i) := (Q ^ J i)⁻¹
  have hs (i) : 0 < s i := by positivity
  have up : (fun i => Q ^ J i * s i) = 1 := funext fun i => mul_inv_cancel₀ (by positivity)
  have Qs (i) : Q * s i ≤ 1 := (mul_le_mul_of_nonneg_right (le_self_pow₀ hQ.le (by have := J1 i; omega)) (hs i).le).trans
    (congrFun up i).le
  let B' := max B D.a
  let Δ (i) := s i * Real.exp (-B' * I.U i)
  have hΔ (i) : 0 < Δ i := by positivity
  have Δs (i) : Δ i ≤ s i := mul_le_of_le_one_right (hs i).le <| Real.exp_le_one_iff.2 <|
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (le_max_of_le_right (by positivity))) (U i).le
  have sz : I.HasSize (fun i => s i / Δ i) B' :=
    (HasSize.exp (-B')).inv.cast (fun i => by have := hs i; simp only [Δ]; field_simp) (neg_neg _)
  let b (r : Σ N, Fin N) (i) := Q ^ (r.2 / r.1 : ℝ) * s i
  have hb (r i) : 0 < b r i := by positivity
  have szb (r) : I.HasSize (fun i => b r i / Δ i) B' :=
    (sz.const_mul (Real.rpow_pos_of_pos Q0 _)).cast (fun i => (mul_div_assoc ..).symm) rfl
  have neg {s : I → ℝ} (k : I.HasSize (fun i => s i / Δ i) B') : I.Negligible (Δ * D.x / s) :=
    (D.size_x.div k).sizeLE.cast (fun i => by simp [div_div_eq_mul_div, mul_comm]) (sub_nonpos.2 (le_max_right _ _))
  have same {s : I → ℝ} (hs : ∀ i, 0 < s i) (k : I.HasSize (fun i => s i / Δ i) B') {C : ℝ} (hC : 0 < C) :=
    h.same_at hs (fun i => mul_pos hC (hs i)) ((HasSize.const hC).cast (fun i => by simp [(hs i).ne']) rfl) hΔ k.moderate (neg k)
  let δ (i) := Δ i / I.U i ^ 20
  have hδ (i) : 0 < δ i := div_pos (hΔ i) (pow_pos (U i) _)
  have δΔ : (fun i => δ i * I.U i ^ 20) = Δ := funext fun i => div_mul_cancel₀ _ (pow_pos (U i) _).ne'
  refine ⟨δ, hδ, frequently_iff_forall_eventually_exists_and.2 fun {R} hR => ?_⟩
  let row (ω) (q : ℕ × Fin D.k) := (Θ ω (q.1 + 1) - 1) q.2
  let A (z : Finset (ℕ × Fin D.k) × ℕ) := {ω | ∀ j, ∃ b : z.1 → ℝ, (∀ q, |b q| ≤ z.2) ∧ ∀ l, ∑ q, b q * row ω q l = row ω j l}
  obtain ⟨⟨t, C⟩, pos⟩ : ∃ z, 0 < μ (A z) := exists_measure_pos_of_not_measure_iUnion_null <| by
    suffices ⋃ z, A z = .univ by rw [this]; simp
    refine Set.iUnion_eq_univ_iff.2 fun ω => Prod.exists.2 (exists_bounded_span (row ω) fun q l => ?_)
    have o := congrFun₂ (orth ω (q.1 + 1)) l l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at o
    refine (abs_sub _ _).trans ((add_le_add ?_ ?_).trans one_add_one_eq_two.le)
    · rw [abs_le_one_iff_mul_self_le_one, ← o]
      exact Finset.single_le_sum (f := fun k => Θ ω _ k l * Θ ω _ k l) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ _)
    · rw [Matrix.one_apply]; split_ifs <;> simp
  have per' (r) := hμ _ <| per (b r) (hb r) fun i => (mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le hQ.le (div_le_one_of_le₀ (by exact_mod_cast r.2.2.le) (by positivity))) (hs i).le).trans (Qs i)
  obtain ⟨ω, ⟨hR, deg, rk₁, rk₂, gr, per, sb, sj, low⟩, tight⟩ := exists_mem_of_nearly (A := fun _ => A (t, C)) pos
    (.of_forall fun _ => le_rfl) <| hR.and <| (hμ (Shtuka.DegOne W fun _ => m.V) (.of_forall fun _ => id)).and <|
    (e₁ Δ fun i => (Δs i).trans (le_min_iff.1 (hJ i)).1).and <| (e₂ Δ fun i => (Δs i).trans (le_min_iff.1 (hJ i)).2).and <|
    (hμ _ (h.graph_at hs hΔ sz.moderate)).and <| (nearly_forall per').and <|
    (nearly_forall fun r : Σ N, Fin N => hμ _ (same hs sz (Real.rpow_pos_of_pos Q0 (r.2 / r.1 : ℝ)))).and <|
    (nearly_forall fun r => nearly_forall fun j : ℕ => hμ _ (same (hb r) (szb r) (pow_pos Q0 j))).and <|
    nearly_forall fun τ : {τ // 2 * D.a + 3 ≤ τ ∧ τ ≤ D.top} => hμ _ <| h.low hδ hs (b := B')
      ((sz.mul₀ (I.hasSize_U.pow₀ 20)).cast (fun i => by simp only [δ, div_div_eq_mul_div]; ring) rfl) (le_max_right _ _) τ.2.1 τ.2.2
  refine ⟨ω, ?_, hR⟩
  replace per (r) {Δ' : I → ℝ} (le : ∀ i, Δ' i ≤ Δ i) := per r Δ' fun i => (le i).trans <|
    mul_le_mul (le_mul_of_one_le_left (hs i).le (Real.one_le_rpow hQ.le (by positivity)))
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _)) (U i).le)) (Real.exp_pos _).le (hb r i).le
  have b0 : b ⟨1, 0⟩ = s := by simp [b]
  have const (r) {Δ' : I → ℝ} (le : ∀ i, Δ' i ≤ Δ i) {τ} (hτ : τ ≤ D.top) : let φ := W.fibre I ω Δ'
      D.Graph φ (τ + 12) (φ.N (D.P s (τ + 12))) → ∀ j : I → ℕ, (∀ i, 1 ≤ j i) →
      ∀ y, φ.hom (D.conj fun i => W.frob (ω i)) (φ.hom D.y₂ y) = φ.hom D.y₂ y →
      (y ∈ φ.N (D.P (fun i => Q ^ j i * b r i) τ) ↔ y ∈ φ.N (D.P s τ)) := by
    intro φ g j hj y e
    have fin : (W.fibre I ω Δ).Finer φ := W.fibre_finer ω 1 zero_le_one (.of_forall (by simpa using le))
    have eq {τ} (k : τ ≤ 3 * D.top) := h.eq_of_finer (hb r) hs (by omega) fin (sb r τ k)
    rw [← eq (by omega)] at g ⊢
    have pow (j : I → ℕ) := conj_zpow deg (fun i => j i) e
    simp only [zpow_natCast] at pow
    obtain ⟨T, T'⟩ := per r le j hj
    refine h.mem_iff_of_turns T T' (hb r) (fun i => by positivity) hc (fun _ => orth _ _) hτ g (pow _)
      (by simpa only [zpow_neg, zpow_natCast, Pi.inv_def] using conj_zpow deg (fun i => -(f * j i : ℕ)) e) fun z hz ez l => ?_
    have k (q : t) := h.ann_of_turns (τ := τ) (per r le (fun _ => q.1.1 + 1) (by simp)).1 (hb r) (fun i => by positivity) hc
      (fun _ => orth _ _) (by omega) g hz
      ((h.eq_of_finer (fun i => by positivity) (hb r) (by omega) fin (sj r _ τ (by omega))).ge hz) (ez ▸ pow _) q.1.2
    have (i : I) : ∃ w : t → ℝ, ω i ∈ A (t, C) → (∀ q, |w q| ≤ C) ∧ ∀ l', ∑ q, w q * row (ω i) q l' = row (ω i) (j i - 1, l) l' := by
      by_cases a : ω i ∈ A (t, C)
      exacts [(a _).imp fun _ k _ => k, ⟨0, fun k => (a k).elim⟩]
    choose w hw using this
    refine (h.ann_sum .univ (b := fun q i => w i q) (by omega) hc (h.le_real φ (hb r) (by omega) hz) k
      fun q => (SizeLE.const C).of_le (tight.mono fun i a => (hw i a).1 q)).congr (tight.mono fun i a l' => ?_)
    simpa only [row, Nat.sub_add_cancel (hj i)] using (hw i a).2 l'
  have turns {Δ' : I → ℝ} (le : ∀ i, Δ' i ≤ Δ i) := per ⟨1, 0⟩ le J J1
  have const₁ {Δ' : I → ℝ} (le : ∀ i, Δ' i ≤ Δ i) {τ} (hτ : τ ≤ D.top) (g) := const ⟨1, 0⟩ le hτ g J J1
  simp only [b0, up] at turns const₁
  have z (i) : (0 : I → ℝ) i ≤ Δ i := (hΔ i).le
  have g₁ {τ} (k : τ ≤ 2 * D.top) : D.Graph (W.fibre I ω 0) τ ((W.fibre I ω 0).N (D.P 1 τ)) := by
    have τ4 : τ ≤ 4 * D.top := by omega
    rw [h.graph_iff_rk one τ4, ← rk₁ ⟨τ, τ4⟩, ← h.graph_iff_rk one τ4]
    exact h.graph_of_turns (turns fun _ => le_rfl).1 one hc (fun _ => orth _ _) (by omega) (gr _ (by omega))
  have g₀ {τ} (k : τ ≤ D.top) : D.Graph (W.fibre I ω 0) (τ + 12) ((W.fibre I ω 0).N (D.P s (τ + 12))) :=
    h.graph_of_turns (turns z).2 hs hc (fun _ => mul_eq_one_comm.1 (orth _ _)) (by omega) (g₁ (by omega))
  refine ⟨fun τ k => g₁ (by omega), fun τ k s' hs' y e => ?_, fun {j τ} F lo hi fix mor => low ⟨τ, lo, hi⟩ j F fix ?_⟩
  · exact (h.fixed_of_dense hQ hs (fun i => (Qs i).trans (hs' i)) (by omega) (fun N r => const ⟨N, r⟩ z k (g₀ k)) y e).trans
      (const₁ z k (g₀ k) y e).symm
  · have τ4 : τ ≤ 4 * D.top := by omega
    rw [δΔ]
    have mor : (W.fibre I ω Δ).Mor (D.T j) (D.P 1 τ) F := by
      rw [(h.state_T j _).mor_iff_rk (st ⟨τ, τ4⟩ _), ← (st ⟨τ, τ4⟩ _).dim_N, (h.dims _ one τ4).1] at mor ⊢
      exact (rk₂ (j, ⟨τ, τ4⟩) _ _).trans_le mor
    refine ((h.state_T j _).mor_iff (h.state hs τ4 _).1).2 fun w hw => (const₁ (fun _ => le_rfl) hi (gr _ (by omega)) _ ?_).1
      (((h.state_T j _).mor_iff (st ⟨τ, τ4⟩ _)).1 mor w hw)
    simp only [hom_hom]
    exact DFunLike.congr_fun (hom_congr (fix.mono fun i e => AddMonoidHom.ext e)) _

end Flags.Basic

theorem isPositive_of (E : PeriodsExist W) : Covered W m → m.IsPositive W := by
  rintro ⟨X, K, cov, ⟨F⟩, m', F', full⟩ I v x q fx
  have out : v.p ∉ X.S := F.ramified ▸ fx.notMem
  obtain ⟨D', b', tame, -⟩ := E I m' X K F' v.p cov fx.prime out
  obtain ⟨D, b, -, k⟩ := E I m X K F v.p cov fx.prime out
  obtain ⟨per, sign⟩ := k (tame full b'.hasUnit)
  have := W.isProbability_anchored (v := v) m.V.isOpen_G (.inr fx.prime)
  obtain ⟨δ, hδ, fr⟩ := b.exists_constant per (W.anchored m.V.G v) (fun P a => Shtuka.HoldsAtPlacesOverPrimeSequence.anchored (v := fun _ => v)
    (H := fun _ => m.V.G) a (.of_forall fun _ => m.V.isOpen_G) (.of_forall fun _ => le_rfl) (m.small I).degree
    (.of_forall fun _ => fx.degOne)) fx.prime.one_lt
  obtain ⟨ω, a, c⟩ := (fr.and_eventually (sign v rfl x q fx δ hδ)).exists
  exact c a

end ShtukaTheory.Positive
