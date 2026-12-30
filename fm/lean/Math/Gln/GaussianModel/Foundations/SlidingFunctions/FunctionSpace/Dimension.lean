import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.DigitBlocks
import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.NearIdentitySets
import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.Coherence
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Staircase

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} {N d : ℕ}

omit [Sheaves L] [Places L] in
theorem Space.exists_stair (d : ℕ) {K B : ℕ} (hK : 0 < K) (hB : 0 < B) : ∃ u : Fin d → Controls ℓ → ℝ, (∀ j, Finitary (u j)) ∧
    ∀ s n, ∃ (ϱ : L.SubspaceFlag) (y : Fin d → L.SubspaceFlag), IsOrthogonalStaircase ϱ y ∧ ∀ (i) (b : Fin s → ℤ_[ℓ]) (f : Fin d → ℝ), Ample (K * B) n b →
      ∑ j, |f j - if i = j then 1 else 0| ≤ 1 / (ℓ ^ B : ℕ) →
        d2 (ϱ + c.mark (K * B) n b fun x => ↑(∑ j, u j x * f j)) (ϱ + y i) ≤ (c.C + 4) / √B := by
  have card : Nat.card (Fin K → Fin d → ZMod (ℓ ^ B)) = ℓ ^ (K * d * B) := by simp; ring
  obtain ⟨U, -⟩ := exists_register (I := ℕ) _ card ∅
  let ext (v : Fin K → Fin d → ZMod (ℓ ^ B)) (a : ℕ) := if h : a < K then v ⟨a, h⟩ else 0
  refine ⟨fun j x => number K (ext (U.read x) · j), fun j => U.finitary.map fun v => number K (ext v · j), fun s n => ?_⟩
  have r := (register ℓ 0 s n).reads
  have r' := r.pair U.reads.controls (register ℓ 0 s n).dependsOn ((dependsOn_inr _).mono (by simp [range_subset_iff]))
  rw [Nat.pow_right_injective (Fact.out : ℓ.Prime).two_le (U.card_eq.symm.trans card)] at r'
  obtain ⟨ϱ, stair, h⟩ := R.exists_stair (k := fun a i x => U.read (x ∘ .inr) a i) (B := B) (by simp) r (by rwa [Fintype.card_fin])
  refine ⟨ϱ, _, stair, fun i b f ample near => ?_⟩
  let X (a x) := head f a (coefficient 0 n b x) (ext (U.read (x ∘ .inr)))
  have v : IsVariable (K * B) (X K) := ample.isVariable (U.finitary.map fun v => (↑(∑ j, number K (ext v · j) * f j) : UnitAddCircle))
  obtain ⟨reads, e⟩ := h i (fun a x => lead (ℓ ^ B) ((ℓ ^ B) ^ a.1 • X a x) + ext (U.read (x ∘ .inr)) a i) fun a x y w k => by
    have : X a x = X a y := by
      simp only [X, head, coefficient_eq_read, w, number]
      congr! 8 with j - a' m
      have l := Finset.mem_range.1 m
      simpa [ext, l.trans a.2] using k ⟨a', l.trans a.2⟩ l j
    simp [this, ext]
  choose carry small eq using fun x (a : Fin K) => exists_block_carry near a.2 (coefficient 0 n b x) (ext (U.read (x ∘ .inr)))
  have o : (1 : ℝ) ≤ K := mod_cast hK
  rw [← e, add_comm ϱ, add_comm ϱ]
  refine (d2_add_le ..).trans ((c.d2_le_of_lead (ε := 4 * √K) v ((R.d2_flag_le_of_carry (e := carry) v.reads_lead reads
    (E := Fintype.piFinset fun _ => .Icc (-2) 2) (by simpa [abs_le] using small) fun x y k e => ?_).trans ?_)).trans ?_)
  · rw [pow_mul']
    exact lead_eq_of_blocks fun a l => (eq x ⟨a, l⟩).trans (.trans congr($k ⟨a, l⟩ + $e ⟨a, l⟩) (eq y ⟨a, l⟩).symm)
  · have two : (2 : ℝ) ≤ ℓ := mod_cast (Fact.out : ℓ.Prime).two_le
    have : logb ℓ 5 ≤ 3 := by grw [logb_le_iff_le_rpow (by linarith) (by simp), ← two]; norm_num
    have : √(K * logb ℓ 5 + 1) ≤ 2 * √K := sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_sqrt K.cast_nonneg]⟩
    simp [logb_pow]; linarith
  · rw [Nat.cast_mul, sqrt_mul K.cast_nonneg]; field_simp; nlinarith [c.C_pos, one_le_sqrt.2 o]

namespace Tower
variable [Averaging L] [Values T] [Ladder T c M] (A : Style M Z)

theorem le_sqrt_coh (h : A.shift = 0) : ∃ C, ∀ᶠ N : ℕ in atTop, (∫ ζ, A.strength ζ) / √M.s - C / √N ≤ √(T.coh c N A) := by
  obtain ⟨B, f⟩ := A.exists_fits
  refine (Ladder.le_norm (T := T) (c := c) (M := M) B).imp fun C l => ?_
  filter_upwards [f, l, eventually_gt_atTop 0] with N f l p
  refine ge_of_tendsto (T.tendsto_atLevel c A p).sqrt (((eventually_ge_atTop (10 * N)).and (eventually_ge_atTop (N + M.slack))).mono fun n k => ?_)
  exact le_of_tendsto_of_tendsto (((T.total_remote A.narrow.confined).div_const _).sub_const _) (T.narrow_remote c A p k.2 0)
    ((tendsto_pos_remote.eventually_ge_atTop _).mono (l n k.1 A f h 0))

theorem sqrt_coh_le {ι : Type} [Fintype ι] (p : 0 < N) {S : ι → Set Z} {δ : ℝ} (m : ∀ i, MeasurableSet (S i)) (cover : ∀ ζ, A.strength ζ ≠ 0 → ∃ i, ζ ∈ S i)
    (h : ∀ᶠ n in atTop, ∃ (ϱ : L.SubspaceFlag) (y : ι → L.SubspaceFlag), IsOrthogonalStaircase ϱ y ∧ ∀ i, ∀ ζ ∈ S i,
      d2 (ϱ + c.mark N n (M.form (A.type ζ) (T.galois ζ)) (A.shift ζ)) (ϱ + y i) ≤ δ) :
    √(T.coh c N A) ≤ √(∑ i, (∫ ζ in S i, A.strength ζ) ^ 2) + δ * ∫ ζ, A.strength ζ := by
  refine le_of_tendsto (T.tendsto_atLevel c A p).sqrt ((h.and (eventually_ge_atTop (N + M.slack))).mono fun n ⟨⟨ϱ, y, s, h⟩, l⟩ => ?_)
  have k := A.narrow.confined
  obtain ⟨K, d⟩ := A.narrow.finitary
  simp only [← integral_indicator (m _)]
  refine le_of_tendsto_of_tendsto' (T.narrow_remote c A p l 0) ((tendsto_finsetSum _ fun i _ => (T.total_remote (k.indicator (m i))).pow 2).sqrt.add
    ((T.total_remote k).const_mul δ)) fun z => T.avg_bessel ⟨?_, 1, fun _ => c.norm_mark_le ..⟩ k 0 z A.nonneg
      (fun _ => c.neutral_mark _ _ _ _) s m cover h
  exact c.measurable_mark (fun _ => M.ample p l ..)
    (A.measurable_ofType fun i => ((M.continuous_residue_form n i).comp (map_continuous T.galois)).measurable) d A.narrow.measurable_shift

theorem card_le_of_slide {φ : Fin d → M.TypeIndex → Z → ℝ} (h : ∀ k, T.Slide c M (φ k))
    (indep : ∀ a : Fin d → ℝ, (∀ τ, ∀ᵐ ζ, ∑ k, a k * φ k τ ζ = 0) → a = 0) : d ≤ M.s := by
  have lim (C : ℝ) : Tendsto (fun n : ℕ => C / √n) atTop (𝓝 0) := (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop C
  suffices ∀ B : ℕ, 0 < B → d / √M.s ≤ √d + (c.C + 4) / √B * d by
    have := ge_of_tendsto (((lim _).mul_const _).const_add _) ((eventually_gt_atTop 0).mono this)
    have s : 0 < M.s := Nat.zero_lt_of_lt (show M.t < M.s by simpa using M.independent.fintype_card_le_finrank)
    rw [zero_mul, add_zero, le_sqrt (by positivity) (by simp), div_pow, sq_sqrt (by simp), div_le_iff₀ (by simpa)] at this
    norm_cast at this; nlinarith
  intro B hB
  obtain ⟨ψ, τ, S, span, dis, k⟩ := Space.exists_sets (fun k => (h k).1) indep (ε := 1 / (ℓ ^ B : ℕ)) (by simp [NeZero.pos])
  choose m bd pos near using k
  have slide (j) : T.Slide c M (ψ j) := (Submodule.span_le (p := T.sliding c M)).2 (range_subset_iff.2 h) (span j)
  have on {V : Type} [AddCommMonoid V] (v : Fin d → V) {i ζ} (e : ζ ∈ S i) : ∑ j, (S j).indicator (fun _ => v j) ζ = v i :=
    (Fintype.sum_eq_single i fun j n => indicator_of_notMem (disjoint_right.1 (dis n) e) _).trans (indicator_of_mem e _)
  let κ (ζ) := ∑ j, (S j).indicator (fun _ => (volume.real (S j))⁻¹) ζ
  have cover (ζ) (n : κ ζ ≠ 0) : ∃ i, ζ ∈ S i := (Finset.exists_ne_zero_of_sum_ne_zero n).imp fun _ h => mem_of_indicator_ne_zero h.2
  obtain ⟨W, w⟩ := (Z.lipschitz_pos.isBounded_image (Bornology.isBounded_iUnion.2 bd)).exists_norm_le
  let A : Style M Z := {
    __ := Style.ofStrength κ (0 : M.TypeIndex) (Finset.measurable_sum _ fun j _ => measurable_const.indicator (m j))
      (fun ζ => Finset.sum_nonneg fun j _ => indicator_nonneg (by simp) ζ) ⟨max (∑ j, (volume.real (S j))⁻¹) W, fun ζ =>
        ⟨le_max_of_le_left (Finset.sum_le_sum fun j _ => indicator_le_self' (by simp) ζ),
          fun n => le_max_of_le_right (w _ ⟨ζ, mem_iUnion.2 (cover ζ n), rfl⟩)⟩⟩
    type ζ := ∑ j, (S j).indicator (fun _ => τ j) ζ
    measurable_type := Finset.measurable_sum _ fun j _ => measurable_const.indicator (m j) }
  have vol (i) : volume.real (S i) ≠ 0 := (ENNReal.toReal_pos (pos i).ne' (bd i).measure_lt_top.ne).ne'
  have each (i) : ∫ ζ in S i, A.strength ζ = 1 := (setIntegral_congr_fun (m i) fun ζ e => on _ e).trans (by simp [vol])
  have all : ∫ ζ, A.strength ζ = d := by
    refine (integral_finsetSum .univ fun i _ =>
      (integrableOn_const (C := (volume.real (S i))⁻¹) (bd i).measure_lt_top.ne).integrable_indicator (m i)).trans ?_
    simp [m, vol]
  obtain ⟨C, low⟩ := T.le_sqrt_coh c A rfl
  have up : Tendsto (· * B) atTop atTop := tendsto_id.atTop_mul_const' hB
  rw [← sub_zero (d / √M.s)]
  refine le_of_tendsto (((lim C).comp up).const_sub _) (((up.eventually low).and (eventually_gt_atTop 0)).mono fun K ⟨low, hK⟩ => ?_)
  have p := Nat.mul_pos hK hB
  obtain ⟨u, f, stair⟩ := Space.exists_stair c d hK hB
  have keeps := Finset.univ.sum_induction _ (T.Keeps c M (K * B)) (fun _ _ => .add) .zero fun j _ => (slide j).keeps p (f j)
  have := T.sqrt_coh_le c (A.addShift _ keeps.1) p m cover (δ := (c.C + 4) / √B) <| (eventually_ge_atTop (K * B + M.slack)).mono fun n l =>
    let ⟨ϱ, y, s, h⟩ := stair M.s n
    ⟨ϱ, y, s, fun i ζ e => by simpa [A, on _ e] using h i _ _ (M.ample p l (τ i) (T.galois ζ)) (near i ζ e)⟩
  rw [keeps.2 (A.shifted_addShift _), Style.addShift_strength] at this
  simpa [all, each] using low.trans this

end GaussianFoundations.SlidingFunctions.Tower
