import Gln.GaussianModel.RankTwo.Planes.Codes.Code
import Gln.GaussianModel.RankTwo.Planes.Codes.CodeSolutionWord
import Gln.GaussianModel.RankTwo.Planes.Codes.ColouredPlaneWords

noncomputable section
namespace RankTwoForms.Planes.Codes
open GaussianFoundations Maass Lattices Pascal Shadow Filter Topology
open Letters (Level Linked Gauge)
variable {τ : Scale} {l h A : ℝ} {L : Lin} [World L] {W : AllFields τ L} (F : Frame W (area τ)) {V : L.Div} {P Q : Board}

theorem independent_grid {K : Type} [Field K] {N : ℕ} {x : Fin 2 → Fin N → K} (h : ∀ j, (x j).Injective) :
    LinearIndependent K fun m a : Fin N × Fin N => x 0 a.1 ^ m.1.1 * x 1 a.2 ^ m.2.1 :=
  Matrix.linearIndependent_cols_of_det_ne_zero (A := .kroneckerMap (· * ·) (.vandermonde (x 0)) (.vandermonde (x 1))) (by
    have this j := Matrix.det_vandermonde_ne_zero_iff.2 (h j)
    rw [Matrix.det_kronecker]; exact mul_ne_zero (pow_ne_zero _ (this 0)) (pow_ne_zero _ (this 1)))

namespace Grid
variable (Γ : Grid) {ν : Ideal FldInt} [Letters.Clear ν] (ℓ : Level ν)

variable [Heights] [Basics]

theorem rk_one {B} (l : Roomy P Γ.side) (o : P = .free B 1 rfl) : rk (Γ.pascal F ℓ P) = P.s * P.w / 2 := by
  obtain ⟨f, k, -⟩ := Γ.exists_spans W ℓ P.exists_bound.choose_spec
  rw [k.pascal_eq F (triSpace τ P)]
  refine tendsto_nhds_unique (Acts.Faithful.ratio_rank _ _ k.adm) ((ratio_area (Basics.tendsto_card P.s.pos P.w.pos)).congr' (k.le.mono fun i h => ?_))
  refine congrArg (fun n : ℕ => (n : ℝ) / _) (le_antisymm ?_ ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_coe _)))
  obtain ⟨x, inj, H⟩ := l _ (τ.N_pos i)
  choose t H using fun a => Γ.exists_in (H a)
  have b (m : triangle (P.s * τ.N i) (P.w * τ.N i)) : m.1.1 < τ.N i + 1 ∧ m.1.2 < τ.N i + 1 := by simpa [o] using (Finset.mem_filter.1 m.2).1
  let r := LinearMap.funLeft Motives.Qbar Motives.Qbar fun a : Σ t, Γ.tile ℓ P (τ.N i) t => a.2.1
  have li : LinearIndependent Motives.Qbar fun m : triangle (P.s * τ.N i) (P.w * τ.N i) => r (monom P.α m) := by
    refine .of_comp (.funLeft _ _ fun a : _ × _ => ⟨(t _, _), _, (Γ.mem_tile ℓ).2 ⟨H ![a.1, a.2], rfl, o ▸ fun _ _ => trivial⟩⟩) ?_
    convert (independent_grid (x := (intEmb ∘ x ·)) fun j => injective_intEmb.comp (inj j)).comp
      (fun m => (⟨_, (b m).1⟩, ⟨_, (b m).2⟩)) fun _ _ e => Subtype.ext (Prod.ext congr($(e).1.1) congr($(e).2.1)) using 1
    ext m a; simp [r, monom, show P.α = 0 from congr($(o).α)]
  dsimp only
  rw [← Fintype.card_coe, ← finrank_span_eq_card li, Matrix.rank_eq_finrank_span_cols]
  refine Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun m => ?_))
  have := Submodule.apply_mem_span_image_of_mem_span r (h (monom_mem m.2))
  rwa [← Set.range_comp] at this

variable [Congruences]

variable (ν) in
def kernel {lip} (l : Γ.lip ≤ lip) (a : 16 + Γ.side ^ (2 * fldDeg) + digits Γ.side ≤ A) : Gauge W ν A lip :=
  have p := pow_pos Γ.side_pos (2 * fldDeg)
  have d := digits_nonneg Γ.side
  have b P (ℓ : Level ν) : Γ.side ^ (2 * fldDeg) * (rk (Γ.pascal F ℓ P) / Γ.unit P) ∈ Set.Icc 0 (1 / 2) :=
    ⟨mul_nonneg p.le (div_nonneg (rk_nonneg _) (Γ.unit_pos P).le), by rw [Grid.unit]; grw [rk_pascal_le]; exact le_of_eq (by field)⟩
  { count P ℓ := 1 / 2 - Γ.side ^ (2 * fldDeg) * (rk (Γ.pascal F ℓ P) / Γ.unit P)
    defect P ℓ V := Γ.side ^ (2 * fldDeg) * (Γ.code F P ℓ).loss V
    abs_le P ℓ := by obtain ⟨_, _⟩ := b P ℓ; exact abs_le.2 ⟨by linarith, by linarith⟩
    defect_mem P ℓ V _ := by
      have u := Γ.unit_pos P
      refine ⟨mul_nonneg p.le (div_nonneg (by grw [Code.low_le, Spec.rk_eq, sub_self]) u.le), ?_⟩
      grw [Code.loss, sub_le_self _ (rk_nonneg _), (b P ℓ).2]; linarith
    sums {P l} ℓ s _ S V m e := by
      simp only [mul_left_comm _ (_ ^ _), ← Finset.mul_sum]
      grw [(Γ.ht_code F ℓ s).2 S V m e, ← mul_assoc, ← mul_div_assoc, mul_div_cancel₀ _ p.ne']
      exact mul_le_mul_of_nonneg_right (by linarith) s.pos.le
    linked {V h P Q u} ℓ m c := by
      have k := abs_test_sub (Γ.close F ℓ m l c) fun _ => Class.bot _
      rw [test_bot, test_bot, abs_sub_comm] at k
      simp only [Code.loss, sub_div, mul_sub, sub_add_sub_cancel, sub_sub_sub_cancel_left]
      grw [← mul_sub, abs_mul, abs_of_pos p, k, ← mul_assoc, mul_add, mul_div_cancel₀ _ p.ne']
      exact mul_le_mul_of_nonneg_right (by linarith) (linked_nonneg c (by linarith [Γ.one_le_lip])) }

end Grid

instance [Basics] [Heights] [Congruences] : Spellings where
  out ϱ ϱ₀ big := by
    have p : 0 ≤ ϱ ^ (2 * fldDeg) := (even_two_mul _).pow_nonneg _
    have := two_le_stableSide.trans big
    have a := digits_nonneg ϱ₀; have b : 0 < ϱ₀ ^ (2 * fldDeg) := by positivity
    have c := div_nonneg (digits_nonneg ϱ) p; have d : 0 ≤ 16 / ϱ ^ (2 * fldDeg) := by positivity
    obtain ⟨A, a⟩ : ∃ A, A = 16 + ϱ₀ ^ (2 * fldDeg) + digits ϱ₀ + 2 * (digits ϱ / ϱ ^ (2 * fldDeg) + 16 / ϱ ^ (2 * fldDeg)) := ⟨_, rfl⟩
    refine ⟨A, by linarith, ?_⟩
    rintro τ L _ W F Γ Γ₀ n _ S Y rfl rfl s d y
    obtain ⟨F', d'⟩ := Frame.exists_fresh (area τ) W (s.union F.finite.countable)
    choose x H using fun P k => exists_spells s d d' y (Γ.code F P k) (Γ.space τ k P) (by simpa only [Fintype.card_coe] using Γ.ratio_tile k P)
      (by simpa using Γ.pascal_le F k P) (Γ.redOn_low F P k)
    have l : 1 ≤ max Γ.lip Γ₀.lip := le_max_of_le_left Γ.one_le_lip
    let K := Γ₀.kernel (A := A) F n (le_max_right Γ.lip _) (by linarith)
    have e P k : K.count P k = 1 / 2 - rk (Γ₀.pascal F k P) / (P.s * P.w) := by simp only [K, Grid.kernel, Grid.unit]; field
    exact ⟨{
      J := _
      countable := ⟨s, (F.finite.union F'.finite).countable⟩
      disjoint := d.union_right (d'.mono_left (by simp))
      lip := _
      one_le := l
      word := x
      bounded P k := ⟨(H P k).bounded.1.trans (by linarith), fun V => ((H P k).bounded.2 V).trans (by linarith)⟩
      size k s := (H _ k).size (Γ.ht_code F k s).1 (Γ.ht_code F k s).2 ((mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right (by linarith) s.pos.le))
      close k m c := (H _ _).close (H _ _) (Γ.close F k m (le_max_left ..) c) (fun t => On.compl (y t).1 d.symm) (by simp)
        ((mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right (by linarith) (linked_nonneg c (by linarith))))
      unstable := K
      unstable_nonneg P k := by rw [e, sub_nonneg, div_le_iff₀ (by positivity)]; linarith [Γ₀.rk_pascal_le F k P]
      unstable_one k i l := by rw [e, Γ₀.rk_one F k (exists_stableSide.choose_spec.2 _ big i l) rfl]; field
      unstable_eq := e
      rk_word P k := (H P k).rk_eq
      sols_word P k _ _ _ X f o := (H P k).specialisationCompat X f (o · |>.1) }⟩

end RankTwoForms.Planes.Codes
