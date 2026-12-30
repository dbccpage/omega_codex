import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.AveragedRows

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared HasConsts moveConsts berth relationSites spare)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

set_option maxHeartbeats 800000

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup L n} {ν : ℝ} {τ e s t T u w : ℚ} {𝓢 : Graded (ℚ × ℚ) c.square.R}
  {Φ : ℚ × ℚ → ℚ × ℚ → c.square.R → c.R} {Λ Ω ι : Type} [Ring Λ] [Fintype Ω] [Fintype ι] {k : ℕ} {G : Gauge Λ} {M : Presentation c.R Λ k} {A B C A' C' : Set (Row c.R k Ω)}
  {𝔞 𝔟 : Set ((ℚ × ℚ) × c.square.R)} {P P' : Formal c.R k} {𝓓 : Finset ℚ} {σ : Bool → Formal c.R k → ℝ}

theorem commute_relationSites {R : Type} [OpField R] (χ f : R) : Commute (ev χ) (moveHom relationSites f) :=
  ((Variety.lies_ev χ).apart (QuaternionForms.lies_move relationSites (Nominal.lies f)) (disjoint_left.2 (by rintro _ ⟨s, rfl⟩; simp [relationSites, spare]))).commute

theorem isImage (h : IsDirect c.Q c.mem false ν τ 𝓢 Φ) : IsImage (onX c) 𝓢 Φ :=
  ⟨⟨(c.square.snd : c.R →ₒ c.square.R).toRingHom, rfl⟩, h.isRep, fun _ => direct_mul h, fun T m => direct_in (k := 1) (T := T) (src := none) h (fun _ => m) () 0⟩

theorem eventually_slab_fits_sections (p : P.Fits (sections _) w) (a : AreSquareEquations c 𝔞) (b : AreSquareEquations c 𝔟) (low : ∀ p ∈ 𝔞, p.1.1 ≤ u) (T) :
    ∀ᶠ Φ in images c ν τ, (productSubquotient (onX c) Φ T 𝔞 𝔟 P).Fits (sections _) u := by
  filter_upwards [rows_boxed p.gen a (T - P.e), rows_boxed p.gen b (T - P.e), rows_boxed p.rel areSquareEquations_one (T - P.e)] with Φ x y z
  exact Formal.fits_iff.2 ⟨x, rows_union.2 ⟨z, y⟩, forall_mem_image2.2 fun _ _ p m => (zero_add p.1.1).symm ▸ ⟨(a.2 m).2.1, low p m⟩⟩

theorem fits_smear (p : P.Fits (sections _) w) (b : AreSquareEquations c 𝔟) (pos : 0 ≤ u) (T) : ∀ᶠ Φ in images c ν τ, (smear (onX c) Φ T 𝔟 P).Fits (sections _) u :=
  eventually_slab_fits_sections p areSquareEquations_one b (fun _ e => e ▸ pos) T

theorem eventually_frequently (p : P.Fits (sections _) w) (b : AreSquareEquations c 𝔟) (T) :
    ∀ᶠ Φ₀ in images c ν τ, ∃ᶠ Φ in images c ν τ, smear (onX c) Φ T 𝔟 P = smear (onX c) Φ₀ T 𝔟 P := eventually_images.2 <| by
  filter_upwards [large_rows p.gen, large_rows p.rel, b.large] with 𝓢 gen rel sub Φ₀ h large
  obtain ⟨F, inside, count, all⟩ := Graded.eventually_large.1 (eventually_images.1 large)
  obtain ⟨Φ, is, same⟩ := h.extend inside count
  have one : {(0, 1)} ⊆ 𝓢.all := singleton_subset_iff.2 𝓢.one_mem
  refine all _ Graded.subset_closure Φ (is.mono (𝓢' := .closure F) (Graded.closure_mono fun _ m => .inl (.inr m))) ?_
  simp only [smear, productSubquotient]
  rw [boxed_congr same gen one, boxed_congr same rel one, boxed_congr same gen sub]

variable (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞)
include fin

theorem Under.null (h : Under M τ A C) (p : (Formal.mk 0 A C).Fits (sections _) u) (lt : u < τ) (t) : (Formal.mk 0 A C).len M G t = 0 := by
  obtain l | l := le_total t τ
  · exact h.len fin p.gen p.rel l
  obtain ⟨B, far⟩ := Formula.macaulay_far c.uniform ((t - τ) / (τ - u))
  obtain ⟨μ, far, mem, top⟩ := ((scaledLengthModels_ring far).and ((rows_union.2 ⟨p.gen, p.rel⟩).eventually.and (scaledLengthModels_top t))).exists
  obtain ⟨𝒢, m, thick, low⟩ := exists_thick fin p μ mem
  have := far thick τ t l fun g m => ⟨(low m).2.trans lt.le,
    (div_mul_cancel₀ _ (sub_pos.2 lt).ne').ge.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (low m).2 τ) (div_nonneg (sub_nonneg.2 l) (sub_pos.2 lt).le))⟩
  rw [Formal.mdl_length_eq (t := τ) fin p.finite.countable μ mem ((sub_zero τ).trans_le (l.trans top)), h.len fin p.gen p.rel le_rfl, mul_zero, ENNReal.ofReal_zero, mul_zero] at this
  rw [Formal.len_eq fin p.finite.countable μ mem ((sub_zero t).trans_le top), nonpos_iff_eq_zero.1 this, ENNReal.toReal_zero, zero_div]

variable (h : IsBracket M G 𝓓 u σ) (pos : 0 ≤ u) (b : AreSquareEquations c 𝔟)
include h pos b

local notation "ρ[" i "]" => rank M G 𝓓 (σ i)

theorem smear_ext (p : (Formal.mk e (A ∪ B) C).Fits (sections _) w) (T i) : ∀ᶠ Φ in images c ν τ,
    ρ[i] (smear (onX c) Φ T 𝔟 ⟨e, A ∪ B, C⟩) ≤ ρ[i] (smear (onX c) Φ T 𝔟 ⟨e, A, B ∪ C⟩) + ρ[i] (smear (onX c) Φ T 𝔟 ⟨e, B, C⟩) := (fits_smear p b pos T).mono fun Φ q => by
  simp only [smear, productSubquotient, union_boxed] at q ⊢
  generalize boxed (onX c) Φ (T - e) A {(0, 1)} = A₁, boxed (onX c) Φ (T - e) B {(0, 1)} = B₁, boxed (onX c) Φ (T - e) C {(0, 1)} = C₁,
    boxed (onX c) Φ (T - e) A 𝔟 = A₂, boxed (onX c) Φ (T - e) B 𝔟 = B₂ at q ⊢
  have r : Rows (B₁ ∪ (C₁ ∪ (A₂ ∪ B₂))) := rows_union.2 ⟨q.gen.mono subset_union_right, q.rel⟩
  have x : B₁ ∪ C₁ ∪ A₂ ⊆ B₁ ∪ (C₁ ∪ (A₂ ∪ B₂)) := by simp only [← union_assoc, subset_union_left]
  have y : C₁ ∪ B₂ ⊆ C₁ ∪ (A₂ ∪ B₂) := union_subset_union_right _ subset_union_right
  exact (h.rank_ext fin q i).trans (add_le_add (Grading.rank_anti h fin i (q.change subset_union_left (r.mono x)) r x)
    (Grading.rank_anti h fin i (q.change subset_union_right (q.rel.mono y)) q.rel y))

theorem smear_sum (p : P.Fits (sections _) w) (p' : P'.Fits (sections _) w) (e : P.e = P'.e) (T i) :
    ∀ᶠ Φ in images c ν τ, ρ[i] (smear (onX c) Φ T 𝔟 (P.prod P')) = ρ[i] (smear (onX c) Φ T 𝔟 P) + ρ[i] (smear (onX c) Φ T 𝔟 P') := by
  filter_upwards [fits_smear p b pos T, fits_smear p' b pos T,
    (eventually_images (c := c)).2 (.of_forall fun _ Φ is => smear_prod (y := onX c) (Φ := Φ) (T := T) (𝔞 := 𝔟) (map_zero c.square.snd) (isImage is).rep e)] with Φ q q' eq
  rw [eq, rank, h.prod q q' rfl, Formal.mass, Finset.sum_congr rfl fun t _ => len_prod (t := t) fin q q' rfl, Finset.sum_add_distrib]
  exact add_add_add_comm ..

theorem smear_onto (f : P.Arrow P' (sections _)) (p : P.Fits (sections _) w) (p' : P'.Fits (sections _) w) (onto : P'.gen ⊆ (·.mul (P.e - P'.e) f.u) '' P.gen) (T i) :
    ∀ᶠ Φ in images c ν τ, ρ[i] (smear (onX c) Φ T 𝔟 P') ≤ ρ[i] (smear (onX c) Φ T 𝔟 P) := eventually_images.2 <| by
  filter_upwards [eventually_images.1 ((fits_smear (ν := ν) (τ := τ) p b pos T).and (fits_smear p' b pos T)), large_rows p.gen, large_rows p.rel, b.large,
    eventually_all.2 fun ω' => eventually_all.2 fun ω => large_relationSites (f.mem ω' ω)] with 𝓢 fits gen rel sub mem Φ is
  exact smear_matrix fin h (isImage is) f gen rel sub mem (fits Φ is).1 (fits Φ is).2 onto i

variable (room : Room n ν τ) (lt : u < τ) (low : ∀ t ∈ 𝓓, t ≤ τ)
include room lt low

theorem smear_within (top : T - e ≤ τ) (p : (Formal.mk e A C).Fits (sections _) w) (p' : (Formal.mk e A' C').Fits (sections _) w) (x : Within M A (A' ∪ C'))
    (y : Within M A' (A ∪ C')) (z : Within M C C') (i) : ∀ᶠ Φ in images c ν τ, ρ[i] (smear (onX c) Φ T 𝔟 ⟨e, A', C'⟩) ≤ ρ[i] (smear (onX c) Φ T 𝔟 ⟨e, A, C⟩) := by
  have r := rows_union.2 ⟨p'.gen, p'.rel⟩
  filter_upwards [fits_smear p b pos T, fits_smear p' b pos T, under_boxed room x p.gen r areSquareEquations_one top, under_boxed room x p.gen r b top,
    under_boxed room y p'.gen (rows_union.2 ⟨p.gen, p'.rel⟩) areSquareEquations_one top, under_boxed room z p.rel p'.rel areSquareEquations_one top, under_one (M := M) room p'.rel b top] with Φ q q' x x' y z o
  simp only [smear, productSubquotient, union_boxed] at q q' x x' y o ⊢
  generalize boxed (k := k) (Ω := Ω) (onX c) Φ (T - e) = f at q q' x x' y z o ⊢
  have := rank_null fin h q q' ((x.mono (union_subset_union_right _ subset_union_left)).null fin (q.change subset_rfl (rows_union.2 ⟨q'.gen, q'.rel⟩)) lt) i
  rwa [Formal.mass, Formal.mass, Finset.sum_eq_zero fun t m => (y.mono (union_subset_union_right _ subset_union_left)).len fin q'.gen (rows_union.2 ⟨q.gen, q'.rel⟩) (low t m),
    Finset.sum_eq_zero fun t m => ((z.mono subset_union_left).union (x'.trans ((under_of_subset subset_union_right).union (o.mono subset_union_left)))).len fin q.rel q'.rel (low t m),
    mul_zero, add_zero, add_zero] at this

omit fin h pos b room lt low in
theorem areSquareEquations_iUnion {E : ι → Set _} (h : ∀ i, AreSquareEquations c (E i)) : AreSquareEquations c (⋃ i, E i) := ⟨finite_iUnion (h · |>.1), fun m => (mem_iUnion.1 m).elim fun i => (h i).2⟩

omit fin h pos room lt low in
theorem AreSquareEquations.times {χ : c.square.R} (mem : ev χ ∈ c.square.graded.sec (s, s)) (ps : 0 ≤ s) : AreSquareEquations c ((fun p => ((s, s) + p.1, ev χ * p.2)) '' 𝔟) :=
  ⟨b.1.image _, by
    rintro _ ⟨p, m, rfl⟩
    exact ⟨c.square.graded.mul_mem mem (b.2 m).1, add_nonneg ps (b.2 m).2.1, lies_both ((Variety.lies_ev χ).mono (by rintro _ ⟨s, rfl⟩; simp [spare])) (b.2 m).2.2⟩⟩

theorem smear_parts (p : P.Fits (sections _) w) (top : T - P.e ≤ τ) (ms : s ∈ Icc 0 u) {χ : ι → c.square.R} (mem : ∀ j, ev (χ j) ∈ c.square.graded.sec (s, s)) {E : ι → Set _}
    (eqs : ∀ j, AreSquareEquations c (E j)) (i) : letI f j (p : (ℚ × ℚ) × c.square.R) := ((s, s) + p.1, ev (χ j) * p.2)
    ∀ᶠ Φ in images c ν τ, ρ[i] (smear (onX c) Φ T 𝔟 P) ≤ ∑ j, ρ[i] ((smear (onX c) Φ (T - s) (E j) P).twist s) +
      2 * (smear (onX c) Φ T ((⋃ j, f j '' {(0, 1)}) ∪ 𝔟) P).mass M G 𝓓 + 2 * (productSubquotient (onX c) Φ T (⋃ j, f j '' E j) 𝔟 P).mass M G 𝓓 := by
  have one (j) := (areSquareEquations_one (c := c)).times (mem j) ms.1
  have each (j) : ∀ᶠ Φ in images c ν τ, letI f (p : (ℚ × ℚ) × c.square.R) := ((s, s) + p.1, ev (χ j) * p.2); letI g := boxed (k := k) (Ω := P.Ω) (onX c) Φ (T - P.e)
      letI Q := Formal.mk 0 (g P.gen (f '' {(0, 1)})) (g P.rel (f '' {(0, 1)}) ∪ g P.gen (f '' E j))
      Q.Fits (sections _) u ∧ ρ[i] Q ≤ ρ[i] ((smear (onX c) Φ (T - s) (E j) P).twist s) := eventually_images.2 <| by
    filter_upwards [eventually_images.1 ((fits_smear (ν := ν) (τ := τ) p (eqs j) (sub_nonneg.2 ms.2) (T - s)).and ((eventually_slab_fits_sections (u := u) p (one j) ((eqs j).times (mem j) ms.1)
      (by rintro _ ⟨_, rfl, rfl⟩; exact (add_zero s).trans_le ms.2) T).and (rows_boxed p.rel (one j) (T - P.e)))), large_rows p.gen, large_rows p.rel, (eqs j).large,
      Graded.eventually_mem (mem j)] with 𝓢 fits gen rel sub mem Φ is
    obtain ⟨q, q', r⟩ := fits Φ is
    replace q' := q'.change subset_rfl (rows_union.2 ⟨r, q'.rel.mono subset_union_right⟩)
    exact ⟨q', smear_scalar fin h (isImage is) gen rel sub mem (commute_relationSites _) ms.1 q i q'⟩
  filter_upwards [eventually_all.2 each, fits_smear p b pos T, under_one (M := M) room p.gen (areSquareEquations_iUnion one) top, under_one (M := M) room p.rel (areSquareEquations_iUnion one) top]
    with Φ each q' x y
  obtain ⟨q, le⟩ := rank_iUnion fin h (each · |>.1) i
  replace le := le.trans (Finset.sum_le_sum fun j _ => (each j).2)
  rw [iUnion_union_distrib, ← boxed_iUnion, ← boxed_iUnion, ← boxed_iUnion] at q le
  have r := rows_union.1 q.rel
  refine (rank_null fin h q q' ((x.mono subset_union_left).null fin (q.change subset_rfl (rows_union.2 ⟨q'.gen, q'.rel⟩)) lt) i).trans
    (add_le_add_three le (le_of_eq ?_) (congrArg _ (Finset.sum_congr rfl fun t m => ?_)).le)
  · rw [smear, productSubquotient, boxed_union, union_left_comm]
  rw [len_union fin r.1 r.2 q'.rel, (y.mono (subset_union_left.trans subset_union_right)).len fin r.1 (rows_union.2 ⟨r.2, q'.rel⟩) (low t m), zero_add]

end FormsAsCovers.Summit.Robustness.Second
