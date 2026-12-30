import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.CommonSystem
import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.RandomMatrices
import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.SumOfGraphs

noncomputable section

open Real NumberField Filter MeasureTheory CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Boxes FontaineMazurTheory.Traces FontaineMazurTheory.Local.Lattice
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.NoPoles

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} [Registers G] {T : Tower K Ω G} {B : Base} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {V : Rep T B ι} {σ : InfinitePlace B.E} {bad : Finset ℕ}

open Scale
open Poles (Ball)

def sparseSeed (seed R : ℕ) (Q : Matrix ι ι ℂ) (u : Ball seed) : Matrix ι ι ℂ := (R * u.val : ℂ) • Q

variable {I : Type} {S : Scale I} {F : ∀ σ, Effective V bad σ} {N c : ℕ}

theorem isAlmostHom_sparseSeed {seed R : I → ℕ} {Q : I → Matrix ι ι ℂ} : S.IsAlmostHom fun i => sparseSeed (seed i) (R i) (Q i) := by
  refine (isAlmostHom_of_add (θ := fun i (z : ℂ) => (R i * z) • Q i) (by simp [mul_add, add_smul])).comp ⟨⟨?_⟩⟩
  refine ((hasSmallRange_of_finite fun i (x : Ball (seed i) × Ball (seed i)) => decide (x.1.val + x.2.val < 2 ^ seed i)).map
    fun i b => if b then (0 : ℂ) else -(2 ^ seed i : ℕ)).of_eq fun i x => ?_
  rw [← Nat.cast_add]
  split_ifs with h
  · rw [ZMod.val_add_of_lt (by simpa using h), sub_self]
  · rw [ZMod.val_add_val_of_le (by simpa using h), Nat.cast_add]; ring

variable (F) in
theorem exists_rounding : ∃ C ≥ (0 : ℝ), ∀ {x} {c : ∀ σ, (F σ).Index → 𝓞 B.E}, (∀ σ, (F σ).Factors N x (c σ)) → ∀ {a : 𝓞 B.E},
    (V.adic (T.gal (T.sheet x))).trace * T.prime x = algebraMap _ _ a → ∀ {Q : ∀ σ, (F σ).Index → Matrix ι ι ℂ}, (∀ σ, ∑ j, Q σ j = 1) →
    ∀ {seed : ℕ} (R : ℕ) (u : Ball seed), ‖(R * u.val / T.prime x : ℝ) • B.emb a - B.emb (∑ τ : Σ σ, (F σ).Index,
      c τ.1 τ.2 * nearest B τ.1 (((F τ.1).twist τ.2).real ((F τ.1).frob x).sheet * sparseSeed seed R (Q τ.1 τ.2) u).trace)‖ ≤ C * T.prime x ^ N := by
  obtain ⟨C, cell, -⟩ := B.exists_cell_bound
  have := (_root_.norm_nonneg _).trans (cell 0)
  refine ⟨Fintype.card (Σ σ, (F σ).Index) * C, by positivity, fun {x c} h a ha Q sum seed R u => ?_⟩
  have : (R * u.val / T.prime x : ℝ) • B.emb a = ∑ τ : Σ σ, (F σ).Index,
      B.emb (c τ.1 τ.2) * Pi.single τ.1 (((F τ.1).twist τ.2).real ((F τ.1).frob x).sheet * sparseSeed seed R (Q τ.1 τ.2) u).trace := by
    ext σ
    rw [Finset.sum_apply, Fintype.sum_sigma, Fintype.sum_eq_single σ fun _ ne => by simp [ne.symm]]
    simp only [Pi.mul_apply, Pi.single_eq_same, sparseSeed, Matrix.mul_smul, Matrix.trace_smul, mul_smul_comm, ← Finset.smul_sum]
    rw [(h σ).trace ha (sum σ), Pi.smul_apply, Complex.real_smul, smul_eq_mul]; push_cast; ring
  rw [this, map_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ => T.prime x ^ N * C) fun τ _ => ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; linarith)
  rw [map_mul, ← mul_sub]; exact norm_mul_le_of_le ((h τ.1).size τ.2) (cell _)

namespace Cells

variable {n h : ℕ} {u l e : ℝ} (C : Cells F N c n h u l e) (seed R : ℕ) (Q : ∀ σ, (F σ).Index → Matrix ι ι ℂ)

abbrev on (σ) : Probe (F σ).tower.toSites C.W := (F σ).same.probe C.probe fun w => (F σ).frob (C.place w)

abbrev value (w : C.W) (τ : Σ σ, (F σ).Index) (u : Ball seed) : Res B n :=
  reading ((F τ.1).twist τ.2) τ.1 n ((F τ.1).frob (C.place w)).sheet (sparseSeed seed R (Q τ.1 τ.2) u)

abbrev times (w : C.W) (τ : Σ σ, (F σ).Index) : Res B n →+ Res B n := .mulLeft (residue B n (C.factor w τ.1 τ.2))

abbrev equation (w : C.W) := combined (traceForm V n (T.sheet (C.place w))) (C.times w) (C.value seed R Q w)

abbrev form (w : C.W) (τ : Σ σ, (F σ).Index) := traceForm ((F τ.1).twist τ.2) n ((F τ.1).frob (C.place w)).sheet

theorem pos : 0 < totalSize C.probe.depth := (exp_pos _).trans_le C.total

variable (τ : Σ σ, (F σ).Index)

theorem areForms : AreForms C.probe.depth (Fintype.card (ι × ι)) fun w => C.form w τ := by
  have := (C.isSpanningTraceSystem₂ τ.1 τ.2).areForms
  rw [SamePlaces.depth_transport_samePlaces] at this
  simpa only [SamePlaces.probe_rep] using this

theorem spans : dist (upper G C.probe.apart (Fintype.card (ι × ι)) fun w => ⇑(C.form w τ)) (G.points.whole _) ^ 2 ≤ e := by
  have := (C.isSpanningTraceSystem₂ τ.1 τ.2).spans
  rw [SamePlaces.upper_apart_transport_samePlaces] at this
  simpa only [SamePlaces.probe_rep] using this

theorem graph_eq : graph ((F τ.1).twist τ.2) τ.1 n (C.on τ.1) (sparseSeed seed R (Q τ.1 τ.2)) =
    equations G (Fintype.card (ι × ι)) C.probe.apart (fun w => C.form w τ) fun w => C.value seed R Q w τ := by
  rw [graph, SamePlaces.upper_apart_transport_samePlaces]
  simp only [SamePlaces.probe_rep]

theorem times_form (w m) : C.times w τ (C.form w τ m) = traceForm V n (T.sheet (C.place w)) m := (C.factors w τ.1).form τ.2 n m

end Cells

variable {δ : Λ} {A : ℝ} (Z : Poles.LargeKernel V bad δ A) {p : I → ℕ}

theorem moderate_registers (bounded : S.Bounded fun i => Z.n (p i)) :
    (S.Moderate fun i => Res B (Z.level (p i))) ∧ S.Moderate fun i => Ball (Z.seed (p i)) := by
  obtain ⟨c, le⟩ := Z.bounded
  have := B.unit_pos
  refine ⟨⟨inferInstance, (bounded.const_mul (c * B.unit)).mono fun i => ?_⟩, inferInstance, (bounded.const_mul (c * log 2)).mono fun i => ?_⟩
  · grw [log_card_res, (le _).2]; push_cast; linarith
  · grw [Nat.card_zmod, Nat.cast_pow, log_pow, (le _).1]; push_cast; linarith

theorem boundedPrimes_res (n : I → ℕ) : BoundedPrimes fun i => Res B (n i) := by
  have card m : Nat.card (Res B m) = Nat.card (Res B 1) ^ m := Nat.cast_injective (R := ℝ) <| by
    rw [Nat.cast_pow]
    refine log_injOn_pos (Set.mem_Ioi.2 (Nat.cast_pos.2 Nat.card_pos)) (Set.mem_Ioi.2 (pow_pos (Nat.cast_pos.2 Nat.card_pos) m)) ?_
    rw [log_pow, log_card_res, log_card_res, Nat.cast_one, one_mul]
  exact ⟨Nat.card (Res B 1), fun i q hq dvd => Nat.le_of_dvd Nat.card_pos (hq.dvd_of_dvd_pow (dvd.trans (card (n i)).dvd))⟩

variable (ι) in
theorem boundedPrimes_matrices {R : I → Type} (h : BoundedPrimes R) : BoundedPrimes fun i => Matrix ι ι (R i) :=
  inferInstanceAs (BoundedPrimes fun i => ι → ι → R i)

theorem small_kernel [ne : Nonempty (Σ σ, (F σ).Index)] (hA : 2 * N ≤ A) (bounded : S.Bounded fun i => Z.n (p i)) (small : S.Small fun i => log (log (Z.R (p i))))
    {h : I → ℕ} {e : I → ℝ} (se : S.Small e) (e0 : ∀ i, 0 ≤ e i) (le : ∀ i, 2 * e i ≤ Z.n (p i) * log 2)
    (C : ∀ i, Cells F N c (Z.level (p i)) (h i) (Z.u (p i)) (Z.u (p i) + Z.n (p i) * log 2) (e i))
    (Q : I → ∀ σ, (F σ).Index → Matrix ι ι ℂ) (sum : ∀ i σ, ∑ j, Q i σ j = 1) (β : I → G.points.Pairing) [∀ i, (β i).IsLocal]
    (good : ∀ σ j, S.Small fun i => slack (β i) (graph ((F σ).twist j) σ (Z.level (p i)) ((C i).on σ) (sparseSeed (Z.seed (p i)) (Z.R (p i)) (Q i σ j)))) :
    S.Small fun i => (β i).pair (Z.test (p i)) (Z.box (p i)) - Fintype.card (ι × ι) * ∑ _ : InfinitePlace B.E, 2 * Z.radius (p i) := by
  obtain ⟨_, _⟩ := moderate_registers Z bounded
  have pR := boundedPrimes_res (B := B) fun i => Z.level (p i)
  have pA := boundedPrimes_matrices ι pR
  have pU : BoundedPrimes fun i => Ball (Z.seed (p i)) := ⟨2, fun i q hq dvd => Nat.le_of_dvd two_pos (hq.dvd_of_dvd_pow (Nat.card_zmod (2 ^ _) ▸ dvd))⟩
  have := pA.comap (Sigma.fst (β := fun i => (C i).W))
  have := pU.comap (Sigma.fst (β := fun i => (C i).W))
  let D i := residue B (Z.level (p i)) '' intBall B fun _ => Z.radius (p i)
  let θ i := (C i).equation (Z.seed (p i)) (Z.R (p i)) (Q i)
  have res {J : Type} (q : J → I) : (S.comap q).IsAlmostHom fun j => residue B (Z.level (p (q j))) := isAlmostHom_of_add (by simp)
  have approx {J : Type} (q : J → I) : (S.comap q).IsApprox fun j => D (q j) := isApprox_intBall.image (res q)
  have hom {J : Type} (q : J → I) (w : ∀ j, (C (q j)).W) : (S.comap q).IsAlmostHom fun j => θ (q j) (w j) :=
    isAlmostHom_combined _ _ fun _ => isAlmostHom_traceReading.comp isAlmostHom_sparseSeed
  have represents := ((approx _).preimage (hom (Sigma.fst (β := fun i => (C i).W)) Sigma.snd)).represents (P := fun _ => G.points)
  have forms i : AreForms (C i).probe.depth (Fintype.card (ι × ι)) fun w => traceForm V (Z.level (p i)) (T.sheet ((C i).place w)) :=
    ⟨(C i).pos, fun w => traceForm_surjective ((C i).factors w ne.some.1).mem, ((C i).areForms ne.some).card⟩
  have graphs τ : IsGraph (Fintype.card (ι × ι)) S (fun i => (C i).probe.apart) β (fun i w => (C i).form w τ)
      fun i w => (C i).value (Z.seed (p i)) (Z.R (p i)) (Q i) w τ :=
    ⟨fun i => (C i).areForms τ, isAlmostHom_traceReading.comp isAlmostHom_sparseSeed, se.mono fun i => (C i).spans τ,
      (good τ.1 τ.2).mono fun i => (congrArg (slack (β i)) ((C i).graph_eq _ _ (Q i) τ)).ge⟩
  have both := sum_of_graphs (pA := pA) (pC := pR) (pU := pU) (D := D) (z := fun i w => G.points.ofSet (almostPreimage (θ i w) (D i)))
    (ℓ' := fun i => (C i).form) (f := fun i => (C i).value (Z.seed (p i)) (Z.R (p i)) (Q i)) (c := fun i => (C i).times)
    forms (fun i w τ => (C i).times_form τ w) graphs (approx _) represents
  obtain ⟨crude, dim⟩ := both
  have near i : Poles.IsNear V bad (C i).probe (Z.u (p i)) (Z.n (p i) * log 2) (e i) := ⟨le i, (C i).total, fun w x ne =>
    have ⟨a, b, c, d, f⟩ := (C i).good w x ne
    ⟨a, b, c, by rwa [add_comm, add_sub_add_left_eq_sub] at d, f.trans (exp_le_exp.2 (le_add_of_nonneg_right (e0 i)))⟩⟩
  have radius i : N * (2 * Z.n (p i)) ≤ Z.radius (p i) := by grw [← Z.le_radius, ← hA]; linarith [N.cast_nonneg (α := ℝ)]
  refine small_of_elements β fun E => ?_
  rw [E.value_sub, sub_nonpos]
  refine (Z.le p bounded small se near (fun _ => .prodMap (.id _) (Pi.constAddMonoidHom (Σ σ, (F σ).Index) _))
    (L := fun i w => almostPreimage (θ i w) (D i)) represents ?_ Fintype.card_pos crude E).trans <| (dim E).trans <|
    E.value_le_of_le (S.small_const (Fintype.card (ι × ι) * ∑ _ : InfinitePlace B.E, 2 * log 7)) fun i => ?_
  swap
  · obtain ⟨fin, count⟩ := B.finite_box (R := fun _ => exp (Z.radius (p i))) fun _ => one_le_exp (le_trans (by positivity) (radius i))
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ((log_natCast_mono (Set.ncard_image_le fin)).trans (count.trans (Finset.sum_le_sum fun _ _ => ?_))) (by positivity)
    rw [log_mul (by norm_num) (exp_ne_zero _), log_exp]; linarith
  obtain ⟨C₀, C0, rounding⟩ := exists_rounding (N := N) F
  have each i w x (ne : (C i).probe.fn w x ≠ 0) : ∀ z ∈ Poles.hyperplane V (Z.level (p i)) (Z.seed (p i)) (Z.R (p i)) (Z.radius (p i)) x,
      ∃ b, ‖B.emb b‖ ≤ (1 + C₀) * exp (Z.radius (p i)) ∧ θ i w (z.1, fun _ => z.2) = residue B _ b := by
    rintro z ⟨a, b, ha, hb, close⟩
    obtain ⟨red, prime, trace⟩ := (C i).same w x ne
    rw [prime] at ha close
    have := (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add close (rounding ((C i).factors w) (trace.symm.trans ha) (sum i) _ z.2))
    rw [← map_sub] at this
    refine ⟨_, this.trans ?_, ?_⟩
    · rw [add_mul, one_mul, ← prime]
      gcongr
      refine le_exp_of_log_le (le_trans ?_ (radius i))
      rw [log_pow]; gcongr
      nlinarith [le_of_abs_le ((near i).place w x ne).2.2.2.1, le i, log_two_lt_d9, (Z.n (p i)).cast_nonneg (α := ℝ)]
    rw [map_sub, map_sum, ← hb]
    exact congrArg₂ (· - ·) (congrArg (fun m => (m * z.1).trace) red.symm) (Finset.sum_congr rfl fun _ _ => (map_mul (residue B _) ..).symm)
  choose b size eq using each
  exact ((hom _ fun j : Σ i, {x : (C i).W × T.Place // (C i).probe.fn x.1 x.2 ≠ 0} => j.2.1.1).within_preimage (approx _)).2 <| (res _).within_image.2
    ⟨fun j z => b j.1 _ _ j.2.2 z z.2, Sized.within ⟨_, Lattice.mild_const (1 + C₀), fun _ _ w => (norm_le_pi_norm _ w).trans (size ..)⟩,
      close_of_eq fun j z => eq j.1 _ _ j.2.2 z z.2⟩

end FontaineMazurTheory.Local.Infinity.NoPoles
