import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.AverageOfMarks
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false

noncomputable section
namespace ShtukaTheory.Shtuka
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology TensorProduct GalRep

variable [HeightAverageLaws] [StateTheory] [Chebotarev] {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] {W : HeightedPlaceSystem} {V : I → GalRep R O} {tr : O →ₗ[R] R}
  {A : I → Set GalQ} {x s Δ : I → ℝ} {n t : I → ℕ} {B : I → Set ℕ} {y : ∀ i, W.Flag (Res R M (n i))}
  {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] {Y' : ∀ i, W.Flag (X i)}
  {f : ∀ i, Res R (O ⊗[R] M) (n i) →+ X i} {Y : I → W.Boxes R M}

theorem Frames.spreadFlag_mor_local (h : Frames V A) (hV : Small V tr) (hx : Large x)
    (hs : ∀ᶠ i in I.𝒰, 0 < s i ∧ s i ≤ Δ i) (hn : I.Modulus n) (hy : (W.generic I).State y)
    (hY : (W.generic I).State Y') (l : W.Light Y' s) (r : I.Rare x B)
    (m : ∀ p : I → ℕ, (∀ᶠ i in I.𝒰, p i ∈ Galois.window (V i).S (x i) ∧ p i ∉ B i) → HoldsAtPlacesOverPrimeSequence W V p fun ω =>
      (W.fibre I ω Δ).Mor y Y' fun i => (f i).comp (markHom R M (n i) ((V i).ρ (W.frob (ω i))))) :
    (W.generic I).Mor (spreadFlag W V A x s y) (fun i => ((Module.finrank R O : ℝ) • Y' i)) f := by
  have := hV.free; have := hV.finite; have := hV.nontrivial
  let c : ℝ := Module.finrank R O
  let C (i : I) (ω : W.Place) := W.oplus ((c : ℝ) • mark W ((V i).ρ (W.frob ω)) (y i)) ((c : ℝ) • Y' i)
  have key : ∀ᶠ ω in I.nearly fun i => W.weighted ((V i).weight (A i) (x i)),
      W.SameAt ω (fun i => Δ i / I.U i) (fun i => W.move (shear (f i)) (C i (ω i))) fun i => C i (ω i) := by
    unfold HeightedPlaceSystem.SameAt
    refine Index.nearly_forall_gt (fun ε ε' ω _ le e => e.mono fun i e =>
      e.trans (mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg _))) fun ε hε => ?_
    refine h.nearly_of_at hV hx r (q := fun i ω => dist ((W.red ω (Δ i / I.U i)).flag (W.move (shear (f i)) (C i ω)))
      ((W.red ω (Δ i / I.U i)).flag (C i ω)) ≤ ε * √(I.U i)) fun p hp => Eventually.mono (m p hp) fun ω m d => ?_
    have g := W.generic_finer (W.fibre I ω Δ)
    have k := ((g.state hy).mark_mor (z := fun i => (V i).ρ (W.frob (ω i))) (f := f) hn
      (Eventually.mono d fun i d => (V i).isUnit d) (g.state hY) (m d)).smul c
    refine W.sameAt_of_same (Δ' := fun i => Δ i / I.U i) k (fun a ha => ?_) ε hε
    filter_upwards [hs, I.eventually_ge a⁻¹] with i hs u
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ ha u) (hs.1.le.trans hs.2)
  refine ((h.marking hV hx hy.tame c).mor_avg_local (s := s) (Δ := fun i => Δ i / I.U i) (f := f)
    (marking_const (hY.tame.dil (t := fun _ => c) (B := c) (.of_forall fun _ => le_rfl)) _) ?_ ?_).congr
    (h.same_average_avgMarks hV hx _ s y).symm ((l.dil c).avg_const (hs.mono fun _ h => h.1))
  · filter_upwards [hs, h.weight_le_pow hV hx 2] with i hs w
    refine ⟨hs.1, fun v => ?_⟩
    have u := I.U_pos i
    calc _ ≤ Δ i * (I.U i ^ 2)⁻¹ * I.U i :=
          mul_le_mul_of_nonneg_right (mul_le_mul hs.2 (w v) (Weight.nonneg _ _) (hs.1.le.trans hs.2)) u.le
      _ = _ := by field_simp
  · filter_upwards [key, (W.tendsto_prime_weighted _).eventually (h.nearly hV hx r)] with ω a b
    have k : (W.fibre I ω fun i => Δ i / I.U i).Mor (fun i => ((c : ℝ) • mark W ((V i).ρ (W.frob (ω i))) (y i)))
      (fun i => ((c : ℝ) • Y' i)) f := a.same
    refine k.congr (.of_eq ?_) (.refl _)
    filter_upwards [b, h.sub] with i ⟨b, _, m⟩ sub
    rw [W.underlyingPrime_p_eq_char, Galois.mem_window] at b
    rw [(V i).place_eq b.1 b.2.1 (((V i).place_mem b.1 b.2.1).1 (sub _ m))]

theorem Core.mor_out (core : Core W V tr s Y) (hV : Small V tr) (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s)
    (hn : I.Modulus n) (ht : t ≤ n) {D : ∀ i, AddSubgroup (X i)} (box : (W.generic I).Box Y' D) (l : W.Low Y' s)
    (hΔ : I.HasSize (Δ / s) 0)
    (m : AtWindow W V fun ω => (W.fibre I ω Δ).Mor (fun i => Y i (n i) (t i)) Y'
      fun i => (f i).comp (markHom R M (n i) ((V i).ρ (W.frob (ω i))))) :
    (W.generic I).Mor (fun i => tensor W V s Y i (n i) (t i)) Y' f := by
  have := hV.finite
  obtain ⟨x, B, hx, r, m⟩ := m
  obtain ⟨e, g, fr⟩ := hV.frames.exists_frame
  have fr := fr.mono fun _ h => h.1
  have pos : ∀ᶠ i in I.𝒰, 0 < Δ i := hΔ.pos.mono fun i h => (div_pos_iff_of_pos_right (hs i)).1 h
  have l' : W.Low Y' Δ := l.mono pos (by simpa using hΔ.inv.sizeLE)
  have k := ((Frames.of fr).spreadFlag_mor_local (s := Δ) (f := f) hV hx.toLarge (pos.mono fun _ h => ⟨h, le_rfl⟩) hn
    (hY.box n t hn ht).toState box.toState l'.light r m).congr (core.spread e g x Δ fr hx hΔ n t hn ht) (.refl _)
  refine (core.low.box n t hn ht).mor_of_smul box one_pos (Nat.cast_pos.2 hV.rank_pos) ?_
  simpa only [GaussianFoundations.Flag.one_smul] using k

theorem Core.toOut (core : Core W V tr s Y) (hV : Small V tr) (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s) :
    Out W V s Y := by
  rintro M' _ _ _ _ Y' f a Δ hY' hΔ ⟨x, B, hx, r, m⟩ n t t' hn ht ht' le
  exact core.mor_out hV hs hY hn ht (hY'.box n t' hn ht') (hY'.low n t' hn ht') hΔ
    ⟨x, B, hx, r, fun p hp => Eventually.mono (m p hp) fun ω m d =>
      (m d n t t' hn ht ht' le).of_eq (.of_forall fun _ => Res.map_comp _ _)⟩

end ShtukaTheory.Shtuka
