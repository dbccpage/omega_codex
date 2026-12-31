import Gln.Motives.AbelianVarieties.Shtukas.Gluing.CompatiblePairs

noncomputable section
namespace ShtukaTheory.Gluing
open Filter Topology Theta Index

theorem theorem_of (W : HeightedPlaceSystem) [StateTheory] [HeightAverageLaws] [PointsThroughPrimes] [Theta.Theorem W] [Theta.Corollary W] :
    Gluing.Theorem W := by
  constructor
  intro ℓ _ ι κ _ _ _ X _ D I M _ _ _ _ Y G ρ P C Q a low many ne hyp
  classical
  obtain ⟨s₀, _, -, -, -, e₀⟩ := hyp _ fun i => (ne i).choose_spec
  obtain ⟨i₀, -, ok₀, -⟩ := e₀.exists
  have : Nonempty (Seed κ M X) := ⟨s₀ i₀⟩
  have : Nonempty X.Pt := ⟨(s₀ i₀).x⟩
  have (n : ℕ) : Nonempty (Pair D a κ n) := ⟨(s₀ i₀).pair D a n⟩
  have hC : (0 : ℝ) < C := Nat.cast_pos.2 ((Nat.pos_of_ne_zero (finiteIndex_of_isOpen ok₀.isOpen).1).trans_le ok₀.index)
  let Good (δ : ℝ) (i : I) (p : ℕ) (y : Fin D.m → ℤ) := ∃ s : Seed κ M X, s.v.p = p ∧ D.p₀ ≤ p ∧
    Close s.v.pri (C : ℝ)⁻¹ (D.coord s.x) (fun k => y k) ∧ (∃ b ≤ Real.exp (δ * I.U i), Q i s b) ∧
    HoldsOnMeasureAtLeast W (fun ω => W.char ω = s.v.p ∧ ∃ σ : G, σ = W.mover s.v ω ∧
      ∀ n, (ℓ : ℝ) ^ n ≤ Real.exp (I.U i) → Pair.Fit (Y i) (I.U i) δ ω (σ • s.pair D a n)) ((C : ℝ)⁻¹ / 2)
  obtain ⟨δ, -, hδ, good⟩ := I.diagonal_pos (P := fun δ i => ∀ p ∈ P i, ∃ y, Good δ i p y) fun δ pos =>
    I.uniform_mem (A := fun i p => p ∈ P i) ne fun p hp => by
      obtain ⟨s, ν, hν, small, fits, e⟩ := hyp p hp
      filter_upwards [e, hν δ pos, heavy_pair_of_fits (a := a) small fits
        (e.mono fun i e => ⟨e.1 ▸ many.prime i _ (hp i), e.2.1⟩) pos] with i ⟨e, ok, q⟩ le heavy
      obtain ⟨y, cl⟩ := ok.close
      exact ⟨y, s i, e, e ▸ ok.large, cl, ⟨_, (le_abs_self _).trans le, q⟩, heavy⟩
  obtain ⟨y, hy⟩ := I.skolem (P := fun i (y : ℕ → Fin D.m → ℤ) => ∀ p ∈ P i, Good (δ i) i p (y p)) <|
    good.mono fun i h => by choose! y h using h; exact ⟨y, h⟩
  obtain ⟨ε, hε, ν, hν, one, pass⟩ := PointsThroughPrimes.out D.ideal D.p₀ y many <| hy.mono fun i h p m => by
    obtain ⟨s, rfl, -, cl, -⟩ := h p m
    exact ⟨s.v.pri, AlgebraicPrime.base_p (.inr (many.prime i _ m)), _, D.range.subset ⟨s.x, rfl⟩, fun k =>
      (cl k).2.2.trans_lt (by simpa using hC)⟩
  obtain ⟨r, g⟩ := exists_gen (ℓ := ℓ) (ι := ι) (M := M)
  obtain ⟨τ, hτ, τ1, lt⟩ : ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ (r * Fintype.card κ : ℕ) * τ < ε := by
    obtain ⟨τ, hτ, lt⟩ := exists_pos_mul_lt hε (r * Fintype.card κ : ℕ)
    exact ⟨min τ 2⁻¹, by positivity, (min_le_right _ _).trans_lt (by norm_num), lt_of_le_of_lt (by gcongr; simp) lt⟩
  obtain ⟨n, hn⟩ := I.exists_powSize ℤ_[ℓ] hτ.le
  obtain ⟨H, hH, hh⟩ : ∃ H ≥ 0, ∀ x, X.h x ≤ H * height (D.coord x) := let ⟨H, h⟩ := D.h_le
    ⟨|H|, abs_nonneg _, fun x => (h x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (zero_le_one.trans (one_le_height' _)))⟩
  let Δ (i) := min (C : ℝ)⁻¹ (ν i)⁻¹
  let Γ (i) := Real.exp (ε * I.U i)
  have hΔ : I.HasSize Δ 0 := (HasSize.const (inv_pos.2 hC)).min (hν.hasSize (.of_forall one)).inv₀
  let Wit (i) (b : Pair D a κ (n i)) := X.h b.x ≤ H * ν i ∧ Linkage W (Pair.Fit (Y i) (I.U i) (δ i)) (Δ i) (Γ i) b
  let A (k i) (e : X.Pt × Finset (ResiduePairHom ℓ ι M (n i))) := ∀ c ∈ e.2, ∃ b, Wit i b ∧ b.x = e.1 ∧ b.c k = c
  obtain ⟨η, -, hη, bound⟩ := I.diagonal_pos (P := fun η i => ∀ k e, A k i e → |(e.2.card : ℝ)| ≤ Real.exp (η * I.U i))
    fun η pos => eventually_all.2 fun k => I.uniform_on (A := A k) fun e he => by
      refine negligible_card_compatible_pairs low hn hτ (x := fun i => (e i).1) (F := fun i => (e i).2) (fun c hc => ?_) η pos
      obtain ⟨f, hf⟩ := I.skolem (P := fun i f => Wit i ⟨(e i).1, f⟩ ∧ f k = c i) <| (he.and hc).mono fun i h => by
        obtain ⟨b, w, x, c⟩ := h.1 _ h.2
        exact ⟨b.c, x ▸ w, c⟩
      have small : X.Small fun i => (e i).1 := small_of_le (SizeLE.const_mul hν H) (hf.mono fun _ h => h.1.1)
      exact ⟨small, fun t ht => (mor_of_linkage (D := D) (a := a) (b₀ := fun i => ⟨(e i).1, f i⟩) low hn.modulus ht hδ hΔ
        (fun _ => Real.exp_pos _) small (hf.mono fun _ h => h.1.2) k).of_eq (hf.mono fun _ h => h.2)⟩
  obtain ⟨B, glued⟩ := exists_glued (κ := κ) D a
  have sz := hn.sizeLE.pow (r * Fintype.card κ)
  refine ⟨τ, n, fun i => max (Real.exp (δ i * I.U i)) (max (4 * C * (ν i * Real.exp (η i * I.U i) ^ Fintype.card κ)) (ν i + |B|)),
    hτ, τ1.le, hn, SizeLE.max (negligible_exp hδ)
      (SizeLE.max (SizeLE.const_mul (hν.mul ((negligible_exp hη).pow _)) _) (SizeLE.add hν (.const _))), ?_⟩
  filter_upwards [hy, pass, bound, hn.eventually_lt τ1, sz.mul_negligible hν ε lt,
    sz.mul_negligible (SizeLE.const (H * (4 * C))) ε lt] with i hy ⟨ps⟩ bound nU le₂ le₁
  choose! s vp large cl q heavy using hy
  have hνi := one_pos.trans_le (one i)
  obtain ⟨p, hp, b, u, T, m, e, ix, hT⟩ := exists_pair W (c := (4 * C)⁻¹) (Δ := Δ i) ps (g (n i)) (fun p => (s p).v)
    (fun p => (s p).pair D a (n i)) (Pair.Fit (Y i) (I.U i) (δ i)) (by positivity) (min_le_right _ _) (Real.exp_pos _)
    (by positivity) hH hh (by rw [le_mul_inv_iff₀ (by positivity), mul_assoc]; exact (le_abs_self _).trans le₁)
    ((le_abs_self _).trans le₂) fun p m => ⟨vp p m, many.prime i p m, large p m, (cl p m).weaken (min_le_left _ _),
      (heavy p m).mono (fun ω ⟨c, σ, e, f⟩ => ⟨c.trans (vp p m), σ, e, f _ (by simpa using nU.le)⟩) (le_of_eq (by ring))⟩
  refine ⟨s p, by rwa [vp p hp], (q p hp).imp fun b h => ⟨le_max_of_le_left h.1, h.2⟩,
    glued ps m e (le_max_of_le_right (le_max_of_le_left ?_)) (le_max_of_le_right (le_max_right _ _))⟩
  rw [← inv_mul_le_iff₀ (by positivity)]
  refine ix.trans <| (card_pairs (fun t m => (hT t m).1) (Real.exp_pos (η i * I.U i)).le fun x k F h => ?_).trans
    (mul_le_mul_of_nonneg_right ps.card_le (by positivity))
  exact (le_abs_self _).trans <| bound k (x, F) fun c m => (h c m).imp fun t ⟨m, e⟩ =>
    ⟨⟨(hh _).trans (mul_le_mul_of_nonneg_left (ps.height_le (hT t m).1) hH), (hT t m).2⟩, e⟩

end ShtukaTheory.Gluing
