import Gln.GaussianModel.SteinbergForms.Legs.Ordinary.MatrixHeights

noncomputable section
namespace SteinbergForms.Legs.Ordinary
open GaussianFoundations Maass Theta Heights Filter Topology Matrix NumberField Module
open GaussianFoundations.Motives (Qbar)
open Abelian (QPlace)
open Fintype (card)

variable {τ : Scale} {ι κ μ : τ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] [∀ i, Fintype (μ i)] {K : Finset Qbar} {c Δ δ : ℝ} (Q : QPlace)

theorem le_exp_N (c : ℝ) : ∀ᶠ i in τ.𝒰, c ≤ Real.exp (τ.N i) := (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.comp τ.tendsto_N)).eventually_ge_atTop c

theorem pow_le_exp {k : ℕ} {N : ℝ} (h : k ≤ c * N) : (Q.p : ℝ) ^ k ≤ .exp (Real.log Q.p * c * N) := by
  grw [mul_assoc, ← h, mul_comm, Real.exp_nat_mul, Real.exp_log (mod_cast Q.prime.pos)]

theorem exists_whole {U : ∀ i, Submodule Qbar (ι i → Qbar)} (h : Low U) :
    ∃ (K : _) (c : _) (B : ∀ i, Matrix (ι i) (ι i) Qbar), Whole K c B ∧ ∀ᶠ i in τ.𝒰, ∀ z, z ∈ U i ↔ B i *ᵥ z = 0 := by
  obtain ⟨a, ⟨F, _, _, j, b, m, e⟩, k⟩ := h
  obtain ⟨D, p, h⟩ := exists_integral m
  obtain ⟨K, mem⟩ := (eventually_all.2 fun u => eventually_mem (j (finBasis ℚ F u))).exists
  have mem (x) : j x ∈ fld K := by
    rw [← (finBasis ℚ F).sum_repr x, map_sum]; exact sum_mem fun u _ => by rw [map_rat_smul]; exact SubfieldClass.qsmul_mem _ _ (mem u)
  refine ⟨K, Real.log (D * D), fun i => (D : Qbar) ^ τ.N i • a i, ?_, k.mono fun i k z => by simp [k, smul_mulVec, p.ne']⟩
  filter_upwards [e, h] with i e h u v
  refine ⟨by simpa [e] using mem_fieldIntegers.2 ⟨mem (D ^ τ.N i * b i u v), isIntegral_map j ⟨_, (h u v).1⟩⟩, fun σ => ?_⟩
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity), mul_pow]
  simpa [e, p] using (norm_embedding_le_house _ (σ.comp j)).trans (h u v).2

theorem exists_congruent (poly : τ.Poly fun i => card (ι i)) {U : ∀ i, Submodule Qbar (ι i → Qbar)} (low : Low U) {M : ∀ i, Matrix (κ i) (ι i) Qbar}
    (w : Whole K c M) (pos : 0 < Δ) (h : ∀ᶠ i in τ.𝒰, ∀ z ∈ U i, (∀ v, Q.v (z v) ≤ 1) → ∀ u, Q.v ((M i *ᵥ z) u) ≤ Q.v Q.p ^ ⌊Δ * τ.N i⌋₊) :
    ∃ K c J, Whole K c J ∧ ∀ᶠ i in τ.𝒰, U i ≤ LinearMap.ker (J i).mulVecLin ∧ ∀ u v, Q.v (J i u v - M i u v) ≤ Q.v Q.p ^ ⌊Δ * τ.N i⌋₊ := by
  classical
  obtain ⟨K', b, B, x, ker⟩ := exists_whole low
  obtain ⟨C, row⟩ := exists_row Q (K ∪ K')
  suffices ∀ᶠ i in τ.𝒰, ∃ J : Matrix (κ i) (ι i) Qbar, (∀ u v, J u v ∈ fieldIntegers (K ∪ K') ∧ ∀ e : Qbar →+* ℂ, ‖e (J u v)‖ ≤ .exp ((2 + Real.log Q.p * Δ + b) * τ.N i)) ∧
      U i ≤ LinearMap.ker J.mulVecLin ∧ ∀ u v, Q.v (J u v - M i u v) ≤ Q.v Q.p ^ ⌊Δ * τ.N i⌋₊ from
    (Filter.skolem.1 this).elim fun J h => ⟨_, _, J, eventually_and.1 h⟩
  filter_upwards [h, ker, w.mono (K.subset_union_left (s₂ := K')) le_rfl, x.mono (K.subset_union_right) le_rfl, le_exp_N C, poly.le_exp one_pos] with i h ker w x one two
  choose y small int using fun u => row (B i) (M i u) _ (x · · |>.1) (w u · |>.1) fun z e l => h z ((ker z).2 e) l u
  refine ⟨of y * B i, fun u v => ⟨(int u v).1, fun e => ?_⟩, fun z m => by simp [(ker z).1 m], fun u v => (Q.v.map_sub_swap ..).trans_le (int u v).2⟩
  rw [mul_apply, map_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => .exp (τ.N i) * .exp (Real.log Q.p * Δ * τ.N i) * .exp (b * τ.N i)) fun r _ => ?_).trans ?_
  · grw [map_mul, norm_mul, (x r v).2, of_apply, small, one, pow_le_exp Q (Nat.floor_le (by positivity))]
  grw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, two]; simp only [← Real.exp_add]; apply le_of_eq; ring_nf

theorem exists_approx {g : ∀ i, Matrix (κ i) (ι i) Qbar} (h : ∀ᶠ i in τ.𝒰, ∀ u v, g i u v ∈ fld K ∧ Q.v (g i u v) ≤ 1) (l : ℕ) :
    ∃ T, Adm T ∧ ∀ᶠ i in τ.𝒰, ∀ u v, Q.v (g i u v - T i u v) ≤ Q.v Q.p ^ (l * τ.N i) := by
  obtain ⟨C, k⟩ := exists_residue Q K
  choose! y int near small using k
  refine ⟨fun i u v => y (g i u v) (l * τ.N i), Whole.adm (K := K) (c := 1 + Real.log Q.p * l) ?_, h.mono fun i h u v => near _ (h u v).1 (h u v).2 _⟩
  filter_upwards [h, le_exp_N C] with i h one u v
  refine ⟨int _ (h u v).1 (h u v).2 _, fun e => ?_⟩
  grw [small _ (h u v).1 (h u v).2, one, pow_le_exp Q (Nat.cast_mul ..).le, one_add_mul, Real.exp_add]

theorem exists_limit {f : τ → ℝ} {a b} (h : ∀ᶠ i in τ.𝒰, f i ∈ Set.Icc a b) : ∃ p ∈ Set.Icc a b, Tendsto f τ.𝒰 (𝓝 p) :=
  isCompact_Icc.ultrafilter_le_nhds' (τ.𝒰.map f) h

variable {L : Lin} [World L] {W : AllFields τ L} [HasAdic W] [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (κ i)] {α : Type} [Finite α] {R : Chart ι} {R' : Chart κ}

theorem exists_below (f : IsFull W R) (f' : IsFull W R') {V : α → ∀ i, Submodule Qbar (κ i → Qbar)} (low : ∀ a, Low (V a))
    {M : α → ∀ i, Matrix (ι i) (ι i) Qbar} (w : ∀ a, Whole K c (M a)) (pos : 0 < Δ) (small : δ < 1) {g : ∀ i, Matrix (κ i ⊕ μ i) (ι i) Qbar} {l : ℕ} {K'}
    (h : ∀ᶠ i in τ.𝒰, |(card (κ i) - card (ι i) : ℝ)| ≤ δ * card (ι i) ∧ card (μ i) ≤ δ * card (ι i) ∧ (∀ u v, g i u v ∈ fld K' ∧ Q.v (g i u v) ≤ 1) ∧
      ∀ a z, (∀ v, Q.v (z v) ≤ 1) → ∀ y ∈ V a i, (∀ u, Q.v ((g i *ᵥ z) u - Sum.elim y 0 u) ≤ Q.v Q.p ^ (l * τ.N i)) →
        ∀ u, Q.v ((M a i *ᵥ z) u) ≤ Q.v Q.p ^ ⌊Δ * τ.N i⌋₊) :
    ∃ J : α → ∀ i, Matrix (ι i) (ι i) Qbar, (∀ a, (∃ K c, Whole K c (J a)) ∧ ∀ᶠ i in τ.𝒰, ∀ u v, Q.v (J a i u v - M a i u v) ≤ Q.v Q.p ^ ⌊Δ * τ.N i⌋₊) ∧
      ∀ γ, (Config.ofSubspaces W γ R' V).Below (.ofSubspaces W γ R fun a i => LinearMap.ker (J a i).mulVecLin) (2 * δ) := by
  classical
  obtain ⟨T, adm, near⟩ := exists_approx Q (h.mono fun _ h => h.2.2.1) l
  have one : Adm fun i => (1 : Matrix (κ i ⊕ μ i) (κ i ⊕ μ i) Qbar) := by simpa using adm_map (ι := fun i => κ i ⊕ μ i) (Rat.castHom Qbar) .one
  have sub {ι' κ' : τ → Type} (p : ∀ i, κ' i → κ i ⊕ μ i) (q : ∀ i, ι' i → κ i ⊕ μ i) : Adm fun i => (1 : Matrix _ _ Qbar).submatrix (p i) (q i) :=
    one.of_entries fun i u v => some (p i u, q i v)
  have poly : τ.Poly fun i => card (κ i ⊕ μ i) := (f'.poly.add f.poly).mono <| h.mono fun i h => by
    rw [Fintype.card_sum]; exact Nat.add_le_add_left (Nat.cast_le.1 (h.2.1.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) small.le))) _
  obtain ⟨S, -, full⟩ := exists_isFull W poly (f'.nonempty.mono fun _ _ => inferInstance) Set.countable_empty
  obtain ⟨U, lowU, mem⟩ : ∃ U : α → ∀ i, Submodule Qbar (κ i ⊕ μ i → Qbar), (∀ a, Low (U a)) ∧ ∀ a i z, z ∈ U a i ↔ z ∘ .inl ∈ V a i ∧ z ∘ Sum.inr = 0 := by
    refine ⟨_, fun a => ((low a).comap (sub (fun _ => .inl) fun _ => id) f'.poly).inf (sub (fun _ => .inr) fun _ => id).low, fun a i z => ?_⟩
    have {J : Type} (p : J → κ i ⊕ μ i) : (1 : Matrix _ _ Qbar).submatrix p id *ᵥ z = z ∘ p := congrArg (· ∘ p) (one_mulVec z)
    simp only [Submodule.mem_inf, Submodule.mem_comap, LinearMap.mem_ker, mulVecLin_apply, this]
  choose K c J whole k using fun a => exists_congruent Q f.poly ((lowU a).comap adm poly) (w a) pos (by
    filter_upwards [h, near] with i h near z m int
    obtain ⟨x, y⟩ := (mem ..).1 m
    refine h.2.2.2 a z int _ x fun u => ?_
    rw [← y, Sum.elim_comp_inl_inr, mulVecLin_apply, ← Pi.sub_apply, ← sub_mulVec]
    exact Q.v.map_sum_le fun v _ => by grw [map_mul, int, mul_one]; exact near u v)
  refine ⟨J, fun a => ⟨⟨_, _, whole a⟩, (k a).mono fun _ h => h.2⟩, fun γ Y => ?_⟩
  have ne : ∀ᶠ i in τ.𝒰, (0 : ℝ) < card (ι i) := f.nonempty.mono fun _ _ => by positivity
  obtain ⟨p, ⟨p0, p1⟩, tp⟩ := exists_limit (f := fun i => card (κ i) / card (ι i)) (a := 1 - δ) (b := 1 + δ) (by
    filter_upwards [h, ne] with i h z
    rw [Set.mem_Icc, le_div_iff₀ z, div_le_iff₀ z]; constructor <;> linarith [_root_.abs_le.1 h.1])
  obtain ⟨q, ⟨q0, q1⟩, tq⟩ := exists_limit (f := fun i => card (μ i) / card (ι i)) (a := 0) (b := δ) (by
    filter_upwards [h, ne] with i h z using ⟨by positivity, (div_le_iff₀ z).2 h.2.1⟩)
  have z : 0 < p + q := by linarith
  have A := f.le_count (γ := γ) (p := (p + q)⁻¹) full (fun a => (whole a).adm.low) lowU adm (by simpa [← add_div] using (tp.add tq).inv₀ z.ne')
    (fun a => (k a).mono fun _ h => h.1) Y
  have e (i) : (1 : Matrix (κ i ⊕ μ i) (κ i ⊕ μ i) Qbar).submatrix id .inl = fromRows 1 0 := by ext (_ | _) _ <;> simp [one_apply]
  have B := f'.count_le (γ := γ) (p := p / (p + q)) (e := 0) full low lowU (sub (fun _ => id) fun _ => .inl)
    ((tp.div (tp.add tq) z.ne').congr' (ne.mono fun i h => by simp [← add_div, div_div_div_cancel_right₀ h.ne']))
    (.of_forall fun i => by
      rw [e, Matrix.rank, LinearMap.finrank_range_of_inj fun x y e => by simpa using congr($e ∘ Sum.inl)]; simp)
    (fun a => .of_forall fun i x m => by simpa [e, mem]) Y
  have := B.trans (add_le_add_left A 0)
  field_simp at this
  nlinarith [(Config.ofSubspaces W γ R' V).count_le_one Y, (Config.ofSubspaces W γ R' V).count_nonneg Y]

end SteinbergForms.Legs.Ordinary
