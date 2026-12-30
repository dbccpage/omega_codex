import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Defs
import Gln.GaussianModel.Foundations.Motives.NumberFields.Embedding.SubfieldMatrices

noncomputable section
namespace Maass
open Filter Topology GaussianFoundations NumberField Matrix Module
open GaussianFoundations.Motives.Fields.NumberFieldEmbedding (under weight weight_pos exists_fibre abs_map_le)
open scoped Kronecker

variable {τ : Scale} {K F F' : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Field F'] [NumberField F'] {ι κ μ ν : τ → Type}

theorem Chart.poly [∀ i, Fintype (ι i)] (R : Chart ι) (h : ∀ᶠ i in τ.𝒰, Nonempty (R.Copy i)) : τ.Poly fun i => Fintype.card (ι i) :=
  (Scale.Poly.N.pow R.sites.card).mono <| h.mono fun i ⟨c⟩ =>
    (Fintype.card_le_of_injective (fun u (s : R.sites) => R.emb i u c s) fun _ _ e => (R.inj fun s m => congrFun e ⟨s, m⟩).1).trans
      (by simpa using Nat.pow_le_pow_left (τ.base_le i) _)

namespace Adic
variable {a a' : ∀ i, Matrix (ι i) (κ i) K} {b : ∀ i, Matrix (μ i) (ν i) K} {D E : Spot K →₀ ℝ}

def Below (a : ∀ i, Matrix (ι i) (κ i) K) (D : Spot K →₀ ℝ) : Prop := ∀ᶠ i in τ.𝒰, ∀ v u u', Spot.abs v (a i u u') ≤ Real.exp (D v * τ.N i)

theorem Below.admissible (h : Below a D) : Admissible a := ⟨D, h⟩

theorem Below.sizeLe (h : Below a D) : SizeLe a D := fun v _ l => h.mono fun _ h _ _ => (h v ..).trans (by gcongr)

theorem Below.le (h : Below a D) (l : D ≤ E) : Below a E := h.mono fun _ h v _ _ => (h v ..).trans (by gcongr; exact l v)

theorem SizeLe.mono (h : SizeLe a D) (l : D ≤ E) : SizeLe a E := fun v c g => h v c ((l v).trans_lt g)

theorem Admissible.exists_below (h : Admissible a) (s : SizeLe a D) : ∃ E ≥ 0, ∀ ε > (0 : ℝ), Below a (D + ε • E) := by
  obtain ⟨B, h⟩ := h
  refine ⟨(B - D) ⊔ 0, le_sup_right, fun ε p => ?_⟩
  have := (eventually_all_finset ((B - D) ⊔ 0).support).2 fun v m => s v ((D + ε • ((B - D) ⊔ 0)) v) (by simpa [p] using m)
  filter_upwards [h, this] with i h k v u u'
  by_cases m : v ∈ ((B - D) ⊔ 0).support
  · exact k v m u u'
  have l : B v ≤ D v := by simpa using m
  exact (h v u u').trans (by gcongr; simpa [l])

def Sums (a : ∀ i, Matrix (ι i) (κ i) K) (b : ∀ i, Matrix (μ i) (ν i) K) : Prop := ∃ d, τ.Poly d ∧
  ∀ᶠ i in τ.𝒰, ∀ u u', ∃ (α : Type) (s : Finset α) (f : α → ι i) (g : α → κ i), s.card ≤ d i ∧ b i u u' = ∑ k ∈ s, a i (f k) (g k)

theorem Sums.admissible : Sums a b → Admissible a → Admissible b
  | ⟨d, p, e⟩, ⟨D, h⟩ => ⟨.single none (finrank ℚ K) + D, by
    filter_upwards [e, h, p.le_exp one_pos] with i e h l v u u'
    obtain ⟨α, s, f, g, c, e⟩ := e u u'
    simpa [e, add_mul] using v.abs_sum_le s (fun k => a i (f k) (g k)) ((Nat.cast_le.2 c).trans l) fun _ _ => h ..⟩

theorem Sums.sizeLe (e : Sums a b) (h : SizeLe a D) : SizeLe b D := fun v c l => by
  obtain ⟨d, p, e⟩ := e
  obtain ⟨ε, q, l⟩ := exists_pos_mul_lt (sub_pos.2 l) (Finsupp.single none (finrank ℚ K : ℝ) v)
  filter_upwards [e, h v _ (lt_sub_comm.1 l), p.le_exp q] with i e h l u u'
  obtain ⟨α, s, f, g, c, e⟩ := e u u'
  exact e ▸ (v.abs_sum_le s _ ((Nat.cast_le.2 c).trans l) fun _ _ => h ..).trans_eq (by ring_nf)

omit [NumberField K] in
theorem Sums.of_entries (e : ∀ᶠ i in τ.𝒰, ∀ u u', b i u u' = 0 ∨ ∃ w w', b i u u' = a i w w') : Sums a b :=
  ⟨_, .const 1, e.mono fun _ e u u' => (e u u').elim (fun e => ⟨Empty, ∅, nofun, nofun, by simpa⟩)
    fun ⟨w, w', e⟩ => ⟨Unit, {()}, fun _ => w, fun _ => w', by simpa⟩⟩

omit [NumberField K] in
theorem Sums.mul [∀ i, Fintype (κ i)] {b : ∀ i, Matrix (κ i) (μ i) K} (p : τ.Poly fun i => Fintype.card (κ i)) :
    Sums (fun i => a i ⊗ₖ b i) fun i => a i * b i := ⟨_, p, .of_forall fun _ u u' => ⟨_, .univ, (u, ·), (·, u'), le_rfl, rfl⟩⟩

omit [NumberField K] in
theorem Sums.add : Sums (fun i => fromRows (a i) (a' i)) fun i => a i + a' i :=
  ⟨_, .const 2, .of_forall fun _ u u' => ⟨_, .univ, ![.inl u, .inr u], fun _ => u', by simp⟩⟩

theorem Below.of_zero_one (h : ∀ i u u', a i u u' = 0 ∨ a i u u' = 1) : Below a 0 :=
  .of_forall fun i _ u u' => by obtain h | h := h i u u' <;> simp [h]

theorem Below.zero : Below (fun i => (0 : Matrix (ι i) (κ i) K)) D := .of_forall (by simp [Real.exp_nonneg])

theorem Below.one [∀ i, DecidableEq (ι i)] : Below (fun i => (1 : Matrix (ι i) (ι i) K)) 0 :=
  .of_zero_one fun _ _ _ => by rw [one_apply]; split <;> simp

theorem abs_mul_le_exp {v : Spot K} {x y : K} {r s : ℝ} (h : v.abs x ≤ Real.exp r) (h' : v.abs y ≤ Real.exp s) : v.abs (x * y) ≤ Real.exp (r + s) :=
  (v.abs_mul_le x y).trans (Real.exp_add r s ▸ mul_le_mul h h' (v.abs_nonneg _) (Real.exp_nonneg _))

variable (f : K →+* F)

def placesAbove₂ (u : Spot K) : Finset (Spot F) := (exists_fibre f u).choose

@[simp] theorem mem_placesAbove₂ {u v} : v ∈ placesAbove₂ f u ↔ v.map (under f) = u := (exists_fibre f u).choose_spec.1 v

theorem weight_cast_pos (u : Spot K) : (0 : ℝ) < weight u := mod_cast weight_pos u

theorem sum_weight (u) : ∑ v ∈ placesAbove₂ f u, (weight v : ℝ) = finrank ℚ F / finrank ℚ K * weight u := by
  rw [div_mul_eq_mul_div, eq_div_iff (mod_cast finrank_pos.ne'), mul_comm]; exact mod_cast (exists_fibre f u).choose_spec.2

def liftSize : (Spot K →₀ ℝ) →ₗ[ℝ] Spot F →₀ ℝ :=
  Finsupp.linearCombination ℝ fun u => (weight u : ℝ)⁻¹ • ∑ v ∈ placesAbove₂ f u, Finsupp.single v (weight v : ℝ)

theorem liftSize_apply (D v) : liftSize f D v = weight v / weight (v.map (under f)) * D (v.map (under f)) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ a b => simp [a, b, mul_add]
  | single u c => by_cases h : v.map (under f) = u <;> simp [liftSize, Finsupp.single_apply, eq_comm (a := u), h]; ring

theorem liftSize_liftSize (g : F →+* F') (D) : liftSize g (liftSize f D) = liftSize (g.comp f) D := by
  ext v
  rw [liftSize_apply, liftSize_apply, liftSize_apply, ← mul_assoc, div_mul_div_cancel₀ (weight_cast_pos _).ne', Option.map_map]; rfl

theorem Below.map (h : Below a D) : Below (fun i => (a i).map f) (liftSize f D) :=
  h.mono fun _ h v _ _ => by rw [liftSize_apply, mul_assoc]; exact abs_map_le f v (h ..)

namespace SizeLe

theorem map (h : SizeLe a D) : SizeLe (fun i => (a i).map f) (liftSize f D) := fun v c l => by
  have p := div_pos (weight_cast_pos v) (weight_cast_pos (v.map (under f)))
  exact (h _ _ ((lt_div_iff₀' p).2 (liftSize_apply f D v ▸ l))).mono fun n h i j =>
    (abs_map_le f v (h i j)).trans_eq (by rw [← mul_assoc, mul_div_cancel₀ _ p.ne'])

theorem of_entries (h : SizeLe a D) (e : ∀ᶠ i in τ.𝒰, ∀ u u', b i u u' = 0 ∨ ∃ w w', b i u u' = a i w w') : SizeLe b D := (Sums.of_entries e).sizeLe h

theorem congr (h : SizeLe a D) (e : ∀ᶠ i in τ.𝒰, a i = a' i) : SizeLe a' D := h.of_entries (e.mono fun _ e u u' => .inr ⟨u, u', e ▸ rfl⟩)

theorem submatrix (h : SizeLe a D) (e : ∀ i, μ i → ι i) (f : ∀ i, ν i → κ i) : SizeLe (fun i => (a i).submatrix (e i) (f i)) D :=
  h.of_entries (.of_forall fun _ _ _ => .inr ⟨_, _, rfl⟩)

theorem transpose (h : SizeLe a D) : SizeLe (fun i => (a i)ᵀ) D := h.of_entries (.of_forall fun _ _ _ => .inr ⟨_, _, rfl⟩)

theorem of_zero_one (h : ∀ i u u', a i u u' = 0 ∨ a i u u' = 1) : SizeLe a 0 := (Below.of_zero_one h).sizeLe

@[simp] theorem zero : SizeLe (fun i => (0 : Matrix (ι i) (κ i) K)) D := Below.zero.sizeLe

@[simp] theorem one [∀ i, DecidableEq (ι i)] : SizeLe (fun i => (1 : Matrix (ι i) (ι i) K)) 0 := Below.one.sizeLe

theorem neg (h : SizeLe a D) : SizeLe (fun i => -a i) D := by simpa [SizeLe] using h

theorem fromRows {b : ∀ i, Matrix (μ i) (κ i) K} (h : SizeLe a D) (h' : SizeLe b D) : SizeLe (fun i => fromRows (a i) (b i)) D :=
  fun v c l => by simpa using ⟨h v c l, h' v c l⟩

theorem fromCols {b : ∀ i, Matrix (ι i) (μ i) K} (h : SizeLe a D) (h' : SizeLe b D) : SizeLe (fun i => fromCols (a i) (b i)) D := by
  simpa [transpose_fromRows] using (h.transpose.fromRows h'.transpose).transpose

theorem fromBlocks {p : ∀ i, Matrix (ι i) (ν i) K} {q : ∀ i, Matrix (μ i) (κ i) K} (h : SizeLe a D) (k : SizeLe p D) (k' : SizeLe q D) (h' : SizeLe b D) :
    SizeLe (fun i => fromBlocks (a i) (p i) (q i) (b i)) D := by simpa using (h.fromCols k).fromRows (k'.fromCols h')

theorem add (h : SizeLe a D) (h' : SizeLe a' D) : SizeLe (fun i => a i + a' i) D := Sums.add.sizeLe (h.fromRows h')

theorem sub (h : SizeLe a D) (h' : SizeLe a' D) : SizeLe (fun i => a i - a' i) D := by simpa only [sub_eq_add_neg] using h.add h'.neg

theorem sum {α : Type*} {s : Finset α} {a : α → ∀ i, Matrix (ι i) (κ i) K} (h : ∀ k ∈ s, SizeLe (a k) D) : SizeLe (fun i => ∑ k ∈ s, a k i) D := by
  simpa only [Finset.sum_fn] using s.sum_induction a (SizeLe · D) (fun _ _ => add) zero h

theorem kronecker (h : SizeLe a D) (h' : SizeLe b E) : SizeLe (fun i => a i ⊗ₖ b i) (D + E) := fun v c l => by
  obtain ⟨r, l, l'⟩ := exists_between (lt_sub_iff_add_lt.2 l)
  filter_upwards [h v r l, h' v (c - r) (lt_sub_comm.1 l')] with i h h' u u'
  exact (abs_mul_le_exp (h ..) (h' ..)).trans_eq (by ring_nf)

theorem mul [∀ i, Fintype (κ i)] {b : ∀ i, Matrix (κ i) (μ i) K} (h : SizeLe a D) (h' : SizeLe b E) (p : τ.Poly fun i => Fintype.card (κ i)) :
    SizeLe (fun i => a i * b i) (D + E) := (Sums.mul p).sizeLe (h.kronecker h')

end SizeLe

namespace Admissible

theorem exists_sizeLe : Admissible a → ∃ D ≥ 0, SizeLe a D | ⟨D, h⟩ => ⟨D ⊔ 0, le_sup_right, (Below.sizeLe h).mono le_sup_left⟩

theorem map : Admissible a → Admissible fun i => (a i).map f | ⟨_, h⟩ => (Below.map f h).admissible

theorem of_entries (h : Admissible a) (e : ∀ᶠ i in τ.𝒰, ∀ u u', b i u u' = 0 ∨ ∃ w w', b i u u' = a i w w') : Admissible b := (Sums.of_entries e).admissible h

theorem congr (h : Admissible a) (e : ∀ᶠ i in τ.𝒰, a i = a' i) : Admissible a' := h.of_entries (e.mono fun _ e u u' => .inr ⟨u, u', e ▸ rfl⟩)

theorem submatrix (h : Admissible a) (e : ∀ i, μ i → ι i) (f : ∀ i, ν i → κ i) : Admissible fun i => (a i).submatrix (e i) (f i) :=
  h.of_entries (.of_forall fun _ _ _ => .inr ⟨_, _, rfl⟩)

theorem transpose (h : Admissible a) : Admissible fun i => (a i)ᵀ := h.of_entries (.of_forall fun _ _ _ => .inr ⟨_, _, rfl⟩)

theorem of_zero_one (h : ∀ i u u', a i u u' = 0 ∨ a i u u' = 1) : Admissible a := (Below.of_zero_one h).admissible

@[simp] theorem zero : Admissible fun i => (0 : Matrix (ι i) (κ i) K) := ⟨0, Below.zero⟩

@[simp] theorem one [∀ i, DecidableEq (ι i)] : Admissible fun i => (1 : Matrix (ι i) (ι i) K) := Below.one.admissible

theorem neg (h : Admissible a) : Admissible fun i => -a i := by simpa [Admissible] using h

theorem fromRows {b : ∀ i, Matrix (μ i) (κ i) K} : Admissible a → Admissible b → Admissible fun i => fromRows (a i) (b i)
  | ⟨D, h⟩, ⟨E, h'⟩ => ⟨D ⊔ E, by
    filter_upwards [Below.le h (le_sup_left (b := E)), Below.le h' (le_sup_right (a := D))] with i h h' v
    exact Sum.forall.2 ⟨h v, h' v⟩⟩

theorem fromCols {b : ∀ i, Matrix (ι i) (μ i) K} (h : Admissible a) (h' : Admissible b) : Admissible fun i => fromCols (a i) (b i) := by
  simpa [transpose_fromRows] using (h.transpose.fromRows h'.transpose).transpose

theorem fromBlocks {p : ∀ i, Matrix (ι i) (ν i) K} {q : ∀ i, Matrix (μ i) (κ i) K} (h : Admissible a) (k : Admissible p) (k' : Admissible q) (h' : Admissible b) :
    Admissible fun i => fromBlocks (a i) (p i) (q i) (b i) := by simpa using (h.fromCols k).fromRows (k'.fromCols h')

theorem add (h : Admissible a) (h' : Admissible a') : Admissible fun i => a i + a' i := Sums.add.admissible (h.fromRows h')

theorem sub (h : Admissible a) (h' : Admissible a') : Admissible fun i => a i - a' i := by simpa only [sub_eq_add_neg] using h.add h'.neg

theorem sum {α : Type*} {s : Finset α} {a : α → ∀ i, Matrix (ι i) (κ i) K} (h : ∀ k ∈ s, Admissible (a k)) : Admissible fun i => ∑ k ∈ s, a k i := by
  simpa only [Finset.sum_fn] using s.sum_induction a Admissible (fun _ _ => add) zero h

theorem kronecker : Admissible a → Admissible b → Admissible fun i => a i ⊗ₖ b i
  | ⟨D, h⟩, ⟨E, h'⟩ => ⟨D + E, by
    filter_upwards [h, h'] with i h h' v u u'
    exact (abs_mul_le_exp (h ..) (h' ..)).trans_eq (by simp [add_mul])⟩

theorem mul [∀ i, Fintype (κ i)] {b : ∀ i, Matrix (κ i) (μ i) K} (h : Admissible a) (h' : Admissible b) (p : τ.Poly fun i => Fintype.card (κ i)) :
    Admissible fun i => a i * b i := (Sums.mul p).admissible (h.kronecker h')

end Admissible

abbrev asMatrix (x : τ → K) (i : τ) : Matrix Unit Unit K := .of fun _ _ => x i

theorem Admissible.smul {x : τ → K} (h : Admissible (asMatrix x)) (h' : Admissible a) : Admissible fun i => x i • a i :=
  (h.kronecker h').submatrix (fun _ u => ((), u)) fun _ u => ((), u)

theorem SizeLe.smul {x : τ → K} (h : SizeLe (asMatrix x) D) (h' : SizeLe a E) : SizeLe (fun i => x i • a i) (D + E) :=
  (h.kronecker h').submatrix (fun _ u => ((), u)) fun _ u => ((), u)

theorem exists_abs_le (x : K) : ∃ D : Spot K →₀ ℝ, 0 ≤ D ∧ ∀ v : Spot K, v.abs x ≤ Real.exp (D v) := by
  obtain rfl | n := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  refine ⟨.ofSupportFinite (fun v => |Real.log (Spot.abs v x)|) ?_, fun _ => abs_nonneg _, fun v => Real.le_exp_of_log_le (le_abs_self _)⟩
  refine ((((FinitePlace.hasFiniteMulSupport n).preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).image some).insert none).subset ?_
  rintro (_ | p) h
  · simp
  refine .inr ⟨p, fun e => h ?_, rfl⟩
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding] at e
  simp [Spot.abs, e]

theorem Admissible.pow (x : K) {n : τ → ℕ} {C : ℝ} (l : ∀ᶠ i in τ.𝒰, n i ≤ C * τ.N i) : Admissible (asMatrix fun i => x ^ n i) := by
  obtain ⟨D, p, h⟩ := exists_abs_le x
  have k v (n : ℕ) : Spot.abs v (x ^ n) ≤ Real.exp (n * D v) := by
    induction n with
    | zero => simp
    | succ n k => simpa [pow_succ, add_mul] using abs_mul_le_exp k (h v)
  exact ⟨C • D, l.mono fun i l v _ _ => (k v _).trans (by have : 0 ≤ D v := p v; simp; nlinarith)⟩

theorem Admissible.const (x : K) : Admissible (asMatrix fun _ : τ => x) := by
  simpa using Admissible.pow (τ := τ) x (n := fun _ => 1) (C := 1) (.of_forall fun i => by simpa using Nat.succ_le_of_lt (τ.N_pos i))

theorem SizeLe.const (x : K) : SizeLe (asMatrix fun _ : τ => x) 0 := fun v _ p =>
  ((Scale.Poly.const ⌈v.abs x⌉₊).le_exp p).mono fun _ l _ _ => (Nat.le_ceil _).trans l

theorem Admissible.const_smul (h : Admissible a) (x : K) : Admissible fun i => x • a i := (Admissible.const x).smul h

theorem SizeLe.const_smul (h : SizeLe a D) (x : K) : SizeLe (fun i => x • a i) D := by simpa using (SizeLe.const x).smul h

theorem Below.of_isIntegral {C : ℝ} (h : ∀ᶠ i in τ.𝒰, ∀ u u', IsIntegral ℤ (a i u u') ∧ house (a i u u') ≤ Real.exp (C * τ.N i)) :
    Below a (.single none (finrank ℚ K * C)) := h.mono fun i h v u u' => by
  obtain _ | p := v
  · simpa [Spot.abs, mul_assoc, Real.exp_nat_mul] using pow_le_pow_left₀ (house_nonneg _) (h u u').2 (finrank ℚ K)
  · simpa [Spot.abs, FinitePlace.norm_embedding] using! FinitePlace.norm_le_one K p (⟨_, (h u u').1⟩ : 𝓞 K)

variable {ι κ : ℕ → Type} {a : ∀ i, Matrix (ι i) (κ i) K}

theorem Admissible.exists_found (h : Admissible (τ := .factorial) a) : ∃ b, GaussianFoundations.Admissible b ∧ ∀ᶠ i in hyperfilter ℕ, a i = b i := by
  classical
  obtain ⟨D, h⟩ := h
  obtain ⟨S, m, h⟩ := h.exists_mem
  refine ⟨fun i => if i ∈ S then a i else 0, ⟨D, fun v i u u' => ?_⟩, by filter_upwards [m] with i m using (ite_eq_left m).symm⟩
  by_cases m : i ∈ S
  exacts [by simpa [m] using h i m v u u', by simp [m, Real.exp_nonneg]]

end Adic
end Maass
