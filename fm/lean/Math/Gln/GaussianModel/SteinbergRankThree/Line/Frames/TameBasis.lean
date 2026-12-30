import Gln.GaussianModel.SteinbergRankThree.Line.Diagonals.CurveStructure

noncomputable section
namespace SteinbergRankThree.Line
open Maass GaussianFoundations Adic Filter Topology Polynomial Fractions
open GaussianFoundations.Ideles (Place pnorm)
variable {K : Type} [Field K] [NumberField K] {v : Place K} {σ : Scale} {E : Type} [NontriviallyNormedField E] {Q : Embedding v E}
  {k : Lin} [Tensor k] [Complete k] {𝒜 : Adic σ E k} {m : σ → ℤ} {w : ℝ}

theorem Fractions.null_of_moderate {α β : σ → Type} {x : ∀ i, α i → E} {y : ∀ i, β i → E} (n : Null x)
    (h : ∀ c : σ → E, (Moderate fun i a => c i * x i a) → Moderate fun i b => c i * y i b) : Null y := by
  obtain ⟨π, l⟩ := NormedField.exists_one_lt_norm E
  obtain ⟨m, top, small⟩ := σ.exists_slow fun m : ℕ => n (-(m * Real.log ‖π‖))
  have e (i) : ‖π ^ (m i * σ.N i)‖ = Real.exp (m i * Real.log ‖π‖ * σ.N i) := by
    rw [mul_right_comm, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log (one_pos.trans l), norm_pow]
  obtain ⟨B, b⟩ := h (fun i => π ^ (m i * σ.N i)) ⟨0, small.mono fun i s a => by grw [norm_mul, e, s]; simp [← Real.exp_add]⟩
  intro C
  filter_upwards [b, ((tendsto_natCast_atTop_iff.2 top).atTop_mul_const (Real.log_pos l)).eventually_ge_atTop (B - C)] with i b l a
  have b := b a
  rw [norm_mul, e, ← le_div_iff₀' (Real.exp_pos _), ← Real.exp_sub, ← sub_mul] at b
  grw [b]; gcongr; linarith

variable [IsUltrametricDist E] [CharZero E]

variable (Q) in
theorem null_of_taylor (h : IsLevel v σ m) {d : σ → ℕ} (t : Density v m d w) {D : Div v} (l : w < D.mass) {f : σ → E[X]} (deg : ∀ i, (f i).degree < d i)
    (n : Null fun i (p : Slots (orders (m i) (σ.N i) D)) => (taylor (Q.pos p.1.1) (f i)).coeff p.1.2) :
    Null fun i (p : disc v (m i) × ℕ) => (taylor (Q.pos p.1) (f i)).coeff p.2 := fun C => by
  obtain ⟨u, lt, l⟩ := exists_between l
  let P := Poles.standard h (tendsto_floor (t.nonneg.trans lt.le))
  obtain ⟨A, a⟩ := P.exists_determines Q h.tendsto bot_le (.inl rfl) l
  filter_upwards [a, n (C - A), t.le (P.tendsto_degree h.tendsto) lt] with i a n le p
  obtain ⟨z, -, sub, -, a⟩ := a 1
  rw [one_smul] at sub
  refine (Q.coeff_le_gauss ..).trans ((a _ ((deg i).trans_le (Nat.cast_le.2 le)) (Real.exp ((C - A) * σ.N i) / Q.gauss 0 0 (Q.zeros (P.order i)))
    (by positivity) (.mono (fun b s l => (n ⟨(b, s), l⟩).trans_eq ?_) sub) _ p.1.2).trans_eq ?_)
  · simp [P, Q.gauss_standard (of_orders_ne_zero (Nat.ne_zero_of_lt l)).1]
  · simp [P, Q.gauss_standard p.1.2, mul_assoc, ← Real.exp_add, sub_mul]

theorem IsLine.exists_frame_of_basis [IsRich k] {C} (h : IsLine Q 𝒜 m C) (full : C.IsFull) (p : 0 < w) {ι : σ → Type} [∀ i, Fintype (ι i)] (R : Chart ι)
    (n : 𝒜.top R ≠ ⊥) (f : ∀ i, (ι i → E) →ₗ[E] E[X]) (range : ∀ i, LinearMap.range (f i) = degreeLT E (Fintype.card (ι i)))
    (dens : Tendsto (fun i => Fintype.card (ι i) / ((pnorm v : ℝ) ^ m i * σ.N i)) σ.𝒰 (𝓝 w))
    (tame : ∀ x, Moderate x ↔ Moderate fun i (p : disc v (m i) × ℕ) => (taylor (Q.pos p.1) (f i (x i))).coeff p.2) :
    ∃ T ∈ C.frames, T.width = w ∧ T.sites = R.sites ∧ ∀ D, T.K D = 𝒜.ker R fun x =>
      Null fun i (p : {p : K × ℕ // p.2 < orders (m i) (σ.N i) D p.1}) => (taylor (Q.pos p.1.1) (f i (x i))).coeff p.1.2 := by
  let B : Coords σ E := ⟨ι, R, f, fun i => LinearMap.ker_eq_bot.1 <| Submodule.finrank_eq_zero.1 <| by
    have := (f i).finrank_range_add_finrank_ker
    rw [range, (degreeLTEquiv E _).finrank_eq] at this; simpa using this⟩
  let V (D : Div v) : Cond E ι := fun x => Null fun i (p : Slots (orders (m i) (σ.N i) D)) => (taylor (Q.pos p.1.1) (f i (x i))).coeff p.1.2
  let e (D : Div v) (i) (p : Slots (orders (m i) (σ.N i) D)) : disc v (m i) × ℕ := (⟨_, (of_orders_ne_zero (Nat.ne_zero_of_lt p.2)).1⟩, p.1.2)
  have null (x) : Null x ↔ Null fun i (p : disc v (m i) × ℕ) => (taylor (Q.pos p.1) (f i (x i))).coeff p.2 := by
    have (c : σ → E) := tame fun i => c i • x i
    simp only [map_smul, coeff_smul] at this
    exact ⟨(null_of_moderate · fun c => (this c).1), (null_of_moderate · fun c => (this c).2)⟩
  have s : Tests Q B m 1 (fun i => Fintype.card (ι i)) w V := by
    refine ⟨fun a b C => ?_, fun ⟨y, mem, n⟩ => ?_, fun D l x d n => (null x).2 (null_of_taylor Q h.level dens l d n)⟩
    · filter_upwards [a C, b C] with i a b ⟨p, l⟩
      exact (lt_max_iff.1 (l.trans_eq congr($orders_sup _))).elim (a ⟨p, ·⟩) (b ⟨p, ·⟩)
    · refine (((null _).1 n).comp (e _)).congr (.of_forall fun i => funext fun p => ?_)
      simpa [e] using pow_dvd_iff_taylor.1 (Q.zeros_dvd_iff.1 (mem_multiples.1 (mem i)).2 p.1.1) p.1.2 (by simpa using p.2)
  have l : ∀ᶠ i in σ.𝒰, degreeLT E (Fintype.card (ι i)) ≤ LinearMap.range (B.poly i) := .of_forall fun i => (range i).ge
  obtain ⟨T, red, width, -⟩ := exists_reduces Q 𝒜 B p n dens h.level dens l s
  refine ⟨T, h.frames_eq full ▸ red.atLevel.mem_line h.level (j := 0) (by simp), width, red.sites, fun D => (red.K_eq D).trans ?_⟩
  have c : IsCond (V D) := isCond_null_family (fun i (p : Slots (orders (m i) (σ.N i) D)) => lcoeff E p.1.2 ∘ₗ taylor (Q.pos p.1.1) ∘ₗ f i)
    fun x m => ((tame x).1 m).comp (e D)
  refine (eq_exact Q 𝒜 B p n dens h.level dens l s c (fun _ => id) (𝒜.sub_le_ker R fun x _ m => s.near ⟨x, m, by simp⟩)).trans (inf_eq_right.2 ?_)
  exact (𝒜.ker_le_iff R).2 fun Y _ => 𝒜.sub_mono R (.of_forall fun i x _ => mem_multiples.2 ⟨mem_degreeLT.1 ((range i).le ⟨x, rfl⟩), by simp⟩)

end SteinbergRankThree.Line
