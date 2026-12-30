import Gln.GaussianModel.SteinbergForms.Theta.Adic.JetLifts

noncomputable section
namespace SteinbergForms.Theta
open Filter Topology Maass Abelian Matrix MvPowerSeries
open SteinbergRankThree.Half (Cl)
open scoped ComplexOrder

variable [SteinbergRankThree.Datum] {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} {y : Polarised A} {σ : Scale} {κ μ ρ : σ → Type} {num : Qbar →+* Cl}
  {H : σ → Matrix ι ι ℂ} {C ν η δ w : ℝ} {ω : ι → ℝ}

theorem converges_along (c) (i : ι) : Converges num (along c i) := by classical exact along_eq (ι := ι) c ▸ .ofMatrix _ i

theorem Mild.square (p : ∀ i, 0 < ω i) {f s : ∀ i, κ i → MvPowerSeries ι Qbar} (a : Mild num f) (b : Mild num s) (c) {e : ∀ i, κ i → ι →₀ ℕ}
    (l : ∀ i u, Finsupp.weight ω (e i u) ≤ η * σ.N i) : Mild num fun i u => square c (e i u) (f i u) (s i u) := by
  obtain ⟨B, h⟩ := ((b.pull (converges_along c)).mul (a.pull (converges_along 1))).exists
  obtain ⟨C, z, k⟩ := exists_degree_le p
  refine .of (𝕜 := B.1) (ρ := fun _ => B.2) (B.2 + C * η * B.2) (h.mono fun i h u d => disc_mono (h u (d.sumElim (e i u))) ?_)
  grw [← Sum.elim_lam_const_lam_const, weight_sumElim, weight_const _ (e i u), k, l]; linarith

theorem JetRowControl.square [∀ i, Fintype (κ i)] (p : ∀ i, 0 < ω i) {P : ∀ i, Matrix (ρ i) (κ i) Cl} {f : ∀ i, μ i → κ i → MvPowerSeries ι Qbar} {s : ∀ i, μ i → _}
    (a : JetRowControl num ω P (ν + η) f) (b : Mild num s) (c) {e : ∀ i, μ i → ι →₀ ℕ} (l : ∀ i u, Finsupp.weight ω (e i u) ≤ η * σ.N i) :
    JetRowControl num ω P ν fun i j u => square c (e i j) (f i j u) (s i j) :=
  have q : ∀ i, 0 < Sum.elim ω ω i := by simpa
  ((a.pull q (converges_along 1) fun _ _ _ => along_above p 1).mul q (b.pull (converges_along c))).of_sums
    (.of_forall fun i _ h j d k => h j (d.sumElim (e i j)) (by rw [weight_sumElim]; linarith [l i j]))

theorem Polarised.Lifts.exists_operator [A.Algebraic] [∀ i, Fintype (κ i)] (lift : y.Lifts C) (e0 : 0 < η) (d0 : 0 < δ) (big : C * (3 * η) < δ) (w0 : 0 ≤ w)
    (c : Classes A y.Λ (w • y.pol) H) {f : ∀ i, κ i → _} (sec : y.Sections num H f) (a : V) {r : ∀ i, μ i → ι →₀ ℕ} (low : ∀ i j, Finsupp.weight y.weight (r i j) < η * σ.N i) :
    ∃ w' ≤ w + 4 * δ, ∃ (H' : σ → _) (u : σ → V → MvPowerSeries ι Qbar) (F : ∀ i, μ i → κ i → _), 0 < w' ∧ Classes A y.Λ (w' • y.pol) H' ∧
      y.Sections num H' (fun i (_ : Unit) => u i) ∧ (∃ v : σ → _, Mild num (fun i (_ : Unit) => v i) ∧ ∀ᶠ i in σ.𝒰, v i * u i a = 1) ∧
      y.Sections num H' (fun i (q : μ i × κ i) => F i q.1 q.2) ∧ (∀ b ν, JetRowControl num y.weight (y.rows num f (b, ν + 2 * η)) ν fun i j k => F i j k b) ∧
      ∀ᶠ i in σ.𝒰, ∀ j k, F i j k a - coeff (r i j) (f i k a) • u i a ∈ above y.weight (η * σ.N i) := by
  classical
  have p := y.weight_pos
  obtain ⟨j, lo, hi⟩ : ∃ j : ℕ, w + δ < j * δ ∧ j * δ ≤ w + 2 * δ := ⟨⌊w / δ⌋₊ + 2, by
    push_cast; exact ⟨by linarith [(div_lt_iff₀ d0).1 (Nat.lt_floor_add_one (w / δ))], by linarith [(le_div_iff₀ d0).1 (Nat.floor_le (div_nonneg w0 d0.le))]⟩⟩
  obtain ⟨X, x⟩ := exists_classes A y.Λ σ (Submodule.smul_mem _ δ y.real)
  have t0 : 0 < 3 * η := by positivity
  have one : Mild num fun (_ : σ) (_ : Unit) => (1 : MvPowerSeries ι Qbar) := .const (.monomial 0 1)
  obtain ⟨s, S, es⟩ := lift t0 big x a one
  obtain ⟨z, Z, ez⟩ := lift (w := j * δ - w) (H := fun i => j • X i - H i) t0 (by linarith) (by convert (x.nsmul j).sub c using 1; module) a one
  have c' : Classes A y.Λ (((j + 2) * δ) • y.pol) fun i => X i + (X i + j • X i) := by convert x.add (x.add (x.nsmul j)) using 1; module
  obtain ⟨u, U, inv⟩ := c'.exists_invertible (y.posDef.smul (by positivity)) num (Set.finite_singleton a)
  choose k taylor using fun (i : σ) (m : μ i) => exists_taylor p (η * σ.N i) (r i m)
  let J (i : σ) := (finite_weight_lt p (η * σ.N i)).toFinset
  have mild : Mild num fun i (q : μ i × J i) => monomial q.2.1 (k i q.1 q.2.1 : Qbar) :=
    .of (𝕜 := ⊥) (ρ := fun _ => 0) 0 (.of_forall fun i q => grows_monomial (by simpa using zsmul_mem disc_one (k i q.1 q.2.1)))
  obtain ⟨h, hs, eh⟩ := lift t0 big x a (((U.2 a).comp fun _ _ => ()).mul mild)
  have le (i : σ) (m : μ i) (e : J i) : Finsupp.weight y.weight (r i m + e.1) ≤ 2 * η * σ.N i := by
    rw [map_add]; linarith [low i m, ((Set.Finite.mem_toFinset _).1 e.2).out]
  have G := (Z.comp fun _ _ => ()).mul sec
  simp only [sub_add_cancel] at G
  let D (i : σ) (q : μ i × J i) (v : κ i) (b : V) := square (-j) (r i q.1 + q.2.1) (z i () b * f i v b) (s i () b)
  have ds : y.Sections num (fun i => X i + j • X i) fun i (q : (μ i × J i) × κ i) => D i q.1 q.2 :=
    ⟨by filter_upwards [x.1, G.1, S.1] with i x g s q using y.square_mem x.1 (g q.2) (s ()) _,
      fun b => (((G.2 b).comp fun i (q : (μ i × J i) × κ i) => q.2).square p ((S.2 b).comp fun _ _ => ()) (-j) fun i q => le i q.1.1 q.1.2 :)⟩
  have all := ((hs.comp fun i (q : (μ i × J i) × κ i) => q.1).mul ds).sum (fun i (_ : μ i × κ i) => (.univ : Finset (J i))) fun _ q e => ((q.1, e), q.2)
  refine ⟨(j + 2) * δ, by linarith, _, u, fun i m v => ∑ e : J i, h i (m, e) * D i (m, e) v, by positivity, c', U, inv a rfl, all, fun b ν => ?_, ?_⟩
  · simp only [Finset.sum_apply]
    have := (leads_self₂ num y.weight (ν + 2 * η) (f · · b) fun i => μ i × J i).mul p ((Z.2 b).comp fun _ _ => ())
    have := (this.square p ((S.2 b).comp fun _ _ => ()) (-j) fun i q => le i q.1 q.2).mul p (hs.2 b)
    exact (this.sum (fun i (_ : μ i) => (.univ : Finset (J i))) fun _ m e => (m, e) :)
  filter_upwards [es, ez, eh] with i es ez eh m v
  have N : (0 : ℝ) < σ.N i := mod_cast σ.N_pos i
  let π := Ideal.Quotient.mk { above y.weight (η * σ.N i) with smul_mem' := fun g _ => mul_above p g }
  have eq {f g} : π f = π g ↔ f - g ∈ above y.weight (η * σ.N i) := Ideal.Quotient.eq
  have thin := above_anti (ω := y.weight) (show η * σ.N i ≤ 3 * η * σ.N i by nlinarith)
  have t := eq.2 (taylor i m (-j) (z i () a * f i v a))
  rw [show coeff (r i m) (z i () a * f i v a) = coeff (r i m) (f i v a) by
    simpa [mul_sub, sub_eq_zero, mul_comm] using mul_above p (f i v a) (thin (ez ())) _ (low i m), ← Finset.sum_coe_sort] at t
  rw [← eq, smul_eq_C_mul, map_mul, ← t, Finset.sum_apply, map_sum, map_sum, Finset.sum_mul]
  refine Fintype.sum_congr _ _ fun e => ?_
  rw [Pi.mul_apply, map_mul, eq.2 (thin (eh (m, e))), eq.2 (square_sub p _ _ _ (above_anti (by linarith [le i m e]) (es ()))), map_mul, map_mul]; ring

end SteinbergForms.Theta
