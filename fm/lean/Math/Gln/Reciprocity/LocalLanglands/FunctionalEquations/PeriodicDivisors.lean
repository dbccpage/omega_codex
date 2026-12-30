import Gln.Reciprocity.LocalLanglands.Compatibility.GroupPropositions

open NumberField Filter Complex
open scoped Classical Topology

noncomputable section
namespace LocalLanglandsTheory.Div

theorem div_mul {f g : ℂ → ℂ} {d e : ℂ → ℤ} (h : HasDiv f d) (h' : HasDiv g e) : HasDiv (fun s => f s * g s) fun s => d s + e s :=
  ⟨fun s m => (h.1 s m).mul (h'.1 s m), fun s => by
    have := meromorphicOrderAt_mul (h.1 s trivial) (h'.1 s trivial)
    rw [h.2, h'.2] at this
    push_cast
    exact this⟩

theorem div_unit {f : ℂ → ℂ} (h : Differentiable ℂ f) (h0 : ∀ s, f s ≠ 0) : HasDiv f fun _ => 0 :=
  ⟨fun s _ => (h.analyticAt s).meromorphicAt, fun s => by
    rw [(h.analyticAt s).meromorphicOrderAt_eq, (h.analyticAt s).analyticOrderAt_eq_zero.2 (h0 s)]
    rfl⟩

theorem div_prod {ι : Type} (S : Finset ι) {f : ι → ℂ → ℂ} {d : ι → ℂ → ℤ} (h : ∀ i, HasDiv (f i) (d i)) :
    HasDiv (fun s => ∏ i ∈ S, f i s) fun s => ∑ i ∈ S, d i s := by
  induction S using Finset.induction_on with
  | empty => simpa using div_unit (f := fun _ => 1) (by fun_prop) (by simp)
  | insert a S ha ih => simpa only [Finset.prod_insert ha, Finset.sum_insert ha] using div_mul (h a) ih

theorem div_eq {f g : ℂ → ℂ} {d e : ℂ → ℤ} (h : HasDiv f d) (h' : HasDiv g e) (k : ∀ s, meromorphicOrderAt f s = meromorphicOrderAt g s) (s : ℂ) :
    d s = e s := by
  have := k s
  rw [h.2, h'.2] at this
  exact_mod_cast this

theorem per_sub {p : ℕ} {d e : ℂ → ℤ} (h : Per p d) (h' : Per p e) : Per p fun s => d s - e s := by
  obtain ⟨a, X, hX⟩ := h
  obtain ⟨b, Y, hY⟩ := h'
  refine ⟨fun s => by simp only [a, b], X ∪ Y, fun s m => ?_⟩
  by_cases c : d s = 0
  · exact Finset.mem_union_right _ (hY s fun c' => m (by simp [c, c']))
  · exact Finset.mem_union_left _ (hX s c)

theorem per_shift {p : ℕ} (hp : p.Prime) {d : ℂ → ℤ} (h : Per p d) : Per p fun s => d (s - 1) := by
  obtain ⟨a, X, hX⟩ := h
  refine ⟨fun s => by beta_reduce; rw [← a (s - 1)]; congr 1; ring, X.image (· * p), fun s m => Finset.mem_image.2 ⟨_, hX _ m, ?_⟩⟩
  have p0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [cpow_sub _ _ p0, cpow_one, div_mul_cancel₀ _ p0]

theorem per_sum {p : ℕ} {ι : Type} (S : Finset ι) {d : ι → ℂ → ℤ} (h : ∀ i ∈ S, Per p (d i)) : Per p fun s => ∑ i ∈ S, d i s := by
  choose! X hX using fun i m => (h i m).2
  refine ⟨fun s => Finset.sum_congr rfl fun i m => (h i m).1 s, S.biUnion X, fun s m => ?_⟩
  obtain ⟨i, hi, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero m
  exact Finset.mem_biUnion.2 ⟨i, hi, hX i hi s e⟩

theorem periodic_difference_sub_difference {p : ℕ} (hp : p.Prime) {d e : ℂ → ℤ} (h : Per p d) (h' : Per p e) : Per p fun s => (d s - d (s - 1)) - (e s - e (s - 1)) :=
  per_sub (per_sub h (per_shift hp h)) (per_sub h' (per_shift hp h'))

theorem split (sep : St_sep) {ι : Type} (S : Finset ι) (pr : ι → ℕ) (e : ι → ℂ → ℤ) (h : ℂ → ℤ) (B : ℝ)
    (hp : ∀ v, (pr v).Prime ∧ Per (pr v) (e v)) (hB : ∀ s, h s ≠ 0 → |s.im| ≤ B) (hs : ∀ s, ∑ v ∈ S, e v s + h s = 0) :
    h = 0 ∧ ∀ p s, ∑ v ∈ S.filter (fun v => pr v = p), e v s = 0 := by
  obtain ⟨a, b⟩ := sep.1 (S.image pr) (fun p s => ∑ v ∈ S.filter (fun v => pr v = p), e v s) h B
    (fun p m => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 m
      exact ⟨(hp u).1, per_sum _ fun v hv => (Finset.mem_filter.1 hv).2 ▸ (hp v).2⟩) hB
    (fun s => by rw [Finset.sum_fiberwise_of_maps_to fun v hv => Finset.mem_image_of_mem pr hv]; exact hs s)
  refine ⟨b, fun p s => ?_⟩
  by_cases m : p ∈ S.image pr
  · exact congrFun (a p m) s
  · exact Finset.sum_eq_zero fun v hv => (m (Finset.mem_image.2 ⟨v, Finset.mem_filter.1 hv⟩)).elim

variable {K : Type} [Field K] [NumberField K]

theorem place (v : RamanujanSelberg.Pl K) : ∃ p f : ℕ, p.Prime ∧ 0 < f ∧ Ideal.absNorm v.asIdeal = p ^ f ∧ ∀ l : ℕ, l.Prime → ((l : 𝓞 K) ∈ v.asIdeal ↔ p = l) := by
  have := v.isMaximal
  letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field _
  haveI : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  letI := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  obtain ⟨p, hc, n, hp, e⟩ := FiniteField.card' (𝓞 K ⧸ v.asIdeal)
  refine ⟨p, n, hp, n.pos, ?_, fun l hl => ?_⟩
  · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]; exact e
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero_iff (𝓞 K ⧸ v.asIdeal) p, Nat.prime_dvd_prime_iff_eq hp hl]

theorem places {p : ℕ} (hp : p.Prime) : ∃ S : Finset (RamanujanSelberg.Pl K), ∀ v, v ∈ S ↔ (p : 𝓞 K) ∈ v.asIdeal := by
  have h0 : Ideal.span {(p : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  exact ⟨(Ideal.finite_factors h0).toFinset, fun v => by simp [Ideal.dvd_span_singleton]⟩

theorem root {p : ℕ} (hp : p.Prime) (f : ℕ) (m : ℤ) (r : ℚ) :
    (((p ^ f : ℕ) : ℂ) ^ (-(m : ℂ) * (2 * Real.pi * I / Real.log p * r))) ^ r.den = 1 := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have l0 : ((Real.log p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos p1).ne'
  have q0 : ((p ^ f : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos f).ne'
  have hl : log ((p ^ f : ℕ) : ℂ) = f * (Real.log p : ℝ) := by
    rw [← natCast_log, Nat.cast_pow, Real.log_pow]; push_cast; rfl
  have hr : (r : ℂ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
  rw [cpow_def_of_ne_zero q0, ← exp_nat_mul, hl, ← exp_int_mul_two_pi_mul_I (-(f * m * r.num))]
  congr 1
  generalize ((Real.log p : ℝ) : ℂ) = L at l0
  push_cast
  rw [← hr]
  field_simp

theorem norm_ne (v : RamanujanSelberg.Pl K) : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ≠ 0 := by
  obtain ⟨p, f, hp, -, e, -⟩ := place v
  rw [e]; exact_mod_cast (pow_pos hp.pos f).ne'

end LocalLanglandsTheory.Div
