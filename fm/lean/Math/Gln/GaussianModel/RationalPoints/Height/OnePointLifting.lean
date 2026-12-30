import Gln.GaussianModel.RationalPoints.Height.LocalLifts
import Gln.GaussianModel.RationalPoints.Height.TateLimit

noncomputable section
namespace GaussianFoundations.Points.Height
open Submodule Filter
variable {k : Type} [Field k] {ι κ : Type} [Finite ι] [Finite κ] {L : Lin} [World L] [Module k L.M] [Scalars k L] {P : Point k L}
  {E : M k → Submodule k (ι → k)} {F : M k → Submodule k (κ → k)}

theorem binary_le_span (n : ℕ) : binary k n ≤ span k {f | ∃ i j, i + j = n ∧ s ^ i * t ^ j = f} := by
  induction n with
  | zero => exact one_le.2 (subset_span ⟨0, 0, by simp⟩)
  | succ n ih =>
    rw [binary, _root_.pow_succ]; refine (mul_le_mul' ih le_rfl).trans ((span_mul_span ..).trans_le (span_mono ?_))
    rintro _ ⟨_, ⟨i, j, rfl, rfl⟩, _, rfl | rfl, rfl⟩
    exacts [⟨i + 1, j, by omega, by ring⟩, ⟨i, j + 1, by omega, by ring⟩]

variable [Ground k]

theorem eventually_lifts (f : Matrix κ ι k) (hE : Subbundle E) (hF : Subbundle F) (e : ∀ p, (E p).map (actₗ k f) = F p) :
    ∀ᶠ N in atTop, ∀ S ∈ binary k N, Lifts (sections k N) (actₗ k f) E F S := by
  have := Fintype.ofFinite κ
  obtain ⟨n, h⟩ := eventually_atTop.1 (eventually_all.2 fun c : Fin 2 => hE.exists_lift hF f e fun _ => c)
  have mul (c) {i j N g} (l : n ≤ i) (m : g ∈ binary k j) (q : i + j = N) : Lifts (sections k N) (actₗ k f) E F (![s, t] c ^ i * g) := by
    obtain ⟨A, a, b, d⟩ := h i l c
    refine ⟨fun p => g p • actₗ k (A p), fun w x => ?_, fun p w => smul_mem _ _ (b p w), fun p w m => ?_⟩
    · rw [show uniform (M k) i = .single () i from Finsupp.ext fun () => by simp [uniform]] at a
      convert sections_mul (sum_mem (t := .univ) fun y _ => smul_mem _ (w y) (isForm_iff.1 (a x y))) (binary_le _ m) q
      simp [act_apply, mul_comm]
    · fin_cases c <;> simp [d p w m, chart, finprod_eq_single (α := Idx (M k)) _ () (fun _ h => (h rfl).elim), pencil_eq₂, smul_smul, mul_comm]
  filter_upwards [eventually_ge_atTop (2 * n)] with N hN S m
  refine span_induction ?_ ⟨0, by simp [← Pi.zero_def]⟩ ?_ ?_ (binary_le_span N m)
  · rintro _ ⟨i, j, q, rfl⟩
    obtain l | l : n ≤ i ∨ n ≤ j := by omega
    exacts [mul 0 l (t_pow_mem j) q, mul_comm (t ^ j) (s (k := k) ^ i) ▸ mul 1 l (s_pow_mem i) (by omega)]
  · rintro S T - - ⟨A, a, b, c⟩ ⟨B, a', b', c'⟩
    exact ⟨A + B, fun w i => add_mem (a w i) (a' w i), fun p w => add_mem (b p w) (b' p w), fun p w m => by
      simp only [Pi.add_apply, LinearMap.add_apply, map_add, c p w m, c' p w m, _root_.add_smul]⟩
  · rintro x S - ⟨A, a, b, c⟩
    exact ⟨x • A, fun w i => smul_mem _ x (a w i), fun p w => smul_mem _ x (b p w), fun p w m => by
      simp only [Pi.smul_apply, LinearMap.smul_apply, map_smul, c p w m, _root_.smul_assoc]⟩

theorem system_sections_le (hP : Bdl (P line)) (j : ℕ) : (plain k L).system P (sections k (j + 1)) ≤ (j + 1) * (2 * P.naive - P.canonical) := by
  have := concave_le (d := fun j => (plain k L).system P (sections k (j + 1))) (fun j => (plain k L).system_pencil hP (a := s) (b := t)
    (free_sections _) (free_sections _) (free_sections _) (free_sections _)
    (by simp only [sections, ← binary_succ (j + 2), ← binary_succ j, Submodule.mul_sup, mul_left_comm (k ∙ y)]; ac_rfl)
    (fun _ h => sections_mul (binary_le _ t_mem) h) fun _ h => sections_mul (binary_le _ s_mem) h) 0 j
  simp only [zero_add, system_two hP] at this
  change _ ≤ delta P 1 + j * (_ - delta P 1) at this
  nlinarith [delta_one_le hP, canonical_le_delta hP, j.cast_nonneg (α := ℝ)]

theorem exists_loss_le (f : Matrix κ ι k) (hE : Subbundle E) (hF : Subbundle F) (e : ∀ p, (E p).map (actₗ k f) = F p) :
    ∃ C, ∀ P : Point k L, Bdl (P line) →
      ht (P E) ≤ ht (P fun p => E p ⊓ LinearMap.ker (actₗ k f)) + ht (P F) + C * (P.naive - P.canonical) := by
  obtain ⟨r, lifts⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (r := 4) (by norm_num)).eventually (eventually_lifts f hE hF e)).exists
  obtain ⟨n, q, forms⟩ := hasForms_pow (k := k) r
  refine ⟨Nat.card κ * (6 * 4 ^ r), fun P hP => ?_⟩
  obtain ⟨Q, h⟩ := exists_image P (2 ^ r)
  obtain ⟨S, hS, T, hT, ne, e₁, e₂⟩ := h.exists_pencil (plain k L) hP forms
  refine (ht_le_of_lifts hP _ hE hF e (free_sections (n + 1)) (binary_le _ hS) (binary_le _ hT) ((q ▸ lifts) S hS) ((q ▸ lifts) T hT)
    (free_of_pair (.trans (span_le.2 (by simp [Set.insert_subset_iff, hS, hT])) (binary_le (n + 1))) (subset_span ⟨0, rfl⟩) (subset_span ⟨1, rfl⟩) ne)
    (free_of_pair (.trans (span_le.2 (Set.range_subset_iff.2 fun i => by fin_cases i <;> exact binary_mul ‹_› ‹_›)) (binary_le (2 * n + 2)))
      (subset_span ⟨0, rfl⟩) (subset_span ⟨2, rfl⟩) (by simpa using ne))).trans ?_
  rw [show Set.range ![S, T] = {S, T} by ext; simp; tauto, show Set.range ![S * S, S * T, T * T] = {S * S, S * T, T * T} by ext; simp; tauto,
    ← e₁, ← e₂, mul_assoc]
  gcongr
  have a := system_sections_le hP n
  rify at q; rw [q] at a
  change _ - delta Q 1 - delta Q 2 ≤ _
  linarith [h.delta_succ hP 0, h.delta_succ hP 1, delta_zero (h.bundle_of_isImage hP)]

end GaussianFoundations.Points.Height
