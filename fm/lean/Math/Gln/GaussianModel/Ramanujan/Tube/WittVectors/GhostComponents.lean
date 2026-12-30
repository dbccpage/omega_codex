import Gln.GaussianModel.Ramanujan.Tube.WittVectors.LocalField

noncomputable section
namespace RamanujanBound.Witt.Ghost
open Finset MvPolynomial
variable (F : Local) {A B : Type} [CommRing A] [Algebra F.O A] [CommRing B] [Algebra F.O B] {τ : Type}

local notation "π" => algebraMap F.O _ F.ϖ

def term (i : ℕ) (x : A) (n : ℕ) : A := π ^ i * x ^ F.p ^ (F.f * n - i)

def ghost (x : ℕ → A) (n : ℕ) : A := ∑ i ∈ range n, term F i (x i) n

variable {F} {i j n N : ℕ}

theorem le_mul (n : ℕ) : n ≤ F.f * n := Nat.le_mul_of_pos_left _ F.f_pos

theorem dvd_term (h : n ≤ i) (x : A) : π ^ n ∣ term F i x n := (pow_dvd_pow _ h).mul_right _

theorem map_ghost (g : A →ₐ[F.O] B) (x : ℕ → A) : g (ghost F x n) = ghost F (fun i => g (x i)) n := by simp [ghost, term]

theorem dvd_pow_sub {x y : A} (h : π ∣ x - y) (e : ℕ) : π ^ (e + 1) ∣ x ^ F.p ^ e - y ^ F.p ^ e := by
  rw [← Ideal.mem_span_singleton, ← SModEq.sub_mem] at h ⊢
  rw [← Ideal.span_singleton_pow]
  exact SModEq.pow_pow_add_one (Ideal.mem_span_singleton.2 (by simpa using map_dvd (algebraMap F.O A) F.ϖ_dvd_p)) h e

theorem dvd_term_sub {x y : A} (h : π ∣ x - y) : π ^ n ∣ term F i x n - term F i y n := by
  rw [term, term, ← mul_sub]
  refine .trans ?_ (mul_dvd_mul_left _ (dvd_pow_sub h _))
  rw [← pow_add]; exact pow_dvd_pow _ (by have := le_mul (F := F) n; omega)

theorem dvd_ghost_sub {x y : ℕ → A} (h : ∀ i < n, π ∣ x i - y i) : π ^ n ∣ ghost F x n - ghost F y n := by
  rw [ghost, ghost, ← sum_sub_distrib]; exact dvd_sum fun i m => dvd_term_sub (h i (mem_range.1 m))

theorem dvd_sum_sub {a : A} {g : ℕ → A} {M : ℕ} (h : ∀ i, n ≤ i → a ∣ g i) (l : n ≤ N) (l' : n ≤ M) :
    a ∣ ∑ i ∈ range N, g i - ∑ i ∈ range M, g i := by
  rw [← sum_range_add_sum_Ico _ l, ← sum_range_add_sum_Ico _ l', add_sub_add_left_eq_sub]
  exact (dvd_sum fun i m => h i (mem_Ico.1 m).1).sub (dvd_sum fun i m => h i (mem_Ico.1 m).1)

variable (F A) in
def null (N : ℕ) : Ideal (ℕ → A) where
  carrier := {s | ∀ n ≤ N, π ^ n ∣ s n}
  add_mem' h h' n l := (h n l).add (h' n l)
  zero_mem' _ _ := dvd_zero _
  smul_mem' _ _ h n l := (h n l).mul_left _

variable (F) in
def T (N i : ℕ) (x : A) : (ℕ → A) ⧸ null F A N := Ideal.Quotient.mkₐ F.O _ (term F i x)

theorem mk_eq {s t : ℕ → A} :
    Ideal.Quotient.mkₐ F.O (null F A N) s = Ideal.Quotient.mkₐ F.O _ t ↔ ∀ n ≤ N, π ^ n ∣ s n - t n := Ideal.Quotient.eq

theorem T_zero (h : N ≤ i) (x : A) : T F N i x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 fun _ l => dvd_term (l.trans h) x

theorem T_mul (x y : A) : T F N i x * T F N j y = T F N (i + j) (x ^ F.p ^ j * y ^ F.p ^ i) := by
  rw [T, T, T, ← map_mul, mk_eq]
  intro n _
  obtain h | h := le_total n (i + j)
  · refine .sub ?_ (dvd_term h _)
    rw [Pi.mul_apply, term, term, mul_mul_mul_comm, ← pow_add]; exact (pow_dvd_pow _ h).mul_right _
  have := le_mul (F := F) n
  convert dvd_zero _
  simp only [Pi.mul_apply, term]
  rw [show F.f * n - i = j + (F.f * n - (i + j)) by omega, show F.f * n - j = i + (F.f * n - (i + j)) by omega]; ring

theorem T_one : T F N i (1 : A) = algebraMap F.O _ (F.ϖ ^ i) := by
  rw [T, ← (Ideal.Quotient.mkₐ F.O (null F A N)).commutes]; congr 1; ext; simp [term]

variable (F A) in
def span (N j : ℕ) : Submodule F.O ((ℕ → A) ⧸ null F A N) := .span F.O {s | ∃ i ≥ j, ∃ x, T F N i x = s}

theorem T_mem (h : j ≤ i) (x : A) : T F N i x ∈ span F A N j := Submodule.subset_span ⟨i, h, x, rfl⟩

theorem T_add (x y : A) : ∃ z, T F N i x + T F N i y - T F N i z ∈ span F A N (i + 1) := by
  obtain ⟨u, hu⟩ := F.ϖ_dvd_p
  let w := WittVector.teichmuller F.p x + WittVector.teichmuller F.p y
  have : T F N i x + T F N i y = ∑ l ∈ range (N + 1), u ^ l • T F N (i + l) (w.coeff l) := by
    simp only [T, ← map_add, ← map_smul, ← map_sum, mk_eq]
    intro n l
    have e : term F i x n + term F i y n = ∑ l ∈ range (F.f * n - i + 1), u ^ l • term F (i + l) (w.coeff l) n := by
      have := WittVector.ghostComponent_apply (F.f * n - i) w
      rw [map_add, WittVector.ghostComponent_teichmuller, WittVector.ghostComponent_teichmuller, aeval_wittPolynomial,
        ← map_natCast (algebraMap F.O A), hu] at this
      rw [term, term, ← mul_add, this, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      simp only [term, Algebra.smul_def, map_mul, map_pow, Nat.sub_sub]; ring
    simp only [Pi.add_apply, e, Finset.sum_apply, Pi.smul_apply]
    have := le_mul (F := F) n
    exact dvd_sum_sub (n := n - i) (fun l h => Algebra.smul_def (A := A) (u ^ l) _ ▸ (dvd_term (by omega) _).mul_left _) (by omega) (by omega)
  refine ⟨w.coeff 0, ?_⟩
  rw [this, sum_range_succ', pow_zero, one_smul, add_zero, add_sub_cancel_right]
  exact sum_mem fun l _ => Submodule.smul_mem _ _ (T_mem (by omega) _)

theorem T_smul (c : F.O) (x : A) : ∃ z, c • T F N i x - T F N i z ∈ span F A N (i + 1) := by
  have cong (e : ℕ) : F.ϖ ∣ c - c ^ F.p ^ (F.f * e) := F.residue_eq_zero.1 (by simp [F.pow_p_pow])
  have : T F N 0 (algebraMap F.O A c) = algebraMap F.O _ (c ^ F.p ^ (F.f * N)) := by
    rw [T, ← (Ideal.Quotient.mkₐ F.O (null F A N)).commutes, mk_eq]
    intro n l
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' l
    have := dvd_pow_sub (F := F) (by simpa using map_dvd (algebraMap F.O A) (cong e)) (F.f * n)
    convert (pow_dvd_pow _ ((le_mul (F := F) n).trans (Nat.le_succ _))).trans this using 1
    simp [term, mul_add, pow_add, ← pow_mul]
  obtain ⟨d, hd⟩ := cong N
  refine ⟨algebraMap F.O A c ^ F.p ^ i * x ^ F.p ^ 0, ?_⟩
  have e := T_mul (F := F) (N := N) (i := 0) (j := i) (algebraMap F.O A c) x
  rw [zero_add, this, ← Algebra.smul_def] at e
  rw [← e, ← sub_smul, hd, mul_comm, mul_smul, show F.ϖ • T F N i x = algebraMap F.O _ F.ϖ * T F N i x from Algebra.smul_def F.ϖ (T F N i x), ← pow_one F.ϖ, ← T_one, T_mul]
  exact Submodule.smul_mem _ _ (T_mem (by omega) _)

theorem exists_digit {s} (h : s ∈ span F A N j) : ∃ x, s - T F N j x ∈ span F A N (j + 1) := by
  have zero : T F N j (0 : A) = 0 := by rw [T, show term F j (0 : A) = 0 by ext; simp [term], map_zero]
  induction h using Submodule.span_induction with
  | mem s h =>
    obtain ⟨i, l, x, rfl⟩ := h
    obtain rfl | l := l.eq_or_lt
    · exact ⟨x, by simp⟩
    · exact ⟨0, by simpa [zero] using T_mem l x⟩
  | zero => exact ⟨0, by simp [zero]⟩
  | add s t _ _ h h' =>
    obtain ⟨⟨x, h⟩, y, h'⟩ := And.intro h h'
    obtain ⟨z, m⟩ := T_add (F := F) (N := N) (i := j) x y
    exact ⟨z, by convert add_mem (add_mem h h') m using 1; abel⟩
  | smul c s _ h =>
    obtain ⟨x, h⟩ := h
    obtain ⟨z, m⟩ := T_smul (N := N) (i := j) c x
    exact ⟨z, by convert add_mem (Submodule.smul_mem _ c h) m using 1; rw [smul_sub]; abel⟩

theorem mk_ghost (x : ℕ → A) : Ideal.Quotient.mkₐ F.O (null F A N) (ghost F x) = ∑ i ∈ range N, T F N i (x i) := by
  simp only [T, ← map_sum, mk_eq, Finset.sum_apply]
  exact fun n l => dvd_sum_sub (fun i h => dvd_term h _) le_rfl l

theorem exists_ghost {s} (h : s ∈ span F A N 0) : ∃ x, Ideal.Quotient.mkₐ F.O _ (ghost F x) = s := by
  have (j : ℕ) : ∃ x : ℕ → A, s - ∑ i ∈ range j, T F N i (x i) ∈ span F A N j := by
    induction j with
    | zero => simpa
    | succ j ih =>
      obtain ⟨x, h⟩ := ih
      obtain ⟨a, h⟩ := exists_digit h
      refine ⟨Function.update x j a, ?_⟩
      rwa [sum_range_succ, Function.update_self, ← sub_sub, sum_congr rfl fun i m => by rw [Function.update_of_ne (mem_range.1 m).ne]]
  obtain ⟨x, h⟩ := this N
  have bot : span F A N N = ⊥ := Submodule.span_eq_bot.2 (by rintro _ ⟨i, l, x, rfl⟩; exact T_zero l x)
  rw [bot, Submodule.mem_bot, sub_eq_zero] at h
  exact ⟨x, by rw [h, mk_ghost]⟩

theorem exists_ghost_aeval (Φ : MvPolynomial τ F.O) (x : τ → ℕ → A) (N : ℕ) :
    ∃ y : ℕ → A, ∀ n ≤ N, π ^ n ∣ ghost F y n - aeval (fun a => ghost F (x a) n) Φ := by
  have mul : span F A N 0 * span F A N 0 ≤ span F A N 0 := by
    rw [span, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, -, x, rfl⟩, _, ⟨j, -, y, rfl⟩, rfl⟩
    beta_reduce; rw [T_mul]; exact T_mem (Nat.zero_le _) _
  have : Ideal.Quotient.mkₐ F.O _ (aeval (fun a => ghost F (x a)) Φ) ∈ span F A N 0 := by
    induction Φ using MvPolynomial.induction_on with
    | C c =>
      convert Submodule.smul_mem _ c (T_mem (F := F) (N := N) (le_refl 0) (1 : A))
      rw [aeval_C, AlgHom.commutes, T_one, pow_zero, map_one]; exact Algebra.algebraMap_eq_smul_one _
    | add _ _ h h' => rw [map_add, map_add]; exact add_mem h h'
    | mul_X _ a h =>
      rw [map_mul, map_mul, aeval_X, mk_ghost]
      exact mul (Submodule.mul_mem_mul h (sum_mem fun i _ => T_mem (Nat.zero_le _) _))
  obtain ⟨y, h⟩ := exists_ghost this
  exact ⟨y, fun n l => (congrArg (_ ∣ _ - ·) (comp_aeval_apply (f := fun a => ghost F (x a)) (Pi.evalAlgHom F.O _ n) Φ)).mp (mk_eq.1 h n l)⟩

theorem prime_unif : Prime (π : MvPolynomial τ F.O) := (prime_C_iff _).2 (irreducible_unif F.O).prime

theorem dvd_of_ghost {x y : ℕ → MvPolynomial τ F.O} (h : ∀ n ≤ N, π ^ n ∣ ghost F x n - ghost F y n) : i < N → π ∣ x i - y i := by
  induction i using Nat.strong_induction_on with | _ i ih => ?_
  intro l
  have := h (i + 1) l
  rw [ghost, ghost, ← sum_sub_distrib, sum_range_succ,
    dvd_add_right (dvd_sum fun j m => dvd_term_sub (ih j (mem_range.1 m) ((mem_range.1 m).trans l))), term, term, ← mul_sub, pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero _ prime_unif.ne_zero)] at this
  obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq F.p_prime (x i - y i) (y i) (F.f * (i + 1) - i)
  rw [sub_add_cancel] at e
  have d : π ∣ (F.p : MvPolynomial τ F.O) := by simpa using map_dvd (algebraMap F.O (MvPolynomial τ F.O)) F.ϖ_dvd_p
  refine prime_unif.dvd_of_dvd_pow (n := F.p ^ (F.f * (i + 1) - i)) ?_
  convert this.sub (d.mul_right ((x i - y i) * y i * r)) using 1
  rw [e]; ring

theorem exists_poly (Φ : MvPolynomial τ F.O) : ∃ y : ℕ → MvPolynomial (τ × ℕ) F.O,
    ∀ n, π ^ n ∣ ghost F y n - aeval (fun a => ghost F (fun i => X (a, i)) n) Φ := by
  choose y h using exists_ghost_aeval Φ fun a i => (X (a, i) : MvPolynomial (τ × ℕ) F.O)
  refine ⟨fun i => y (i + 1) i, fun n => ?_⟩
  rw [← sub_add_sub_cancel _ (ghost F (y n) n)]
  refine (dvd_ghost_sub fun i l => dvd_of_ghost (N := i + 1) (fun m k => ?_) (Nat.lt_succ_self i)).add (h n n le_rfl)
  simpa using (h _ m k).sub (h n m (k.trans l))

def poly (Φ : MvPolynomial τ F.O) : ℕ → MvPolynomial (τ × ℕ) F.O := (exists_poly Φ).choose

theorem ghost_poly (Φ : MvPolynomial τ F.O) (x : τ → ℕ → A) (n : ℕ) :
    π ^ n ∣ ghost F (fun i => aeval (fun a => x a.1 a.2) (poly Φ i)) n - aeval (fun a => ghost F (x a) n) Φ := by
  have := map_dvd (aeval (R := F.O) fun a : τ × ℕ => x a.1 a.2) ((exists_poly Φ).choose_spec n)
  simpa only [map_pow, AlgHom.commutes, map_sub, map_ghost, comp_aeval_apply, aeval_X, poly] using this

end RamanujanBound.Witt.Ghost
