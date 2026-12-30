import Gln.GaussianModel.TensorProducts.IntersectionNumbers.Defs
import Gln.GaussianModel.TensorProducts.IntersectionNumbers.Corrections

noncomputable section
namespace GaussianTensorProducts.Number
open Grand Grand.Limit Real Theory Finset Filter Asymptotics ComplexConjugate

variable {I P ι K : Type} {n N : I → ℕ} [Fintype I] [DecidableEq I] {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ} {A : ∀ k, GaussianFoundations.Ideles.Place ℚ → Fin (n k) → ℂ}
  {ρ v : ℝ} {q : ℕ}

variable (A) in
def eigen (q : ℕ) (a : ∀ k, Fin (n k)) : ℂ := ∏ k, A k (place q) (a k)

theorem trace_eq (q) : trace A q = fun j => ∑ a, eigen A q a ^ j := by ext; simp [trace, eigen, prod_univ_sum, prod_pow]

theorem norm_eigen (h : ∀ k i, ‖A k (place q) i‖ = 1) (a) : ‖eigen A q a‖ = 1 := by simp [eigen, h]

variable (n) in
abbrev Slot := Fin (count (∀ k, Fin (n k)))

variable (A) in
def total (q : ℕ) (S : Finset ℕ) (t t' : ℝ) (φ ψ : ℝ → ℝ) : ℂ := ∑ j : Slot n, ∑ k : Slot n, conj (coef q (eigen A q) j) * coef q (eigen A q) k *
  ∑ p ∈ S, crossAt (trace A p) p (fun σ => φ (σ - (t + j * log q))) fun σ => ψ (σ - (t' + k * log q))

theorem small_of_total {χ : ℝ → ℝ} {S : Finset ℕ} {M t y θ θ' : ℝ} (h : ∀ a, ‖eigen A q a‖ = 1) (smooth compact ne) (ar : Around (1 / 2) 0 χ)
    (prime : ∀ p ∈ S, p.Prime) (ram : ∀ p : ℕ, p.Prime → p ∈ S ∨ exp (t / 2) ≤ p → ∀ k i, ‖A k (place p) i‖ = 1)
    (far : count (∀ k, Fin (n k)) * log q + 1 < t) (all : ∀ p : ℕ, p.Prime → exp (t / 2) ≤ p → p ≤ exp (2 * t) → p ∈ S)
    (card : Fintype.card (∀ k, Fin (n k)) ≤ M) (le : ‖total A q S t 0 (χ * Zeros.oscillatingProfile y θ) (χ * Zeros.oscillatingProfile y θ')‖ ≤ M) :
    (datum q h χ smooth compact ne).Small (fun p => ∏ k, ∑ i, A k (place p) i) M t y θ θ' := by
  classical
  have z : 0 ≤ M := (Nat.cast_nonneg _).trans card
  have bound (p : ℕ) (pr : p.Prime) (k : p ∈ S ∨ exp (t / 2) ≤ p) (j) : ‖trace A p j‖ ≤ M := by
    rw [trace_eq]; exact (norm_sum_le ..).trans (le_of_eq_of_le (by simp [norm_eigen (ram p pr k)]) card)
  refine ⟨fun m => if m.Prime ∧ exp (t / 2) ≤ m then trace A m 1 * (log m : ℝ) else terms S (trace A) m, fun m => ?_, fun p a b => by simp [a, b, trace], le_of_eq_of_le ?_ le⟩
  · dsimp only; split_ifs with k
    · rw [norm_mul, Complex.norm_real, norm_of_nonneg (log_natCast_nonneg m), ArithmeticFunction.vonMangoldt_apply_prime k.1]
      exact mul_le_mul_of_nonneg_right (bound m k.1 (.inr k.2) 1) (log_natCast_nonneg m)
    · exact norm_terms_le z (fun p m => bound p (prime p m) (.inl m)) m
  simp only [datum_d, datum_dense, datum_sparse, sum_range, total, zero_add]
  refine congrArg _ (sum_congr rfl fun j _ => sum_congr rfl fun k _ => congrArg _ ?_)
  have mem (j : Slot n) : j * log q ∈ Set.Icc 0 (count (∀ k, Fin (n k)) * log q) :=
    have := log_natCast_nonneg q; ⟨by positivity, by gcongr; exact j.2.le⟩
  have a (θ α) : Around (1 / 2) α fun σ => (χ * Zeros.oscillatingProfile y θ) (σ - α) := Around.shift (A := χ * Zeros.oscillatingProfile y θ) (fun σ ne => ar σ (left_ne_zero_of_mul ne)) α
  rw [show (datum q h χ smooth compact ne).χ = χ from rfl, crossing_eq, sum_crossAt prime (a _ _) (a _ _) (by linarith [(mem j).1, (mem k).2])]
  refine tsum_congr fun m => ?_
  split_ifs with c; swap; · rfl
  obtain l | l := le_or_gt (m : ℝ) (exp (2 * t))
  · simpa only [pow_one, all m c.1 c.2 l, ite_true] using congrArg (· * _) (terms_pow (s := S) (T := trace A) c.1 one_ne_zero).symm
  · have := log_lt_log (exp_pos _) l
    rw [overlap_eq_zero (a _ _) (a _ _) (lt_abs.2 (.inr (by rw [log_exp] at this; linarith [(mem j).2, (mem k).1])))]; simp

variable [Setting I n P] {R α β c L Q ω : ι → ℝ} {𝒯 : Theory R P} {S : ι → Finset ℕ} {t : Bool → ι → ℝ} {φ : Bool → ι → ℝ → ℝ}
  {B : Bool → Slot n → ι → P → ℝ} {y x : Bool → Slot n → ι → Cls P}

variable (A) in
def combine (q : ℕ) (y : Slot n → Cls P) : Cls P := ∑ j : Slot n, coef q (eigen A q) j • y j

theorem deg_combine (x y : Slot n → Cls P) : deg (star (combine A q x) * combine A q y) =
    ∑ j : Slot n, ∑ k : Slot n, conj (coef q (eigen A q) j) * coef q (eigen A q) k * deg (star (x j) * y k) := by
  simp only [combine, star_sum, star_smul, sum_mul_sum, smul_mul_smul_comm, map_sum, map_smul]; rfl

theorem star_mem {k} {x : Cls P} (h : x ∈ grade P k) : star x ∈ grade P k := by
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap c => exact algebraMap_star_comm (A := Cls P) c ▸ Submodule.algebraMap_mem _
  | add x y _ _ _ a b => exact star_add x y ▸ add_mem a b
  | mem_mul u m i x _ a =>
    rw [star_mul, grade, pow_succ]
    refine Submodule.mul_mem_mul a (Submodule.span_induction ?_ (by simp) (fun x y _ _ a b => star_add x y ▸ add_mem a b)
      (fun c x _ a => star_smul c x ▸ Submodule.smul_mem _ _ a) m)
    rintro _ ⟨u, d, rfl⟩; exact Submodule.subset_span ⟨u, d, by simp⟩

theorem deg_combine_flow {y : Slot n → Cls P} (g : ∀ j, y j ∈ grade P (half n)) {c : ℂ} {t : ℝ} (e : ‖c‖ ^ 2 = exp (half n * t)) :
    letI η := combine A q fun j => c • (isMap_flow P t).pull (y j); deg (star η * η) = deg (star (combine A q y) * combine A q y) := by
  rw [deg_combine, deg_combine]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => congrArg _ ?_
  rw [star_smul, smul_mul_smul_comm, ← IsMap.pull_star, ← map_mul, map_smul, deg_flow t (mul_mem_grade (star_mem (g j)) (g k)), smul_eq_mul, ← mul_assoc,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, e, ← Complex.ofReal_mul, ← exp_add]; simp

theorem bounded_combine {y : Slot n → ι → Cls P} (h : ∀ j, Bdd R (y j)) : Bounded R fun i => deg (star (combine A q (y · i)) * combine A q (y · i)) :=
  have b := Bdd.sum (s := univ) fun j _ => (h j).smul (.const (coef q (eigen A q) j))
  (b.star.mul b).deg

variable (𝒯 F ρ q t φ B y) in
structure Sides : Prop where
  bounded (σ) : Bounded R fun i => exp |t σ i|
  around (σ i) : Around (ρ / 2) 0 (φ σ i)
  lip (σ) : Lip R (φ σ)
  applies (σ) (j : Slot n) : letI α i := t σ i + j * log q; Applies 𝒯 F ρ α (fun i s => φ σ i (s - α i)) (B σ j) (fun i => strip ρ (α i)) (y σ j)

theorem Sides.shape (h : Sides F ρ q 𝒯 t φ B y) (σ) (r : ℝ) : Shape R (ρ / 2) (fun i => t σ i + r) fun i s => φ σ i (s - (t σ i + r)) :=
  ⟨bounded_exp (h.bounded σ) 1 |r| fun i => by simpa using abs_add_le .., fun i => (h.around σ i).shift _, (h.lip σ).shift _⟩

variable [Nonempty I]

theorem Forms.poles_of_le {a b} {y y' : ι → Cls P} (f : Forms N 𝒯 F A ρ v) (s : Primes 𝒯 {q | ∀ k, ¬q ∣ N k} S) (mem : ∀ i, q ∈ S i) (bc : Bounded R c)
    (big : ∀ i, exp (|α i| + 1) ≤ c i) (sa : Shape R (ρ / 2) α a) (sb : Shape R (ρ / 2) β b) (le : ∀ i, β i ≤ α i)
    (h : Applies 𝒯 F ρ α a (fun i => zs (S i)) (fun i => trunkStump q (c i)) y) (h' : Applies 𝒯 F ρ β b (fun i => zs (S i)) (fun i => trunkStump q (c i)) y') :
    Negligible R fun i => deg (star (y i) * y' i) - (-2 * (c i)⁻¹ * ((-1) ^ (half n - 1) * v) * log q : ℝ) * polar q (eigen A q) (a i) (b i) := by
  obtain ⟨X, x, h⟩ := h
  obtain ⟨X', x', h'⟩ := h'
  refine ((f.crosses x x' le).trunkStump_mul_trunkStump (f.placed sa.bounded x) (f.placed sb.bounded x') sa sb (s.comp (fun i => i) fun i => singleton_subset_iff.2 (mem i)) bc big s.isOver
    (.of_le fun i p => (abs_of_nonneg (fibreWeight_nonneg ..)).trans_le (primeFibre_le_setFibre (mem i) p)) h h').congr fun i => ?_
  rw [trace_eq, crossAt_eq_polar (sa.around i) (sb.around i) (by linarith [log_two_gt_d9, log_le_log two_pos (Nat.ofNat_le_cast.2 (s.prime i q (mem i)).two_le), f.short]) (le i),
    Complex.ofReal_mul _ (log q), mul_assoc (_ : ℂ)]

theorem Forms.poles {a b} {y y' : ι → Cls P} (f : Forms N 𝒯 F A ρ v) (s : Primes 𝒯 {q | ∀ k, ¬q ∣ N k} S) (mem : ∀ i, q ∈ S i) (bc : Bounded R c)
    (ram : ∀ a, ‖eigen A q a‖ = 1) (big : ∀ i, exp (|α i| + 1) ≤ c i) (big' : ∀ i, exp (|β i| + 1) ≤ c i) (sa : Shape R (ρ / 2) α a) (sb : Shape R (ρ / 2) β b)
    (h : Applies 𝒯 F ρ α a (fun i => zs (S i)) (fun i => trunkStump q (c i)) y) (h' : Applies 𝒯 F ρ β b (fun i => zs (S i)) (fun i => trunkStump q (c i)) y') :
    Negligible R fun i => deg (star (y i) * y' i) - (-2 * (c i)⁻¹ * ((-1) ^ (half n - 1) * v) * log q : ℝ) * polar q (eigen A q) (a i) (b i) := by
  refine .by_cases (fun i => β i ≤ α i) ?_ ?_
  · exact (f.comp Subtype.val).poles_of_le (s.comp _ fun _ => le_rfl) (mem ·.1) (bc.comp _) (big ·.1) (sa.comp _) (sb.comp _) (·.2) (h.comp _) (h'.comp _)
  refine ((f.comp (Subtype.val (p := fun i => ¬β i ≤ α i))).poles_of_le (s.comp _ fun _ => le_rfl) (mem ·.1) (bc.comp _) (big' ·.1) (sb.comp _) (sa.comp _)
    (le_of_not_ge ·.2) (h'.comp _) (h.comp _)).mono fun i => (norm_star _).symm.trans_le (le_of_eq (congrArg _ ?_))
  rw [star_sub, ← deg_star, star_mul, star_star, Complex.star_def, map_mul conj, Complex.conj_ofReal, conj_polar ram]

variable (h : Sides F ρ q 𝒯 t φ B y) (f : Forms N 𝒯 F A ρ v) (s : Primes 𝒯 {q | ∀ k, ¬q ∣ N k} S)
include h f s

theorem Sides.cross (far : ∀ i, t false i + count (∀ k, Fin (n k)) * log q + 1 < t true i) (w : Bounded R ω) (two : ∀ i, 2 ≤ ω i)
    (band : ∀ σ (j : Slot n), IsBand 𝒯 ρ (fun i => t σ i + j * log q) (B σ j))
    (apart : ∀ j k, NegligibleSize R fun i p => min (deep (S i) (ω i) (B true j i) p) (deep (S i) (ω i) (B false k i) p)) :
    Negligible R fun i => deg (star (combine A q (y true · i)) * combine A q (y false · i)) -
      ((-1) ^ (half n - 1) * v : ℝ) * total A q (S i) (t true i) (t false i) (φ true i) (φ false i) := by
  have key (j k : Slot n) :=
    have lt (i) : 2 * ρ < t true i + j * log q - (t false i + k * log q) := by
      have : (k : ℝ) ≤ count (∀ k, Fin (n k)) := mod_cast k.2.le
      nlinarith [far i, log_natCast_nonneg q, f.short, Nat.cast_nonneg (α := ℝ) j]
    have x := (h.applies true j).choose_spec
    have x' := (h.applies false k).choose_spec
    (Bounded.const (conj (coef q (eigen A q) j) * coef q (eigen A q) k)).mul_negligible <|
      (f.crosses x.1 x'.1 fun i => by linarith [lt i, f.pos]).bands (f.placed (h.shape ..).bounded x.1) (f.placed (h.shape ..).bounded x'.1) (h.shape ..) (h.shape ..)
        lt s w two (band ..) (band ..) (apart j k) x.2 x'.2
  refine (Negligible.sum (s := univ) fun j _ => Negligible.sum (s := univ) fun k _ => key j k).congr fun i => ?_
  rw [deg_combine, total, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

theorem Sides.stumps (pr : q.Prime) (ram : ∀ a, ‖eigen A q a‖ = 1) (mem : ∀ i, q ∈ S i) (bQ : Bounded R Q) (one : ∀ i, 1 ≤ Q i) (bc : Bounded R c)
    {α : ι → K → ℝ} (pick : Bool → Slot n → K) (eq : ∀ i σ j, α i (pick σ j) = t σ i + j * log q) (big : ∀ σ j i, exp (|α i (pick σ j)| + 1) ≤ c i)
    (hx : ∀ σ (j : Slot n), letI α i := t σ i + j * log q
      Applies 𝒯 F ρ α (fun i s => -2 * c i * (1 + exp (-s)) * φ σ i (s - α i)) (fun i => zs (S i)) (fun i => trunkStump q (c i)) (x σ j)) :
    ∀ᶠ ω in wide R, ∀ (st : ∀ i, Stumps P ρ (α i) (L i) (S i) (Q i) (ω i)) (o e : Bool → Slot n → ι → Cls P),
      (∀ σ (j : Slot n), letI β i := t σ i + j * log q; letI Z := Applies 𝒯 F ρ β (fun i s => φ σ i (s - β i)) fun i => zs (S i)
        Normed R (fun i => whole (st i) q (c i) (pick σ j)) ∧ Z (fun i => own (S i) (ω i) (strip ρ (β i))) (o σ j) ∧ Z (fun i => whole (st i) q (c i) (pick σ j)) (e σ j)) →
      letI η σ i := combine A q fun j => y σ j i - o σ j i + e σ j i + x σ j i
      ∀ σ σ', ∃ M, ∀ i, ‖deg (star (η σ i) * η σ' i) - deg (star (combine A q (y σ · i)) * combine A q (y σ' · i))‖ ≤ M := by
  have z (i) : 1 ≤ c i := (one_le_exp (by positivity)).trans (big true ⟨0, Nat.succ_pos _⟩ i)
  choose X hX ev using h.applies
  have pl (σ j) := f.placed (h.shape ..).bounded (hX σ j)
  have each (σ σ' j k) := eventually_stumps (L := L) (α := α) (a := pick σ j) (a' := pick σ' k) s mem bQ one z pr
    (by simpa only [eq] using (pl σ j).shaped (h.shape ..)) (by simpa only [eq] using (pl σ' k).shaped (h.shape ..))
    ((ev σ j).bdd.add (hx σ j).bdd) ((ev σ' k).bdd.add (hx σ' k).bdd)
  simp only [eq] at each big
  simp only [← eventually_all] at each
  filter_upwards [each, wide_bounded] with ω each w st o e H σ σ'
  have cuts (σ j) := And.intro (H σ j).1 (And.intro ((H σ j).2.1.evals f (h.shape ..) (s.good_own_of_bounded w (pl σ j).good) (hX σ j))
    ((H σ j).2.2.evals f (h.shape ..) ((H σ j).1.actual 𝒯).good (hX σ j)))
  simp only [mul_one_add] at hx
  have b := (Bounded.const (-2)).mul bc
  have sp (σ r) := (h.shape σ r).polar (by linarith [f.short]) b b
  have kill (σ σ' j k) : IsNegligibleClass R fun i => y σ j i * star (x σ' k i) :=
    let ⟨_, a, e⟩ := hx σ' k
    negligible_mul_star_trunkStump (pl σ j) (f.placed (h.shape ..).bounded a) (h.shape ..) (sp ..) pr z s.isOver (ev σ j) e
  have all (j k : Slot n) := (((each σ σ' j k st (cuts σ j) (cuts σ' k)).add (isBigO_of_negligible ((kill σ σ' j k).star.add (kill σ' σ k j)).deg)).add
    (isBigO_of_negligible (f.poles s mem bc ram (big σ j) (big σ' k) (sp ..) (sp ..) (hx σ j) (hx σ' k)))).const_mul_left (conj (coef q (eigen A q) j) * coef q (eigen A q) k)
  refine (isBigO_top.1 (IsBigO.fun_sum (s := univ) fun j _ => IsBigO.fun_sum (s := univ) fun k _ => all j k)).imp fun M le i => le_of_eq_of_le (congrArg _ ?_) ((le i).trans (by simp))
  rw [deg_combine, deg_combine, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have zero := congrArg (conj (coef q (eigen A q) j) * (-2 * (c i)⁻¹ * ((-1) ^ (half n - 1) * v) * log q : ℝ) * ·) <|
    sum_polar pr.one_lt (fun a => norm_ne_zero_iff.1 (ne_zero_of_eq_one (ram a)))
    ((sp σ (j * log q)).around i) (h.around σ' i) ((sp ..).lip.continuous i) ((h.lip σ').continuous i) (-2 * c i) (-2 * c i) (t σ' i)
  simp only [mul_zero, sum_range, mul_sum] at zero
  rw [← sub_eq_zero, ← zero, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [star_add, star_sub, star_mul', star_star, mul_add (_ : Cls P), add_mul (_ : Cls P), mul_sub (_ : Cls P), sub_mul (_ : Cls P), map_add, map_sub,
    mul_comm (y σ' k i)]
  ring

end GaussianTensorProducts.Number
