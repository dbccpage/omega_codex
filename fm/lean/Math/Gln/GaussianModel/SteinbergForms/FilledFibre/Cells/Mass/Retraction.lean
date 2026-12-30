import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.TateAlgebra

noncomputable section
namespace SteinbergForms.Filling.Cells.Mass
open SteinbergRankThree.Half Set MvPolynomial SteinbergForms.Local
open Filter hiding map
open SteinbergForms.Leaf (toC norm_toC)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Roots zeta)
open SteinbergForms.Leaf.Roots (log)
open scoped Topology

variable [SteinbergRankThree.Datum] {T μ κ : Type} [Fintype κ] {U : Set T} {A : Subalgebra Cl (T → Cl)} {w : κ → T → Cl} {f g : T → Cl} {n k : ℕ}

variable (U A w) in
def null : AddSubmonoid (T → Cl) where
  carrier := {f | ∀ ε > 0, ∃ G : κ → _, (∀ j, G j ∈ closed U A) ∧ ∀ x ∈ U, ‖f x - ∑ j, w j x * G j x‖ ≤ ε}
  zero_mem' ε p := ⟨0, fun _ => zero_mem _, by simp [p.le]⟩
  add_mem' a b ε p := let ⟨F, a, x⟩ := a ε p; let ⟨G, b, y⟩ := b ε p
    ⟨F + G, fun j => add_mem (a j) (b j), fun z m => by simpa [mul_add, Finset.sum_add_distrib, add_sub_add_comm] using add_le (x z m) (y z m)⟩

namespace null

theorem of_near (h : ∀ ε > 0, ∃ g ∈ null U A w, ∀ x ∈ U, ‖f x - g x‖ ≤ ε) : f ∈ null U A w := fun ε p =>
  let ⟨_, a, b⟩ := h ε p; (a ε p).imp fun _ => .imp_right fun a x m => near_trans (b x m) (a x m)

theorem congr (h : f ∈ null U A w) (e : ∀ x ∈ U, f x = g x) : g ∈ null U A w := of_near fun _ p => ⟨f, h, fun x m => by simp [e x m, p.le]⟩

theorem gen (j) : w j ∈ null U A w := fun ε p => by classical exact ⟨fun i _ => if i = j then 1 else 0, fun _ => closed.const _, by simp [p.le]⟩

theorem mul (h : f ∈ null U A w) (k : g ∈ closed U A) : f * g ∈ null U A w := fun ε p => by
  obtain ⟨N, o, b⟩ := k.1
  obtain ⟨G, a, l⟩ := h _ (div_pos p o)
  refine ⟨_, fun j => mul_mem (a j) k, fun x m => ?_⟩
  simp only [Pi.mul_apply, ← mul_assoc, ← Finset.sum_mul]
  grw [← sub_mul, norm_mul, l x m, b x m, div_mul_cancel₀ _ o.ne']

variable (W : ∀ j, w j ∈ closed U A)
include W

theorem mem (h : f ∈ null U A w) : f ∈ closed U A := closed.of_near fun ε p =>
  let ⟨_, a, l⟩ := h ε p; ⟨_, sum_mem (t := .univ) fun j _ => mul_mem (W j) (a j), fun x m => by simpa [norm_sub_rev] using l x m⟩

theorem eval {x y : T → μ → Cl} (a : ∀ j, (x · j) ∈ closed U A) (b : ∀ j, (fun t => y t j - x t j) ∈ null U A w) (F) :
    (fun t => eval (y t) F - eval (x t) F) ∈ null U A w := by
  induction F using MvPolynomial.induction_on with
  | C c => exact congr (zero_mem _) (by simp)
  | add _ _ a b => exact congr (add_mem a b) (by simp [add_sub_add_comm])
  | mul_X F j h => exact congr (add_mem (mul h (add_mem (a j) (mem W (b j)))) (mul (b j) (eval_mem_alg a F))) fun _ _ => by simp; ring

theorem exp {r : T → Roots Cl} (h : (fun t => log (r t)) ∈ null U A w) (l : ∀ t ∈ U, ‖r t 1 - 1‖ ≤ (ℓ : ℝ)⁻¹ ^ 2) : (fun t => r t 1 - 1) ∈ null U A w := by
  have p := p_pos
  suffices ∀ j : ℕ, ∃ g ∈ null U A w, ∀ t ∈ U, ‖r t 1 - 1 - g t‖ ≤ (ℓ : ℝ)⁻¹ ^ (j + 2) from of_near fun ε p =>
    let ⟨j, o⟩ := exists_pow_lt_of_lt_one p inv_p_lt
    (this j).imp fun _ => .imp_right fun k t m => (k t m).trans ((pow_le_pow_of_le_one inv_p_pos.le inv_p_lt.le (by simp)).trans o.le)
  refine Nat.rec ⟨0, zero_mem _, by simpa using l⟩ fun j ⟨g, a, b⟩ => ?_
  obtain ⟨N, k⟩ := exists_near_log Cl inv_p_lt (pow_pos inv_p_pos (j + 1 + 2))
  refine ⟨_, add_mem (add_mem a h) (eval W (x := fun _ (_ : Unit) => 1) (y := fun t _ => 1 + g t) (fun _ => one_mem _) (by simpa) (-(N : Cl)⁻¹ • X () ^ N)), fun t m => ?_⟩
  have o : (ℓ : ℝ)⁻¹ ^ (j + 2) ≤ (ℓ : ℝ)⁻¹ ^ 2 := pow_le_pow_of_le_one inv_p_pos.le inv_p_lt.le (by simp)
  have G := (le_of_near' ((b t m).trans o) (l t m)).trans sq_le_inv.le
  obtain ⟨x, e⟩ := Roots.exists_apply_one (c := 1 + g t) (by simpa using G.trans_lt inv_p_lt)
  have d : ‖(r t - x) 1 - 1‖ ≤ (ℓ : ℝ)⁻¹ ^ (j + 2) := by rw [Roots.norm_sub_apply, e, ← sub_sub]; exact b t m
  have first := (Roots.norm_log_sub_le ((d.trans o).trans_lt sq_le_inv)).trans (c := (ℓ : ℝ)⁻¹ ^ (j + 1 + 2)) (by
    rw [sq]; nth_grw 1 [d.trans o]; grw [d]; apply le_of_eq; simp only [pow_succ]; field_simp)
  have second := (norm_mul_le_of_le d G).trans (pow_succ ..).ge
  convert add_le (sub_le second first) (k x (by simpa using (apply_le_iff (x := x) (a := 1) le_rfl).1 (by simpa [e]))) using 2
  have z : 1 + g t ≠ 0 := e ▸ x.apply_ne_zero 1
  simp [show x N = _ by simpa [e] using x.apply_nat_mul N 1, e, Algebra.smul_def]
  field_simp; ring

end null

def outer (j : ℕ) (L : Matrix (Fin n) (Fin n) Cl) (a b : Fin n) : Cl := (∑ i : Fin n, L a i * j ^ i.1) * ∑ i : Fin n, j ^ i.1 * L i b

def minor (j : ℕ) (a b : Fin n) (L : Matrix (Fin n) (Fin n) Cl) : Cl := outer j L a b - form L j * L a b

theorem minor_eq_zero {L : Matrix (Fin n) (Fin n) Cl} (h : RankOne L) (j a b) : minor j a b L = 0 := by
  simp only [minor, outer, form, sub_eq_zero, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by linear_combination j ^ i.1 * j ^ k.1 * h a i k b

theorem form_mem {L : T → Matrix (Fin n) (Fin n) Cl} (h : ∀ a b, (L · a b) ∈ A) (j) : (fun t => form (L t) j) ∈ A := by
  simpa [form] using eval_mem_alg (fun p : _ × _ => h p.1 p.2) (form (.of fun a b => X (a, b)) j)

theorem minor_mem {L : T → Matrix (Fin n) (Fin n) Cl} (h : ∀ a b, (L · a b) ∈ A) (j a b) : (fun t => minor j a b (L t)) ∈ A :=
  sub_mem (x := fun t => outer j (L t) a b) (by
    simpa [outer] using eval_mem_alg (β := Fin n × Fin n) (fun p => h p.1 p.2)
      ((∑ i : Fin n, X (R := Cl) (a, i) * C (σ := Fin n × Fin n) (j ^ i.1 : Cl)) * ∑ i : Fin n, C (σ := Fin n × Fin n) (j ^ i.1 : Cl) * X (R := Cl) (i, b)))
    (mul_mem (form_mem h j) (h a b))

variable (n) in
abbrev Corner [NeZero n] := {i : Fin n // i ≠ 0} × {i : Fin n // i ≠ 0}

theorem minor_span [NeZero n] (j) (a b : Fin n) : ∃ c : Corner n → ℤ, ∀ L, minor j a b L = ∑ q : Corner n, minor j q.1.1 q.2 L * c q := by
  let H := Submodule.span ℤ (range fun q : Corner n => minor j q.1.1 q.2)
  have key (W : Fin n → _) (e : ∑ i, j ^ i.1 • W i = 0) (h : ∀ i ≠ 0, W i ∈ H) (i) : W i ∈ H := by
    obtain rfl | z := eq_or_ne i 0; swap; · exact h i z
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), Fin.val_zero, pow_zero, one_smul] at e
    exact eq_neg_of_add_eq_zero_left e ▸ neg_mem (sum_mem fun i m => nsmul_mem (h i (Finset.ne_of_mem_erase m)) _)
  refine ((Submodule.mem_span_range_iff_exists_fun ℤ).1 (key (minor j · b) ?_ (fun a z => key (minor j a) ?_ (fun b y => Submodule.subset_span ⟨(⟨a, z⟩, ⟨b, y⟩), rfl⟩) b) a)).imp
    fun c e L => by simp [← e, mul_comm]
  all_goals
    ext L; simp only [Finset.sum_apply, Pi.smul_apply]
    simp only [minor, nsmul_eq_mul, Nat.cast_pow, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply, sub_eq_zero, mul_left_comm _ (form L j), ← Finset.mul_sum, outer]
  · simp only [← mul_assoc, ← Finset.sum_mul]
    congr 1; simp only [form, Finset.mul_sum, mul_assoc]
  · generalize e : ∑ i, L a i * j ^ i.1 = x
    simp only [mul_left_comm _ x, ← Finset.mul_sum]
    rw [mul_comm, form, Finset.sum_comm, ← e]; congr 1 <;> simp only [Finset.mul_sum, mul_comm]

def root (k : ℕ) (c : Cl) : Roots Cl := Classical.epsilon fun x => x ((ℓ : ℚ_[ℓ])⁻¹ ^ k) = c

theorem level_ne : (ℓ : ℚ_[ℓ])⁻¹ ^ k ≠ 0 := pow_ne_zero _ (inv_ne_zero p_ne)

theorem root_apply {c : Cl} (h : ‖c - 1‖ < 1) : root k c ((ℓ : ℚ_[ℓ])⁻¹ ^ k) = c :=
  let ⟨x, e⟩ := Roots.exists_apply_one h
  Classical.epsilon_spec (p := fun x : Roots Cl => x _ = c) ⟨((ℓ : ℚ_[ℓ])⁻¹ ^ k)⁻¹ • x, by rwa [Roots.smul_apply, inv_mul_cancel₀ level_ne]⟩

theorem level_pow (x : Roots Cl) (m : ℕ) : x ((ℓ : ℚ_[ℓ])⁻¹ ^ k) ^ (m * ℓ ^ k) = x m := by simp [← Roots.apply_nat_mul]

theorem log_root (x : Roots Cl) : log (root k (x ((ℓ : ℚ_[ℓ])⁻¹ ^ k))) = log x := by
  rw [← sub_eq_zero, ← map_sub]
  refine Roots.log_of_eq_one ?_
  rw [← Nat.cast_one, ← level_pow (k := k), Roots.sub_apply, root_apply (x.norm_apply_sub_one_lt _)]; simp

def logs (k : ℕ) (t : Fin n × Fin n → Cl) : Matrix (Fin n) (Fin n) Cl := .of fun a b => log (root k (t (a, b)))

theorem logs_zeta (z : Leaf.Pt n) : logs k (zeta k · z) = .of z.log := Matrix.ext fun _ _ => log_root _

theorem logs_mem {R : Type} [Field R] [Algebra R Cl] {A : Subalgebra R (T → Cl)} {t : T → Fin n × Fin n → Cl} {r} (h : ∀ p, (t · p) ∈ closed U A) (o : r < 1)
    (l : ∀ x ∈ U, ∀ p, ‖t x p - 1‖ ≤ r) (a b) : (fun x => logs k (t x) a b) ∈ closed U A := closed.of_near fun ε p => by
  obtain ⟨B, bd, B₁⟩ := ((eventually_smul_bdd Cl (max_lt o inv_p_lt) ((ℓ : ℚ_[ℓ])⁻¹ ^ k)⁻¹).and self_mem_nhdsWithin).exists
  obtain ⟨N, near⟩ := exists_near_log Cl B₁ p
  refine ⟨_, Subalgebra.smul_mem _ (sub_mem (pow_mem (h (a, b)) (N * ℓ ^ k)) (one_mem _)) (N : R)⁻¹, fun x m => ?_⟩
  have e := root_apply (k := k) ((l x m (a, b)).trans_lt o)
  have := near _ (bd _ ((apply_le_iff (le_max_right ..)).1 (e.symm ▸ le_max_of_le_left (l x m _))))
  rw [inv_smul_smul₀ level_ne, ← level_pow (k := k), e] at this
  simpa [Algebra.smul_def, logs] using this

theorem exists_retract (n k j : ℕ) [NeZero n] : ∃ ρ : (Fin n × Fin n → Cl) → Leaf.Pt n, ∀ c > 0, ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0,
    ∀ (T : Type) (U : Set T) (t : T → Fin n × Fin n → Cl), (∀ x ∈ U, (∀ p, ‖t x p - 1‖ < 1) ∧ c ≤ ‖form (logs k (t x)) j‖ ∧ ∀ q : Corner n, ‖minor j q.1.1 q.2 (logs k (t x))‖ ≤ δ) →
      ∀ p, (∀ x ∈ U, ‖zeta k p (ρ (t x)) - t x p‖ ≤ ε) ∧ ∀ (κ : Type) [Fintype κ] (A) (w : κ → _), (∀ i, w i ∈ closed U A) → (t · p) ∈ closed U A →
        (fun x => form (logs k (t x)) j)⁻¹ ∈ closed U A → (∀ q : Corner n, (fun x => minor j q.1.1 q.2 (logs k (t x))) ∈ null U A w) →
          (fun x => zeta k p (ρ (t x)) - t x p) ∈ null U A w := by
  have (s : Cl) : ∃ x : Roots Cl, log x = s ∧ (‖s‖ < (ℓ : ℝ)⁻¹ → ‖x 1 - 1‖ = ‖s‖) := by
    by_cases h : ‖s‖ < (ℓ : ℝ)⁻¹ <;> simp only [h, true_implies, false_implies, and_true]
    exacts [Roots.exists_log h, Roots.log_surjective s]
  choose ex lg small using this
  set τ := (ℓ : ℚ_[ℓ])⁻¹ ^ k
  have τ₀ : τ ≠ 0 := level_ne
  let s (t : Fin n × Fin n → Cl) (a b) := τ • (outer j (logs k t) a b / form (logs k t) j - logs k t a b)
  refine ⟨fun t => ⟨fun a b => root k (t (a, b)) + τ⁻¹ • ex (s t a b), fun _ _ _ _ => ?_⟩, fun c c₀ ε ε₀ => ?_⟩
  · have (a b : Fin n) : log (root k (t (a, b))) = logs k t a b := rfl
    simp only [map_add, map_smul, lg, s, inv_smul_smul₀ τ₀, this, outer]; ring
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min ε ((ℓ : ℝ)⁻¹ ^ 2) * c / ‖τ‖ by have := p_pos; positivity)] with δ ⟨δ₀, δ₁⟩ T U t H ⟨a, b⟩
  obtain ⟨z, span⟩ := minor_span j a b
  have S (x) (m : x ∈ U) : s (t x) a b = τ • (minor j a b (logs k (t x)) / form (logs k (t x)) j) :=
    congrArg _ (div_sub' (norm_pos_iff.1 (c₀.trans_le (H x m).2.1)))
  have le (x) (m : x ∈ U) : ‖ex (s (t x) a b) 1 - 1‖ ≤ min ε ((ℓ : ℝ)⁻¹ ^ 2) := by
    have k : ‖minor j a b (logs k (t x))‖ ≤ δ := span _ ▸ sum_le δ₀.le fun q => by grw [norm_mul, IsUltrametricDist.norm_intCast_le_one, mul_one, (H x m).2.2]
    suffices ‖s (t x) a b‖ ≤ min ε ((ℓ : ℝ)⁻¹ ^ 2) by rwa [small _ ((le_min_iff.1 this).2.trans_lt sq_le_inv)]
    grw [S x m, norm_smul, norm_div, k, ← (H x m).2.1, δ₁]
    apply le_of_eq; field_simp
  have E (x) (m : x ∈ U) : (ex (s (t x) a b) 1 - 1) * t x (a, b) = (root k (t x (a, b)) + τ⁻¹ • ex (s (t x) a b)) τ - t x (a, b) := by
    rw [Roots.add_apply, Roots.smul_apply, inv_mul_cancel₀ τ₀, root_apply ((H x m).1 _)]; ring
  refine ⟨fun x m => (congrArg norm (E x m)).ge.trans ?_, fun κ _ A w W mem inv nul =>
    null.congr (null.mul (null.exp W ?_ fun x m => (le_min_iff.1 (le x m)).2) mem) E⟩
  · grw [norm_mul, le_of_near ((H x m).1 _).le norm_one.le, mul_one, le x m, min_le_left]
  refine null.congr (null.mul (sum_mem (t := .univ) fun q _ => null.mul (nul q) (closed.const (z q))) (mul_mem inv (closed.const (algebraMap _ _ τ)))) fun x m => ?_
  rw [lg, S x m, span, Algebra.smul_def]
  simp only [Pi.mul_apply, Finset.sum_apply, Pi.inv_apply]; ring

end SteinbergForms.Filling.Cells.Mass
