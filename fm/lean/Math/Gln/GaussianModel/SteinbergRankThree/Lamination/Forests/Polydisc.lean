import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.Polydiscs
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.GridBounds

noncomputable section

namespace SteinbergRankThree.Lam.Forests

open Half Finset IsUltrametricDist MvPolynomial
open scoped NNReal

variable [Datum] {ι : Type} {F F' : (ι → Cl) → Cl} {B ε : ℝ≥0} {α : ι →₀ ℕ} {t : ι → Cl}

variable (ι) in
def cube : Set (ι → Cl) := {t | ∀ n, ‖t n‖₊ ≤ 1}

def IsSeries (F : (ι → Cl) → Cl) : Prop := ∀ ε > 0, ∃ p : MvPolynomial ι Cl, ∀ t ∈ cube ι, ‖F t - p.eval t‖₊ ≤ ε

namespace IsSeries

theorem poly (p : MvPolynomial ι Cl) : IsSeries (p.eval ·) := fun _ _ => ⟨p, by simp⟩

theorem const (c : Cl) : IsSeries fun _ : ι → Cl => c := by simpa using poly (ι := ι) (C c)

theorem apply (n : ι) : IsSeries fun t : ι → Cl => t n := by simpa using poly (X n)

theorem of_near (h : ∀ ε > 0, ∃ F', IsSeries F' ∧ ∀ t ∈ cube ι, ‖F t - F' t‖₊ ≤ ε) : IsSeries F := fun ε p =>
  let ⟨_, a, b⟩ := h ε p; (a ε p).imp fun _ a t m => by simpa using nnnorm_add_le_of_le (b t m) (a t m)

theorem congr (h : IsSeries F) (e : ∀ t ∈ cube ι, F' t = F t) : IsSeries F' := of_near fun _ _ => ⟨F, h, by simp +contextual [e]⟩

theorem add (a : IsSeries F) (b : IsSeries F') : IsSeries fun t => F t + F' t := fun ε o =>
  let ⟨p, a⟩ := a ε o; let ⟨q, b⟩ := b ε o
  ⟨p + q, fun t m => by rw [map_add, add_sub_add_comm]; exact nnnorm_add_le_of_le (a t m) (b t m)⟩

theorem bounded (h : IsSeries F) : ∃ B > 0, ∀ t ∈ cube ι, ‖F t‖₊ ≤ B := by
  obtain ⟨p, h⟩ := h 1 one_pos
  refine ⟨1 ⊔ p.support.sup (‖p.coeff ·‖₊), by positivity, fun t m => ?_⟩
  rw [← sub_add_cancel (F t) (p.eval t)]
  refine (nnnorm_add_le_max ..).trans (max_le_max (h t m) (nnnorm_sum_le_of_forall_le fun α k => le_sup_of_le k ?_))
  simpa [Finsupp.prod] using! mul_le_of_le_one_right' (a := ‖p.coeff α‖₊) (prod_le_one fun n (_ : n ∈ α.support) => pow_le_one' (m n) (α n))

theorem mul (a : IsSeries F) (b : IsSeries F') : IsSeries fun t => F t * F' t := fun ε o => by
  obtain ⟨B, u, k⟩ := b.bounded
  obtain ⟨p, a⟩ := a (ε / B) (by positivity)
  obtain ⟨A, v, l⟩ := (poly p).bounded
  obtain ⟨q, b⟩ := b (ε / A) (by positivity)
  refine ⟨p * q, fun t m => ?_⟩
  rw [show F t * F' t - (p * q).eval t = (F t - p.eval t) * F' t + (F' t - q.eval t) * p.eval t by rw [map_mul]; ring]
  apply nnnorm_add_le_of_le
  · grw [nnnorm_mul, a t m, k t m, div_mul_cancel₀ _ u.ne']
  · grw [nnnorm_mul, b t m, l t m, div_mul_cancel₀ _ v.ne']

theorem sum {κ : Type*} {S : Finset κ} {F : κ → (ι → Cl) → Cl} (h : ∀ k, IsSeries (F k)) : IsSeries fun t => ∑ k ∈ S, F k t := by
  rw [← sum_fn]; exact sum_induction _ _ (fun _ _ => add) (const 0) fun k _ => h k

theorem pow (h : IsSeries F) (n : ℕ) : IsSeries fun t => F t ^ n := by
  induction n with
  | zero => simpa using const 1
  | succ n i => simpa [pow_succ] using i.mul h

theorem inv (h : IsSeries F) {c : Cl} (l : B < ‖c‖₊) (k : ∀ t ∈ cube ι, ‖F t - c‖₊ ≤ B) : IsSeries fun t => (F t)⁻¹ := of_near fun ε o => by
  have p := l.pos
  obtain ⟨n, s⟩ := NNReal.exists_pow_lt_of_lt_one (mul_pos o p) ((div_lt_one p).2 l)
  refine ⟨_, (sum (S := range n) ((const 1).add ((const (-c⁻¹)).mul h)).pow).mul (const c⁻¹), fun t m => ?_⟩
  have e := nnnorm_eq_of_sub_lt ((k t m).trans_lt l)
  have a := nnnorm_pos.1 p; have b := nnnorm_pos.1 (e ▸ p)
  have : (F t)⁻¹ - (∑ k ∈ range n, (1 + -c⁻¹ * F t) ^ k) * c⁻¹ = (1 + -c⁻¹ * F t) ^ n / F t := by
    rw [eq_div_iff b]; linear_combination geom_sum_mul (1 + -c⁻¹ * F t) n + inv_mul_cancel₀ b
  grw [this, show 1 + -c⁻¹ * F t = -(F t - c) / c by field, nnnorm_div, nnnorm_pow, nnnorm_div, nnnorm_neg, e, k t m, s.le, mul_div_cancel_right₀ _ p.ne']

end IsSeries

section

variable {P Q : Type} [Leaf P] [Leaf Q] {φ : (ι → Cl) → P} {𝕜 : Coef}

def IsAnalyticPolydiscMap (φ : (ι → Cl) → P) : Prop := ∀ ⦃𝕜⦄ ⦃f : P → Cl⦄, IsFn 𝕜 f → IsSeries fun t => f (φ t)

namespace IsAnalyticPolydiscMap

theorem const (z : P) : IsAnalyticPolydiscMap fun _ : ι → Cl => z := fun _ _ _ => .const _

theorem comp (h : IsAnalyticPolydiscMap φ) {ψ : P → Q} (k : IsFn ⊥ ψ) : IsAnalyticPolydiscMap fun t => ψ (φ t) :=
  fun 𝕜 f a => @h 𝕜 (fun z => f (ψ z)) (a.comp (k.mono bot_le))

theorem of_walls (a : ∀ i, IsSeries fun t => coord (φ t) i) (b : ∀ w ∈ walls (P := P), IsSeries fun t => (w (coord (φ t)))⁻¹) : IsAnalyticPolydiscMap φ :=
  fun _ _ h => IsFn.induction (p := fun f _ => IsSeries fun t => f (φ t)) (fun c _ => .const c) a b (fun _ _ _ _ => .add) (fun _ _ _ _ => .mul) h

theorem pi {V : Type} [Fintype V] {φ : (ι → Cl) → V → P} (h : ∀ v, IsAnalyticPolydiscMap (φ · v)) : IsAnalyticPolydiscMap φ := by
  refine of_walls (fun i => (h i.1 (isFn_coord (𝕜 := ⊥) i.2) :)) fun w m => ?_
  obtain ⟨v, a, k, rfl⟩ := Set.mem_iUnion.1 m
  exact (h v (isFn_wall_inv (𝕜 := ⊥) k) :)

theorem of_disc (a : ∀ i, IsSeries fun t => coord (φ t) i) {z r} (l : r * height z < 1) (m : ∀ t ∈ cube ι, φ t ∈ disc z r) : IsAnalyticPolydiscMap φ := by
  refine of_walls a fun w k => .inv ?_ (lt_of_mul_lt_mul_right' (l.trans_le (one_le_wall_mul_height k z))) fun t o =>
    (Leaf.isWall w k).nnnorm_sub_le (m t o)
  obtain ⟨c, -, e⟩ := Leaf.isWall w k
  simp only [e, Algebra.smul_def]
  exact .add (.const _) (.sum fun i => .mul (.const _) (a i))

end IsAnalyticPolydiscMap

end

variable [Fintype ι]

theorem coeff_le {p : MvPolynomial ι Cl} (c : ι → Cl) (h : ∀ t ∈ cube ι, ‖p.eval (c * t)‖₊ ≤ B) (α) : ‖p.coeff α * ∏ n, c n ^ α n‖₊ ≤ B := by
  obtain ⟨x, a, b⟩ := exists_nodes
  refine (coeff_le_of_nodes (W := 1) (B := B) (k := p.totalDegree + α.degree + 1) (c := fun α => p.coeff α * ∏ n, c n ^ α n)
    (fun i j e => by_contra fun n => by simpa [e] using b i j n) a (fun i _ => (prod_eq_one fun j m => ?_).le) (fun u => ⟨_, ?_, h _ fun n => a (u n)⟩)
    (fun β l => ?_) (by omega)).trans (by simp)
  · rw [b i j (ne_of_mem_erase m).symm, inv_one]
  · simp only [eval_eq', Pi.mul_apply, mul_pow, prod_mul_distrib, ← mul_assoc]
    exact hasSum_sum_of_ne_finset_zero (by simp +contextual)
  · simp [coeff_eq_zero_of_totalDegree_lt (show p.totalDegree < β.degree by omega)]

def lacks (α : ι →₀ ℕ) (ε : ℝ≥0) : AddSubmonoid ((ι → Cl) → Cl) where
  carrier := {F | ∃ p : MvPolynomial ι Cl, (∀ t ∈ cube ι, ‖F t - p.eval t‖₊ ≤ ε) ∧ ‖p.coeff α‖₊ ≤ ε}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨p, a, b⟩ ⟨q, c, d⟩ => ⟨p + q, fun t m => by
    rw [Pi.add_apply, map_add, add_sub_add_comm]; exact nnnorm_add_le_of_le (a t m) (c t m), nnnorm_add_le_of_le b d⟩

omit [Fintype ι] in
theorem lacks_of_small (h : ∀ t ∈ cube ι, ‖F t‖₊ ≤ ε) : F ∈ lacks α ε := ⟨0, by simpa⟩

theorem IsSeries.mem_lacks (h : IsSeries F) (o : 0 < ε) {S : Finset ι} {m} (l : ∑ n ∈ S, α n < m)
    (k : ∀ t ∈ cube ι, ‖F t‖₊ ≤ B * S.sup (‖t ·‖₊) ^ m) : F ∈ lacks α ε := by
  classical
  obtain ⟨η, u, v⟩ := exists_pos_mul_lt o B
  obtain ⟨c, a, b⟩ := exists_nnnorm_between (lt_min u one_pos)
  obtain ⟨b, d⟩ := le_min_iff.1 b.le
  obtain ⟨p, h⟩ := h (ε * ‖c‖₊ ^ ∑ n ∈ S, α n) (by positivity)
  refine ⟨p, fun t m => (h t m).trans (mul_le_of_le_one_right' (pow_le_one' d _)), le_of_mul_le_mul_right ?_ (pow_pos a (∑ n ∈ S, α n))⟩
  refine le_trans (by simp [prod_pow_eq_pow_sum]) (coeff_le (p := p) (fun n => if n ∈ S then c else 1) (fun t i => ?_) α)
  set t' := (fun n => if n ∈ S then c else 1) * t
  have j : t' ∈ cube ι := fun n => (nnnorm_mul ..).trans_le (mul_le_one' (by dsimp only; split_ifs <;> simp [d]) (i n))
  have s : S.sup (‖t' ·‖₊) ≤ ‖c‖₊ := Finset.sup_le fun n m => by simpa [t', m] using mul_le_of_le_one_right' (i n)
  rw [← sub_sub_cancel (F t') (p.eval t')]
  refine nnnorm_sub_le_of_le ?_ (h _ j)
  grw [k _ j, s, pow_le_pow_right_of_le_one' d l, pow_succ', ← mul_assoc, ← v.le, ← b]

theorem IsSeries.le_of_lacks (h : IsSeries F) (o : 0 < ε) (b : ∀ t ∈ cube ι, ‖F t‖₊ ≤ B) (m : t ∈ cube ι) {W}
    (k : ∀ α, F ∈ lacks α ε ∨ ∏ n, ‖t n‖₊ ^ α n ≤ W) : ‖F t‖₊ ≤ ε ⊔ B * W := by
  obtain ⟨p, h⟩ := h ε o
  have c {p : MvPolynomial ι Cl} {B} (α) : (∀ t ∈ cube ι, ‖p.eval t‖₊ ≤ B) → ‖p.coeff α‖₊ ≤ B := fun h => by simpa using coeff_le 1 (by simpa) α
  rw [← sub_add_cancel (F t) (p.eval t)]
  refine nnnorm_add_le_of_le (le_sup_of_le_left (h t m)) ?_
  rw [eval_eq']
  refine nnnorm_sum_le_of_forall_le fun α _ => ?_
  simp only [nnnorm_mul, nnnorm_prod, nnnorm_pow]
  by_cases s : ‖p.coeff α‖₊ ≤ ε
  · exact le_sup_of_le_left (mul_le_of_le_of_le_one s (prod_le_one fun n _ => pow_le_one' (m n) _))
  obtain ⟨q, a, d⟩ | k := k α
  · exact (s (by simpa using nnnorm_add_le_of_le (c (p := p - q) α fun t m => by simpa using nnnorm_sub_le_of_le (a t m) (h t m)) d)).elim
  · exact le_sup_of_le_right (mul_le_mul' ((le_max_iff.1 (c α fun t m => by
      simpa only [sub_sub_cancel] using nnnorm_sub_le_of_le (le_sup_of_le_right (b t m)) (le_sup_of_le_left (h t m)))).resolve_left s) k)

end SteinbergRankThree.Lam.Forests
