import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.TransportedSheaves
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.Basic

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory RamanujanBound RamanujanBound.Axes Finset
open Grand.Limit (Divisors)

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {ι : Type} [Fintype ι]

abbrev Test (H : (convex P).Convex) : Type := (Deg H → ℝ) →ₗ[ℝ] ℝ

abbrev value (t : Test H) (E : Y.Cx H) : ℝ := t E.obj.chi

def gauge (h : Deg H) (θ : ℝ) (E : Y.Cx H) : ℝ := thinAt h θ E + θ * size h E

def gauges (h : Deg H) (b θ : ι → ℝ) (E : Y.Cx H) : ℝ := ∑ i, b i * gauge h (θ i) E

structure Weighs (b θ : ι → ℝ) (s : ℝ) : Prop where
  nonneg (i : ι) : 0 ≤ b i
  pos (i : ι) : 0 < θ i
  le (i : ι) : θ i ≤ s

variable (X) in
def Bounded (t : Test H) (D : Set (P → ℝ)) (h : Deg H) (f : ∀ ⦃Y : X.Over⦄, Y.Cx H → ℝ) : Prop :=
  ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄, IsFine D h E → |value t E| ≤ f E

variable (X) in
def Clears (h Z : Deg H) (K C C' ε : ℝ) : Prop := ∀ ⦃t : Test H⦄ ⦃D⦄ ⦃ι : Type⦄ [Fintype ι] ⦃b θ : ι → ℝ⦄ ⦃a a' a'' : ℝ⦄, Weighs b θ (1 / 2) → 0 ≤ a → 0 ≤ a' → 0 ≤ a'' →
  AreSmall X.self D (C⁻¹ • h) → Bounded X t D (K • h) (fun _ E => a * size h E + a' * along h Z E + gauges h b θ E) →
  Bounded X t (insert Z.1 D) h (fun _ E => a'' * size h E + gauges h b θ E) →
  Bounded X t D h fun _ E => (C * (a + a'') + ε * a') * size h E + C' * gauges h b (2 * θ ·) E

variable {t : Test H} {D : Set (P → ℝ)} {h : Deg H} {b θ : ι → ℝ} {a s K C x : ℝ} {E : Y.Cx H}

theorem gauge_nonneg (p : 0 ≤ x) : 0 ≤ gauge h x E := add_nonneg (thin_nonneg ..) (mul_nonneg p (size_nonneg ..))

theorem Weighs.gauges_nonneg (w : Weighs b θ s) : 0 ≤ gauges h b θ E := sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (gauge_nonneg (w.pos i).le)

omit [Fintype ι] in
theorem Weighs.mono (w : Weighs b θ s) (l : s ≤ x := by norm_num) : Weighs b θ x := ⟨w.nonneg, w.pos, fun i => (w.le i).trans l⟩

omit [Fintype ι] in
theorem Weighs.mul (w : Weighs b θ s) (p : 0 < a) (l : a * s ≤ x) : Weighs b (a * θ ·) x :=
  ⟨w.nonneg, fun i => mul_pos p (w.pos i), fun i => by grw [w.le i, l]⟩

theorem gauges_le {Y' : X.Over} {E' : Y'.Cx H} {h' θ'} (w : Weighs b θ s) (l : ∀ i, gauge h (θ i) E ≤ C * gauge h' (θ' i) E') :
    gauges h b θ E ≤ C * gauges h' b θ' E' := by
  rw [gauges, gauges, mul_sum]
  exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (l i) (w.nonneg i)).trans_eq (mul_left_comm ..)

theorem le_of_sum {n : ℕ} {Y' : Fin n → X.Over} {F : ∀ j, (Y' j).Cx H} {c e : Fin n → ℝ} (chi : ∀ g, E.obj.chi g = ∑ j, c j * (F j).obj.chi g)
    (big : ∑ j, |c j| * size h (F j) ≤ C * size h E) (thin : ∀ θ ∈ Set.Ioc 0 1, ∑ j, |c j| * thinAt h (θ / 2) (F j) ≤ C * (thinAt h θ E + θ * size h E))
    (w : Weighs b θ (1 / 2)) (a0 : 0 ≤ a) (C0 : 0 ≤ C) (l : ∀ j, |value t (F j)| ≤ a * size h (F j) + gauges h b θ (F j) + e j) :
    |value t E| ≤ C * a * size h E + 2 * C * gauges h b (2 * θ ·) E + ∑ j, |c j| * e j := by
  have eq : E.obj.chi = ∑ j, c j • (F j).obj.chi := funext fun g => by simp [chi]
  have g i : ∑ j, |c j| * gauge h (θ i) (F j) ≤ 2 * C * gauge h (2 * θ i) E := by
    have p := w.pos i
    have := thin (2 * θ i) ⟨by linarith, by linarith [w.le i]⟩
    rw [mul_div_cancel_left₀ _ two_ne_zero] at this
    simp only [gauge, mul_add, sum_add_distrib, mul_left_comm _ (θ i), ← mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left big p.le, mul_nonneg C0 (mul_nonneg p.le (size_nonneg h E)), mul_nonneg C0 (show 0 ≤ thinAt h (2 * θ i) E from thin_nonneg ..)]
  calc _ ≤ ∑ j, |c j| * (a * size h (F j) + gauges h b θ (F j) + e j) := by
        rw [value, eq, map_sum]
        exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => by rw [map_smul, smul_eq_mul, abs_mul]; gcongr; exact l j)
    _ = a * ∑ j, |c j| * size h (F j) + ∑ i, b i * ∑ j, |c j| * gauge h (θ i) (F j) + ∑ j, |c j| * e j := by
        simp only [gauges, mul_add, sum_add_distrib, mul_sum, mul_left_comm |_|]; rw [sum_comm]
    _ ≤ a * (C * size h E) + ∑ i, b i * (2 * C * gauge h (2 * θ i) E) + ∑ j, |c j| * e j :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left big a0) (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (g i) (w.nonneg i))) le_rfl
    _ = _ := by simp only [gauges, mul_left_comm (b _), ← mul_sum]; ring

theorem Splits.le (k : Splits D h K C E) (w : Weighs b θ (1 / 2)) (a0 : 0 ≤ a) (C0 : 0 ≤ C)
    (l : Bounded X t D (K • h) fun _ E => a * size h E + gauges h b θ E) : |value t E| ≤ C * a * size h E + 2 * C * gauges h b (2 * θ ·) E := by
  obtain ⟨n, Y', F, c, fine, chi, big, thin, -⟩ := k
  simpa using le_of_sum (t := t) (e := 0) chi big thin w a0 C0 fun j => (l (fine j)).trans (add_zero _).ge

end FormsAsCovers.Summit.Transport
