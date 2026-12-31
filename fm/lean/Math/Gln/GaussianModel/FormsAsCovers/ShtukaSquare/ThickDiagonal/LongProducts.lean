import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Equations

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology
open QuaternionForms hiding red ulim
open Grand.Variety (late ev od)
open Model (slow along)
open Real (exp)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {A A' : Set (Label n)} {θ θ' ε l c c' μ w : ℝ} {fr : Frame}

def low {R : Type} [OpField R] (fr : Frame) (f g : R) : ℕ → ℝ → R
  | 0, m => if 0 < m then 1 else 0
  | k + 1, m => low fr f g k (m - 1) * fresh fr k f + low fr f g k m * fresh fr k g

theorem low_apart {R : Type} [OpField R] (f g a : R) {k j : ℕ} (h : k ≤ j) (m) : low fr f g k m ⫫ fresh fr j a := by
  induction k generalizing m with
  | zero => exact ite_apart one_apart zero_apart
  | succ k i => exact add_apart (mul_apart (i (by omega) _) (fresh_apart_fresh fr (by omega) ..)) (mul_apart (i (by omega) _) (fresh_apart_fresh fr (by omega) ..))

namespace Pair
variable {P : Pair L n} {f g : P.R}

variable (P) in
def Tail (A : Set (Label n)) (l c : ℝ) (f : P.R) : Prop := ∀ r, P.Nearly A r (c * exp (l * r)) f

namespace Tail

theorem mono (h : P.Tail A l c f) (le : c ≤ c') : P.Tail A l c' f := fun r => (h r).mono le_rfl (by gcongr)
protected theorem zero (p : 0 ≤ c) : P.Tail A l c 0 := fun _ => .of_norm (by rw [norm_zero]; positivity)
protected theorem add (h : P.Tail A l c f) (k : P.Tail A l c' g) : P.Tail A l (c + c') (f + g) := fun r => add_mul c c' _ ▸ (h r).add (k r)

protected theorem one (p : 0 ≤ l) (le : 1 ≤ c) : P.Tail A l c 1 := fun r => (le_total r 0).elim (fun h => (Nearly.of_poly (one_mem _)).mono h (by positivity))
  fun h => .of_norm (norm_one.trans_le (one_le_mul_of_one_le_of_one_le le (Real.one_le_exp (by positivity))))

theorem tensor (k : P.Tail A l c g) (h : P.Nearly A θ ε f) (poly : f ∈ P.poly) (apart : g ⫫ f) (pc : 0 ≤ c) (pos : 0 ≤ l * θ) :
    P.Tail A l (c * (ε + (1 - ε) * exp (-(l * θ)))) (g * f) := fun r => apart.comm.eq ▸
  (h.tensor poly apart.symm (k r) (k (r - θ)) (by gcongr _ * exp ?_; linarith)).mono le_rfl (by rw [mul_sub l, sub_eq_add_neg (l * r), Real.exp_add]; linarith)

end Tail

variable (P) in
def Damps (A : Set (Label n)) (l μ : ℝ) (f : P.R) : Prop :=
  ∀ (γ : 𝔖) ⦃c : ℝ⦄ ⦃g : P.R⦄, P.Tail A l (exp c) g → g ⫫ γ • f → P.Tail A l (exp (c - μ)) (g * γ • f)

theorem Nearly.damps (h : P.Nearly A θ ε f) (poly : f ∈ P.poly) (pos : 0 ≤ l * θ) (le : ε + (1 - ε) * exp (-(l * θ)) ≤ exp (-μ)) : P.Damps A l μ f :=
  fun γ c _ k apart => (k.tensor (h.copy γ) (copy_poly γ poly) apart c.exp_nonneg pos).mono (by grw [le, ← Real.exp_add]; rfl)

theorem damps_zero (poly : f ∈ P.poly) : P.Damps A l 0 f := (Nearly.of_poly poly).damps poly (by simp) (by simp)

theorem Damps.fresh (h : P.Damps A l μ f) {k} (t : P.Tail A l (exp c) g) (apart : g ⫫ fresh fr k f) : P.Tail A l (exp (c - μ)) (g * fresh fr k f) := by
  obtain ⟨γ, e⟩ := exists_fresh_eq fr k f; rw [e] at apart ⊢; exact h γ t apart

theorem Damps.tail_tensorPow (h : P.Damps A l μ f) (pos : 0 ≤ l) (k : ℕ) : P.Tail A l (exp (-(μ * k))) (standardTensorPower fr k f) := by
  induction k with
  | zero => exact .one pos (by simp)
  | succ k i => exact (h.fresh i (tensorPower_apart_fresh fr le_rfl ..)).mono (Real.exp_le_exp.2 (by push_cast; linarith))

theorem exp_add_exp_le {a b c : ℝ} (h : a ≤ c - 1) (k : b ≤ c - 1) : exp a + exp b ≤ exp c := by
  grw [h, k, ← mul_two, ← one_add_one_eq_two, Real.add_one_le_exp, ← Real.exp_add, sub_add_cancel]

theorem Damps.high (h : P.Damps A l μ f) (poly : g ∈ P.poly) (pos : 0 ≤ l) (p : 0 ≤ μ) (k : ℕ) (m) :
    P.Tail A l (exp (k - μ * m)) (QuaternionForms.standardTensorPower fr k (f + g) - low fr f g k m) := by
  induction k generalizing m with
  | zero => rw [low]; split_ifs; exacts [by simpa using .zero (Real.exp_nonneg _), by simpa using .one pos (Real.one_le_exp (by nlinarith))]
  | succ k i =>
    have apart (m) (a : P.R) := sub_apart (tensorPower_apart_fresh fr (le_refl k) (f + g) a) (low_apart f g a le_rfl m)
    convert ((h.fresh (i (m - 1)) (apart ..)).add ((damps_zero poly).fresh (i m) (apart ..))).mono
      (exp_add_exp_le (c := (k + 1 : ℕ) - μ * m) (by push_cast; linarith) (by push_cast; linarith)) using 1
    rw [standardTensorPower_succ, low, fresh_add]; noncomm_ring

theorem Damps.low (h : P.Damps A l μ g) (poly : f ∈ P.poly) (pos : 0 ≤ l) (p : 0 ≤ μ) (k : ℕ) (m) : P.Tail A l (exp (k - μ * (k - m))) (low fr f g k m) := by
  induction k generalizing m with
  | zero => rw [Diagonal.low]; split_ifs; exacts [.one pos (Real.one_le_exp (by push_cast; nlinarith)), .zero (Real.exp_nonneg _)]
  | succ k i =>
    exact (((damps_zero poly).fresh (i (m - 1)) (low_apart _ _ _ le_rfl _)).add (h.fresh (i m) (low_apart _ _ _ le_rfl _))).mono
      (exp_add_exp_le (by push_cast; linarith) (by push_cast; linarith))

theorem Nearly.damps_of_small (h : P.Nearly A θ (exp (-μ - 1)) f) (poly : f ∈ P.poly) (pos : 0 < θ) (p : 0 ≤ μ) : P.Damps A ((μ + 1) / θ) μ f := by
  refine h.damps poly (by positivity) ?_
  grw [div_mul_cancel₀ _ pos.ne', sub_le_self 1 (Real.exp_nonneg _), one_mul]
  exact exp_add_exp_le le_rfl (by linarith)

end Pair

namespace Square
variable {S : Square L n} {f g a σ τ : S.R} {D D' : ℝ × ℝ} {k : ℕ} {u u' : ℕ → S.R}

theorem eventually_ne_zero₂ : ∀ᶠ k in late, k ≠ 0 := Nat.hyperfilter_le_atTop (eventually_ne_atTop 0)

theorem move_mem (h : f ∈ S.sec D) (J) : move J f ∈ S.sec D := let ⟨γ, e⟩ := exists_move_eq J f; e ▸ S.copy_mem γ h

theorem tensorPow_mem_sec (h : f ∈ S.sec D) (k) : standardTensorPower fr k f ∈ S.sec (k • D) := by
  induction k with
  | zero => simpa using S.one_mem
  | succ k i => exact succ_nsmul D k ▸ S.mul_mem i (move_mem h _)

theorem tensorPow_mem_poly (h : f ∈ S.poly) (k) : standardTensorPower fr k f ∈ S.poly := by
  induction k with
  | zero => exact S.poly.one_mem
  | succ k i => obtain ⟨γ, e⟩ := exists_fresh_eq fr k f; exact S.poly.mul_mem i (e ▸ Pair.copy_poly γ h)

theorem low_mem (h : f ∈ S.sec D) (h' : g ∈ S.sec D) (k m) : low fr f g k m ∈ S.sec (k • D) := by
  induction k generalizing m with
  | zero => rw [low]; split_ifs <;> simp [S.one_mem]
  | succ k i => exact succ_nsmul D k ▸ add_mem (S.mul_mem (i _) (move_mem h _)) (S.mul_mem (i _) (move_mem h' _))

theorem along_congr (h : ∀ᶠ k in late, u k = u' k) : ∀ᶠ κ in slow, along κ u = along κ u' :=
  (Model.eventually_slow (h.mono fun _ e => .of_forall fun _ => e)).mono fun _ h => UltraPower.mk_congr late (h.mono fun m e => congrArg (fun x => (UltraPower.mk_surjective late x).choose m) e)

theorem along_mem (h : ∀ᶠ k in late, u k ∈ S.sec D) : ∀ᶠ κ in slow, along κ u ∈ S.sec D := by
  classical
  filter_upwards [along_congr (u' := fun k => if u k ∈ S.sec D then u k else 0) (h.mono fun _ m => (ite_eq_left m).symm),
    S.lim_mem (D := D) (s := fun k => if u k ∈ S.sec D then u k else 0) fun _ => by split_ifs <;> simp [*]] with κ e m using e ▸ m

theorem nearly_root (h : S.Nearly A θ ε f) (ne : k ≠ 0) : S.Nearly A (θ / k) ε (UltraPower.map late (S.root k) f) := by
  simpa [Real.exp_neg, Real.exp_log (show (0 : ℝ) < k by positivity), inv_mul_eq_div] using h.flow (S.lifts_root ne)

theorem nearly_of_tail (pos : 0 < l) (h : ∀ k : ℕ, S.Tail A l (exp (c - l * θ * k)) (u k)) {δ} (p : 0 < δ) :
    ∀ᶠ k in late, S.Nearly A (θ - δ) δ (UltraPower.map late (S.root k) (u k)) := by
  have : Tendsto (fun k : ℕ => exp (c + -(l * δ * k))) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp <| tendsto_atBot_add_const_left _ _ <|
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  filter_upwards [eventually_ne_zero₂, Nat.hyperfilter_le_atTop (this.eventually_le_const p)] with k ne small
  exact (nearly_root (h k ((θ - δ) * k)) ne).mono (by simp [ne]) (le_trans (by rw [← Real.exp_add]; gcongr exp ?_; linarith) small)

theorem nearly_long (h : S.Nearly A θ ε a) (poly : a ∈ S.poly) (pos : 0 ≤ θ) (le : ε ≤ 1) (fr) (t : ℝ) :
    ∀ᶠ κ in slow, S.Nearly A (t * θ * (1 - ε)) 0 (along κ (S.term fr a t)) := Pair.Nearly.along fun δ p => by
  simp only [term, ← map_tensorPower]
  have q := sub_nonneg.2 le
  obtain ⟨l, pl, near⟩ : ∃ l > 0, t * θ * (1 - ε) - δ / 2 < t * θ * (1 - ε) / (1 + l * θ) :=
    ((ContinuousAt.tendsto (x := 0) (by fun_prop (disch := simp))).eventually_const_lt (by simpa)).exists_gt
  have damps : S.Damps A l (l * (θ * (1 - ε) / (1 + l * θ))) a := h.damps poly (by positivity) <| by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have : exp (-(l * θ)) ≤ (1 + l * θ)⁻¹ := by rw [Real.exp_neg]; gcongr; linarith [Real.add_one_le_exp (l * θ)]
    grw [this]; exact le_of_eq (by field_simp; ring)
  refine (nearly_of_tail (c := l * (θ * (1 - ε) / (1 + l * θ))) (θ := t * θ * (1 - ε) / (1 + l * θ)) pl
    (fun k => (damps.tail_tensorPow (fr := fr) pl.le ⌊t * k⌋₊).mono (Real.exp_le_exp.2 ?_)) (half_pos p)).mono fun _ h =>
      h.mono (θ' := t * θ * (1 - ε) - δ) (ε' := 0 + δ) (by linarith) (by linarith)
  grw [← Nat.sub_one_lt_floor]; exact le_of_eq (by ring)

theorem long_mem (h : a ∈ S.sec D) (fr) (t : ℕ) : ∀ᶠ κ in slow, along κ (S.term fr a t) ∈ S.sec (t • D) := along_mem <| eventually_ne_zero₂.mono fun k ne => by
  convert S.root_mem ne (tensorPow_mem_sec (fr := fr) h ⌊(t * k : ℝ)⌋₊) using 2
  · rw [← Nat.cast_mul, Nat.floor_natCast, mul_nsmul, ← Nat.cast_smul_eq_nsmul ℝ k, inv_smul_smul₀ (by simpa)]
  · exact (map_tensorPower ..).symm

variable (S) in
def shrink (κ : ℕ → ℕ) (u : ℕ → S.R) : S.R := along κ fun k => UltraPower.map late (S.root k) (u k)

theorem shrink_mem (h : ∀ k, u k ∈ S.sec (k • D)) : ∀ᶠ κ in slow, S.shrink κ u ∈ S.sec D := along_mem <| eventually_ne_zero₂.mono fun k ne => by
  simpa only [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 ne : (k : ℝ) ≠ 0)] using S.root_mem ne (h k)

theorem shrink_add (u u' : ℕ → S.R) : ∀ᶠ κ in slow, S.shrink κ (fun k => u k + u' k) = S.shrink κ u + S.shrink κ u' := by
  simp only [shrink, map_add]; exact Model.along_add ..

theorem shrink_mul (u u' : ℕ → S.R) : ∀ᶠ κ in slow, S.shrink κ (fun k => u k * u' k) = S.shrink κ u * S.shrink κ u' := by
  simp only [shrink, map_mul]; exact Model.along_mul ..

theorem shrink_nearly (pos : 0 < l) (h : ∀ k : ℕ, S.Tail A l (exp (-(l * θ * k))) (u k)) : ∀ᶠ κ in slow, S.Nearly A θ 0 (S.shrink κ u) :=
  Pair.Nearly.along fun δ p => by simpa only [zero_add] using nearly_of_tail (c := 0) pos (by simpa using h) p

theorem IsDenom.shrink (h : S.IsDenom D σ) (fr) (N : ℕ) : ∀ᶠ κ in slow, S.IsDenom (N • D) (S.shrink κ fun k => standardTensorPower fr (N * k) σ) := by
  obtain ⟨τ, poly, e⟩ := h.inv
  filter_upwards [shrink_mem (D := N • D) fun k => mul_nsmul D N k ▸ tensorPow_mem_sec (fr := fr) h.mem (N * k), shrink_mul (fun k => standardTensorPower fr (N * k) τ) fun k => standardTensorPower fr (N * k) σ,
    Model.along_const (1 : S.R), Pair.along_poly fun k => (S.lifts_root (k := max k 1) (by simp)).poly (tensorPow_mem_poly (fr := fr) poly (N * k)),
    along_congr (u := fun k => UltraPower.map late (S.root (max k 1)) (standardTensorPower fr (N * k) τ))
      (u' := fun k => UltraPower.map late (S.root k) (standardTensorPower fr (N * k) τ)) (eventually_ne_zero₂.mono fun k ne => by rw [max_eq_left (by omega)])] with κ m x y p z
  exact ⟨m, _, p, z ▸ x.symm.trans (by simpa only [← map_mul, e, map_one, Square.shrink])⟩

theorem exists_split (h : S.IsDenom D (f + g)) (m : f ∈ S.sec D) (pos : 0 < θ) (x : S.Nearly A θ (exp (-4 - 1)) f) (y : S.Nearly A' θ (exp (-4 - 1)) g) (θ' : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∃ f ∈ S.eqns A θ' (N • D), ∃ g ∈ S.eqns A' θ' (N • D), S.IsDenom (N • D) (f + g) := by
  have m' : g ∈ S.sec D := by simpa using sub_mem h.mem m
  have p : 0 < (4 + 1) / θ := by positivity
  obtain ⟨fr, -⟩ := exists_frame ()
  refine (tendsto_natCast_atTop_atTop.eventually_ge_atTop ((4 + 1) / θ * θ')).mono fun N large => ?_
  have lo (k) := mul_nsmul D N k ▸ low_mem (fr := fr) m m' (N * k) (N * k / 2)
  obtain ⟨κ, a, b, c, d, e, denom⟩ := ((shrink_mem fun k => sub_mem (mul_nsmul D N k ▸ tensorPow_mem_sec (fr := fr) h.mem (N * k)) (lo k)).and <|
    (shrink_nearly (θ := θ') p fun k => ((x.damps_of_small (S.poly_mem m) pos (by simp)).high (fr := fr) (S.poly_mem m') p.le (by simp) (N * k) (N * k / 2)).mono <|
      Real.exp_le_exp.2 (by grw [large]; push_cast; linarith)).and <| (shrink_mem lo).and <|
    (shrink_nearly (θ := θ') p fun k => ((y.damps_of_small (S.poly_mem m') pos (by simp)).low (fr := fr) (S.poly_mem m) p.le (by simp) (N * k) (N * k / 2)).mono <|
      Real.exp_le_exp.2 (by grw [large]; push_cast; linarith)).and <|
    (shrink_add (fun k => standardTensorPower fr (N * k) (f + g) - low fr f g (N * k) (N * k / 2)) fun k => low fr f g (N * k) (N * k / 2)).and (h.shrink fr N)).exists
  exact ⟨_, ⟨a, b⟩, _, ⟨c, d⟩, by simpa only [← e, sub_add_cancel]⟩

variable (S) in
structure IsMonomial (s : S.R) : Prop where
  scalar (γ : 𝔖) : γ • s = s
  root {k : ℕ} : k ≠ 0 → UltraPower.map late (S.root k) s ^ k = s

theorem IsMonomial.move (h : S.IsMonomial a) (J) : move J a = a := (exists_move_eq J a).choose_spec.trans (h.scalar _)
theorem IsMonomial.comm (h : S.IsMonomial a) (f : S.R) : Commute a f := (Apart.of_fixed h.scalar).comm
theorem IsMonomial.tensorPow_eq_pow (h : S.IsMonomial a) (k) : standardTensorPower fr k a = a ^ k := by induction k <;> simp [standardTensorPower_succ, QuaternionForms.fresh, h.move, pow_succ, *]

theorem IsMonomial.shrink (h : S.IsMonomial a) (N : ℕ) (u : ℕ → S.R) : ∀ᶠ κ in slow, S.shrink κ (fun k => a ^ (N * k) * u k) = a ^ N * S.shrink κ u := by
  filter_upwards [shrink_mul (fun k => a ^ (N * k)) u, Model.along_const (a ^ N), along_congr (u := fun k => UltraPower.map late (S.root k) (a ^ (N * k)))
    (u' := fun _ => a ^ N) (eventually_ne_zero₂.mono fun k ne => by rw [map_pow, pow_mul', h.root ne])] with κ x y z
  rw [x, Square.shrink, z, y]

theorem exists_trade {s s₀ : S.R} {D₀ D₁ : ℝ × ℝ} (mono : S.IsMonomial s) (mono₀ : S.IsMonomial s₀) (ms : s ∈ S.sec D₁) (m₀ : s₀ ∈ S.sec D₀) (h : S.IsDenom D σ)
    (m : g ∈ S.sec (D₁ + D - D₀)) (pos : 0 < θ) (pw : 0 < w) (x : S.Nearly A θ (exp (-(2 / w) - 1)) (s * σ - s₀ * g)) {N j : ℕ} (large : (2 / w + 1) / θ * θ' ≤ N)
    (le : j ≤ (1 - w) * N) : ∃ σ, S.IsDenom (N • D) σ ∧ ∃ b ∈ S.sec (N • (D₁ + D) - j • D₀), S.Nearly A θ' 0 (s ^ N * σ - s₀ ^ j * b) := by
  obtain ⟨fr, -⟩ := exists_frame ()
  have mg : s₀ * g ∈ S.sec (D₁ + D) := by simpa using S.mul_mem m₀ m
  have mf := sub_mem (S.mul_mem ms h.mem) mg
  have sum := sub_add_cancel (s * σ) (s₀ * g)
  generalize s * σ - s₀ * g = f at x mf sum
  have dvd (k : ℕ) : ∀ (j : ℕ) (r : ℝ), j ≤ k - r → ∃ b ∈ S.sec (k • (D₁ + D) - j • D₀), low fr f (s₀ * g) k r = s₀ ^ j * b := by
    induction k with
    | zero => exact fun
      | 0, r, _ => ⟨_, by simpa using low_mem (fr := fr) mf mg 0 r, (one_mul _).symm.trans (by rw [pow_zero])⟩
      | j + 1, r, l => ⟨0, zero_mem _, by rw [low, ite_eq_right (by push_cast at l; linarith [j.cast_nonneg (α := ℝ)]), mul_zero]⟩
    | succ k i =>
      rintro (_ | j) r l
      · exact ⟨_, by simpa using low_mem (fr := fr) mf mg (k + 1) r, (one_mul _).symm.trans (by rw [pow_zero])⟩
      obtain ⟨b, mb, e⟩ := i (j + 1) (r - 1) (by push_cast at l ⊢; linarith)
      obtain ⟨c, mc, e'⟩ := i j r (by push_cast at l; linarith)
      refine ⟨b * fresh fr k f + c * fresh fr k g, add_mem ?_ ?_, ?_⟩
      · convert S.mul_mem (s' := fresh fr k f) mb (move_mem mf _) using 2; module
      · convert S.mul_mem (s' := fresh fr k g) mc (move_mem m _) using 2; module
      · rw [low, e, e', fresh_mul, show fresh fr k s₀ = s₀ from mono₀.move _]; simp only [mul_add, mul_assoc, pow_succ, ← (mono₀.comm c).left_comm]
  choose b mb e using fun k => dvd (N * k) (j * k) (w * N * k) (by push_cast; grw [le]; linarith)
  have p : 0 < (2 / w + 1) / θ := by positivity
  obtain ⟨κ, a, b, c, d, e', denom⟩ := ((shrink_mem (u := b) (D := N • (D₁ + D) - j • D₀) fun k => by simpa only [mul_nsmul, nsmul_sub] using mb k).and <|
    (shrink_nearly (θ := θ') p fun k =>
      ((x.damps_of_small (S.poly_mem mf) pos (by positivity)).high (fr := fr) (S.poly_mem mg) p.le (by positivity) (N * k) (w * N * k)).mono <|
        Real.exp_le_exp.2 (by grw [large]; push_cast; field_simp; linarith)).and <|
    (shrink_add (fun k => standardTensorPower fr (N * k) (f + s₀ * g) - low fr f (s₀ * g) (N * k) (w * N * k)) fun k => low fr f (s₀ * g) (N * k) (w * N * k)).and <|
    (mono.shrink N fun k => standardTensorPower fr (N * k) σ).and <| (mono₀.shrink j b).and (h.shrink fr N)).exists
  refine ⟨_, denom, _, a, ?_⟩
  rw [eq_sub_of_add_eq c.symm] at b
  simpa only [sub_add_cancel, sum, map_mul, mono.tensorPow_eq_pow, e, d, e'] using b

end Square
end FormsAsCovers.Blur.Diagonal
