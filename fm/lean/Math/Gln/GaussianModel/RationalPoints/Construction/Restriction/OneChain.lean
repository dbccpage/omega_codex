import Gln.GaussianModel.RationalPoints.Construction.Restriction.Ensemble
import Gln.GaussianModel.RationalPoints.Construction.Instability.BogomolovInequality
import Gln.GaussianModel.RationalPoints.Construction.Instability.Sublinearity

noncomputable section
namespace GaussianFoundations.Points.Construction.Cut
open Filter Topology MeasureTheory Mixture SlopeInstability
open Finset (range)
open scoped NNReal ENNReal RealInnerProductSpace
variable {Z : Flow} {S : Zeros.Spectrum Z} {U U' α D E : Type*} [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] [FiniteDimensional ℝ U]
  [AddCommGroup U'] [Module ℝ U'] [ShiftRightModule S U'] [FiniteDimensional ℝ U'] [Lattice α] [BoundedOrder α] [RankLattice α] [AddCommGroup E] [Module ℝ E]
  {X : Directions D E} {V : DegreeData α X} {χ : D → D → ℝ} {n : Form U} {P : Mixture U}

def Caps (C : α → Prop) (d : α → ℝ) (a b : α) (m : ℝ → ℝ) : Prop := ∀ s x, C x → a ≤ x → x ≤ b → d x - d a + s * (rk x - rk a) ≤ m s

theorem exists_caps {C : α → Prop} {d : α → ℝ} {a b : α} {γ : ℝ} (ha : C a) (hb : C b) (l : a ≤ b) (bdd : ∃ K, ∀ x, C x → d x ≤ K)
    (e : (rk b - rk a) * γ = d b - d a) (f : pieceInstability C d a b ≠ ∞) : ∃ m, Caps C d a b m ∧ Variance (rk b - rk a) γ (pieceInstability C d a b).toReal m := by
  obtain ⟨K, bdd⟩ := bdd
  have r := sub_nonneg.2 (rk_mono l)
  have fin (u) : above C d a b u ≠ ∞ := ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := K - d a + |u| * (rk b - rk a))) <| iSup₂_le fun x h =>
    ENNReal.ofReal_le_ofReal (by nlinarith [bdd x h.1, rk_mono h.2.1, rk_mono h.2.2, neg_le_abs u, abs_nonneg u])
  have mono : Monotone fun s => (above C d a b (-s)).toReal := fun _ _ k => ENNReal.toReal_mono (fin _) (antitone_above (neg_le_neg k))
  refine ⟨_, fun s x h k k' => (ENNReal.ofReal_le_iff_le_toReal (fin _)).1 (le_iSup₂_of_le x ⟨h, k, k'⟩ (by simp)), mono, fun {B} p => ?_⟩
  let g (u) := gain C (tilt d u) a b (max (tilt d u a) (tilt d u b))
  have split (s) : above C d a b (-(s - γ)) = g (γ - s) + .ofReal ((rk b - rk a) * max s 0) := by
    have : tilt d (γ - s) b - tilt d (γ - s) a = (rk b - rk a) * s := by unfold tilt; linarith
    rw [neg_sub, above_eq_gain]; unfold g
    obtain p | p := le_total 0 s
    · have k : tilt d (γ - s) a ≤ tilt d (γ - s) b := by nlinarith
      rw [gain_eq_add hb l le_rfl k, this, max_eq_right k, max_eq_left p]
    · rw [max_eq_left (by nlinarith)]; simp [p]
  have i : IntervalIntegrable (fun s => (above C d a b (-(s - γ))).toReal) volume (-B) B := Monotone.intervalIntegrable fun _ _ _ => mono (by gcongr)
  have j {u v : ℝ} := (continuous_id'.max (continuous_const (y := (0 : ℝ)))).intervalIntegrable (μ := volume) u v
  have ramp : ∫ s in -B..B, max s 0 = B ^ 2 / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) j j, intervalIntegral.integral_congr (a := 0) (g := fun a => a) fun a m => max_eq_left (Set.uIcc_of_le p ▸ m).1,
      intervalIntegral.integral_congr (b := 0) (g := fun _ => 0) fun a m => max_eq_right (Set.uIcc_of_le (neg_nonpos.2 p) ▸ m).2]; simp
  have key : 2 * ‖∫ s in -B..B, ((above C d a b (-(s - γ))).toReal - (rk b - rk a) * max s 0)‖ₑ ≤ pieceInstability C d a b := by
    grw [intervalIntegral.integral_of_le (neg_le_self p), enorm_integral_le_lintegral_enorm, setLIntegral_le_lintegral, pieceInstability, ← lintegral_sub_left_eq_self g γ]
    gcongr with s
    have := ENNReal.add_ne_top.1 (split s ▸ fin _)
    rw [split, ENNReal.toReal_add this.1 this.2, ENNReal.toReal_ofReal (by positivity), add_sub_cancel_right, Real.enorm_toReal this.1]
  have := ENNReal.toReal_mono f key
  grw [ENNReal.toReal_mul, toReal_enorm, ← Real.le_norm_self, intervalIntegral.integral_sub i (j.const_mul _), intervalIntegral.integral_const_mul, ramp, ENNReal.toReal_ofNat] at this
  linarith

variable (U V χ) in
structure Probed where
  dir : U → D
  form : E →ₗ[ℝ] Form U
  law : α → α → U → Measure ℝ
  h0 : α → α → U → ℝ → ℝ
  ev_eq (x g) : X.ev (dir x) g = form g x
  mixed_eq (x v g) : X.mixed (dir x) (dir v) g g = ‖(form g).kappa x v‖ ^ 2
  below (v) : ∃ f : Form U, ∀ x, f x ≤ χ (dir x) v
  slopes {a b} : V.Fin a → V.Fin b → a ≤ b → Slopes (rk b - rk a) (form (V.deg b - V.deg a)) (h0 a b)
  isLaw {a b} : V.Fin a → V.Fin b → a ≤ b → ∀ x, IsFiniteMeasure (law a b x) ∧ (law a b x).real .univ = rk b - rk a ∧ Integrable (fun σ => σ) (law a b x) ∧
    ∫ σ, σ ∂law a b x = form (V.deg b - V.deg a) x ∧ ∀ u, h0 a b x u = ∫ σ, max (σ + u) 0 ∂law a b x
  tendsto {y : ℕ → Chain V.Fin} {c} : V.Tends y atTop c → ∀ j x u, Tendsto (fun i => h0 (y i j) (y i (j + 1)) x u) atTop (𝓝 (h0 (c j) (c (j + 1)) x u))
  sections {P : Mixture D} (c : Chain V.Fin) : P.Positive X.forms → (∀ j, Bounded V.Fin (V.along (X.mix P)) (c j)) → ∃ K : ℕ → ℝ, ∀ (x v) {w : ℝ≥0} {P' : Mixture D}, 0 < w →
    P'.Positive X.forms → X.mix P = X.mix (w • dirac (dir v) + P') → ∃ k : ℕ → ℝ, w * χ (dir x) (dir v) + P'.eval (χ (dir x)) ≤ ∑ j ∈ range c.n, k j ∧ ∀ j {m m'},
      Caps V.Fin (V.along (X.mix P)) (c j) (c (j + 1)) m → Caps V.Fin (V.along (X.mix P')) (c j) (c (j + 1)) m' →
      let g := V.chern c j
      let h := h0 (c j) (c (j + 1))
      ∃ Q, Sections h x v w m m' Q ∧ ∀ a t, Q a t ≤ K j * h x a ∧
        c.rank j * (a * X.mix P g - w * (2 * ⟪(form g).kappa x v, t⟫ + ‖t‖ ^ 2) + P'.eval fun u => X.mixed (dir x) u g g) + k j -
          K j * (h x a - c.rank j * (a + form g x)) ≤ Q a t

namespace Probed
variable (A : Probed U V χ) (c : Chain V.Fin)

@[simps dir form law] def comap (f : ShiftEquivariantMap U' U) : Probed U' V χ where
  dir x := A.dir (f x)
  form := Form.comap f ∘ₗ A.form
  law a b x := A.law a b (f x)
  h0 a b x := A.h0 a b (f x)
  ev_eq _ := A.ev_eq _
  mixed_eq := by simp [A.mixed_eq]
  below v := (A.below v).imp' (Form.comap f) fun _ h _ => h _
  slopes a b l := have s := A.slopes a b l
    ⟨fun _ => s.exists_subgradient _, fun _ => s.mono _, fun _ => s.anti _, fun _ => s.nonneg _, fun _ => s.ge _, by simp [s.scale], s.bdd.imp' (Form.comap f) fun _ h _ => h _,
      fun x v _ k => by simpa using s.continuous (f x) (f v) k⟩
  isLaw a b l _ := A.isLaw a b l _
  tendsto t j _ := A.tendsto t j _
  sections c p b := (A.sections c p b).imp fun K h x v w P' o p e => (h (f x) (f v) o p e).imp fun k h => ⟨h.1, fun j m m' a b => (h.2 j a b).imp fun Q h =>
    ⟨⟨h.1.peel, by simpa only [cost, map_add, f.map_shift] using h.1.cut⟩, by simpa using h.2⟩⟩

def centred : U → ℝ → ℝ := ∑ j ∈ range c.n, fun x a => A.h0 (c j) (c (j + 1)) x (a - A.form (V.chern c j) x)

def var (x : U) : ℝ := ∑ j ∈ range c.n, ∫ σ, (σ - A.form (V.chern c j) x) ^ 2 ∂A.law (c j) (c (j + 1)) x

def instability (P : Mixture U) : ℝ := V.instability c (X.mix (.map A.dir P))

def disc (x v : U) : ℝ := V.disc c χ (A.dir x) (A.dir v)

theorem piece (j) : Slopes (c.rank j) (c.rank j • A.form (V.chern c j)) (A.h0 (c j) (c (j + 1))) := by
  rw [← map_smul, V.smul_chern]; exact A.slopes (c.mem _) (c.mem _) (c.monotone j.le_succ)

theorem chernForm_dir_eq (x v g) : X.ch (A.dir x) (A.dir v) g = (A.form g).ch x v := by rw [Directions.ch, A.ev_eq, A.ev_eq, A.mixed_eq, Form.chernForm_apply]

theorem mix_eq (C : Choices n P) {x} (e : n x = 1) (T : Mixture D) : X.mix (.map A.dir P + T) = X.mix (C.c • dirac (A.dir (-x)) + (.map A.dir (C.rest x) + T)) := by
  ext g; simpa [X.mix_apply, A.ev_eq, ← add_assoc] using agree_iff.1 (C.agree e) (A.form g)

variable {c}

theorem restricts (C : Choices n P) {T : Mixture D} (pos : T.Positive X.forms) (f : V.FiniteMeanSquareSlope c)
    (b : ∀ j, Bounded V.Fin (V.along (X.mix (.map A.dir P + T))) (c j)) : Restricts n C.ψ (rk (⊤ : α)) (A.centred c) fun x =>
      (C.c * A.disc c x (-x) + (.map A.dir (C.rest x) + T : Mixture D).eval (V.disc c χ (A.dir x)) +
        (V.instability c (X.mix (.map A.dir P + T)) + V.instability c (X.mix (.map A.dir (C.rest x) + T))) / (C.c * C.θ)) / (C.c * C.θ) := by
  have : Nonempty D := ⟨A.dir 0⟩
  obtain ⟨K, h⟩ := A.sections c (pos.add_left _) b
  choose! k sum h using fun x (e : n x = 1) => h x (-x) C.pos (pos.add_left _) (A.mix_eq C e T)
  have mix := fun x e => A.mix_eq C (x := x) e T
  generalize (.map A.dir P + T : Mixture D) = Q at *
  obtain ⟨Q', e⟩ : ∃ Q' : U → Mixture D, ∀ x, .map A.dir (C.rest x) + T = Q' x := ⟨_, fun _ => rfl⟩
  simp only [e] at sum h mix ⊢
  let I (Q j) := (pieceInstability V.Fin (V.along (X.mix Q)) (c j) (c (j + 1))).toReal
  have fin (Q) := V.centred_chern c _ ▸ V.instability_eq (f.mix Q)
  have caps (Q j) (m : j ∈ range c.n) := exists_caps (c.mem _) (c.mem _) (c.monotone j.le_succ) (V.isDegree_mix Q).bdd (V.mul_chern c (X.mix Q) j)
    (ENNReal.sum_ne_top.1 (fin Q).1 j m)
  let Δ (j x) := c.rank j * (C.c * X.ch (A.dir x) (A.dir (-x)) (V.chern c j) + (Q' x).eval (X.ch (A.dir x) · (V.chern c j))) - k x j
  rw [← c.sum_rank]
  refine (Restricts.sum (ε := fun j x => (Δ j x + (I Q j + I (Q' x) j) / (C.c * C.θ)) / (C.c * C.θ)) C.divisor.nonneg C.posDef fun j m => ?_).weaken fun x e => ?_
  · have s := A.piece c j
    obtain ⟨g, top⟩ := s.bdd
    obtain ⟨B, l⟩ := exists_form_le C.posDef g
    obtain ⟨B', l'⟩ := exists_form_le C.posDef (A.form (V.chern c j))
    have := c.rank_nonneg j
    refine ⟨fun x _ _ _ => s.mono x (by gcongr), fun x _ _ k => by linarith [s.anti x (sub_le_sub_right k (A.form (V.chern c j) x))], fun _ _ => s.nonneg ..,
      fun x a => (s.ge ..).trans_eq' (by rw [Form.smul_apply]; ring), by simp [← mul_sub, s.scale], ⟨B + c.rank j * B', fun x e => ?_⟩, s.integrable_centred C.divisor,
      C.divisor.nonneg, C.posDef, (K j + |X.mix Q (V.chern c j)|) / (C.c * C.θ), fun x e b p => ?_⟩
    · grw [sub_eq_add_neg, s.le_add, top, le_abs_self (g x), l, abs_neg, l', e, mul_one, mul_one]
    obtain ⟨M, a, v⟩ := caps Q j m
    obtain ⟨M', a', v'⟩ := caps (Q' x) j m
    obtain ⟨q, sec, ends⟩ := h x e j a a'
    have γ : X.mix Q (V.chern c j) = C.c * A.form (V.chern c j) x + X.mix (Q' x) (V.chern c j) := by simp [mix x e, A.ev_eq]
    refine sec.integral_le s C.posDef C.pos C.share C.divisor C.mass C.comass (C.near x e) C.small v (by rwa [γ, add_sub_cancel_left]) (fun a t => (ends a t).1)
      (fun a t => (ends a t).2.trans_eq' ?_) p
    simp only [Δ, Directions.ch, eval_fun_sub, eval_const_mul, ← X.mix_apply, A.mixed_eq, A.ev_eq, Form.apply_neg, γ, norm_add_sq_real, real_inner_comm t]; ring
  · simp only [Finset.sum_apply, ← Finset.sum_div, Finset.sum_add_distrib, (fin _).2, ENNReal.toReal_sum (ENNReal.sum_ne_top.1 (fin _).1)]
    have := C.share.1
    gcongr (?_ + _) / _
    grw [Finset.sum_sub_distrib, ← sum x e]
    change (V.mean c fun g => C.c * X.ch (A.dir x) (A.dir (-x)) g + (Q' x).eval (X.ch (A.dir x) · g)) - _ ≤ _
    unfold disc DegreeData.disc
    rw [V.mean_add, V.mean_const_mul, V.mean_eval, eval_fun_sub]; linarith

end Probed
end GaussianFoundations.Points.Construction.Cut
