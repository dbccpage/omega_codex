import Gln.GaussianModel.RationalPoints.Construction.Reading.PencilProduct

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub MeasureTheory Topology
open Filter hiding mem_bot mem_top mem_map mem_comap mem_sup map comap pi ker
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] {ι κ U : Type} [Finite ι] [Finite κ] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U]
  {K : Lin} [Ranked K] [Module k K.M] [Linear k K]
  {W : FlatSheaf k U K} {x v : U} {A A' Y' Y : K.Sub ι} {B : K.Sub (_root_.Fin 2)} {c : k} {a a' e T : ℝ} {ψ : Z → ℝ}
open Rules

variable (S ψ) in
structure Balanced : Prop where
  divisor : S.Divisor ψ
  mass : mass ψ = 1
  comass : comass ψ = 1

variable (ψ) in
def drift : ℝ := ∫ z, ψ z * |Z.exp z - 1|

variable (S ψ) in
def selfPair : ℝ := ∫ z, ψ z * (2 * |(S.classOf ψ).eval z|)

theorem Balanced.drift_nonneg (h : Balanced S ψ) : 0 ≤ drift ψ := integral_nonneg fun z => mul_nonneg (h.1.2 z) (by positivity)
theorem Balanced.selfPair_nonneg (h : Balanced S ψ) : 0 ≤ selfPair S ψ := integral_nonneg fun z => mul_nonneg (h.1.2 z) (by positivity)

def FlatSheaf.Near (W : FlatSheaf k U K) (x v : U) (Y' Y : K.Sub ι) (e : ℝ) (ψ : Z → ℝ) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (X : K.Sub κ), W.Embeds Y' Y X ∧ ∫ z, ψ z * W.form X (Probe.shift z x + v) ≤ e

variable (W x v A B c) in
structure FlatSheaf.Crossed : Prop extends Acts c A B where
  rk_left : rk A = 1
  fin_left : W.Fin x A
  neutral_right : W.Neutral x B
  neutral_left : W.Neutral v A
  fin_right : W.Fin v B

variable [FiniteDimensional ℝ U]

theorem Balanced.integral_le (h : Balanced S ψ) (F : Form U) {δ : ℝ} (d : 0 ≤ δ) (p : 0 ≤ a) :
    ∫ z, (δ • ψ) z * (max (a * Z.exp z + 2 * |(δ • S.classOf ψ).eval z| + -a) 0 + F (Probe.shift z x + v)) ≤
      δ * (a * drift ψ + δ * selfPair S ψ + ∫ z, ψ z * F (Probe.shift z x + v)) := by
  have n z : 0 ≤ ψ z := h.1.2 z
  have i : Integrable fun z => ψ z * |Z.exp z - 1| := (h.1.profile.3.sub h.1.profile.2).abs.congr <| .of_forall fun z => by
    simp [← sub_one_mul, abs_of_nonneg (n z), mul_comm (ψ z)]
  have j : Integrable fun z => ψ z * (2 * |(S.classOf ψ).eval z|) :=
    ((Probe.integral_shift h.1.1 (Spectrum.N.τ ∘ₗ (star (S.classOf ψ)).ideal.subtype) ⟨_, Spectrum.N.self_mem_ideal _⟩).1.abs.const_mul 2).congr <|
      .of_forall fun z => by simp [abs_of_nonneg (n z), Spectrum.N.eval, mul_left_comm]
  have f := (F.integral x v h.1.1).1
  rw [drift, selfPair, ← integral_const_mul, ← integral_const_mul, ← integral_add (by fun_prop) (by fun_prop), ← integral_add (by fun_prop) f, ← integral_const_mul]
  have le z : max (a * Z.exp z + 2 * |(δ • S.classOf ψ).eval z| + -a) 0 ≤ a * |Z.exp z - 1| + δ * (2 * |(S.classOf ψ).eval z|) :=
    max_le (by simp [Spectrum.N.eval, abs_of_nonneg d]; nlinarith [le_abs_self (Z.exp z - 1)]) (by positivity)
  have g : Integrable fun z => ψ z * max (a * Z.exp z + 2 * |(δ • S.classOf ψ).eval z| + -a) 0 := by
    have := (δ • S.classOf ψ).continuous_eval
    refine ((i.const_mul a).add (j.const_mul δ)).mono' (h.1.profile.2.1.mul (Continuous.aestronglyMeasurable (by fun_prop))) (.of_forall fun z => ?_)
    have := n z
    grw [Real.norm_of_nonneg (by positivity), le]; dsimp; linarith
  refine integral_mono (((g.add f).const_mul δ).congr (.of_forall fun z => by dsimp; ring)) (by fun_prop) fun z => ?_
  have := n z
  dsimp; grw [le]; linarith

namespace FlatSheaf.Crossed
variable (h : W.Crossed x v A B c) (b : Balanced S ψ) (near : W.Near x v (B.right ι) (A.left _ ⊔ B.right ι) e ψ)
include h b near

theorem cut (G : W.Sections x (S.classOf ψ).ideal T) (p : 0 < a') (l : a' ≤ a) (u : a ≤ T) :
    let f a := T * (G.sheaf.ht (v, 0) (G.Ψ a (B.right ι)) - G.sheaf.ht (v, 0) (G.Ψ a (A.left _ ⊔ B.right ι)))
    let err := (a - a') * (a * drift ψ + (a - a') * selfPair S ψ + e)
    f a - f a' ≤ a * (W.h0 x ⊥ A a - W.h0 x ⊥ A a') - (a - a') * W.h0 x ⊥ A a' + err ∧
      (W.h0 x ⊥ A a' = 0 → T * G.sheaf.h0 (v, 0) (G.Ψ a (B.right ι)) (G.Ψ a (A.left _ ⊔ B.right ι)) (-a) ≤ err) := by
  obtain ⟨κ, _, X, emb, small⟩ := near
  obtain ⟨h, one, f, n, m, g⟩ := h
  have d := sub_nonneg.2 l
  let φ : (S.classOf ψ).ideal := ⟨(a - a') • S.classOf ψ, Submodule.smul_mem _ _ (Spectrum.N.self_mem_ideal _)⟩
  have key := G.cut (ψ := (a - a') • ψ) (φ := φ) (a := a) emb (Class.right _ n) (G.Ψ_width (Y := A.left _ ⊔ B.right ι) ▸ h.fin_Ψ G.1 f n le_rfl m g 0)
    ⟨b.1.1.smul _, smul_nonneg d b.1.2⟩ (S.classOf_smul b.1.1 _) (by simpa [mass_smul, b.mass]) u (-a)
  simp only [h.rk_sup, one, add_sub_cancel_right, one_mul, comass_smul, b.comass, mass_smul, b.mass, mul_one, sub_sub_cancel] at key
  have i := (b.integral_le (x := x) (v := v) (W.form X) d (p.le.trans l)).trans (mul_le_mul_of_nonneg_left (add_le_add_right small _) d)
  have r := h.rk_Ψ G.1 f n u
  have r' := h.rk_Ψ G.1 f n (l.trans u)
  refine ⟨?_, fun z => ?_⟩
  · have := mul_le_mul_of_nonneg_left (h.twist_le G.1 f n (l.trans u) m g φ) G.pos.le
    rw [← r, ← r']; dsimp only; linarith [key.1.trans i]
  · have e : G.Ψ a' (B.right ι) = G.Ψ a' (A.left _ ⊔ B.right ι) := eq_of_le_of_rk_le (G.Ψ_mono le_sup_right) (by nlinarith [G.pos])
    simpa only [← e, G.sheaf.h0_self (fin_Ψ_right G.1 n g φ), sub_zero] using key.2.trans i

theorem integral_le (flat : W.IsFlat) (h' : Acts c A' B) (sub : W.IsBundleQuotientAlong x A' A) (pos : 0 < T) (same : ∀ t ≤ T, W.h0 x ⊥ A' t = W.h0 x ⊥ A t) {M : ℝ → ℝ}
    (mono : Monotone M) (bound : ∀ t ≤ T, ∀ E, W.Fin v E → E ≤ A'.tens B → t * rk E - W.ht v E ≤ M t) (fin : W.Fin v A') :
    ∫ t in 0..T, W.h0 x ⊥ A t ≤ (∫ t in 0..T, M t) + T * (T * drift ψ + e) := by
  obtain ⟨G⟩ := flat.sections x (S.classOf ψ).ideal
  replace G := G.on T pos
  have ⟨acts, one, f, n, m, g⟩ := h
  have n' := W.fin_of_neutral n
  have mono' := W.h0_mono (W.isBundleQuotientAlong_bot f)
  let I (F : ℝ → ℝ) a := ∫ t in 0..a, F t
  have step {F : ℝ → ℝ} (m : Monotone F) {s t} (l : t ≤ s) : (s - t) * F t ≤ I F s - I F t ∧ I F s - I F t ≤ (s - t) * F s := by
    rw [intervalIntegral.integral_interval_sub_left m.intervalIntegrable m.intervalIntegrable]
    simp only [← smul_eq_mul, ← intervalIntegral.integral_const]
    exact ⟨intervalIntegral.integral_mono_on l (by simp) m.intervalIntegrable fun _ h => m h.1,
      intervalIntegral.integral_mono_on l m.intervalIntegrable (by simp) fun _ h => m h.2⟩
  let D a := T * (G.sheaf.ht (v, 0) (G.Ψ a (B.right ι)) - G.sheaf.ht (v, 0) (G.Ψ a (A.left _ ⊔ B.right ι)) - G.sheaf.ht (v, 0) (G.Ψ a (A.tens B)))
  let R a := I (W.h0 x ⊥ A) a - I M a - a * (T * drift ψ + e)
  have eq {t} (l : t ≤ T) : G.Ψ t (A'.tens B) = G.Ψ t (A.tens B) := eq_of_le_of_rk_le (G.Ψ_mono (tens_mono sub.3 le_rfl)) <| le_of_mul_le_mul_left (by
    rw [G.rk_Ψ (Class.tens _ f n') l, G.rk_Ψ (Class.tens _ sub.1 n') l, acts.h0_tens f n, h'.h0_tens sub.1 n, same t l]) pos
  have key a (i : a ∈ Set.Ioo 0 T) : R T ≤ a * W.ht v (B.right ι) + R a := by
    have := HarderNarasimhanLattice.le_of_increments (f := D + R) (m := fun t => M t + W.h0 x ⊥ A t + t * selfPair S ψ) i.2.le fun t s p l u => by
      have p := i.1.trans_le p
      have c := (h.cut b near G p l u).1
      have := G.peel (Class.tens _ sub.1 n') (Class.tens _ fin g) (eq u ▸ (acts.ht_Ψ_tens G.1 f n u m g).1) (bound s u) p.le l u
      rw [eq u, eq (l.trans u), h'.h0_tens sub.1 n, h'.h0_tens sub.1 n, same s u, same t (l.trans u)] at this
      dsimp only [Pi.add_apply, D, R] at c ⊢
      linarith [(step mono l).1, (step mono' l).2, mul_nonneg (sub_nonneg.2 l) (mul_nonneg (sub_nonneg.2 u) b.drift_nonneg)]
    have lay := G.ht_layer le_rfl i.1.le i.2.le (Class.right (κ := ι) _ g)
    rw [← G.Ψ_sup_eq le_rfl i.1.le i.2.le (Class.right _ n') (W.h1_of_nonneg (W.isBundleQuotientAlong_bot (Class.right _ n')) (Class.right _ n) le_rfl),
      G.T_of_nonpos le_rfl, pow_bot, sup_bot_eq] at lay
    dsimp only [Pi.add_apply, D] at this
    linarith [mul_le_mul_of_nonneg_left (acts.ht_Ψ_tens G.1 f n le_rfl m g).2 pos.le,
      mul_nonneg pos.le (G.sheaf.ht_nonneg (acts.ht_Ψ_tens G.1 f n i.2.le m g).1), mul_nonneg pos.le (G.sheaf.ht_nonneg (acts.fin_Ψ G.1 f n i.2.le m g 0))]
  have c₁ : Continuous (I M) := intervalIntegral.continuous_primitive (fun _ _ => mono.intervalIntegrable) 0
  have c₂ : Continuous (I (W.h0 x ⊥ A)) := intervalIntegral.continuous_primitive (fun _ _ => mono'.intervalIntegrable) 0
  have := ge_of_tendsto (Continuous.continuousWithinAt (f := fun a => a * W.ht v (B.right ι) + R a) (by fun_prop)) (eventually_of_mem (Ioo_mem_nhdsGT pos) key)
  simp [R, I] at this; linarith

theorem thin (flat : W.IsFlat) {t s : ℝ} (pos : 0 < t) (l : t < a) (low : W.h0 x ⊥ A t = 0) (high : W.ht x A ≤ s) (z : W.h0 v ⊥ (A.tens B) t = 0) :
    W.h1 v (B.right ι) (A.left _ ⊔ B.right ι) (-a) ≤ a * drift ψ + (a - t) * (selfPair S ψ + 1) + e + a * (s - t) / (a - t) := by
  obtain ⟨G⟩ := flat.sections x (S.classOf ψ).ideal
  replace G := G.on a (pos.trans l)
  have c := (h.cut b near G pos l.le le_rfl).2 low
  obtain ⟨h, one, f, n, m, g⟩ := h
  have m' := W.fin_of_neutral m
  have q : W.IsBundleQuotientAlong v (B.right ι) (A.left _ ⊔ B.right ι) := ⟨by in_class, by in_class, le_sup_right⟩
  have q' : G.sheaf.IsBundleQuotientAlong (v, 0) _ _ := ⟨fin_Ψ_right G.1 n g 0, h.fin_Ψ G.1 f n le_rfl m g 0, G.Ψ_mono le_sup_right⟩
  have nn := W.h1_sup_le (W.isBundleQuotientAlong_bot (Class.left _ m')) q.1 0
  rw [W.h1_of_nonneg (W.isBundleQuotientAlong_bot (Class.left _ m')) (Class.left _ m) le_rfl, bot_sup_eq] at nn
  have key := G.h1_le q q'.1 q'.2 (nn.antisymm (W.h1_nonneg q 0)) (neg_nonpos.2 G.pos.le) pos.le l.le le_rfl
  have r := h.rk_Ψ G.1 f n le_rfl
  have ex : a * exc (G.Ψ a (A.left _ ⊔ B.right ι)) (G.layer t a (B.right ι)) = W.h0 x ⊥ A a := by
    rw [← G.Ψ_sup_eq pos.le l.le le_rfl (Class.right _ n.1) (W.h1_of_nonneg (W.isBundleQuotientAlong_bot (Class.right _ n.1)) (Class.right _ n) pos.le), exc,
      ← sup_assoc, sup_of_le_left q'.3]
    linear_combination a * G.rk_Ψ_sup (Y := A.left _ ⊔ B.right ι) l.le - a * G.rk_Ψ_sup (Y := B.right ι) l.le + r - h.rk_Ψ G.1 f n l.le - low
  obtain ⟨fin, pen⟩ := h.ht_Ψ_tens G.1 f n le_rfl m g
  have peel := G.peel (s := t) (m := 0) (Class.tens _ f n.1) (Class.tens _ m' g) fin
    (fun E e i => by have := W.le_h0 (W.isBundleQuotientAlong_bot (Class.tens _ m' g)) e bot_le i t; simp [z] at this; linarith) pos.le l.le le_rfl
  rw [h.h0_tens f n, h.h0_tens f n, low] at peel
  rw [ex, h.rk_sup, one] at key
  have u := W.h0_le_add (W.isBundleQuotientAlong_bot f) l.le
  have w := W.le_h0 (W.isBundleQuotientAlong_bot f) f bot_le le_rfl a
  simp only [low, one, rk_bot, W.ht_bot] at u w
  rw [← sub_le_iff_le_add', le_div_iff₀ (sub_pos.2 l)]
  linarith [congr(a * $(G.sheaf.h0_sub_h1 q' (-a))), congr(a * $r), mul_le_mul_of_nonneg_left pen G.pos.le, mul_le_mul_of_nonneg_left u (sub_pos.2 l).le,
    mul_nonneg G.pos.le (G.sheaf.ht_nonneg (G.fin_Ψ_of_le fin l.le)), mul_le_mul_of_nonneg_left w G.pos.le, mul_le_mul_of_nonneg_left high G.pos.le]

end FlatSheaf.Crossed
end GaussianFoundations.Points.Construction
