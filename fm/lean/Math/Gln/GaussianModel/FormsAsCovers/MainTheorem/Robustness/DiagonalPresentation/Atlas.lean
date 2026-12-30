import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.DiagonalDirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.GeneratingSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.DiagonalGenerators

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Slow
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.Diagonal FormsAsCovers.Blur.Image Square
open QuaternionForms hiding red ulim img
open Grand.Variety (ev od late norm_hom)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal NNReal
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground IsScalar Tower termwise_const)
open scoped FormsAsCovers.Blur.True

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M}
  [NeZero (2 * frank n - 2)] {γ : ℕ → V} {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
set_option quotPrecheck false in
local notation "𝕂" => Op (ground 𝓖).k.lin
local notation "𝔽" => Op (Sht (matrices L) n)
set_option maxHeartbeats 800000
open Layer (idealInDegree img gens deg)
open Ambient (self)

variable {k l j : ℕ} {D e t T : ℚ}
local notation "Sec" => Graded.sec (sections M.X.Lim)
local notation "𝕐" => M.X.geometry.toSpace

variable (M mem) in
def powers : Powers M.X.Lim := ⟨(Diagonal.mono M).compAddMonoidHom ((smulAddHom ℚ V).flip (γ 0)), fun _ => isScalar_mono _, (Layer.mono_sec · (mem 0))⟩

variable (Q mem) in
structure Diagram (k l : ℕ) (r ε : ℝ≥0∞) extends Scheme M.X.Lim k l where
  (T τ : ℚ)
  (U A : Set (Label n))
  (θ η : ℝ)
  𝔣 : Set ((ℚ × ℚ) × (𝕊).R)
  𝓣 : Set ℚ
  (s s' : M.X.Lim)
  order : 0 < w ∧ 2 * w < ω ∧ ω ≤ τ ∧ 0 ≤ T ∧ T + ω ≤ τ
  finite : 𝔣.Finite
  sub : ∀ p ∈ 𝔣, p.2 ∈ (𝕊).graded.sec p.1 ∧ Lies (odd '' .range odd) p.2
  span : (𝕊).space₂.excess (deep 𝕊 A θ) (Layer.gens 𝔣) ((τ + 2 * ω : ℚ), (7 * τ + 1 : ℚ)) ≤ r * ε
  upper {t T T' : ℚ} : t ∈ Set.Icc ω (τ + 2 * ω) → T ∈ Set.Icc ω (τ + ω) → t + T ≤ T' + 6 * ω → (𝕊).space₂.excess {(0, 1)} (deep 𝕊 A θ) (t, T) ≤ r * ((𝕐).G ((𝕐).Γ T') ⊥ + ε)
  lower {E : ℝ × ℝ} {σ : (𝕊).R} {T : ℚ} : (𝕊).IsDenom E σ → ω ≤ T → r * (𝕐).G ((𝕐).Γ T) ⊥ ≤ (𝕊).space₂.excess {(E, σ)} (Layer.gens 𝔣) (E + (((ω - 2 * w : ℚ) : ℝ), (T : ℝ)))
  near {E : ℝ × ℝ} {f : (𝕊).R} : f ∈ (𝕊).sec E → (𝕊).Nearly U θ η f → (l + l' + 1 : ℕ) * (𝕊).space₂.excess {(E, f)} (deep 𝕊 A θ) ((τ + 2 * ω : ℚ), (7 * τ + 1 : ℚ)) ≤ r * ε
  inside : (𝕊).space₂.excess (.range fun i => ((eqs.deg i, eqs.deg' i), eqn Q mem (eqs.q i) (eqs.c i))) (deep 𝕊 A θ) ((τ + 2 * ω : ℚ), (7 * τ + 1 : ℚ)) ≤ r * ε
  den : s ∈ Sec w ∧ s * s' ∈ Sec (2 * w) ∧ IsUnit (s * s') ∧ Lies (even '' .range even)ᶜ (s * s')
  first : row.σ ∈ Sec w ∧ (∀ i, row.p i ∈ Sec (T + w)) ∧ HasNearlyEqualRatios Q mem U θ η T w s row.σ row.q row.p
  second : ∀ t ∈ 𝓣, t ∈ Set.Icc ω (τ + 2 * ω) ∧ (lifts t).σ ∈ Sec w ∧ (∀ i, (lifts t).p i ∈ Sec (t - ω + w)) ∧ HasNearlyEqualRatios Q mem U θ η (t - ω) (2 * w) (s * s') (lifts t).σ (lifts t).q (lifts t).p
  factor : ∀ t ∈ 𝓣, ∀ i, ∃ q ∈ Sec (t - ω + w), (lifts t).q i = s * q ∧ ∀ n, q ⫫ ev (ev (row.p n))
  grid {n : ℕ} : n * ω ∈ Set.Icc ω (τ + 2 * ω) → n * ω ∈ 𝓣
  fills : ∀ t ∈ 𝓣, ∀ T ∈ 𝓣, (𝕐).G ((𝕐).Γ (t - ω + T : ℚ)) (⨆ i, (𝕐).im (shared ((lifts t).p i)) (T - w : ℚ)) ≤ ε
  fill : l' * (𝕐).G ((𝕐).Γ (T + ω : ℚ)) (⨆ i, (𝕐).im (shared (row.p i)) (ω - w : ℚ)) ≤ ε
  step {T T' : ℚ} : T ≤ τ → T' ∈ Set.Icc (T - ω) T → (𝕐).G ((𝕐).Γ T) ⊥ ≤ (𝕐).G ((𝕐).Γ T') ⊥ + ε

theorem model_lies {μ : ScaledLengthModel M.X} {a b s Z} (m : s ∈ μ.𝓡.sec (b - a)) (h : Lies Z s) : Lies (even '' Z ∪ .range odd) (μ.π a b s).1 :=
  let ⟨_, _, k⟩ := μ.is.lies; (k m h).mono (by gcongr; simp)

theorem Extension.has_row {μ : ScaledLengthModel M.X} (φ : Extension Q mem μ) (P : Stencil M.X.Lim k) (m : ∀ r i, od (P.q r i) ∈ μ.𝓡.sec (P.deg r)) (r) :
    φ.Has (P.deg r) (P.deg' r) (eqn Q mem (P.q r) (P.c r)) (P.row μ.π · r) :=
  .sum fun i => ((φ.has_fst (m r i)).right (s := od (ev (P.c r i))) (Image.move_mem _ (Image.move_mem _ (P.mem' r i)))).congr fun _ => rfl

namespace Diagram
variable {r ε : ℝ≥0∞} (X : Diagram Q mem k l r ε) (μ : ScaledLengthModel M.X)

structure Fits : Prop where
  top : X.τ + 2 * X.ω ≤ μ.τ
  powers : ∀ t ≥ 0, powers M mem t ∈ μ.𝓡.sec t
  mem : ∀ s ∈ ({X.s, X.s * X.s'} ∪ .range X.row.q) ∪ (.range (Function.uncurry X.eqs.q) ∪ .range (Function.uncurry fun t => (X.lifts t).q) : Set M.X.Lim), ∀ D, s ∈ Sec D → od s ∈ μ.𝓡.sec D
  factor : ∀ t ∈ X.𝓣, ∀ i, ∃ q, od q ∈ μ.𝓡.sec (t - X.ω + X.w) ∧ (X.lifts t).q i = X.s * q ∧ ∀ n, q ⫫ ev (ev (X.row.p n))

theorem eventually_fits : ∀ᶠ μ in scaledLengthModels M.X, X.Fits μ := by
  have has {s D} (m : s ∈ Sec D) := scaledLengthModels_ring (X := M.X) (Graded.eventually_mem m)
  refine ((scaledLengthModels_top _).and (.and (eventually_countable_forall.2 fun t => eventually_imp_distrib_left.2 fun p => Graded.eventually_mem ((Slow.powers M mem).mem (t := t) p))
    (.and ?_ ?_) |> scaledLengthModels_ring (p := fun 𝓡 => (∀ t ≥ 0, Slow.powers M mem t ∈ 𝓡.sec t) ∧
      (∀ s ∈ ({X.s, X.s * X.s'} ∪ .range X.row.q) ∪ (.range (Function.uncurry X.eqs.q) ∪ .range (Function.uncurry fun t => (X.lifts t).q) : Set M.X.Lim), ∀ D, s ∈ Sec D → od s ∈ 𝓡.sec D) ∧
      ∀ t ∈ X.𝓣, ∀ i, ∃ q, od q ∈ 𝓡.sec (t - X.ω + X.w) ∧ (X.lifts t).q i = X.s * q ∧ ∀ n, q ⫫ ev (ev (X.row.p n))))).mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · exact (eventually_countable_ball (by simp [Set.countable_range])).2 fun s _ => eventually_countable_forall.2 fun D => eventually_imp_distrib_left.2 fun m =>
      Graded.eventually_mem (Image.move_mem odd m)
  exact eventually_countable_forall.2 fun t => eventually_imp_distrib_left.2 fun m => eventually_all.2 fun i => let ⟨q, m, h⟩ := X.factor t m i
    (Graded.eventually_mem (𝓐 := sections _) (Image.move_mem odd m)).mono fun _ m => ⟨q, m, h⟩

variable {X μ} (h : X.Fits μ) {φ : Extension Q mem μ} (sub : X.𝔣 ⊆ φ.𝓢.all) (scale : .ofReal (μ.ν / M.X.tower.v) * r = (j + 1 : ℝ≥0∞)⁻¹)

variable (X μ) in
abbrev lat (t : ℚ) (x : M.X.Lim) (e T : ℚ) := (self 𝕐).lat (Slow.powers M mem) (self 𝕐).Γ (μ.π t (X.τ + 2 * X.ω) (Slow.powers M mem (X.τ + 2 * X.ω - t)) * x * Slow.powers M mem (-e)) T

variable (X φ) in
abbrev null := Ambient.null (Slow.powers M mem) 𝕐 (img true φ.Φ (X.τ + 2 * X.ω) X.𝔣) (7 * X.τ + 1)

include h sub scale

theorem small {ι : Type} {D e : ι → ℚ} {f : ι → _} {x : ι → _} (has : ∀ i, φ.Has (D i) (e i) (f i) (x i)) (a : t ≤ X.τ + 2 * X.ω) (b : T ≤ 7 * X.τ + 1)
    (le : (𝕊).space₂.excess (.range fun i => ((D i, e i), f i)) (deep 𝕊 X.A X.θ) ((X.τ + 2 * X.ω : ℚ), (7 * X.τ + 1 : ℚ)) ≤ r * ε) :
    (𝕐).G (⨆ i, X.lat μ t (x i t) (e i) (T - e i)) (X.null φ) ≤ (ε + ε) / (j + 1) := by
  have := Extension.lat_le (Slow.powers M mem) (κ := Empty) (D' := 0) (e' := 0) (g := 0) (y := 0) has nofun sub h.top (h.powers _ (sub_nonneg.2 a)) b X.span fun u m _ => (excess_high m).trans le
  rwa [iSup_of_empty (ι := Empty), bot_sup_eq, ← mul_add, ← mul_assoc, scale, ← ENNReal.div_eq_inv_mul] at this

theorem thin {N : ℕ} {f : Fin N → _} {x : Fin N → _} (few : N ≤ l + X.l' + 1) (has : ∀ i, φ.Has D e (f i) (x i)) (near : ∀ i, (𝕊).Nearly X.U X.θ X.η (f i)) (a : t ≤ X.τ + 2 * X.ω)
    (b : T + e ≤ 7 * X.τ + 1) : (𝕐).G (⨆ i, X.lat μ t (x i t) e T) (X.null φ) ≤ (ε + ε) / (j + 1) := by
  rw [← add_sub_cancel_right T e]
  refine small h sub scale has a b ((excess_range ..).trans ((Finset.sum_le_card_nsmul _ _ (r * ε / (l + X.l' + 1 : ℕ)) fun i _ => ?_).trans ?_))
  · rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]; have m := φ.is.le (D, e) (has i).1; exact X.near (E := (D, e)) m (near i)
  · grw [Finset.card_fin, nsmul_eq_mul, few, ENNReal.mul_div_le]

theorem coker {ι : Type} {D e : ι → ℚ} {f : ι → _} {x : ι → _} {δ} (has : ∀ i, φ.Has (D i) (e i) (f i) (x i)) (a : t ≤ X.τ + 2 * X.ω) (b : T ≤ 7 * X.τ + 1)
    (le : (𝕊).space₂.excess {(0, 1)} ((.range fun i => ((D i, e i), f i)) ∪ deep 𝕊 X.A X.θ) (t, T) ≤ r * δ) :
    (𝕐).G ((self 𝕐).lat (Slow.powers M mem) (self 𝕐).Γ (μ.π t (X.τ + 2 * X.ω) (Slow.powers M mem (X.τ + 2 * X.ω - t))) T) ((⨆ i, X.lat μ t (x i t) (e i) (T - e i)) ⊔ X.null φ) ≤
      (δ + ε) / (j + 1) := by
  have := Extension.lat_le (Slow.powers M mem) (δ := r * δ) (fun _ : Unit => φ.has_one) has sub h.top (h.powers _ (sub_nonneg.2 a)) b X.span fun u m c => (excess_low m c).trans (by
    rwa [Set.range_const, Rat.cast_zero])
  rwa [iSup_const, ← mul_add, ← mul_assoc, scale, ← ENNReal.div_eq_inv_mul, neg_zero, AddChar.map_zero_eq_one, mul_one, sub_zero, ← Subring.coe_mul,
    ← μ.is.isRep.mul (h.powers _ (sub_nonneg.2 a)) (by simpa using μ.𝓡.one_mem), mul_one] at this

theorem pair {f g x y} (one : φ.Has D e f x) (two : φ.Has D e g y) (a : t ≤ X.τ + 2 * X.ω) (b : T ≤ 7 * X.τ + 1)
    (le : (𝕊).space₂.excess {(((D : ℝ), (e : ℝ)), f)} ({(((D : ℝ), (e : ℝ)), g)} ∪ deep 𝕊 X.A X.θ) (t, T) ≤ r * ε) :
    (𝕐).G (X.lat μ t (x t) e (T - e)) (X.lat μ t (y t) e (T - e) ⊔ X.null φ) ≤ (ε + ε) / (j + 1) := by
  have := Extension.lat_le (Slow.powers M mem) (δ := r * ε) (D := fun _ : Unit => D) (e := fun _ => e) (D' := fun _ : Unit => D) (e' := fun _ => e)
    (f := fun _ => f) (g := fun _ => g) (x := fun _ => x) (y := fun _ => y) (fun _ : Unit => one) (fun _ : Unit => two) sub h.top (h.powers _ (sub_nonneg.2 a)) b X.span fun u m c =>
    (excess_low m c).trans (by simpa only [Set.range_const] using le)
  rwa [iSup_const, iSup_const, ← mul_add, ← mul_assoc, scale, ← ENNReal.div_eq_inv_mul] at this

theorem exists_atlas : ∃ C L kills chart, let Z : Atlas M.X.Lim k l j := ⟨X.toScheme, C, Slow.powers M mem, μ.𝓡, μ.π, X.T, X.τ, 7 * X.τ + 1, img true φ.Φ (X.τ + 2 * X.ω) X.𝔣, L, X.s, X.s',
    μ.is.isRep, h.powers _, X.order, kills, chart⟩; Z.Good 𝕐 X.𝓣 (ε + ε) ∧ Lies aside L := by
  obtain ⟨_, _, _, _, _⟩ := X.order
  let ϑ := Slow.powers M mem
  have ms := h.mem _ (by simp) _ X.den.2.1
  have mu : ϑ (X.τ + 2 * X.ω - X.ω) * od (X.s * X.s') ∈ μ.𝓡.sec (X.τ + 2 * X.ω - (X.ω - 2 * X.w)) := by rw [← sub_add]; exact μ.𝓡.mul_mem (h.powers _ (by linarith)) ms
  obtain ⟨E, L, units, const, lies, corner, basis, kills⟩ := exists_projection (j := j) (𝔞 := img true φ.Φ (X.τ + 2 * X.ω) X.𝔣) (X.finite.image _)
    (fun p m => ⟨Layer.img_mem φ.is sub p m, by
      obtain ⟨p, m, rfl⟩ := m; obtain ⟨_, -, k⟩ := φ.is.lies
      exact (k (by rw [sub_sub_cancel]; exact sub m) (X.sub p m).2).mono (by rintro _ (⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩ | ⟨s, -, rfl⟩) <;> simp [aside])⟩) (μ.π ..).2
    ((model_lies mu (lies_mul (.of_fixed (ϑ.scalar _).2) (lies_move odd X.den.2.2.2))).mono (by rintro _ (⟨_, ⟨s, m, rfl⟩, rfl⟩ | ⟨s, rfl⟩); simpa [aside] using m; simp [aside])) <|
    (eventually_ge_atTop X.ω).mono fun T l => by
      have len := Extension.len (κ := Empty) (D' := 0) (e' := 0) (g := 0) (y := 0) (fun _ : Unit => φ.has_fst mu) nofun sub h.top T
      rw [iSup_const, iSup_of_empty, bot_sup_eq, Set.range_const, Set.range_eq_empty, Set.empty_union, sub_sub_cancel, sub_zero] at len
      rw [len, ENNReal.div_eq_inv_mul, ← scale, mul_assoc]
      exact mul_le_mul_right ((X.lower (E := ((X.τ + 2 * X.ω - (X.ω - 2 * X.w) : ℚ), 0)) (IsDenom.fst (Q.mem_sec₁ mem (μ.is.le _ mu)) ((ϑ.scalar _).1.mul (X.den.2.2.1.map od))) l).trans_eq (by
        rw [Prod.mk_add_mk, ← Rat.cast_add, sub_add_cancel, zero_add, Rat.cast_zero])) _
  refine ⟨⟨E, units, const, fun t => if t ≤ X.τ then ϑ (t - X.ω) * (L * μ.π t (X.τ + 2 * X.ω) (ϑ (X.τ + 2 * X.ω - t))) else 0, fun t => ?_, fun t => ?_, 0, 0, 0, by simp⟩, L,
    fun p m => ⟨Layer.img_mem φ.is sub p m, kills p m⟩, fun l => ite_eq_left l, ?_⟩
  · split_ifs with l
    exacts [lies_mul (.of_fixed (ϑ.scalar _).2) (lies_mul lies ((model_lies (Z := ∅) (h.powers _ (by linarith)) (.of_fixed (ϑ.scalar _).2)).mono (by simp [aside, Set.range_subset_iff]))),
      .of_fixed smul_zero]
  · rw [mul_ite, mul_zero, ← (ϑ.comm ..).left_comm, ← mul_assoc (E 0 0), corner]
  intro Z
  have close {N D v σ} {r : ProportionalRows M.X.Lim N} (few : N ≤ l + X.l' + 1) (p : D ∈ Set.Icc 0 (X.τ + X.ω)) (a : od σ ∈ μ.𝓡.sec v) (b : ∀ i D, r.q i ∈ Sec D → od (r.q i) ∈ μ.𝓡.sec D)
      (c : r.σ ∈ Sec X.w ∧ (∀ i, r.p i ∈ Sec (D + X.w)) ∧ HasNearlyEqualRatios Q mem X.U X.θ X.η D v σ r.σ r.q r.p) : Z.Close 𝕐 D v σ r ((ε + ε) / (j + 1)) := by
    have sec {s D} (m : s ∈ Sec D) : od (ev (ev s)) ∈ Sec D := Image.move_mem _ (Image.move_mem _ (Image.move_mem _ m))
    refine ⟨p.1, ⟨a, Image.move_mem _ (sec c.1)⟩, fun i => ⟨b i _ (c.2.2 i).1, Image.move_mem _ (sec (c.2.1 i))⟩, fun {t T} x (y : T ≤ X.τ + 2 * X.ω) => ?_⟩
    have := thin h sub scale (T := T) few (fun i => ((φ.has_fst (b i _ (c.2.2 i).1)).right (Graded.mul_mem _ (ϑ.mem p.1) (sec c.1))).sub
      ((φ.has_fst (μ.𝓡.mul_mem (h.powers _ p.1) a)).right (sec (c.2.1 i)))) (fun i => (congrArg _ ?_).mp ((c.2.2 i).2.move odd)) x (by linarith [p.2])
    · rwa [zero_add, map_mul ev, (ϑ.scalar _).ev_eq] at this
    have key {R R₂ : Type} [OpField R] [OpField R₂] (y x : R →ₒ R₂) {t} (c : IsScalar t) (q σ τ p) :
      od (y q * x (t * τ) - y (t * σ) * x p) = y (od q) * x (t * od τ) - y (t * od σ) * x (od p) := by simp only [map_sub, map_mul od, ← Variety.map_oddEmbedding, c.odd_eq_self]
    exact key (R := M.X.Lim) (𝕊).fst (𝕊).snd (ϑ.scalar D) ..
  have mq (r i) := h.mem _ (.inr (.inl ⟨(r, i), rfl⟩)) _ (X.eqs.mem r i)
  refine ⟨⟨fun {t} l => ⟨M.X.tower.Γ_eq_bot fun p => (p ()).not_ge (Rat.cast_nonpos.2 l), norm_eq_zero.1 ((μ.is.rank (by linarith [h.top])).trans ?_)⟩, ?_,
    close (by omega) ⟨X.order.2.2.2.1, by linarith⟩ (h.mem X.s (by simp) _ X.den.1) (fun i => h.mem (X.row.q i) (by simp)) X.first, fun t m => close (N := X.l') (by omega)
      ⟨sub_nonneg.2 (X.second t m).1.1, by linarith [(X.second t m).1.2]⟩ ms (fun i => h.mem _ (.inr (.inr ⟨(t, i), rfl⟩))) (X.second t m).2, fun t m i => ?_, X.grid,
    fun t a T b => le_add_right (X.fills t a T b), le_add_right X.fill, fun {t T T'} a b c => ?_, fun {T T'} a b => le_add_right ?_, fun m z => ((model_lies m (Variety.lies_ev _)).apart
      (lies_move even (Variety.lies_range_odd_oddEmbedding _)) (Set.disjoint_right.2 (by simp))).commute, mq, fun {t} (l : t ≤ X.τ) => by
      have := small h sub scale (t := t) (x := fun r t => X.eqs.row μ.π t r) (φ.has_row X.eqs mq) (by linarith) (T := X.ω) (by linarith) X.inside
      exact this⟩, lies⟩
  · rw [max_eq_right (Rat.cast_nonpos.2 l), zero_pow (NeZero.ne _), mul_zero]
  · rwa [Atlas.basis, Atlas.up, Z.mul (h.powers (X.τ + 2 * X.ω - X.ω) (by linarith)) ms rfl (sub_sub_cancel ..).symm]
  · obtain ⟨q, m, e, apart⟩ := h.factor t m i
    refine ⟨_, m, (congrArg od e).trans (map_mul ..), fun m n => ?_⟩
    obtain ⟨S, a, b⟩ := apart n
    exact ((model_lies m (lies_mul (.of_fixed (ϑ.scalar _).2) (lies_move odd a))).apart (lies_move even (lies_move odd b))
      (Set.disjoint_right.2 (by rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩; simpa using m))).commute
  · have := coker h sub scale (ι := Empty) (D := 0) (e := 0) (f := 0) (x := 0) (T := T) nofun a.2 (b.2.trans (by change X.τ + X.ω ≤ _; linarith))
      (by rw [Set.range_eq_empty, Set.empty_union]; exact X.upper a b c)
    rwa [iSup_of_empty, bot_sup_eq, add_assoc] at this
  have len (T : ℚ) : (𝕐).G (Z.lat 𝕐 1 T) ⊥ = (𝕐).G ((𝕐).Γ T) ⊥ := M.X.tower.Rk_map (isUnit_one.mul (ϑ.scalar _).1) _
  exact (near_symm (N := ⊥) ((𝕐).G.eq_zero (le_sup_of_le_left (by simpa only [mul_one] using (self 𝕐).lat_le ϑ (x := 1) (one_mem _) b.2))).le
    ((len T).trans_le ((X.step a b).trans_eq (congrArg (· + ε) (len T').symm))) ((len T').trans_ne ((𝕐).finite _))).trans' (by rw [sup_bot_eq]) |>.trans_eq (add_zero _)

end Diagram
end FormsAsCovers.Summit.Robustness.Slow
