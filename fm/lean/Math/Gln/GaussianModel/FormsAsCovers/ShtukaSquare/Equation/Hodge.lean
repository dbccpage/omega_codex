import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.ThetaOrder
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Generic
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Separation
namespace FormsAsCovers.Blur.Equation
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology MeasureTheory Diagonal Skoda
open QuaternionForms hiding red ulim Profile
open Hodge (height)
open Grand.Variety (late Consts)
open _root_.FormsAsCovers.Blur.True (thetas approx)
open scoped Blur.True Pointwise

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {a : Size n} [NeZero n] {S : Square L n} {𝓖 : Setting L n} {K : Type} [OpField K] [Consts K S.F]
  {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {X : AddChar V S.F₁} {γ φ φ' : ℕ → V} {j : S.F₁ →ₒ S.F} {t : ℝ} {P : Places S 𝓖} {c c' : P.Index → Chain n}
  {𝔾 : Subgroup (Label n)} {g g' : Label n}

variable (X) in
def multiples (Φ : Set (Exponent n)) : Set S.R₁ :=
  {s | ∃ (ψ : Exponent n) (m : ψ.val ∈ V), (∀ c : Chain n, ∃ φ ∈ Φ, c.val φ ≤ c.val ψ) ∧ UltraPower.diag late (X ⟨_, m⟩) = s}

variable (X) in
def SeesRemote : Prop := ∀ Φ ∈ criterion n, ∀ t : ℚ, 0 < t →
  ∃ σ ∈ S.sec₁ t, IsUnit σ ∧ ∃ β ∈ AddSubmonoid.closure (multiples X Φ * {s | s ∈ S.sec₁ t}), ‖σ - β‖ ≤ t

variable (X φ φ' t) in
noncomputable def mono : S.R := S.fst (power X φ t) * S.snd (power X φ' t)

theorem theta_mul_ratio : S.theta (t, t) * (ratio X φ S.y t * ratio X φ' S.x t) = mono X φ φ' t := by
  rw [Square.theta, (Apart.of_fixed (x := S.snd (S.Θ t)) fun g => by rw [← map_smul, S.Θ_scalar]).commute.mul_mul_mul_comm]
  simp only [ratio, AddChar.coe_mk, ← map_mul, ← mul_assoc (S.Θ t), ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul]; rfl

variable (a 𝓖 X γ 𝔾) in
structure IsTrue : Prop extends IsModular a 𝓖 X γ where
  halves : Halves a 𝔾
  criterion : ∀ Φ ∈ criterion n, ∀ ψ ∈ Φ, ψ.val ∈ V
  remote : SeesRemote X
  stable : ∀ g ∈ 𝔾, ∀ N, g.1 • (γ N).1 ∈ V
  root {k : ℕ} : k ≠ 0 → ∀ j ∈ [S.y, S.x], ∀ φ, S.root k (j (X φ)) = j (X ((k : ℚ)⁻¹ • φ))
  generate : ∀ t ≥ 0, ∀ D : ℝ × ℝ, 0 < D.1 → 0 < D.2 →
    S.G (S.Γ ((t, t) + D)) (⨆ φ : Bool → {φ : V // φ.1 ∈ thetas n}, S.im (mono X (fun _ => φ false) (fun _ => φ true) t) D) = 0
  closed {D : ℝ × ℝ} {s : S.R} : s ∈ S.poly → (∀ D', S.G (S.im s D') (S.Γ (D + D')) = 0) → s ∈ S.sec D
  act {g g' : Label n} : g ∈ 𝔾 → g' ∈ 𝔾 → ∃ f, S.Lifts f (Sht.act _ g.1) (Sht.act _ g'.1) ∧ (∀ D, Set.BijOn (UltraPower.map late f) (S.sec D) (S.sec D)) ∧
    (∀ b : Op _, Sht.consts _ n b.graph → ∀ j ∈ [S.y, S.x], f (j (S.fixed b)) = j (S.fixed b)) ∧
    ∀ φ ψ : V, (ψ.1 = g.1 • φ.1 → f (S.y (X φ)) = S.y (X ψ)) ∧ (ψ.1 = g'.1 • φ.1 → f (S.x (X φ)) = S.x (X ψ))

namespace IsTrue
variable (M : IsTrue a 𝓖 X γ 𝔾)
include M

theorem mono_fixed (σ : 𝔖) (φ φ' t) : σ • mono X φ φ' t = mono X φ φ' t := by simp only [mono, smul_mul', ← map_smul, M.fixed]

theorem mono_add (s t) : mono X φ φ' (s + t) = mono X φ φ' s * mono X φ φ' t := by
  simp only [mono, AddChar.map_add_eq_mul, map_mul]
  exact (Apart.of_fixed fun g => by rw [← map_smul, M.fixed]).commute.mul_mul_mul_comm ..

theorem root_mono {k : ℕ} (z : k ≠ 0) : UltraPower.map late (S.root k) (mono X φ φ' t) = mono X φ φ' ((k : ℝ)⁻¹ * t) := by
  have e (i) : approx (fun _ : Unit => (k : ℝ)⁻¹ * t) i () = (k : ℚ)⁻¹ * approx (fun _ : Unit => t) i () := by
    simpa [Pi.smul_def, Rat.smul_def] using congrFun (True.approx_smul (k : ℚ)⁻¹ (fun _ : Unit => t) i) ()
  simp only [mono, map_mul, power, AddChar.coe_mk, UltraPower.map_mk, M.root z S.y (by simp), M.root z S.x (by simp), e, mul_smul]

theorem mono_mem (m : ∀ i, (φ i).1 ∈ thetas n) (m' : ∀ i, (φ' i).1 ∈ thetas n) (p : 0 ≤ t) : mono X φ φ' t ∈ S.sec (t, t) := by
  simpa using! S.mul_mem (M.mem m t p).1 (M.mem m' t p).2

theorem isMonomial : Skoda.IsMonomial S (mono X φ φ' t) := by
  have pow (s) (k : ℕ) : mono X φ φ' s ^ k = mono X φ φ' (k * s) := by
    induction k with
    | zero => simp [mono]
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, add_one_mul, M.mono_add]
  exact ⟨(((power X φ).val_isUnit t).map S.fst).mul (((power X φ').val_isUnit t).map S.snd), fun σ => M.mono_fixed σ φ φ' t,
    fun z => by rw [M.root_mono z, pow, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 z)]⟩

theorem generated : Generated S := fun t p D x y => by
  refine bot_unique ((S.G.anti_right (iSup_le fun φ => ?_)).trans (M.generate t p D x y).le)
  exact le_biSup (S.im · D) ⟨M.mono_mem (fun _ => (φ false).2) (fun _ => (φ true).2) p, M.isMonomial⟩

variable (h : Facts S 𝓖 K)
include h

theorem ae_generic (side : j ∈ [S.y, S.x]) (chain : IsChainAt P j c) : ∀ᵐ x ∂P.μ, Hodge.IsGeneric (c x) := by
  obtain ⟨count, valid, key⟩ := (exists_generic_criterion n).choose_spec
  refine ((ae_ball_iff count).2 fun Φ m => ?_).mono fun x => key (c x)
  have this (x : P.Index) : ∃ w : ℝ, (∀ ψ ∈ Φ, w ≤ (c x).val ψ) ∧ (w ≤ 0 → ∃ ψ ∈ Φ, (c x).val ψ ≤ 0) := by
    obtain rfl | ne := Φ.eq_empty_or_nonempty
    · exact ⟨1, by simp⟩
    obtain ⟨ψ, k, l⟩ := Φ.exists_min_image (c x).val (valid Φ m).1 ne
    exact ⟨_, l, (⟨ψ, k, ·⟩)⟩
  choose w low top using this
  have key := ae_le_v_of h P (A := UltraPower.map late j '' multiples X Φ) (w := w) (D := 0) (Deg.of_sec S.one_mem).isFunction (by
    rintro _ ⟨_, ⟨ψ, mem, hull, rfl⟩, rfl⟩
    obtain ⟨s, e⟩ := M.ae_unit h side chain mem
    rw [UltraPower.map_diag]
    refine ⟨s.3, ?_⟩
    filter_upwards [e, s.ae_within h P] with x e k
    obtain ⟨φ, i, l⟩ := hull (c x)
    exact (EReal.coe_le_coe (((low x φ i).trans l).trans e.ge)).trans k.le) fun k => by
      obtain ⟨σ, mσ, u, β, span, near⟩ := M.remote Φ m (1 / (k + 1)) Nat.one_div_pos_of_nat
      have p : (0 : ℝ) ≤ 1 / (k + 1) := Nat.one_div_pos_of_nat.le
      rw [show ((1 / (k + 1) : ℚ) : ℝ) = 1 / (k + 1) by simp] at mσ span near
      generalize (1 / (k + 1) : ℝ) = t at p mσ span near ⊢
      obtain ⟨D, sec⟩ : ∃ D, ∀ s ∈ S.sec₁ t, S.theta D * UltraPower.map late j s ∈ S.sec (t, t) := by
        obtain rfl | rfl := List.mem_pair.1 side
        exacts [⟨(0, t), fun s m => by simpa using S.mul_mem (theta_mem (D := (0, t)) ⟨le_rfl, p⟩) m.1⟩,
          ⟨(t, 0), fun s m => by simpa using S.mul_mem (theta_mem (D := (t, 0)) ⟨p, le_rfl⟩) m.2⟩]
      simp only [theta_zero, one_mul, Set.image_id']
      refine ⟨_, sec σ mσ, (isUnit_theta D).mul (u.map _), S.theta D * UltraPower.map late j β, ?_, by rwa [← mul_sub, rank_unit_mul (isUnit_theta D), ← map_sub, OpHom.rank_map]⟩
      clear near
      induction span using AddSubmonoid.closure_induction with
      | zero => simp
      | add _ _ _ _ a b => rw [map_add, mul_add]; exact add_mem a b
      | mem _ k =>
        obtain ⟨a, i, b, m, rfl⟩ := k
        rw [map_mul, (commute_theta D _).left_comm]; exact AddSubmonoid.subset_closure (Set.mul_mem_mul (Set.mem_image_of_mem _ i) (sec b m))
  filter_upwards [key] with x l
  exact top x (EReal.coe_nonpos.1 (le_of_le_of_eq (b := v (P.val x 1)) l (by simp [P.one])))

theorem ae_mono (m : ∀ i, (φ i).1 ∈ thetas n) (m' : ∀ i, (φ' i).1 ∈ thetas n) (p : 0 ≤ t) (P : Places S 𝓖) :
    ∀ᵐ x ∂P.μ, HasOrder (ord P (ratio X φ S.y t) x + ord P (ratio X φ' S.x t) x) (P.val x (S.theta (-(t, t)) * mono X φ φ' t)) := by
  have s := (M.scalar_ratio (j := S.y) (by simp) m p).1; have s' := (M.scalar_ratio (j := S.x) (by simp) m' p).1
  filter_upwards [s.ae_mul h P s', (s.mul h s').ae_within h P] with x e k
  rwa [← theta_mul_ratio, theta_mul, neg_add_cancel, theta_zero, one_mul, ← e]

theorem poles (k : IsChainAt P S.y c) (k' : IsChainAt P S.x c') (p : 0 ≤ t) {s} (d : Deg S (t, t) s) :
    ∀ᵐ x ∂P.μ, (-(t * (a (c x) + a (c' x))) : ℝ) ≤ v (P.val x s) := by
  refine ae_le_v h P (A := .range fun φ : Bool → {φ : V // φ.1 ∈ thetas n} => S.theta (-(t, t)) * mono X (fun _ => φ false) (fun _ => φ true) t) (D := (t, t)) d.isFunction
    (Set.forall_mem_range.2 fun φ => ⟨isFunction_of_mem (M.mono_mem (fun _ => (φ _).2) (fun _ => (φ _).2) p), ?_⟩) fun r q => ?_
  · filter_upwards [M.ae_mono h (fun _ => (φ false).2) (fun _ => (φ true).2) p P, M.ae_theta h (by simp) k (M.ae_generic h (by simp) k) (φ false).2 p,
      M.ae_theta h (by simp) k' (M.ae_generic h (by simp) k') (φ true).2 p] with x o e e'
    exact (EReal.coe_le_coe (by linear_combination t * ((φ false).2.1.divisor_nonneg (c x) + (φ true).2.1.divisor_nonneg (c' x)) - e - e')).trans o.le
  simp only [← Set.range_comp, iSup_range, Function.comp_apply, theta_mul, add_neg_cancel, theta_zero, one_mul]
  exact S.G.zero_trans (S.G.eq_zero (im_le d)) (M.generate t p _ q q)

theorem exists_translate (m : g ∈ 𝔾) (m' : g' ∈ 𝔾) : ∃ φ φ' : ℕ → V, (∀ i, (φ i).1 = g.1 • (γ i).1 ∧ (φ' i).1 = g'.1 • (γ i).1) ∧ ∀ t ≥ 0, mono X φ φ' t ∈ S.sec (t, t) ∧
    ∀ {P : Places S 𝓖} {c c'}, IsChainAt P S.y c → IsChainAt P S.x c' → ∀ᵐ x ∂P.μ,
      HasOrder (t * (a (g.1⁻¹ • c x) + a (g'.1⁻¹ • c' x) - (a (c x) + a (c' x)))) (P.val x (S.theta (-(t, t)) * mono X φ φ' t)) := by
  have act (g : Label n) (i) : g.1 • (γ i).1 ∈ thetas n :=
    have m := M.mem_thetas i; ⟨m.1.act g.1, by simpa using m.2.1, by rw [Test.integral_act, g.2.2, one_smul, m.2.2]⟩
  let φ {g} (m : g ∈ 𝔾) (i) : V := ⟨_, M.stable g m i⟩
  refine ⟨φ m, φ m', fun i => ⟨rfl, rfl⟩, fun t p => ⟨M.mono_mem (act g) (act g') p, fun {P c c'} k k' => ?_⟩⟩
  filter_upwards [M.ae_mono h (φ := φ m) (φ' := φ m') (act g) (act g') p P, (M.ae_translate h (φ := φ m) (by simp) k (M.ae_generic h (by simp) k) g (fun _ => rfl) p).2,
    (M.ae_translate h (φ := φ m') (by simp) k' (M.ae_generic h (by simp) k') g' (fun _ => rfl) p).2] with x o e e'
  rwa [e, e', ← mul_add, sub_add_sub_comm] at o

theorem exists_divides {C : ℝ} (pC : 0 ≤ C) (mem : ∀ t ≥ 0, mono X φ φ' t ∈ S.sec (t, t)) (p : 0 < t)
    (order : ∀ P : Places S 𝓖, ∀ᵐ x ∂P.μ, ∃ s ≤ 2 * t * (C * heights h a P x), HasOrder s (P.val x (S.theta (-(2 * t, 2 * t)) * mono X φ φ' (2 * t)))) :
    mono X φ φ' (-t) * S.theta ((3 + 6 * C) * t, (3 + 6 * C) * t) ∈ S.sec (-(t, t) + ((3 + 6 * C) * t, (3 + 6 * C) * t)) := by
  let 𝔞 (θ D) := {f | ∃ r ≥ 0, θ * (2 * t) ≤ r ∧ ∃ s ∈ S.sec (-(r, r) + D), mono X φ φ' r * s = f}
  have filt : IsFiltration S 𝔞 := ⟨fun _ _ _ ⟨r, p, _, s, m, e⟩ => by simpa only [add_neg_cancel_left, e] using! S.mul_mem (mem r p) m,
    fun _ s m => ⟨0, le_rfl, by simp, s, by simpa [Prod.mk_zero_zero], by simp [mono]⟩, fun _ l _ ⟨r, p, k, e⟩ => ⟨r, p, le_trans (by gcongr) k, e⟩, by
      rintro θ θ' D D' _ _ ⟨r, p, l, s, m, rfl⟩ ⟨r', p', l', s', m', rfl⟩
      exact ⟨r + r', by positivity, by linarith, _, by rw [← Prod.mk_add_mk, neg_add, add_add_add_comm]; exact S.mul_mem m m',
        by rw [M.mono_add, (Apart.of_fixed (M.mono_fixed · φ φ' r')).commute.mul_mul_mul_comm]⟩, by
      rintro k θ D _ z ⟨r, p, l, s, m, rfl⟩
      exact ⟨(k : ℝ)⁻¹ * r, by positivity, by grw [mul_assoc, l], _, by simpa using S.root_mem z m, by rw [map_mul, M.root_mono z]⟩⟩
  obtain ⟨e, pe, eq⟩ : ∃ e ≥ 0, e = 4 * t * C := ⟨_, by positivity, rfl⟩
  have has {s} (m : s ∈ S.sec (e, e)) : mono X φ φ' (2 * t) * s ∈ 𝔞 1 ((2 * t, 2 * t) + (e, e)) := ⟨2 * t, by positivity, by simp, s, by rwa [neg_add_cancel_left], rfl⟩
  have pos : 0 < 2 * t + e := by positivity
  have key := h.decides.monomial filt (D := (2 * t, 2 * t) + (e, e)) pos pos
    ⟨_, has (theta_mem ⟨pe, pe⟩), (((AddChar.val_isUnit ..).map _).mul ((AddChar.val_isUnit ..).map _)).mul (isUnit_theta _)⟩ (theta_mem ⟨pos.le, pos.le⟩) (isMonomial_theta h _)
    (fun P w _ low => by
      obtain ⟨T, fin, sub, halves⟩ := M.halves _ one_half_pos
      have k := isChainAt h P S.y; have k' := isChainAt h P S.x
      have step (g) (m : g ∈ T) : ∀ᵐ x ∂P.μ, w x ≤ 2 * t * (C * heights h a P x) +
          e * (a (g.1⁻¹ • chain h P S.y (by simp) x) + a (g.1⁻¹ • chain h P S.x (by simp) x) - heights h a P x) := by
        obtain ⟨ψ, ψ', -, o⟩ := M.exists_translate h (sub m) (sub m)
        filter_upwards [order P, (o e pe).2 k k', low 1 zero_le_one _ (by rw [one_smul]; exact has (o e pe).1),
          P.mul (isFunction_of_mem (mem (2 * t) (by positivity))) (isFunction_of_mem (o e pe).1)] with x ⟨s, l, o₁⟩ o₂ low mul
        rw [one_smul, neg_add, theta_add, (commute_theta _ _).mul_mul_mul_comm, mul, one_mul] at low
        refine le_trans (not_lt.1 fun lt => one_ne_zero (((o₁.mul o₂).rks_eq_one le_rfl).symm.trans (rks_eq_zero_of_le low lt))) (add_le_add l le_rfl)
      filter_upwards [fin.eventually_all.2 step, M.ae_generic h (by simp) k, M.ae_generic h (by simp) k'] with x step gen gen'
      obtain ⟨g, m, l, l'⟩ := halves _ _ gen gen'
      have k := step g m
      rw [heights, eq] at k
      rw [← theta_add, neg_add_cancel, theta_zero, P.one, mean_one]; linear_combination k + 4 * t * C * (l + l')) one_half_pos
  rw [← theta_add, show (1 / 2 : ℝ) • ((2 * t, 2 * t) + (e, e)) + ((2 * t, 2 * t) + (e, e)) = ((3 + 6 * C) * t, (3 + 6 * C) * t) by simp [eq]; ring,
    show (1 + 1 / 2 : ℝ) • ((2 * t, 2 * t) + (e, e)) = ((3 + 6 * C) * t, (3 + 6 * C) * t) by simp [eq]; ring] at key
  generalize ((3 + 6 * C) * t, (3 + 6 * C) * t) = D at key
  refine M.closed (mul_mem (mul_mem (Pair.fst_mem _) (Pair.snd_mem _)) (theta_poly _)) fun D' => ?_
  rw [im_eq, ← map_act]
  refine S.G.zero_trans (bot_unique ((S.G.map_le ..).trans (key D').le)) (S.G.eq_zero ?_)
  simp only [Submodule.map_iSup, iSup_le_iff]
  rintro _ ⟨r, -, l, s, m, rfl⟩
  rw [im_eq, map_act, ← mul_assoc, ← M.mono_add]
  exact im_le (by convert S.mul_mem (mem (-t + r) (by linarith)) m using 2; ext <;> simp <;> ring)

theorem isHodge : IsHodge S 𝓖 a 𝔾 := by
  refine ⟨M.halves, M.ae_generic h, fun k k' t p s => M.poles h k k' p, fun {g g'} m m' => ?_⟩
  obtain ⟨φ, φ', eq, o⟩ := M.exists_translate h m m'
  obtain ⟨f, lifts, bij, const, scalars⟩ := M.act m m'
  have theta (t) : UltraPower.map late f (S.theta (t, t)) = mono X φ φ' t := by
    simp only [Square.theta, M.theta, mono, map_mul, power, AddChar.coe_mk, UltraPower.map_mk]
    congr 2 <;> funext i
    exacts [(scalars ..).1 ((congrArg _ (eq i).1).trans (smul_comm g.1 (_ : ℝ) _).symm), (scalars ..).2 ((congrArg _ (eq i).2).trans (smul_comm g'.1 (_ : ℝ) _).symm)]
  have deg {t s} (d : Deg S (t, t) s) : mono X φ φ' t * UltraPower.map late f s ∈ S.sec (t, t) := by rw [← theta, ← map_mul]; exact (bij _).1 d
  refine ⟨f, fun t => S.theta (-(t, t)) * mono X φ φ' t, lifts, { const := fun b k j side => ⟨b, k, j, side, (const b k j side).symm⟩, onto := (bij 0).2.2, degree := ?_ },
    fun σ t => by simp [M.mono_fixed], fun t => (isUnit_theta _).mul (theta t ▸ (isUnit_theta _).map _),
    fun p d => by rw [Deg, mul_assoc, theta_mul, add_neg_cancel, theta_zero, one_mul]; exact deg d, fun k k' t p => (o t p).2 k k'⟩
  have grow (g : Label n) : ∀ᶠ C in atTop, ∀ c : Chain n, Hodge.IsGeneric c → a (g.1⁻¹ • c) ≤ C * a c := by
    obtain ⟨C, l⟩ := Hodge.exists_height_smul_le (n := n) a.exp g.1⁻¹
    obtain ⟨κ, -, le⟩ := a.exists_le
    exact (eventually_ge_atTop (κ * |C|)).mono fun _ k c gen => (le g gen (abs_nonneg C) ((l c (gen.hasHeight a.ne_zero)).2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Hodge.height_nonneg ..)))).trans (mul_le_mul_of_nonneg_right k (a.nonneg _))
  obtain ⟨C, pC, l, l'⟩ := ((eventually_ge_atTop 0).and ((grow g).and (grow g'))).exists
  refine ⟨3 + 6 * C, by positivity, fun t p s d => ?_⟩
  obtain rfl | p := eq_or_lt_of_le p
  · simpa [mono, Prod.mk_zero_zero] using deg d
  have key := S.mul_mem (M.exists_divides h pC (fun t p => (o t p).1) p fun P => by
    have k := isChainAt h P S.y; have k' := isChainAt h P S.x
    filter_upwards [(o (2 * t) (by positivity)).2 k k', M.ae_generic h (by simp) k, M.ae_generic h (by simp) k'] with x o gen gen'
    have pos := heights_nonneg h a P x
    exact ⟨_, by rw [heights] at pos ⊢; linear_combination 2 * t * (l _ gen + l' _ gen' + pos), o⟩) (deg d)
  rwa [neg_add_cancel_comm, (commute_theta _ _).mul_mul_mul_comm, ← M.mono_add, neg_add_cancel, show mono X φ φ' 0 = 1 by simp [mono], one_mul] at key

theorem hasSeparation (flows : HasFlows S) (frames : HasFrames S 𝓖) (ratios : S.HasRatios) (k : ℕ) (e : a.exp = k) : ∃ β ∈ 𝓝 1, ∀ θ > 0, S.HasSeparation 𝔾 k θ β :=
  e ▸ exists_hasSeparation h flows (M.isHodge h) frames M.generated ratios

end IsTrue
end FormsAsCovers.Blur.Equation
