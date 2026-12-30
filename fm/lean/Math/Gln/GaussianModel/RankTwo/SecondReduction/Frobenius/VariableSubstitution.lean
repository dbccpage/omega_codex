import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.AuxiliaryVariables
import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.ShiftSubstitution

noncomputable section
namespace RankTwoForms.Integers.Frobenius.Setting
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Legs.Exact Polynomial
open scoped Kronecker
open Fintype (card)

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] {W : AllFields τ L} {S : Setting Ω W} {w : Width τ} {b a : Fld} {x : ℝ} {ξ η : S.J → Fld[X][X]}

variable (S ξ) in
structure Variable : Prop where
  linear (j) : ∃ (s : Fld) (g : _), ξ j = s • X + Polynomial.C g
  tame : ∀ᶠ j in S.𝒰, Tame (S.q j) 1 (ξ j)

variable (S) in
abbrev zeta (j) := Frobenius.zeta (S.q j) (S.t j)

theorem Variable.zeta : S.Variable S.zeta :=
  ⟨fun j => ⟨(S.t j)⁻¹, -((S.t j)⁻¹ • X ^ (S.q j).1), by simp [Frobenius.zeta, ← smul_C, sub_eq_add_neg]⟩, .of_forall fun j => .zeta (S.q_div_t j)⟩

theorem Variable.neg (h : S.Variable ξ) : S.Variable fun j => -ξ j :=
  ⟨fun j => let ⟨s, g, e⟩ := h.1 j; ⟨-s, -g, by simp [e, add_comm]⟩, h.2.mono fun _ h => by simpa using h.smul (neg_mem (one_mem _))⟩

theorem Variable.C {g : S.J → Fld[X]} (h : ∀ᶠ j in S.𝒰, g j ∈ intPolys (S.q j)) : S.Variable fun j => Polynomial.C (g j) :=
  ⟨fun j => ⟨0, g j, by simp⟩, h.mono fun _ => .C⟩

theorem Variable.fermat (a) : S.Variable fun j => Polynomial.C (fermat (S.q j) (S.t j) a) := .C ((S.eventually_mem_integers_ultrafilter a).mono fun j => fermat_mem (S.q_div_t j))

theorem exists_poles_le {D : τ → ℕ} (s : Short D) : ∃ c > (0 : ℝ), ∀ j, ∀ᶠ i in τ.𝒰, let B := thinBandParameters S.M (S.n j) i
    ((B.n * B.n + (D i + 1) * B.loss : ℕ) : ℝ) ≤ c * S.κ j * τ.N i * B.n := by
  obtain ⟨c, l⟩ := (S.linear.short.add (s.add (.const 1))).mul 2
  refine ⟨c + 1, by positivity, fun j => (l.and (thin S.M (S.n j))).mono fun i ⟨l, h⟩ => ?_⟩
  have := (h.poles (D i + 1)).trans (Nat.mul_le_mul_right _ (l.trans (Nat.mul_le_mul_right _ c.le_succ)))
  dsimp only; rw [mul_comm _ (S.κ j), mul_assoc, mul_assoc, κ, le_inv_mul_iff₀ h.cast_pos, ← mul_assoc]; exact_mod_cast this

namespace Rig
variable (G : S.Rig) (F : S.Plain fun i => Fin (w i)) [w.Linear]

theorem size_le {α : τ → Type} [∀ i, Fintype (α i)] (n) :
    ∃ C : ℕ, ∀ᶠ i in τ.𝒰, card (α i) * S.M i ^ 2 ≤ C * card ((α i × Fin (thinBandParameters S.M n i).n) × Fin (thinBandParameters S.M n i).e) :=
  (bands S.M n).wide.elim fun c h => ⟨c ^ 2, h.mono fun i h => by
    simp only [Fintype.card_prod, Fintype.card_fin]; grw [h, Band.n_eq, ← le_add_self]; exact le_of_eq (by ring)⟩

theorem formula_subst {p : ℕ} [Above p] (𝓦 : Words S.Mq p) (n) {s : Fld} (hb : b ∈ integralSubring₃ p) (ha : a ∈ integralSubring₃ p) (hs : s ∈ integralSubring₃ p) (hx : x ∈ Set.Icc 0 (3 / 4)) :
    𝓦.Formula (fun i => card (Fin (w i)) * S.M i ^ 2) fun j i => (thinBandParameters S.M n i).lift (S.room n b a x j i) (subst (w i) (s • X)) := by
  have short := Width.Linear.short (Q := w)
  have e (i) (u v : Fin (w i)) (k : ℕ) : subst _ (s • X : Fld[X]) u v * X ^ k = monomial (v - u + k) (subst _ s u v) := by
    simp [subst, ← C_mul_X_pow_eq_monomial, smul_eq_C_mul]; ring
  obtain ⟨c, l⟩ := exists_nat_gt (w.scale / S.M.scale)
  have le := eventually_lt w.ratio_scale (Width.ratio_mul _ c S.M.ratio_scale) ((div_lt_iff₀ S.scale_pos).1 l)
  refine (𝓦.formula_mat S.Λ (bands S.M n) hb ha hx (K := fun i => w i + (thinBandParameters S.M n i).n)
    (F := fun i => .of fun (u : Fin (w i)) (v : Fin (w i) × Fin (thinBandParameters S.M n i).n) => monomial (v.1 - u + v.2) (subst _ s u v.1))
    ⟨c + 1, (le.and (thin S.M n)).mono fun i h => by linarith [h.2.small, (thinBandParameters S.M n i).n.zero_le]⟩ (fun _ => le_add_self)
    (fun _ _ _ => (natDegree_monomial_le _).trans_lt (by omega)) ?_).congr fun j => .of_forall fun i => ?_
  · simp only [Matrix.of_apply, coeff_monomial]
    exact ⟨Digits.ite ((Digits.subst s short).submatrix (fun _ => Prod.fst) fun _ => Prod.fst), fun _ _ _ => by simp [ite_mem, subst_mem hs]⟩
  · rw [Band.lift_eq]; congr 2; refine Matrix.ext fun u v => ?_
    rw [Matrix.map_apply, Matrix.of_apply, ← e]; simp [subst, Algebra.smul_def]

theorem lift_C (n j) (g : Fld[X]) (l : x ≤ 1) (d : Disjoint F.chart.sites (S.Q j).chart.sites) :
    (Adic.Admissible fun i => (thinBandParameters S.M n i).lift (S.room n b a x j i) (subst (w i) (.C g))) ∧
      (act W (G.whole F n j).chart fun i => (thinBandParameters S.M n i).lift (S.room n b a x j i) (subst (w i) (.C g))) =
        act W (F.chart.tens (S.Q j).chart d) fun i => shiftMatrix _ _ ((X - .C a) ^ (S.Mq j).len x i) (taylor (-b) g) := by
  have s := admissible_shift (Q := w) Width.Linear.short Width.Linear.short a (taylor (-b) g) (len_le (Q := S.Mq j) l)
  have c := Digits.cut (n := S.Mq j) (c := fun i => (S.room n b a x j i).k * (S.q j * (thinBandParameters S.M n i).e))
  have facts := And.intro (And.intro F.le (And.intro G.apart S.disjoint.2.2.1)) (And.intro (And.intro (G.N_le n) (G.E_le n)) (And.intro (S.Q_le j) (And.intro (S.Q'_le j) (S.Q_Q' j))))
  simp only [Planes.Frame.sites] at facts
  let A := F.tens (.of (S.Q j)) (Finset.disjoint_coe.2 d)
  let B := ((G.N n).tens (G.E n) (G.N_E n)).tens (.of (S.Q' j)) (by simp [-Finset.disjoint_coe]; grind)
  have k := (Adic.Admissible.one (ι := fun i => Fin (thinBandParameters S.M n i).n × Fin (thinBandParameters S.M n i).e)).kronecker c
  have o : Disjoint (A.chart.sites : Set Site) B.chart.sites := by simp [A, B, -Finset.disjoint_coe]; grind
  let e (i) (u : ((Fin (w i) × Fin (thinBandParameters S.M n i).n) × Fin (thinBandParameters S.M n i).e) × Two (S.Mq j i)) := ((u.1.1.1, u.2.2), (u.1.1.2, u.1.2), u.2.1)
  have key := A.act_tens B o s k
  rw [← act_submatrix (S := (G.whole F n j).chart) e (fun _ u => ⟨(((u.1.1, u.2.1.1), u.2.1.2), u.2.2, u.1.2), rfl⟩) (by simp [A, B]; grind)
    (by intros; simp only [A, B, e, Factor.tens_chart, joins_tens]; tauto), Factor.act_right _ _ _ c, Factor.of_chart, act_copies, mul_one] at key
  convert! And.intro ((s.kronecker k).submatrix e e) key
  all_goals
    rw [← subst_map Polynomial.C]; ext u v
    rw [Band.lift_C, Room.line, room_f (len_le l _)]
    simp [e, shiftMatrix_eq, subst, Matrix.one_apply, taylor_apply, mul_comm]

variable (hx : x ∈ Set.Icc 0 (3 / 4))

def shift (b a : Fld) (x : ℝ) (ξ : S.J → Fld[X][X]) :=
  S.value fun j => act W (G.whole F (S.n j) j).chart fun i => (thinBandParameters S.M (S.n j) i).lift (S.room (S.n j) b a x j i) (subst _ (ξ j))

include hx

theorem gives_shift (b a) (h : S.Variable ξ) : S.Gives (G.shift F b a x ξ) (fun j => G.whole F (S.n j) j)
    fun j i => (thinBandParameters S.M (S.n j) i).lift (S.room (S.n j) b a x j i) (subst _ (ξ j)) := by
  obtain ⟨c, pos, small⟩ := exists_poles_le (S := S) (Width.Linear.short (Q := w))
  refine Huge.gives_value (Huge.exists_gives_of_poles _ (fun j => ?_) (w := fun j i => w i + (thinBandParameters S.M (S.n j) i).n)
    (fun j => Width.Linear.short.add (S.linear.short.mono ((bands S.M (S.n j)).small.mono (by dsimp; omega)))) (fun j => mul_pos pos (S.κ_pos j))
    (by simpa using S.tendsto_κ.const_mul c) ?_)
  · obtain ⟨s, g, e⟩ := h.1 j
    obtain ⟨p, hb, ha, hs⟩ := ((S.eventually_mem_integers_ultrafilter b).and ((S.eventually_mem_integers_ultrafilter a).and (S.eventually_mem_integers_ultrafilter s))).exists
    simp only [e, ← subst_mul, map_mul]
    exact ((formula_subst (S.words _ ∅) _ hb ha hs hx).1 j).mul (G.lift_C F _ j g (by linarith [hx.2]) (F.disjoint j)).1 Small.poly
  · filter_upwards [h.2, S.good b a x] with j t g
    refine (small j).mono fun i l => ?_
    have tame (u) (v : Fin (w i) × Fin (thinBandParameters S.M (S.n j) i).n) := (t.subst u v.1).mul ((Tame.X.pow _).mono v.2.2.le)
    rw [Band.lift_eq]
    refine ⟨Band.integral_mat _ (g _ i) (by exact tame), _, Band.poles_mat (K := w i) _ (g _ i) (by exact tame), ?_⟩
    rw [Nat.cast_mul, Nat.cast_mul]; dsimp only at l; grw [l]; simp; exact le_of_eq (by ring)

theorem hasValue_shift (b a) {g : S.J → Fld[X]} (h : S.Variable fun j => .C (g j)) : S.HasValue (fun j => act W (F.chart.tens (S.Q j).chart (F.disjoint j))
    fun i => shiftMatrix _ _ ((X - .C a) ^ (S.Mq j).len x i) (taylor (-b) (g j))) (G.shift F b a x fun j => .C (g j)) := by
  simpa only [(G.lift_C F _ _ _ (hx.2.trans (by norm_num)) (F.disjoint _)).2] using (G.gives_shift F hx b a h).2

omit [w.Linear] in
theorem gives_const {α : τ → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (F : S.Plain α) (b a) {A g} (h : S.Gives g (fun _ => F.1) A) :
    S.Gives (g * S.jetQ a x) (fun j => G.whole F (S.n j) j) fun j i => (thinBandParameters S.M (S.n j) i).lift (S.room (S.n j) b a x j i) ((A j i).map (algebraMap Fld _)) := by
  simp only [Band.lift_const _ (len_le (hx.2.trans (by norm_num)) _)]
  have k := S.gives_jet S.Q a x
  exact ⟨fun j => (((h.1 j).kronecker .one).kronecker .one).kronecker (Digits.cut.kronecker (k.1 j)),
    by simpa only [G.act_whole F _ _ (h.1 _) Digits.cut (k.1 _), act_copies, one_mul] using! h.2.mul k.2⟩

theorem shift_cancel (h : S.Variable ξ) (k : S.Variable η) (e : ∀ j, ξ j + η j = 0) : G.shift F b a x ξ * G.shift F b a x η = S.jetQ a x :=
  ((G.gives_shift F hx b a h).mul (G.gives_shift F hx b a k)).unique (G.gives_const hx F b a .one) (by simp [← map_mul, subst_mul, e])

theorem shift_jet (h : S.Variable ξ) : G.shift F b a x ξ * S.jetQ a x = G.shift F b a x ξ :=
  ((G.gives_shift F hx b a h).mul (G.gives_const hx F b a .one)).unique (G.gives_shift F hx b a h) (by simp [← map_mul])

theorem jet_shift (h : S.Variable ξ) : S.jetQ a x * G.shift F b a x ξ = G.shift F b a x ξ :=
  ((G.gives_const hx F b a .one).mul (G.gives_shift F hx b a h)).unique (G.gives_shift F hx b a h) (by simp [← map_mul])

theorem on_shift (b a) (h : S.Variable ξ) : (On (↑F.chart.sites ∪ G.sites ∪ S.lines)).HasMap (G.shift F b a x ξ) :=
  (G.gives_shift F hx b a h).on fun _ => G.whole_le ..

end Rig
end RankTwoForms.Integers.Frobenius.Setting
