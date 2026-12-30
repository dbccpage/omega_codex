import Gln.GaussianModel.RationalPoints.Construction.Plane.Limit.PlaneInequality
import Gln.GaussianModel.RationalPoints.Construction.Plane.Limit.SummandFlags
import Gln.GaussianModel.RationalPoints.Construction.Plane.Limit.EnsembleMeans

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane.Limit
open Filter Topology Matrix Zeros Zeros.Spectrum SlopeInstability Mixture
open scoped NNReal ENNReal
variable {Z : Flow} {S : Spectrum Z} {π : S.Zero} {e : S.N} {Ω : Type*} {I α : Ω → Type*} [∀ ω, Fintype (I ω)] [∀ ω, DecidableEq (I ω)]
  [∀ ω, Lattice (α ω)] [∀ ω, BoundedOrder (α ω)] [∀ ω, RankLattice (α ω)] {M : ∀ ω, Member e (I ω) (α ω)} (W : ℕ → Mixture (View M)) (D : ℝ)

def expected (σ τ : Side) (s t s' t' : Fin 2 → ℝ) : ℝ := if σ = τ then 0 else D * ((s ⬝ᵥ s') * (t ⬝ᵥ t') + (s ⬝ᵥ t') * (t ⬝ᵥ s')) / 2

structure Good : Prop where
  rank (n) : (W n).eval (fun p => rk (⊤ : α p.ω)) = 1
  rational (n) : ∀ p ∈ (W n).support, p.Rational
  instability (a) : Means W (·.instabilityAt (test a)) 0
  error (a) : Means W (·.errorAt (test a)) 0
  moments (a) (k : ℕ) : ∃ K, ∀ n, (W n).eval (fun p => p.split.mean (test a · ^ (2 * k))) ≤ K
  second (σ τ i j k l) : Means W (·.extra fun g => entry σ (unit i) (unit j) g * entry τ (unit k) (unit l) g)
    (expected D σ τ (unit i) (unit j) (unit k) (unit l))

def pieces (n : ℕ) : Mixture (View M × ℕ) := bind (W n) fun p => ∑ j ∈ .range p.chain.n, .single (p, j) (p.chain.rank j).toNNReal

theorem eval_pieces (n f) : (pieces W n).eval f = (W n).eval fun p => ∑ j ∈ .range p.chain.n, p.chain.rank j * f (p, j) := by simp [pieces]

theorem eval_pieces_chern (n) (f : _ → ℝ) : (pieces W n).eval (fun x => f (x.1.chern x.2)) = (W n).eval (·.mean f) := eval_pieces ..

def flagAt (p : View M) (a : Tests) : Flag (α p.ω) := (M p.ω).Φ fun i => test a (pull p.L ((M p.ω).γ i))

def spreadAt (p : View M) (a : Tests) : ℝ := spread p.chain (flagAt p a) fun j => test a (p.chern j)

def re : Forms e (Fin 2) →ₗ[ℝ] Forms e (Fin 2) := Form.realPart.prodMap .id

theorem isReal_re (h : N.Minimal π e) (g : Forms e (Fin 2)) : IsReal (re g) := congrArg (Form.ofMatrix e) (Form.matrix_ofMatrix h g.1.isSymm_matrix)

theorem re_eq_self {g : Forms e (Fin 2)} (h : IsReal g) : re g = g := Prod.ext h rfl

theorem exists_factor : ∃ Λ : (Tests → ℝ) →ₗ[ℝ] Forms e (Fin 2), ∀ g, re (Λ (test · g)) = re g := by
  let f : Forms e (Fin 2) →ₗ[ℝ] Tests → ℝ := .pi test
  obtain ⟨s, p⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨Λ, rfl⟩ := s.exists_extend
  refine ⟨Λ, fun g => ?_⟩
  have k : ∀ a, test a (Λ (test · g)) = test a g := congrFun (congrArg Subtype.val (LinearMap.congr_fun p (f.rangeRestrict g)))
  generalize Λ _ = g' at k
  have H σ : mat σ g' = mat σ g := by
    have A i : mat σ g' i i = mat σ g i i := by simpa only [test, unit, Option.elim, entry_single] using k (σ, some i)
    have B := k (σ, none)
    have C := (isSymm_mat g σ).apply 0 1
    have C' := (isSymm_mat g' σ).apply 0 1
    simp [test, unit, entry_apply, dotProduct, mulVec, A] at B
    simp only [← Matrix.ext_iff, Fin.forall_fin_two, A, true_and, and_true]; constructor <;> linarith
  exact Prod.ext (congrArg (Form.ofMatrix e) (H .A)) (Subtype.ext (funext fun t => show g'.2.1 t = g.2.1 t by simp only [snd_apply, entry_apply, H]))

variable (e) in
def axes (σ : Side) : Mixture (Dir e (Fin 2)) := dirac (axis e σ 0) + dirac (axis e σ 1)

namespace Good
variable {W D} (h : Good W D)
include h

theorem second_sum (σ τ) {f} (c : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (k : ∀ g, f g = ∑ i, ∑ j, ∑ k, ∑ l, c i j k l * (mat σ g i j * mat τ g k l)) :
    Means W (·.extra f) (if σ = τ then 0 else D * (∑ i, ∑ j, (c i j i j + c i j j i)) / 2) :=
  means_congr (means_sum .univ fun i => means_sum .univ fun j => means_sum .univ fun k => means_sum .univ fun l =>
    means_mul (c i j k l) (h.second σ τ (some i) (some j) (some k) (some l)))
    (fun p => by simp only [funext k, p.extra_sum, p.extra_mul, unit, Option.elim, entry_single]) (by split_ifs with q <;> simp [expected, unit, q]; ring)

theorem variance (a) : Means W (·.extra (test a · ^ 2)) 0 := by simpa [expected, test, sq] using h.second a.1 a.1 a.2 a.2 a.2 a.2

theorem spread (a) : Means W (spreadAt · a) 0 := by
  refine tendsto_order.2 ⟨fun r l => .of_forall fun n => l.trans_le ((W n).eval_nonneg fun _ => by unfold spreadAt Limit.spread; positivity),
    fun r l => eventually_eval_lt (h.moments a 1) l fun t pos => ⟨_, means_congr (means_add (h.variance a) (means_mul t⁻¹ (h.instability a))) (fun _ => rfl) (by simp),
      fun n p m => (M p.ω).spread_le p.finite ((h.rational n p m).exists_test a) pos⟩⟩

theorem instability_axes (σ) : Means W (·.instabilityAt ((dirs e _).mix (axes e σ))) 0 :=
  means_squeeze (means_mul 2 (means_add (h.instability (σ, some 0)) (h.instability (σ, some 1)))) (by simp) fun n p m => by
    have f i := (h.rational n p m).finite (dirac (axis e σ i))
    have := (Real.sqrt_le_iff.1 (DegreeData.sqrt_instability_add (f 0) (f 1))).2.trans add_sq_le
    rw [Real.sq_sqrt (DegreeData.instability_nonneg (f 0)), Real.sq_sqrt (DegreeData.instability_nonneg (f 1))] at this
    exact ⟨DegreeData.instability_nonneg ((h.rational n p m).finite _),
      by simpa only [View.instabilityAt, axes, Directions.mix_add, Directions.mix_dirac, ev_axis, LinearMap.add_comp] using this⟩

variable [∀ ω, CompleteSpace (α ω)] (minimal : N.Minimal π e)
include minimal

theorem defect : Means W (·.mean (·.1.defect)) 0 := by
  let P := axes e .A
  have A := h.second_sum .A .A (f := fun g => (P.eval fun x => P.eval fun v => (dirs e _).ch x v g) + g.1.defect)
    (fun i j k l => (if i = j ∧ k = l then 1 else 0) - if i = k ∧ j = l then (‖e‖ ^ 2)⁻¹ else 0) fun g => by
      simp only [P, axes, eval_add, eval_dirac, Directions.ch, ev_axis, test, unit, Option.elim, entry_single]
      simp [axis, Form.defect, mat]; ring
  refine means_squeeze (means_add (means_add A (h.instability_axes .A)) (means_mul 2 (means_add (h.error (.A, some 0)) (h.error (.A, some 1))))) (by simp)
    fun n p m => ⟨DegreeData.mean_nonneg _ _ fun _ => Form.defect_nonneg _ minimal, ?_⟩
  have B := (h.rational n p m).instability_le 0 P
  have C : p.extra (·.1.defect) = p.mean (·.1.defect) := by
    have H {g : Forms e (Fin 2)} (k : g.1.realPart = g.1) : g.1.defect = 0 := by simp [Form.defect_eq _ minimal, k]
    simp [View.extra, p.split_mean, H (isReal_pull p.L ((M p.ω).real _))]
  have E x v : p.disc x v = p.extra ((dirs e _).ch x v) := rfl
  rw [show p.instabilityAt ((dirs e _).mix 0) = 0 by simp [View.instabilityAt], zero_add] at B
  simp only [P, axes, eval_add, eval_dirac, Mixture.eval_zero, p.extra_add, C, View.upper, p.error_self, ev_axis, E] at B ⊢
  linarith

theorem null_rest (ℓ : Module.Dual ℝ (Forms e (Fin 2))) : (fun x => ℓ (x.1.chern x.2 - re (x.1.chern x.2))) ∈ null (pieces W) := by
  induction (dirs e _).span_ev.ge (Submodule.mem_top (x := ℓ)) using Submodule.span_induction with
  | zero => exact zero_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | smul r _ _ a => exact Submodule.smul_mem _ r a
  | mem _ m =>
    obtain ⟨x | t, rfl⟩ := m
    · have : Means (pieces W) (fun x => (x.1.chern x.2).1.defect) 0 := (h.defect minimal).congr fun n => (eval_pieces_chern W n _).symm
      exact means_squeeze (means_mul (Form.sumSq _ e x ^ 2 / ‖e‖ ^ 2) this) (by simp) fun n y _ =>
        ⟨sq_nonneg _, ((y.1.chern y.2).1.sub_realPart x minimal).trans_eq (by ring)⟩
    · convert zero_mem (null (pieces W)); exact sub_self _

theorem near : ∃ f : View M × ℕ → Forms e (Fin 2), ∀ ℓ : Module.Dual ℝ (Forms e (Fin 2)),
    (fun x => ℓ (x.1.chern x.2 - re (f x))) ∈ null (pieces W) ∧ ∀ k, (fun x => ℓ (re (f x))) ∈ bounded (pieces W) k := by
  obtain ⟨Λ, eq⟩ := exists_factor (e := e)
  let m a (x : View M × ℕ) := level x.1.chain (flagAt x.1 a) x.2
  have A a : (fun x => test a (x.1.chern x.2) - m a x) ∈ null (pieces W) := squeeze_zero (fun _ => eval_nonneg _ fun _ => sq_nonneg _)
    (fun n => (eval_pieces ..).trans_le ((W n).eval_mono fun p => level_sub_le p.chain (flagAt p a) fun j => test a (p.chern j))) (h.spread a)
  have B k a : m a ∈ bounded (pieces W) k := fun _ => let ⟨K, l⟩ := h.moments a k; ⟨1 + K, fun n => by
    grw [← l n, ← h.rank n, ← eval_fun_add, eval_pieces]
    refine (W n).eval_mono fun p => ?_
    grw [p.split_mean, ← (M p.ω).level_Φ_le _ p.chain, ← p.chain.sum_rank, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left ?_ (p.chain.rank_nonneg j)).trans (mul_one_add ..).le
    change _ ≤ 1 + m a (p, j) ^ _
    rw [← (even_two_mul k).pow_abs, pow_mul']; nlinarith⟩
  have H (N : Submodule ℝ (View M × ℕ → ℝ)) (φ : Module.Dual ℝ (Tests → ℝ)) {f : Tests → _} (k : ∀ a, f a ∈ N) : (fun x => φ (f · x)) ∈ N := by
    convert N.sum_mem (t := .univ) fun a _ => N.smul_mem (φ fun b => if a = b then 1 else 0) (k a)
    rw [φ.pi_apply_eq_sum_univ]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨fun x => Λ (m · x), fun ℓ => ⟨?_, fun k => H _ (ℓ ∘ₗ re ∘ₗ Λ) (B k)⟩⟩
  convert add_mem (h.null_rest minimal ℓ) (H _ (ℓ ∘ₗ re ∘ₗ Λ) A) with x
  change _ = _ + ℓ (re (Λ ((test · (x.1.chern x.2)) - (m · x))))
  simp only [map_sub, eq, sub_add_sub_cancel]

theorem bounded_chern (ℓ : Module.Dual ℝ (Forms e (Fin 2))) : (fun x => ℓ (x.1.chern x.2)) ∈ bounded (pieces W) 2 := by
  obtain ⟨f, k⟩ := h.near minimal
  convert add_mem (bounded_of_null (k ℓ).1) ((k ℓ).2 2); simp

theorem of_re (B : LinearMap.BilinForm ℝ (Forms e (Fin 2))) {a} (k : Means W (·.extra fun g => B (re g) (re g)) a) : Means W (·.extra fun g => B g g) a := by
  let b := Module.finBasis ℝ (Forms e (Fin 2))
  have E g g' : ∑ k, b.coord k g * B (b k) g' = B g g' := by
    conv_rhs => rw [← b.sum_repr g]
    simp [-Module.Basis.sum_repr]
  have A : Means (pieces W) (fun x => (fun g => B g g - B (re g) (re g)) (x.1.chern x.2)) 0 := means_congr (means_add
    (means_sum .univ fun i => means_null_mul (h.null_rest minimal (b.coord i)) (h.bounded_chern minimal (B (b i))))
    (means_sum .univ fun i => means_null_mul (h.null_rest minimal (B (b i))) (h.bounded_chern minimal (b.coord i ∘ₗ re))))
    (fun x => by simp only [LinearMap.comp_apply, mul_comm (B _ _), E]; simp) (by simp)
  refine means_congr (means_add k (A.congr fun n => eval_pieces_chern W n fun g => B g g - B (re g) (re g))) (fun p => ?_) (add_zero a)
  simp only [View.extra, p.split_mean, re_eq_self (isReal_pull p.L ((M p.ω).real _))]
  simp only [View.mean, DegreeData.mean_sub]; ring

end Good
end GaussianFoundations.Points.Construction.Plane.Limit
