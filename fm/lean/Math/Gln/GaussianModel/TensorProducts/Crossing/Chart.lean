import Gln.GaussianModel.TensorProducts.Crossing.Frame
import Gln.GaussianModel.TensorProducts.Cycles.Defs
import Gln.GaussianModel.TensorProducts.CutsAndConvexity.Rules
import Gln.GaussianModel.TensorProducts.LocalCalculus.GoodDivisors
import Gln.GaussianModel.TensorProducts.Base.Fibres

noncomputable section
namespace GaussianTensorProducts.Cross
open Grand Grand.𝔸 Grand.Limit
open Set hiding Bounded
open Grand.Chain (join origin)
open scoped Matrix

variable {I P ι κ : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R : ι → ℝ} {𝒯 : Theory R P} {n : ℕ} {c : ι → P → Chain n} {B V α : ι → ℝ} {x E U U' : ι → P → ℝ}

theorem widen {Q} (h : 𝒯.IsCut c Q x) (full : 𝒯.Vertical fun _ => majorant) {Q'} (b : Bounded R Q') : 𝒯.IsCut c Q' x := h.widen full b

variable (𝒯 c V α U) in
structure Chart where
  slim : 𝒯.Slim U
  x : ι → P → ℝ
  full : 𝒯.Vertical fun _ => majorant
  {Q : ι → ℝ}
  isCut : 𝒯.IsCut c Q x
  g : ι → P → GL (Fin n) ℝ
  k : ι → P → GL (Fin n) Zhat
  M : ι → Matrix (Fin n) (Fin n) ℝ
  K : ι → ℝ
  bounded : Bounded R K
  pos (i) : 0 < K i
  during (i) : ∀ p ∈ 𝒯.good i, 0 < U i p → During (c i p) (g i p) (k i p) (x i p - U i p) (x i p)
  isNearCentreBasis₂ (i) : ∀ p ∈ 𝒯.good i, 0 < U i p → IsNearCentreBasis (K i) (V i) (M i) (g i p)
  near (i) : ∀ p ∈ 𝒯.good i, 0 < U i p → |position (join (g i p) (k i p)) - α i| ≤ 1 / 3

namespace Chart
variable (C : Chart 𝒯 c V α U)

abbrev frame (i : ι) (p : P) : GL (Fin n) 𝔸 := join (C.g i p) (C.k i p)

def comp (e : κ → ι) : Chart (𝒯.comp e) (fun k => c (e k)) (fun k => V (e k)) (fun k => α (e k)) fun k => U (e k) :=
  ⟨C.slim.comp e, (C.x <| e ·), C.full.comp e, C.isCut.comp e, (C.g <| e ·), (C.k <| e ·), (C.M <| e ·), _, C.bounded.comp e, (C.pos <| e ·), (C.during <| e ·), (C.isNearCentreBasis₂ <| e ·), (C.near <| e ·)⟩

end Chart

theorem exists_charts (h : 𝒯.Ends c B α x E) (full : 𝒯.Vertical fun _ => majorant) (bV : Bounded R V) (hV : ∀ i, 1 ≤ V i) :
    ∃ (A : Type) (s : ι → Finset A) (U : (Σ i, s i) → P → ℝ), Bounded R (fun i => ((s i).card : ℝ)) ∧ Nonempty (Chart (𝒯.terms s) (c ·.1) (V ·.1) (α ·.1) U) ∧
      ∀ i, ∀ p ∈ 𝒯.good i, ∀ σ, |σ - α i| ≤ 1 / 4 → Reaches (B i) (c i p) σ → ∃ a, E i p ≤ U ⟨i, a⟩ p := by
  obtain ⟨C, hC, firm⟩ := exists_nearby_basis_log_det_le n
  have bB := h.bounded
  obtain ⟨ε, pos, bε, small⟩ : ∃ ε : ι → ℝ, (∀ i, 0 < ε i) ∧ Bounded R (fun i => (ε i)⁻¹) ∧ ∀ i, C * (big (B i) * V i * ε i) ≤ 1 :=
    ⟨fun i => (C * (big (B i) * V i))⁻¹, fun i => by have := hV i; have := big_pos (B i); positivity, by simp only [inv_inv]; bounded, fun i => mul_assoc C .. ▸ mul_inv_le_one⟩
  let s (i) := Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin n => Finset.range (⌈2 * big (B i) * (ε i)⁻¹⌉₊ + 1)
  let M (a : Σ i, s i) : Matrix _ _ ℝ := .of fun k l => a.2.1 k l * ε a.1 - big (B a.1)
  let T (a : Σ i, s i) (g : GL _ ℝ) := IsSmall (big (B a.1)) g ∧ (∀ k l, |g.1 k l - M a k l| ≤ ε a.1) ∧ |position (join g 1) - α a.1| ≤ 1 / 4
  replace firm {a g A} (m : T a g) := firm (A := A) (one_le_big _) (hV a.1) (pos _).le (small _) m.1 m.2.1
  have self {a g} (m : T a g) := firm (A := g) m (by simp [(pos _).le])
  have hK (i) : 0 < 2 * (n + 1) ^ 2 * big (B i) := mul_pos (by positivity) (big_pos _)
  have sub {i M A} {v : Fin n → ℝ} (f : IsNearCentreBasis (2 * (n + 1) ^ 2 * big (B i)) (V i) M A) (z : v ≠ 0) (l : ‖v‖ ≤ 1) : act A v ≠ 0 ∧ ‖act A v‖ + 1 ≤ 2 * (n + 1) ^ 2 * big (B i) + 1 :=
    ⟨fun e => by simpa [e, z] using f.lower v, by nlinarith [f.upper v, hK i]⟩
  have blur (i) : Real.exp (-(ε i)⁻¹) ≤ ε i := by rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (pos i) (by linarith [Real.add_one_le_exp (ε i)⁻¹])
  have cut := (widen h.isCut full (Q' := fun i => 2 * (n + 1) ^ 2 * big (B i) + 1) (by bounded)).comp fun a : Σ i, s i => a.1
  have level : (𝒯.terms s).IsLevel (c ·.1) fun _ => 1 := ⟨.const _, fun _ => ⟨one_ne_zero, by simp⟩⟩
  obtain ⟨D, d, hD⟩ := cut.exists_detector (fun a => {v | ∃ g, T a g ∧ ∀ j, real (v j) = act g.1 (Pi.single j 1) ∧ finite (v j) ∈ lattice _ 1}) level (bε.comp Sigma.fst) (h.slim.comp _)
    fun a v ⟨g, m, e⟩ j => ⟨(e j).2, (e j).1 ▸ sub (self m).1 (by simp) (by simp [Pi.norm_single])⟩
  obtain ⟨D', d', hD'⟩ := cut.exists_detector (k := 1) (fun a => {v | ∃ g A y, T a g ∧ (∀ k l, |A k l - g.1 k l| ≤ ε a.1) ∧ ‖y‖ ≤ 1 ∧ (∃ i, |y i| ∈ Icc (1 / 3) (2 / 3)) ∧
    ∀ j, real (v j) = act A y ∧ finite (v j) ∈ lattice _ 1}) level (bε.comp Sigma.fst) (h.slim.comp _)
    fun a v ⟨g, A, y, m, l, b, ⟨i, z⟩, e⟩ j => ⟨(e j).2, (e j).1 ▸ sub (firm m l).1 (by rintro rfl; norm_num at z) b⟩
  have key (a : Σ i, s i) (p) (m : p ∈ 𝒯.good a.1) (l : 0 < max (D a p - D' a p) 0) : ∃ g k, During (c a.1 p) g k (x a.1 p - D' a p - max (D a p - D' a p) 0) (x a.1 p - D' a p) ∧
      IsNearCentreBasis (2 * (n + 1) ^ 2 * big (B a.1)) (V a.1) (M a) g ∧ |position (join g k) - α a.1| ≤ 1 / 3 := by
    replace l : D' a p < D a p := by simpa using l
    have z := d'.nonneg a p m
    obtain ⟨le, -, o⟩ := hD a p m
    obtain ⟨v, ⟨g, t, e⟩, o⟩ := o (z.trans_lt l)
    choose u mem close using o
    have near (k l) : |Matrix.of (fun k l => real (u l) k) k l - g.1 k l| ≤ ε a.1 :=
      ((PiLp.norm_apply_le _ k).trans ((close l).le.trans (blur _))).trans_eq' (by simp [(e l).1, act_eq])
    obtain ⟨f, -, g', eq, det⟩ := firm t near
    rw [← eq] at f near
    obtain ⟨q, hq⟩ := h.isCut.sharp.pos _ p m
    obtain ⟨_, -, -, clean⟩ := h.isCut.clean
    have all (w) : act g'.1 (FormsAsCovers.Tube.ι w) ∈ points (c a.1 p) (x a.1 p - D a p) := by
      convert AddSubgroup.sum_mem (points (c a.1 p) _) (t := .univ) fun j _ => zsmul_mem (show real (u j) ∈ points _ _ from
        ⟨_, mem j, rfl, by simpa using add_mem (close j).mem (e j).2⟩) (w j)
      ext; simp [act_eq, eq, Matrix.mulVec, dotProduct, mul_comm]
    obtain ⟨k, o⟩ := exists_during hq (z_eq_zero_of_zp_pos hq) (sub_lt_sub_left l (x a.1 p)) (fun t o => (clean _ p m t (by linarith)).1) all fun t' lt u o => by
      by_contra! no
      obtain ⟨y, b, i, v, o, e⟩ := exists_shell (fun w => FormsAsCovers.Tube.points_mono _ (le_max_right t' _) (all w)) (FormsAsCovers.Tube.points_mono _ (le_max_left ..) o) no
      have := (hD' a p m).2.1 _ (fun _ => v) ⟨g, _, y, t, near, b, i, fun _ => e⟩ fun _ => o
      clear * - this le l lt; grind
    refine ⟨g', k, by rwa [max_eq_left (sub_nonneg.2 l.le), sub_sub, add_sub_cancel], f, ?_⟩
    have := t.2.2
    rw [position_join] at this ⊢; clear * - this det; grind
  choose! g k key using key
  refine ⟨_, s, _, by simp only [s, Fintype.card_piFinset, Finset.prod_const, Finset.card_range]; push_cast; bounded,
    ⟨.posPart (d.good.sub d'.good) (d.vertical.sub d'.vertical), _, full.comp _, cut.sub d', g, k, M, _, cut.bounded.of_nonneg (fun a => (hK a.1).le) (by simp), (hK ·.1),
      fun a p m l => (key a p m l).1, fun a p m l => (key a p m l).2.1, fun a p m l => (key a p m l).2.2⟩, fun i p m σ l o => ?_⟩
  obtain ⟨e₁, e₂⟩ := h.eq i p m σ (by linarith) o
  obtain ⟨g, b, o, rfl⟩ := o
  replace b : IsSmall (big (B i)) g := fun k l => (b k l).imp (·.trans (le_big _)) (·.trans (le_big _))
  obtain ⟨q, hq⟩ := h.isCut.sharp.pos _ p m
  obtain ⟨k, o⟩ := exists_at hq o
  rw [position_join, ← position_join (k := k)] at e₁ e₂
  rw [o.finish_join hq] at e₁; rw [o.dwell_eq hq] at e₂
  have du : During (c i p) g k (x i p - E i p) (x i p) := ⟨o, by linarith, e₁.le⟩
  obtain ⟨a, t⟩ : ∃ a, T ⟨i, a⟩ g := by
    refine ⟨⟨fun k l => ⌈(g.1 k l + big (B i)) / ε i⌉₊, ?_⟩, b, fun k l => ?_, l⟩
    · simp only [s, Fintype.mem_piFinset, Finset.mem_range_succ_iff]
      exact fun k l => Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith [abs_le.1 (b k l).1]) (pos i).le)
    have x := (div_le_iff₀ (pos i)).1 (Nat.le_ceil ((g.1 k l + big (B i)) / ε i))
    have y := (lt_div_iff₀ (pos i)).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (div_nonneg (neg_le_iff_add_nonneg.1 (abs_le.1 (b k l).1).1) (pos i).le)))
    simp only [M, Matrix.of_apply, abs_le]; constructor <;> linarith [pos i]
  have col (j) := du.mem (Pi.single j 1)
  simp only [ι_single] at col
  choose v mem e using col
  have full := (hD ⟨i, a⟩ p m).2.1 _ v ⟨g, t, e⟩ mem
  refine ⟨a, le_max_of_le_left (le_trans (by simpa using full) ((le_sub_self_iff _).2 (not_lt.1 fun z => ?_)))⟩
  obtain ⟨v, ⟨g', A, y, t', near, one, ⟨j, shell⟩, e⟩, o⟩ := (hD' ⟨i, a⟩ p m).2.2 z
  obtain ⟨u, mem, close⟩ := o 0
  obtain ⟨w, eq, -⟩ := du.exists_eq (sub_lt_self _ z) mem (by simpa using add_mem close.mem (e 0).2)
  have x := (self t).1.abs_le (hK i).le (one.trans (hV i)) (FormsAsCovers.Tube.ι w) j
  have := hK i
  grw [eq, norm_sub_le_norm_sub_add_norm_sub _ (real (v 0)), close.le, blur, (e 0).1] at x
  have lt : |w j - y j| < 1 / 3 := x.trans_lt (by linarith [(firm t' near).1.near (one.trans (hV i)), (self t).2.1])
  have : w j = 0 := Int.abs_lt_one_iff.1 (by rify; linarith [abs_sub_abs_le_abs_sub (w j : ℝ) (y j), shell.2])
  exact shell.1.not_gt (by simpa [this] using lt)

end GaussianTensorProducts.Cross
