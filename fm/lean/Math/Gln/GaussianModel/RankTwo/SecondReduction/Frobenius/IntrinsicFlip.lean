import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.VariableSubstitution
import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.FlipMatrix

noncomputable section
namespace RankTwoForms.Integers.Frobenius.Setting
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Legs.Exact Polynomial Finset
open scoped Kronecker Matrix
open Fintype (card)

theorem rank_one_sub {α : Type} [Fintype α] [DecidableEq α] {d} (a b : Matrix (Fin d) (Fin d) Fld) :
    (1 - (1 : Matrix α α Fld) ⊗ₖ (a ⊗ₖ b)).rank ≤ card α * (((1 - a).rank + (1 - b).rank) * d) := by
  have : 1 - (1 : Matrix α α Fld) ⊗ₖ (a ⊗ₖ b) = Matrix.comp _ _ _ _ Fld 
      (.diagonal fun _ : α => (1 - a) ⊗ₖ 1 + (a ⊗ₖ 1 : Matrix (Two d) (Two d) Fld) * (1 ⊗ₖ (1 - b) : Matrix (Two d) (Two d) Fld)) := by
    rw [← Matrix.mul_kronecker_mul]; ext u v; by_cases h : u.1 = v.1 <;> simp [Matrix.one_apply, Prod.ext_iff, h]; grind
  grw [this, rank_diagonal_le, sum_const, rank_add_le, Matrix.rank_mul_le_right, rank_one_kronecker, rank_kronecker_one]; simp [add_mul]

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] {W : AllFields τ L} (S : Setting Ω W) {a : Fld} {v w x : ℝ}

abbrev flipMatrix (n a x j i) := (thinBandParameters S.M n i).flip (S.room n 0 a x j i) (S.M i) (n + 26) (Band.monomials (S.M i))
abbrev backMatrix (n j i) := (thinBandParameters S.M n i).back (S.room n 0 0 (3 / 4) j i) (S.M i) (n + 26)
abbrev low (n v j i) := (thinBandParameters S.M n i).tens (d := S.Mq j i) (cut (S.M i) (S.M.len v i)) 1

abbrev most (n j i) := (1 : Matrix (Fin (S.M i) × Fin (thinBandParameters S.M n i).e) (Fin (S.M i) × Fin (thinBandParameters S.M n i).e) Fld) ⊗ₖ
  (cut (S.Mq j i) ((n + 27) ^ 3 * (S.q j * (thinBandParameters S.M n i).e)) ⊗ₖ (thinBandParameters S.M n i).innerDegreeSum (S.Mq j i) (S.q j) (n + 26))

def error (n j i) := (S.most n j i - S.backMatrix n j i * S.flipMatrix n 0 (3 / 4) j i) * S.low n (5 / 8) j i

def inverse (n j i) := (∑ s ∈ range ((n + 27) ^ 3 + 1), S.error n j i ^ s) * S.backMatrix n j i

theorem formulas {p : ℕ} [Above p] (𝓦 : Words S.Mq p) (n) :
    ∀ T ∈ [S.flipMatrix n 0 (3 / 4), S.error n, S.inverse n], 𝓦.Formula (fun i => card Unit * S.M i ^ 2) T := by
  let B := thinBandParameters S.M n; let sz (i) := card Unit * S.M i ^ 2
  have tens {α β : τ → Type} [∀ i, Fintype (β i)] {A : ∀ i, Matrix (α i) (β i) Fld} {T} (c : Const p A) (l : 𝓦.Line 0 T) : 𝓦.Formula sz fun j i => (B i).tens (A i) (T j i) :=
    (Words.Exact.base ⟨c.1.kronecker .one, fun i => (c.2 i).kronecker .one⟩ (by simpa using l.2)).formula
  have one : Const p fun i => (1 : Matrix (Fin (S.M i)) _ Fld) := ⟨.one, fun _ => .one⟩
  have unit : 𝓦.Line 0 fun _ _ => 1 := ⟨𝓦.congr (one_mem _) (by simp), 𝓦.congr (one_mem _) (by simp)⟩
  have small {c : τ → ℕ} (l : ∀ i, c i ≤ (B i).L + (B i).γ + (B i).e) : ∀ᶠ i in τ.𝒰, c i ≤ S.M i :=
    (thin S.M n).mono fun i h => (l i).trans ((Nat.le_mul_of_pos_left _ (by simp)).trans h.small)
  have ct {c} (l) := 𝓦.line_cut (zero_mem _) (S.Λ.scaled (@small c l)) (S.Λ.le (small l))
  have le := small (c := fun i => (B i).n) fun _ => le_rfl
  have fit {w} (l : w < n + 26) (j) : ∀ᶠ i in τ.𝒰, (w + 1) * (S.q j * (B i).n) ≤ S.Mq j i := by
    simpa only [mul_left_comm (w + 1)] using S.Λ.le ((thin S.M n).mono fun _ h => (Nat.mul_le_mul_right _ l).trans h.pieces) j
  have into {w} (l : w < n + 26) : 𝓦.Line 0 fun j i => into _ (S.q j * (B i).n) w * pad _ _ :=
    ((𝓦.line_proj (zero_mem _) ((S.Λ.scaled le).mul w) (S.Λ.scaled le) (by simpa only [add_one_mul] using fit l)).mul (ct fun _ => le_rfl)).congr
      fun j => (S.Λ.le le j).mono fun _ l => congrArg _ (into_pad l).symm
  have out {w} (l : w < n + 26) : 𝓦.Line 0 fun j i => (B i).inner _ (S.q j) * (pad _ _ * outOf _ (S.q j * (B i).n) w) :=
    ((ct (by omega)).mul (unit.sub (ct (by omega)))).mul <| ((𝓦.line_proj (zero_mem _) .zero (S.Λ.scaled le) (by simpa using S.Λ.le le)).mul
      (𝓦.line_window (zero_mem _) (S.Λ.scaled le) w fun j => (fit l j).mono fun i => .intro (Nat.mul_pos (S.q j).2.pos ((bandDegree S.M n).pos i)))).congr
      fun j => (S.Λ.le le j).mono fun _ l => congrArg _ (pad_outOf l).symm
  have core : 𝓦.Formula sz fun j i => (B i).core (S.room n 0 0 (3 / 4) j i) (Band.monomials (S.M i)) := by
    have : Small fun _ : τ => Unit := ⟨.const _⟩
    exact ((𝓦.formula_mat S.Λ (bands S.M n) (zero_mem _) (zero_mem _) (x := 3 / 4) (by norm_num) (K := fun i => S.M i + (B i).n) ⟨2, le.mono (by dsimp; omega)⟩
      (F := fun i => .of fun (_ : Unit) (v : Fin (S.M i)) => X ^ v.1) (fun _ => le_add_self) (by simp; omega)
      (.of_zero_one fun _ _ _ => by simp [coeff_X_pow, em'])).submatrix (fun i (u : Fin (B i).n × _) => (((), u.1), u.2)) fun _ => id).congr
      fun _ => .of_forall fun _ => by ext; simp [Band.core, Band.mat, B]
  have back : 𝓦.Formula sz fun j i => (B i).backCore (S.room n 0 0 (3 / 4) j i) (S.M i) := by
    have e := small (c := fun i => (B i).e) (by omega)
    have size {c : τ → ℕ} (l : ∀ᶠ i in τ.𝒰, c i ≤ S.M i) : ∃ C : ℕ, ∀ᶠ i in τ.𝒰, card (Fin (c i) × Fin (B i).e) ≤ C * sz i :=
      ⟨1, (l.and e).mono fun _ h => by simpa [sz, sq] using Nat.mul_le_mul h.1 h.2⟩
    have top {σ} (l : σ < (n + 27) ^ 3) : ∀ᶠ i in τ.𝒰, σ * (B i).e + (B i).e ≤ S.M i := (thin S.M n).mono fun _ h => by grw [← add_one_mul, ← h.le]; gcongr; exact l
    refine (Words.Formula.sum fun σ l => (((Words.Formula.diagonal_proj S.Λ (pos := fun i u => σ * (B i).e - u.1) (c := fun i => (B i).e) (size (c := S.M) (by simp))
      ((top l).mono (by dsimp; grind))).2.mul (tens (A := fun i => .of fun (u : Fin (S.M i)) (v : Fin (B i).n) =>
        if u ≤ σ * (B i).e then lag ((B i).L - 6 * (B i).e) (σ * (B i).e - u) ((σ * (B i).e : ℕ) - v) else 0)
      ⟨(Digits.lag (S.linear.short.mul 5) (((top l).and le).mono fun i _ _ _ => by have := (B i).n_eq; omega)).ite, fun _ _ _ => by simp [ite_mem]⟩ unit)).mul
      ((Words.Formula.diagonal_cut S.Λ (pos := fun i u => (σ + 1) * (B i).e - u.1) (c := 0) (size le) ((top l).mono (by simp; grind))).sub
      (.diagonal_cut S.Λ (pos := fun i u => σ * (B i).e - u.1) (c := 0) (size le) ((top l).mono (by simp; grind)))))).congr fun j => ?_
    refine (S.eventually_k n j).mono fun i k => Matrix.ext fun u v => ?_
    simp only [Band.backCore, k, backLine_eq (Nat.mul_pos (S.q j).2.pos (band_e_pos S.M n i)), B, Matrix.mul_sub, Band.diagonal_tens]
    by_cases h : u.1.2 = v.1.2 <;> simp [Matrix.sum_apply, Matrix.one_apply (i := u.1.2), h, mul_sum, mul_sub, mul_left_comm, -ite_smul, -ite_mul]
  have flip : 𝓦.Formula sz (S.flipMatrix n 0 (3 / 4)) := .sum fun w l => (tens (.of_zero_one fun _ _ _ => (ite_eq_or_eq ..).symm) unit).mul (core.mul (tens one (out l)))
  replace back : 𝓦.Formula sz (S.backMatrix n) := .sum fun w l => ((tens one (into l)).mul back).mul (tens (.of_zero_one fun _ _ _ => (ite_eq_or_eq ..).symm) unit)
  have most : 𝓦.Formula sz (S.most n) := (Words.Formula.sum fun w l => .word ((𝓦.line_cut (zero_mem _) (S.Λ.scaled (bands S.M n).copies) (S.Λ.le (bands S.M n).copies)).kronecker
    ((into l).mul (out l)))).congr fun _ => .of_forall fun _ => by ext; simp [Band.innerDegreeSum, Matrix.sum_apply, mul_sum, mul_assoc, mul_left_comm ((n + 27) ^ 3), B]; rfl
  have err : 𝓦.Formula sz (S.error n) := (most.sub (back.mul flip)).mul (tens ⟨Digits.cut, fun _ => .cut⟩ unit)
  simpa only [List.forall_mem_cons] using ⟨flip, err, (Words.Formula.sum fun _ _ => err.pow _).mul back, nofun⟩

theorem fits (z : 0 ≤ v) (l : v < w) : ∀ᶠ j in S.𝒰, ∀ᶠ i in τ.𝒰, (thinBandParameters S.M (S.n j) i).Fits (S.q j) (S.M.len v i) ((S.Mq j).len w i) := by
  filter_upwards [S.eventually_κ (fun κ => (1 + 2 * κ) * v + κ * 2) (c := w) (by linarith)] with j lt
  filter_upwards [thin S.M (S.n j), S.level j] with i t e u l k j' j'' s' s
  have d := t.natDegree_le (q := S.q j) (i := k) (s := 0) (v := u) j' j'' s' s
  rw [pow_zero, one_mul, res_X_pow] at d
  refine Nat.le_floor ?_
  grw [show (thinBandParameters S.M (S.n j) i).L - _ ≤ (thinBandParameters S.M (S.n j) i).n by rw [Band.n_eq]; omega, Nat.cast_add, Nat.cast_mul, d, t.cast_n_le, l.le, Width.len,
    Nat.floor_le (by positivity), ← lt, e, ← κ]
  push_cast; exact le_of_eq (by ring)

theorem integral_error : ∀ᶠ j in S.𝒰, ∀ᶠ i in τ.𝒰, ∃ A, Integral (S.q j) A ∧ S.error (S.n j) j i = ((S.q j : ℕ) : Fld) ^ (thinBandParameters S.M (S.n j) i).e • A := by
  filter_upwards [S.fits (v := 5 / 8) (w := 3 / 4) (by norm_num) (by norm_num)] with j f
  filter_upwards [f, thin S.M (S.n j), S.eventually_k (S.n j) j] with i f t k
  refine ⟨_, Band.back_flip _ (R := S.room (S.n j) 0 0 (3 / 4) j i) rfl (by simp [room_f (len_le (t := 3 / 4) (by norm_num) _)])
    (by have := t.e_le; have := t.γ_le; omega) ?_ t.pieces f, by rw [smul_inv_smul₀ (pow_ne_zero _ cast_prime_ne), k]; rfl⟩
  have : 8 * S.M.len (5 / 8) i ≤ 5 * S.M i := by rify; grw [Width.len, Nat.floor_le (by positivity)]; linarith
  have := t.ge; have := t.small; have := (thinBandParameters S.M (S.n j) i).n_eq; rw [k, mul_comm]; omega

theorem rank_most (j) : ∀ᶠ i in τ.𝒰, (1 - S.most (S.n j) j i).rank ≤ 6 * S.κ j * card ((Fin (S.M i) × Fin (thinBandParameters S.M (S.n j) i).e) × Two (S.Mq j i)) := by
  filter_upwards [thin S.M (S.n j), S.level j] with i t e
  have le {c} (l : c ≤ S.M i) : S.q j * c ≤ S.Mq j i := e ▸ Nat.mul_le_mul_left _ l
  have a := Band.rank_innerDegreeSum (thinBandParameters S.M (S.n j) i) (le (by have := t.small; omega)) (mul_left_comm _ (S.n j + 26) _ ▸ le t.pieces)
  have b := rank_cut_sub (n := S.Mq j i) (mul_left_comm _ ((S.n j + 27) ^ 3) _ ▸ le t.le)
  rw [cut_of_le le_rfl] at b
  grw [rank_one_sub, (add_le_add b a).trans (c := S.q j * (3 * (thinBandParameters S.M (S.n j) i).n))]
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; grw [t.cast_n_le, ← κ, e]; push_cast; exact le_of_eq (by ring)
  simp only [e, mul_left_comm _ (S.q j : ℕ), ← Nat.mul_sub, ← mul_add]; gcongr
  have := t.mul_n; have := t.mul_γ; have := t.γ_eq; have := t.ge; have := t.e_le; have := t.γ_le; have := (thinBandParameters S.M (S.n j) i).n_eq
  grind

namespace Rig
variable {S} (G : S.Rig)

theorem exists_flip : ∃ Φ Ψ : Ω.Map Unit Unit, (∀ U ∈ [Φ, Ψ], (On (S.P.sites ∪ G.sites ∪ S.lines)).HasMap U ∧ ∀ p, U ∈ S.intrinsic p G.all) ∧
    Ψ * Φ * S.jetP 0 (5 / 8) = S.jetP 0 (5 / 8) ∧ (∀ v w, 0 ≤ v → v < w → w ≤ 3 / 4 → S.jetQ 0 w * Φ * S.jetP 0 v = Φ * S.jetP 0 v) ∧
    ∀ a x, S.ε < x → x ≤ 5 / 8 → S.jetQ a S.ε * Φ * S.jetP 0 (5 / 8) * ((1 - S.jetP a x) * S.jetP 0 (5 / 8)) = 0 := by
  let F (n) := (Factor.of S.P).tens (G.E n) (G.apart.mono (S.plainP.le.trans Set.subset_union_left) (G.E_le n))
  have le (n) : ↑(F n).chart.sites ⊆ S.P.sites ∪ G.sites := (coe_union ..).trans_le (Set.union_subset_union_right _ (G.E_le n))
  have all (n) : ↑(F n).chart.sites ⊆ G.all := (le n).trans (Set.union_subset_union_left _ S.plainP.le)
  let H (j) := (F (S.n j)).tens (S.two j) (G.all_two j (all _))
  have sub (j) : ↑(H j).chart.sites ⊆ S.P.sites ∪ G.sites ∪ S.lines := (coe_union ..).trans_le (Set.union_subset_union (le _) (S.two_le j))
  have ex {T : ∀ n j i, Matrix _ _ Fld} (m : ∀ n, T n ∈ [S.flipMatrix n 0 (3 / 4), S.error n, S.inverse n]) (int : ∀ᶠ j in S.𝒰, ∀ᶠ i in τ.𝒰, Integral (S.q j) (T (S.n j) j i)) :
      ∃ U, S.Gives U H (fun j => T (S.n j) j) ∧ ∀ p, U ∈ S.intrinsic p G.all :=
    (Huge.exists_gives H (fun j => (S.formulas (S.words (S.q j) ∅) _ _ (m _)).1 j) int).imp fun U g => ⟨g, fun p =>
      S.mem_intrinsic_of_off p _ (fun n => S.formula_mem p _ (F n) (all n) (fun j => G.all_two j (all n))
        ((bands S.M n).wide.imp fun _ h => h.mono fun i h => by simp; nlinarith) (S.formulas _ _ _ (m n)))
        (fun j => On.mono (Matrices.on_act _ _ (g.1 j)) ((sub j).trans (by sites [S.disjoint.1, S.disjoint.2.2.1, G.apart]))) g.2⟩
  have int := S.integral_error.mono fun j h => h.mono fun i ⟨_, h, e⟩ => (e ▸ h.smul (pow_mem (natCast_mem ..) _) : Integral (S.q j) (S.error (S.n j) j i))
  obtain ⟨Φ, f, mf⟩ := ex (T := (S.flipMatrix · 0 (3 / 4))) (by simp) ((S.good ..).mono fun _ g => .of_forall fun _ => Band.integral_flip _ (g ..))
  obtain ⟨E, e, -⟩ := ex (T := S.error) (by simp) int
  obtain ⟨Ψ, g, mg⟩ := ex (T := S.inverse) (by simp) (int.mono fun _ h => h.mono fun _ h => .mul (.sum fun _ _ => h.pow _) (Band.integral_back _))
  have P (a x) : S.Gives (S.jetP a x) H fun j i => (thinBandParameters S.M (S.n j) i).tens (centre a (cut _ (S.M.len x i))) 1 :=
    .congr (S.gives_jet ..).left.left (by simp [Band.tens])
  have Q (a x) : S.Gives (S.jetQ a x) H fun j i => (thinBandParameters S.M (S.n j) i).tens 1 (centre a (cut _ ((S.Mq j).len x i))) :=
    .congr (S.gives_jet ..).right.right (by simp [Band.tens])
  have line (n j i g) : (S.room n 0 0 (3 / 4) j i).line g = mulMod _ (X ^ (S.Mq j).len (3 / 4) i) g := by simp [Room.line, room_f (len_le (t := 3 / 4) (by norm_num) _)]
  refine ⟨Φ, Ψ, by simpa using ⟨⟨f.on sub, mf⟩, g.on sub, mg⟩, ?_, fun v w z l h => ?_, fun a x l h => ?_⟩
  · obtain ⟨R, r⟩ := Huge.exists_gives H (fun j => ((S.formulas (S.words (S.q j) ∅) (S.n j) (S.error _) (by simp)).pow ((S.n j + 27) ^ 3 + 1)).1 j)
      (int.mono fun _ h => h.mono fun _ h => h.pow _)
    obtain rfl : R = 0 := r.eq_zero (half_pos S.scale_pos) <| Huge.divisible <| S.integral_error.mono fun j h => by
      filter_upwards [h, thin S.M (S.n j), S.M.ratio_scale.eventually_const_lt (half_lt_self S.scale_pos)] with i ⟨A, h, e⟩ t l
      refine ⟨((thinBandParameters S.M (S.n j) i).e * ((S.n j + 27) ^ 3 + 1) : ℕ), ((lt_div_iff₀ (Width.cast_pos ..)).1 l).le.trans (by norm_cast; linarith [t.ge]), ?_⟩
      rw [e, _root_.smul_pow, ← pow_mul, zpow_neg, zpow_natCast, inv_smul_smul₀ (pow_ne_zero _ cast_prime_ne)]; exact h.pow _
    have := (((Huge.Gives.one.sub r).mul (P 0 (5 / 8))).sub ((g.mul f).mul (P 0 (5 / 8)))).rk_le (c := 0) fun x p =>
      (S.eventually_κ (6 * ·) (c := x) (by simpa)).mono fun j l => (S.rank_most j).mono fun i h => by
        grw [← l, ← h, Nat.cast_le, centre_zero, ← geom_sum_mul_neg, inverse, mul_assoc, mul_assoc, mul_assoc, ← mul_sub, Matrix.rank_mul_le_right]
        convert Matrix.rank_mul_le_left (1 - S.most (S.n j) j i) (S.low (S.n j) (5 / 8) j i) using 2
        rw [one_sub_mul, error, mul_assoc, Band.tens_mul]; simp [sub_mul, mul_assoc, sub_sub]
    exact (Lin.Map.graph_injective (dist_le_zero.1 (by rw [Lin.Map.dist_graph]; rw [sub_zero, one_mul] at this; linarith))).symm
  · refine (((Q 0 w).mul f).mul (P 0 v)).unique (f.mul (P 0 v)) ((S.fits z l).mono fun j f => f.mono fun i f => ?_)
    rw [centre_zero, centre_zero, Band.flip_congr _ _ (S' := 1) rfl f fun g d => by rw [line, cut_mulMod d (by unfold Width.len; gcongr), one_mul]]
    simp [Band.tens]
  · have pos := mul_pos (sub_pos.2 l) S.scale_pos
    have k := (((Q a S.ε).mul f).mul (P 0 (5 / 8))).mul ((Huge.Gives.one.sub (P a x)).mul (P 0 (5 / 8)))
    have r := S.M.ratio_floor (S.ε_pos.trans l).le; have r' := S.M.ratio_ceil S.ε_pos.le
    obtain ⟨c, z, small⟩ := exists_poles_le (S := S) S.linear.short
    refine k.eq_zero_of_smul (θ := fun i => S.M.len x i - ⌈S.ε * S.M i⌉₊) pos (((r.sub r').mul S.M.ratio_scale).congr' ((eventually_lt r' r l).mono fun i h => ?_))
      fun adm => Huge.exists_gives_of_poles _ adm (fun _ => S.linear.short) (fun j => mul_pos z (S.κ_pos j)) (by simpa using S.tendsto_κ.const_mul c) ?_
    · have := S.M.cast_pos i; simp only [Width.len, Nat.cast_sub h.le]; field_simp
    filter_upwards [S.eventually_mem_integers_ultrafilter a, S.fits (v := 5 / 8) (w := 3 / 4) (by norm_num) (by norm_num)] with j m f
    filter_upwards [f, small j, thin S.M (S.n j), S.level j, eventually_lt r' r l] with i f s t e l
    have fit := len_le (Q := S.Mq j) (S.ε_le.trans (by norm_num)) i
    obtain ⟨U, eq, int, poles⟩ := Band.poles_flip _ (R := S.room (S.n j) 0 a S.ε j i) (m := S.M i) (k := S.n j + 26) (c := ⌈S.ε * S.M i⌉₊)
      (θ := S.M.len x i - ⌈S.ε * S.M i⌉₊) m rfl (room_f fit) (Nat.floor_le_of_le (by grw [e, Nat.cast_mul, Nat.cast_mul, ← Nat.le_ceil, mul_left_comm]))
    rw [Nat.add_sub_cancel' (by exact l.le)] at eq
    rw [centre_zero, Band.flip_congr _ _ (S' := 1) (R' := S.room (S.n j) 0 a S.ε j i) (by rfl) f fun g d => by
      rw [line, centre, ← mulMod_one _ fit, mulMod_mulMod _ d (len_le (by norm_num) _)]; simp [Room.line, room_f fit]]
    rw [Band.tens_one, one_mul, mul_assoc, centre, Band.cut_one_sub _ (by unfold Width.len; gcongr), ← mul_assoc, eq, smul_mul_assoc, inv_pow,
      inv_smul_smul₀ (pow_ne_zero _ cast_prime_ne), ← smul_mul_assoc]
    have right := (thinBandParameters S.M (S.n j) i).integral_tens (d := S.Mq j i) (.mul (subst_mem (m := S.M i) m) (.cut (c := S.M.len (5 / 8) i))) .one
    refine ⟨int.mul right, _, poles.mul_right right, ?_⟩
    have p := t.pieces; rify at p; have := S.κ_pos j; dsimp only at s
    rw [Nat.cast_mul, Nat.cast_mul]; grw [s]; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; grw [← p]; exact le_of_eq (by ring)

end Rig
end RankTwoForms.Integers.Frobenius.Setting
