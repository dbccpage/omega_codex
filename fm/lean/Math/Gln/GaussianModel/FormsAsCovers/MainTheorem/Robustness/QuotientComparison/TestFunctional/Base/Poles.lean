import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.Base.BijectiveLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.LocalInverses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.SitePlacement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.WeakAndSocle

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix
open Weak (ample isConvex_of_ample)
open Products.Lat (unit unit_mem Divides)
open Robustness.Link.Wide (Cone OnBase rationals)
open Robustness.Link.Wide.Cone (separates_iff)
local notation "I" => ℕ × ℕ × ℕ
local notation "Cvx" => Grand.Limit.IsConvex
local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {B : Ground} {P : Type} [Limit.Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {a b g o Z : Deg H} {𝓑 : ∀ n, Submodule ℚ (X.E n)}
local notation "𝐡" => Tests.Space.polar H

theorem Ground.SplitsAt.norm_of_box (h : B.SplitsAt tripleUltrafilter) {c₀ : B.Cell tripleUltrafilter} (V₀ : c₀.Cover) {x m} (loc : B.IsLocal x) (one : ‖V₀.cell.loc m x‖ = 1) (c : B.Cell tripleUltrafilter) : ‖c.loc m x‖ = 1 := by
  obtain ⟨V⟩ : Nonempty c.Cover := inferInstance
  have le := h.rk_le V₀.cell m (x := Matrix.of fun _ _ : Unit => x) (fun _ _ => loc) V.cell fun a => ((V₀.diffuse m).rank a).trans ((V.diffuse m).rank a).symm
  have single (c : B.Cell tripleUltrafilter) : Mx.rk ((Matrix.of fun _ _ : Unit => x).map (c.loc m)) = ‖c.loc m x‖ := by
    rw [show (Matrix.of fun _ _ : Unit => x).map (c.loc m) = diagonal fun _ => c.loc m x from rfl]; simp
  rw [single, single, one] at le
  obtain ⟨u, e⟩ := isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm le)
  obtain ⟨keeps, sum⟩ := V.loc loc m
  rw [← e] at keeps sum
  have back {e} (k : e ∣ u.1 * e) : e ∣ u⁻¹.1 * e := (dvd_of_norm_le k ((congrArg _ (u.inv_mul_cancel_left e)).ge.trans (Laurent.rank_mul_le_right ..))).imp fun t k =>
    u.inv_mul_eq_iff_eq_mul.2 (k.trans (mul_assoc ..))
  have := keeps.mul (y := u⁻¹.1) ⟨back keeps.1, back keeps.2⟩
  rw [u.mul_inv, sum, Weak.Piece.sum_apply _ 1] at this
  simp only [mul_one, (V.piece m).total] at this
  exact (norm_hom (moveHom Weak.Mean.halfOddEmbedding) _).symm.trans (isUnit_iff_rank.1 (.of_mul_eq_one _ this.symm))

theorem commute_rationals (t s) : Commute (rationals Y t) s := funext fun n => by
  obtain ⟨a, e⟩ := UltraPower.mk_surjective late (s n)
  change UltraPower.map late _ (UltraPower.mk late _) * s n = s n * UltraPower.map late _ (UltraPower.mk late _)
  rw [← e, UltraPower.map_mk, ← _root_.map_mul, ← _root_.map_mul]
  exact congrArg _ (funext fun k => Robustness.Link.Wide.commute_rat ((emb Y.K Y.F).toRingHom.comp (algebraMap ℚ Y.K)) (t k) (a k))

variable (Y) in
theorem exists_many : ∃ (Λ : Type) (_ : CommRing Λ) (χ : Λ →+* Y.Ring) (t : ℝ → Λ), (∀ c, χ c ∈ Y.all.sec 0 ∧ ∀ s, Commute (χ c) s) ∧ Pairwise fun i j => IsUnit (t i - t j) := by
  refine ⟨_, inferInstance, (rationals Y).kerLift, fun x => Ideal.Quotient.mk _ fun n => ⌊n * x⌋, Ideal.Quotient.mk_surjective.forall.2 fun c => ⟨Y.const_mem_sec _, commute_rationals c⟩,
    fun x y ne => .of_mul_eq_one (Ideal.Quotient.mk _ fun n => (⌊n * x⌋ - ⌊n * y⌋ : ℚ)⁻¹) ?_⟩
  rw [← _root_.map_sub, ← _root_.map_mul, Ideal.Quotient.mk_eq_one_iff_sub_mem]
  refine (congrArg (Y.const.comp (Pi.constRingHom ..)) (norm_eq_zero.1 (tendsto_nhds_unique (UltraPower.tendsto_rank ..) (tendsto_const_nhds.congr' ?_)))).trans (map_zero _)
  filter_upwards [Nat.hyperfilter_le_atTop ((tendsto_natCast_atTop_atTop.atTop_mul_const (abs_sub_pos.2 ne)).eventually_ge_atTop 1)] with n l
  have : (⌊n * x⌋ - ⌊n * y⌋ : ℚ) ≠ 0 := sub_ne_zero.2 fun e => (Int.abs_sub_lt_one_of_floor_eq_floor (Int.cast_injective e)).not_ge (by rwa [← mul_sub, abs_mul, Nat.abs_cast])
  change _ = ‖algebraMap ℚ Y.K ((⌊n * x⌋ - ⌊n * y⌋ : ℚ) * (⌊n * x⌋ - ⌊n * y⌋ : ℚ)⁻¹ - 1)‖
  rw [mul_inv_cancel₀ this]; simp

namespace Inner
variable (R : Inner Y H A) (h : B.SplitsAt tripleUltrafilter) (c : B.Cell tripleUltrafilter) (m : ℕ)

abbrev bare : Cone (Op (c.Λ m).L) Y.all R.n :=
  ⟨fun a b s => R.on c m a b fun _ => s, fun p q k l => R.on_add h c m ⟨p, q, fun _ => k⟩ ⟨p, q, fun _ => l⟩, fun p q r k l => R.on_mul h c m ⟨p, q, fun _ => k⟩ ⟨q, r, fun _ => l⟩⟩

variable (𝓑) in
structure IsLean : Prop where
  big : X.IsBig H
  thick : R.IsThick
  regular : R.genericCone.IsRegular
  size (c : B.Cell tripleUltrafilter) (m : ℕ) {a : Deg H} : Cvx a.1 → Mx.rk (R.on c m a a 1) = Mx.rk (R.act a a 1)
  onto (c : B.Cell tripleUltrafilter) (m : ℕ) {r : ℕ} {z : Fin (r + 1) → _} {a b f δ : Deg H} : Divides Y z f δ → Cvx (a - r • f).1 → Cvx f.1 → a + f = b → Cvx a.1 →
    ∃ w : _ → Matrix (Fin (R.n a)) (Fin (R.n a) × Fin (r + 1)) (Op (c.Λ m).L), Mx.rk (R.on c m b b 1) ≤ Mx.rk (∑ j, R.on c m a b (fun _ => z j) ⬝ w j)
  scalar {n : ℕ} {φ : X.E n} : φ ∈ 𝓑 n → ∃ u ∈ Y.wideSec (X.val n · φ), IsUnit u ∧ R.IsScalar u

variable {R}

theorem rk_mono (reg : R.genericCone.IsRegular) (p : Cvx a.1) (cg : Cvx g.1) : Mx.rk (R.act a a 1) ≤ Mx.rk (R.act (a + g) (a + g) 1) := le_of_forall_pos_le_add fun ε pos => by
  let C : Cone (Op A.L) Y.all R.n := ⟨R.genericCone.act, R.genericCone.add, R.genericCone.mul⟩
  obtain ⟨⟨z, div⟩, Λ, _, χ, t, const, many⟩ := And.intro (Products.Lat.exists_divides Y cg) (exists_many Y)
  refine (Robustness.Link.Wide.Cone.eventually_injective (C := C) p cg pos χ const many div.mem (fun i j => Subring.mem_center_iff.1 (z j).2 _) fun b late v o zero => ?_).exists.elim
    fun x l => l.trans (add_le_add (C.rk_le (b := a + g) p (p.add cg) (mem_step (sum_mem fun j _ => by simpa only [zero_add] using Y.all.mul (const _).1 (div.mem j)) a)).2 le_rfl)
  have q := Robustness.Link.Wide.Cone.isConvex_of_isConvex_sub p late
  obtain ⟨v, rfl⟩ := (R.genericCone.range_val q).ge o
  refine (congrArg _ (open RamanujanBound Ram RamanujanBound.Axes in injective_of_noZero (M := R.genericCone.module) (b := b + g) (fun n => reg.good (Summit.Near.ray_convex q n))
    (fun j => by rw [add_sub_cancel_left]; exact Tests.Filtration.of_mem ..) (div.noZero (δ := d • g)) (funext fun j => ?_))).trans (map_zero _)
  have e := R.genericCone.mul_eq (mem_step (div.mem j) b)
  conv_lhs at e => rw [add_sub_cancel_left]
  rw [map_zero]
  exact congr($e v).trans (R.genericCone.val_injective (a := b + g) (q.add cg) (((R.genericCone.val_step q _ (mem_step (div.mem j) b) v).trans (zero j)).trans (map_zero _).symm))

namespace IsLean
variable (k : R.IsLean 𝓑)
include k

theorem isFlat : (R.bare h c m).IsFlat 𝓑 (.id Y.Ring) := by
  refine ⟨fun {n r φ Q a} v am small => ?_, fun {a ε} p z => ?_⟩
  · have p := isConvex_of_ample am; have cv := v.isConvex
    have le j x := (v.top x).2 ⟨j, rfl⟩
    obtain ⟨w, l⟩ := k.onto c m (δ := (_ : ℝ) • Q) (Products.Lat.divides_units Y v.top) small cv rfl p
    replace l := l.trans (k.thick.rk_row_le h c m k.big (k.size c m) le cv v.nonneg am (k.scalar <| v.mem ·) w)
    have up := ((k.size c m p).trans_le (rk_mono k.regular p cv)).trans (k.size c m (a := a + Q) (p.add cv)).ge
    refine ⟨le_antisymm (l.trans (le_trans (le_of_eq (congrArg Mx.rk ?_)) (Mx.rk_mul_le_right (stack fun j => R.on c m a (a + Q) fun _ => unit Y (φ j)) (R.on c m a a 1)))) up,
      (separates_iff p cv fun j => unit_mem Y (le j)).2 (up.trans l)⟩
    exact Matrix.ext fun i j => (congrFun₂ ((R.bare h c m).act_one (b := a + Q) p (p.add cv) (mem_step (unit_mem Y (le i.1)) a)) i.2 j).symm
  filter_upwards [k.thick c a ε z, self_mem_nhdsWithin] with θ l o
  have q : Cvx (a + θ • 𝐡).1 := p.add (k.big.smul o).convex
  have one := mem_step (u := θ • 𝐡) (Y.all.one (k.big.smul o).nonneg) a
  replace l := l m a _ 1 (.inl rfl) rfl ⟨p, q, fun _ => one⟩ (isUnit_one.map _)
  rw [← k.size c m p, ← k.size c m q] at l
  change (R.bare h c m).dim a + (R.bare h c m).dim _ - 2 * Mx.rk ((R.bare h c m).act a (a + θ • 𝐡) 1) ≤ ε at l
  have := (R.bare h c m).rk_le p q one
  constructor <;> linarith only [l, this.1, this.2]

variable (on : OnBase 𝓑 Z) (cZ : Cvx Z.1)

omit k in
theorem stocks : Robustness.Link.Wide.Cone.Stocks Y.all 𝓑 (.id Y.Ring) ⊤ := fun _ _ φ _ v =>
  ⟨fun j => unit Y (φ j), fun _ j => Subring.mem_center_iff.1 (unit Y (φ j)).2 _, fun j => ⟨trivial, unit_mem Y fun p => (v.top p).2 ⟨j, rfl⟩, 1, Y.all.one le_rfl, one_mul _⟩⟩

include on cZ

theorem dim_eq (p : Cvx a.1) : (R.bare h c m).dim (a + Z) = (R.bare h c m).dim a :=
  Robustness.Link.Wide.Cone.dim_eq (fun _ : Unit => k.isFlat h c m) stocks ((rationals Y).comp (Pi.constRingHom ..)) (fun _ => Y.const_mem_sec _) k.big on cZ p ()

theorem separates {z : Fin (d + 1) → _} (div : Divides Y z Z (d • Z.1)) (p : Cvx a.1) : (R.bare h c m).Separates (z · |>.1) Z a := by
  refine (separates_iff p cZ div.mem).2 (le_of_forall_pos_le_add fun ε pos => ?_)
  have cv : Cvx ((d + 1 : ℝ) • Z).1 := Limit.Divisors.smul_mem (by positivity) cZ
  obtain ⟨θ, o, s, -, mem, l⟩ := (eventually_mem_nhdsWithin.and (Robustness.Link.Wide.Cone.eventually_section (fun _ : Unit => k.isFlat h c m) stocks ((rationals Y).comp (Pi.constRingHom ..))
    (fun _ => Y.const_mem_sec _) k.big (on.smul (c := d + 1) (by positivity)) cv p pos)).exists
  have q : Cvx (a + (d + 1 : ℝ) • Z + θ • 𝐡).1 := (p.add cv).add (k.big.smul o).convex
  obtain ⟨t, sec, rfl⟩ := div.out (D := (θ • 𝐡).1) (k.big.smul o).convex s (Y.sec_le (le_of_eq (by push_cast; module)) mem)
  have jt j : Joins (a + Z) (a + (d + 1 : ℝ) • Z + θ • 𝐡) fun _ : I => t j := ⟨p.add cZ, q, fun _ => Y.sec_le (le_of_eq (by push_cast; module)) (sec j)⟩
  have jz j : Joins a (a + Z) fun _ : I => (z j).1 := ⟨p, p.add cZ, fun _ => mem_step (div.mem j) a⟩
  replace l := (l ()).2
  generalize a + (d + 1 : ℝ) • Z + θ • 𝐡 = b at l jt q
  refine l.trans (add_le_add (le_trans (le_of_eq (congrArg Mx.rk ?_))
    (Mx.rk_mul_le_right (Matrix.of fun i (j : Σ _ : Fin (d + 1), Fin (R.n (a + Z))) => R.on c m (a + Z) b (fun _ => t j.1) i j.2) _)) le_rfl)
  refine .trans (b := ∑ j, R.on c m (a + Z) b (fun _ => t j) ⬝ R.on c m a (a + Z) fun _ => z j) ?_ (Matrix.ext fun _ _ => by rw [Matrix.sum_apply, mul_apply, Fintype.sum_sigma]; rfl)
  simp only [← Subring.mem_center_iff.1 (z _).2]
  induction (Finset.univ : Finset (Fin (d + 1))) using Finset.induction_on with
  | empty => simpa using (R.bare h c m).add p q (zero_mem _) (zero_mem _)
  | insert j S out ih =>
    rw [Finset.sum_insert out, Finset.sum_insert out, ← ih, R.on_mul h c m (jz j) (jt j)]
    exact (R.bare h c m).add p q (((jt j).mul (jz j)).mem 0) (sum_mem fun j _ => ((jt j).mul (jz j)).mem 0)

variable {y : Subring.center Y.Ring} (mem : y.1 ∈ Y.all.sec Z)

include mem in
theorem exists_inverse (p : Cvx a.1) (l : (R.bare h c m).dim a ≤ Mx.rk ((R.bare h c m).act a (a + Z) y)) : ∃ w : Matrix (Fin (R.n a)) (Fin (R.n (a + Z))) (Op (c.Λ m).L),
    w ⬝ (R.bare h c m).act a (a + Z) y = (R.bare h c m).act a a 1 ∧ (R.bare h c m).act a (a + Z) y ⬝ w = (R.bare h c m).act (a + Z) (a + Z) 1 :=
  Yoneda.exists_inverse_of_rk ((R.bare h c m).act_one (b := a + Z) p (p.add cZ) (mem_step mem a)) ((R.bare h c m).one_act (b := a + Z) p (p.add cZ) (mem_step mem a)) l
    ((k.dim_eq h c m on cZ p).trans_le l)

include mem in
theorem dim_le_rank_act_add₂ (am : ample H a) (cg : Cvx g.1) (l : (R.bare h c m).dim a ≤ Mx.rk ((R.bare h c m).act a (a + Z) y)) :
    (R.bare h c m).dim (a + g) ≤ Mx.rk ((R.bare h c m).act (a + g) (a + g + Z) y) := by
  obtain ⟨n, f, cf, rfl, small⟩ : ∃ (n : ℕ) (f : Deg H), Cvx f.1 ∧ n • f = g ∧ Cvx (a - d • f).1 := let ⟨n, small⟩ := Robustness.Link.Wide.Cone.exists_root am (d • g)
    ⟨n + 1, (n + 1 : ℝ)⁻¹ • g, Limit.Divisors.smul_mem (by positivity) cg, by rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_succ, smul_inv_smul₀ (by positivity)], by rwa [smul_comm]⟩
  obtain ⟨z, div⟩ := Products.Lat.exists_divides Y cf
  clear cg
  induction n generalizing a with
  | zero => rwa [zero_smul, add_zero]
  | succ n ih =>
  rw [succ_nsmul', ← add_assoc]
  refine ih ((ample H).add am cf) ?_ (by rw [add_sub_right_comm]; exact small.add cf)
  have p := isConvex_of_ample am
  have q : Cvx (a + f).1 := p.add cf; have o : Cvx (a + Z).1 := p.add cZ; have top : Cvx (a + f + Z).1 := q.add cZ
  obtain ⟨w, -, inv⟩ := k.exists_inverse h c m on cZ mem p l
  obtain ⟨t, l⟩ := k.onto c m (a := a + Z) (δ := d • f) div (by rw [add_sub_right_comm]; exact small.add cZ) cf (add_right_comm ..) o
  refine (k.dim_eq h c m on cZ q).ge.trans (l.trans (le_trans (le_of_eq (congrArg Mx.rk ?_)) (Mx.rk_mul_le_left _ (∑ j, (R.bare h c m).act a (a + f) (z j) ⬝ w ⬝ t j))))
  refine .trans (Finset.sum_congr rfl fun j _ => ?_) (Matrix.mul_sum ..).symm
  have high : (z j).1 ∈ Y.all.sec ↑(a + f + Z - (a + Z)) := mem_shift (mem_step (div.mem j) a) Z
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (R.bare h c m).mul p q top (mem_step (div.mem j) a) (mem_step mem _), Subring.mem_center_iff.1 (z j).2,
    ← (R.bare h c m).mul p o top (mem_step mem a) high, Matrix.mul_assoc _ _ w, inv, (R.bare h c m).act_one o top high]

theorem exists_bijective : ∃ y : Subring.center Y.Ring, y.1 ∈ Y.all.sec Z ∧ ∀ m {a : Deg H}, Cvx a.1 → (R.bare h c m).dim a ≤ Mx.rk ((R.bare h c m).act a (a + Z) y) := by
  obtain ⟨⟨z, div⟩, Λ, _, χ, t, const, many⟩ := And.intro (Products.Lat.exists_divides Y cZ) (exists_many Y)
  have am (n : ℕ) : ample H ((1 / (n + 1) : ℝ) • 𝐡) := ⟨1 / (n + 1), by positivity, by rw [Over.lower, sub_self]; exact .zero⟩
  have all (i : I) := (Robustness.Link.Wide.Cone.eventually_injective (C := R.bare h c i.1) (isConvex_of_ample (am i.2.1)) cZ (ε := 1 / (i.2.2 + 1)) (by positivity) χ const many div.mem
    (fun _ j => Subring.mem_center_iff.1 (z j).2 _) fun b late => k.separates h c _ on cZ div (Robustness.Link.Wide.Cone.isConvex_of_isConvex_sub (isConvex_of_ample (am _)) late))
  obtain ⟨x, good⟩ := (Set.ne_univ_iff_exists_notMem _).1 fun e => Cardinal.not_countable_real (e ▸ Set.countable_iUnion fun i => (mem_cofinite.1 (all i)).countable)
  simp only [Set.mem_iUnion, not_exists, Set.mem_compl_iff, not_not] at good
  obtain ⟨y, mem, good⟩ : ∃ y : Subring.center Y.Ring, y.1 ∈ Y.all.sec Z ∧ ∀ m (n : ℕ), letI a := (1 / (n + 1) : ℝ) • 𝐡; (R.bare h c m).dim a ≤ Mx.rk ((R.bare h c m).act a (a + Z) y) :=
    ⟨⟨∑ j, χ (t x ^ j.1) * z j, sum_mem fun j _ => Subring.mul_mem _ (Subring.mem_center_iff.2 fun s => ((const _).2 s).symm) (z j).2⟩,
      show ∑ j, χ (t x ^ j.1) * (z j).1 ∈ _ from sum_mem fun j _ => by simpa only [zero_add] using Y.all.mul (const _).1 (div.mem j),
      fun m n => le_of_forall_pos_le_add fun ε p => (exists_nat_one_div_lt p).elim fun j l => le_trans (good (m, n, j)) (add_le_add le_rfl l.le)⟩
  refine ⟨y, mem, fun m a p => le_of_forall_pos_le_add fun ε pos => ?_⟩
  obtain ⟨n, -, near⟩ := ((tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun _ => Nat.one_div_pos_of_nat⟩).eventually ((k.isFlat h c m).thick p pos)).exists
  have l := k.dim_le_rank_act_add₂ h c m on cZ mem (am n) p (good m n)
  have big := k.big.smul (Nat.one_div_pos_of_nat (n := n))
  rw [add_comm _ a] at l
  generalize (1 / (n + 1) : ℝ) = θ at l near big
  have q : Cvx (a + θ • 𝐡).1 := p.add big.convex
  have one := mem_step (u := θ • 𝐡) (Y.all.one big.nonneg) a
  have u := ((R.bare h c m).rk_mul (c := a + θ • 𝐡 + Z) p q one (q.add cZ) (mem_step mem _)).2.2
  have v := ((R.bare h c m).rk_mul (b := a + Z) (c := a + θ • 𝐡 + Z) p (p.add cZ) (mem_step mem a) (q.add cZ) (mem_shift one Z)).1
  rw [mul_one] at u; rw [one_mul] at v
  linarith only [u, v, l, near]

end Inner.IsLean

namespace Yoneda.Sites
open NearSectionPair
variable {F : Type} [OpField F] (c : B.Cell tripleUltrafilter) [Consts Y.C F] [Serves Y.C F] {M : Y.Mod H} {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {N : Sites T A}
  {n : Deg H → ℕ} (R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (n a))

theorem isUnit_of_box (V₀ : c.Cover) {k} (q : Matrix (Fin k) (Fin k) N.tame) (h : ∀ m, IsUnit (q.map ((N.hom V₀.cell m).comp (Subring.inclusion inf_le_left)))) : IsUnit q := by
  obtain rfl | _ := eq_zero_or_neZero k
  · exact isUnit_of_subsingleton _
  obtain ⟨W, w, sq, e⟩ := exists_fold (Up Y.C) (q.map N.tame.subtype)
  obtain ⟨V, y, sq, e⟩ : ∃ (V : Matrix _ _ N.tame) (y : N.tame), V * V = 1 ∧ V * q * V = Matrix.diagonal fun _ => y := by
    refine ⟨.of fun i j => ⟨_, const_mem (W i j)⟩, ⟨∑ p : Fin k × Fin k, q p.1 p.2 * emb _ (Up F) (w p), sum_mem fun _ _ => mul_mem (Subtype.prop _) (const_mem _)⟩,
      Matrix.map_injective N.tame.subtype_injective ?_, Matrix.map_injective N.tame.subtype_injective ?_⟩ <;> beta_reduce
    · rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]; exact sq
    · rw [Matrix.map_mul, Matrix.map_mul, Matrix.diagonal_map (map_zero _)]; exact e
  have cell (c : B.Cell tripleUltrafilter) (m) : ‖c.loc m (N.Φ y)‖ = 1 := N.splits.norm_of_box V₀ (N.mem_ring.1 y.2.1)
    ((mul_eq_left₀ (by simp [NeZero.ne])).1 ((rk_folded _ sq e).symm.trans (Mx.isUnit_iff_rk.1 (h m)))) c
  have full : ‖N.Φ y‖ = 1 := (Laurent.rank_le_one _).antisymm ((cell c 0).ge.trans (show ‖N.splits.loc c 0 ⟨N.Φ y, N.splits.mem_ring.2 (N.mem_ring.1 y.2.1)⟩‖ ≤ _ by apply norm_loc_le))
  obtain ⟨u, eq⟩ := isUnit_iff_rank.2 ((N.norm_Φ y).symm.trans full)
  obtain ⟨z, (same : A.ι z = _)⟩ := y.2.2
  obtain ⟨v, rfl⟩ := isUnit_iff_rank.2 ((A.ι.rank_map z).symm.trans (same ▸ full))
  have unit : IsUnit y := ⟨⟨y, ⟨u⁻¹.1, N.mem_ring.2 (.of_mul N.splits (y := N.Φ y) (by rw [← map_mul, ← eq, u.inv_mul]; exact N.mem_ring.1 (one_mem _)) (N.mem_ring.1 y.2.1)
    fun c m => isUnit_iff_rank.2 (cell c m)), v⁻¹.1, left_inv_eq_right_inv (a := N.Φ y) (by rw [← same]; exact (map_mul A.ι ..).symm.trans (by simp))
      (by rw [← map_mul, ← eq, u.mul_inv, map_one])⟩, Subtype.ext (u.mul_inv_of_eq eq), Subtype.ext (u.inv_mul_of_eq eq)⟩, rfl⟩
  have inv : IsUnit V := ⟨⟨V, V, sq, sq⟩, rfl⟩
  rw [← inv.mul_left_iff, ← inv.mul_right_iff, e]; exact unit.map (Matrix.scalar _)

set_option maxHeartbeats 800000 in
theorem exists_local_of_box (V₀ : c.Cover) {s} (j : Joins a b s) (same : Mx.rk ((inner R).act a a 1) = Mx.rk ((inner R).act b b 1))
    (inv : ∀ m, ∃ w : Matrix (Fin ((inner R).n a)) (Fin ((inner R).n b)) (Op (V₀.cell.Λ m).L), w ⬝ (inner R).on V₀.cell m a b s = (inner R).on V₀.cell m a a 1) :
    ∃ W : Matrix (Fin (n a)) (Fin (n b)) (Op A.L), (∀ i j, W i j ∈ (inner R).ring N.splits) ∧
      letI Z : Matrix (Fin (n b)) (Fin (n a)) (Op A.L) := (inner R).act a b s; W ⬝ Z = (inner R).act a a 1 ∧ Z ⬝ W = (inner R).act b b 1 := by
  have k := j.1
  obtain ⟨ρ, val⟩ : ∃ ρ : N.tame →+* Op A.L, ∀ x, A.ι (ρ x) = N.Φ x := by
    choose ρ e using fun x : N.tame => show ∃ z, A.ι z = N.Φ x from x.2.2
    refine ⟨.mk' ⟨⟨ρ, ?_⟩, fun _ _ => ?_⟩ fun _ _ => ?_, e⟩ <;> apply A.ι.injective <;> simp [e]
  have inj {α β : Type} := Matrix.map_injective (m := α) (n := β) (f := ρ) fun x y e => Subtype.ext <| sub_eq_zero.1 <| norm_eq_zero.1 <| by
    rw [← N.norm_Φ, map_sub, ← val, ← val, e, sub_self, norm_zero]
  let κ : Up Y.C →+* N.tame := (emb (Up Y.C) (Up F)).toRingHom.codRestrict _ const_mem
  let Z : Matrix _ _ N.tame := .of fun x y => ⟨_, Row.mat_mem (R a k) (R b j.2) j x y⟩
  have ez : Z.map ρ = (inner R).act a b s := Matrix.ext fun x y => A.ι.injective ((val _).trans (congrFun₂ (ι_act R j) x y).symm)
  have one {a : Deg H} (k : Cvx a.1) : ∃ p : Matrix (Fin (n a)) (Fin (n a)) (Up Y.C), p * p = p ∧ Mx.rk p = Mx.rk (R a k).P ∧ (p.map κ).map ρ = (inner R).act a a 1 := by
    have e : (((R a k).U * (R a k).P * (R a k).V).map κ).map ρ = (inner R).act a a 1 :=
      Matrix.ext fun x y => A.ι.injective ((val _).trans (congrFun₂ ((ι_act R (.one k)).trans (congrArg (Matrix.map · N.Φ) (R a k).mat_one)) x y).symm)
    exact ⟨_, by simp only [mul_assoc]; simp only [← mul_assoc (R a k).V, Row.inv, ← mul_assoc (R a k).P, (R a k).idem],
      (Mx.rk_map (φ := ρ.comp κ) (norm_hom _) _).symm.trans ((congrArg Mx.rk e).trans (rk_one R k)), e⟩
  obtain ⟨⟨p, pp, x, ep⟩, q, qq, y, eq⟩ := And.intro (one k) (one j.2)
  obtain ⟨U, V, uv, vu, pu, qv⟩ := Mx.exists_equivalent pp qq (x.trans (.trans ((rk_one R k).symm.trans (same.trans (rk_one R j.2))) y.symm))
  have zp : Z * p.map κ = Z := inj (by beta_reduce; rw [Matrix.map_mul, ez, ep]; exact ((inner R).mul (.one k) j).trans (congrArg _ (mul_one _)))
  have qz : q.map κ * Z = Z := inj (by beta_reduce; rw [Matrix.map_mul, ez, eq]; exact ((inner R).mul j (.one j.2)).trans (congrArg _ (one_mul _)))
  have map {α β γ : Type} [Fintype β] {U : Matrix α β (Up Y.C)} {V : Matrix β γ (Up Y.C)} {p : Matrix α γ (Up Y.C)}
      (e : U * V = p) : U.map κ * V.map κ = p.map κ := by rw [← e, Matrix.map_mul]
  obtain ⟨W, left, right⟩ := inverse_of_unit (map uv) (map vu) (map pu) zp qz <| isUnit_of_box c V₀ _ fun m => by
    obtain ⟨w, l⟩ := inv m
    generalize V₀.cell = c at w l ⊢
    generalize e : (N.hom c m).comp (Subring.inclusion inf_le_left) = ψ
    have see {α β : Type} (x : Matrix α β N.tame) : c.mat m (x.map ρ) = x.map ψ := e ▸ Matrix.ext fun _ _ => congrArg (c.loc m) (val _)
    rw [Inner.on, Inner.on, ← ez, ← ep] at l; erw [see, see] at l
    exact unit_of_inverse ψ (map uv) (map pu) l (by rw [map vu, qz])
  refine ⟨W.map ρ, fun x y => (inner R).mem_ring.2 ?_, ?_⟩
  · rw [Matrix.map_apply, val]; exact ⟨N.mem_ring.1 (W x y).2.1, N.fixed _⟩
  rw [← ez, ← ep, ← eq, ← left, ← right]; exact ⟨Matrix.map_mul.symm, Matrix.map_mul.symm⟩

def _root_.FormsAsCovers.Summit.Prime.Inner.allPoles (R : Inner Y H A) (h : B.SplitsAt tripleUltrafilter) : R.Poles h where
  Mem u y := Cvx u.1 ∧ y.1 ∈ Y.all.sec u ∧ ∀ {a : Deg H}, Cvx a.1 → ∃ W : Matrix (Fin (R.n a)) (Fin (R.n (a + u))) (Op A.L), (∀ i j, W i j ∈ R.ring h) ∧
    W ⬝ (R.act a (a + u) fun _ => y) = R.act a a 1 ∧ (R.act a (a + u) fun _ => y) ⬝ W = R.act (a + u) (a + u) 1
  one := ⟨.zero, Y.all.one le_rfl, fun {a} p => by
    have := (R.mul (.one p) (.one p)).trans (congrArg _ (mul_one 1))
    rw [add_zero]; exact ⟨R.act a a 1, Inner.act_mem (.one p), this, this⟩⟩
  mul {u v y z} s t := ⟨s.1.add t.1, add_comm v u ▸ Y.all.mul t.2.1 s.2.1, fun {a} p => by
    have i : Joins a (a + u) fun _ : I => y.1 := ⟨p, p.add s.1, fun _ => mem_step s.2.1 a⟩
    have j : Joins (a + u) (a + u + v) fun _ : I => z.1 := ⟨i.2, i.2.add t.1, fun _ => mem_step t.2.1 _⟩
    obtain ⟨⟨U, x, l, r⟩, V, x', l', r'⟩ := And.intro (s.2.2 p) (t.2.2 i.2)
    rw [← add_assoc, show (R.act a (a + u + v) fun _ => (z * y).1) = _ from (R.mul i j).symm]
    refine ⟨U ⬝ V, fun _ _ => sum_mem fun _ _ => MulMemClass.mul_mem (x ..) (x' ..), ?_, ?_⟩
    · rwa [Matrix.mul_assoc, ← Matrix.mul_assoc V, l', R.mul i (.one i.2), one_mul]
    rwa [Matrix.mul_assoc, ← Matrix.mul_assoc _ U, r, ← Matrix.mul_assoc, R.mul (.one i.2) j, mul_one]⟩
  isConvex := And.left
  sec x := x.2.1
  inv x := x.2.2

theorem _root_.FormsAsCovers.Summit.Prime.Inner.Poles.all {R : Inner Y H A} {h} (p : R.Poles h) {y} (k : p.Mem Z y) : (R.allPoles h).Mem Z y := ⟨p.isConvex k, p.sec k, p.inv k⟩

theorem isLean (reg : IsRegular M) (base : Cvx o.1) (big : X.IsBig H) (thick : (inner R).IsThick) (generic : (inner R).genericCone.IsRegular)
    (off : ∀ x, Lies B.rowsᶜ (N.Φ (QuaternionForms.move T.free x))) (mono : ∀ k, ∀ φ ∈ 𝓑 k, ∃ x, T.IsMonomial φ x) : (inner R).IsLean 𝓑 := by
  refine ⟨big, thick, generic, fun c m _ p => (size_eq c m R p).trans (rk_one R p).symm,
    fun c m _ _ _ _ _ _ div small => size_le c m R reg div (by rw [add_sub_right_comm]; exact small.add base), fun {k φ} i => ?_⟩
  obtain ⟨x, h⟩ := mono k φ i
  exact ⟨_, h.mem, h.isUnit.map _, _, off x, fun _ _ _ _ cv p q => act_mirrored R cv p q h.mirrored⟩

include c in
theorem exists_pole (k : (inner R).IsLean 𝓑) (on : OnBase 𝓑 Z) (cZ : Cvx Z.1) : ∃ y, ((inner R).allPoles N.splits).Mem Z y := by
  obtain ⟨V⟩ : Nonempty c.Cover := inferInstance
  obtain ⟨y, mem, l⟩ := k.exists_bijective N.splits V.cell on cZ
  exact ⟨y, cZ, mem, fun {a} p => exists_local_of_box (b := a + Z) c R V ⟨p, p.add cZ, fun _ => mem_step mem a⟩
    ((k.size c 0 p).symm.trans ((k.dim_eq N.splits c 0 on cZ p).symm.trans (k.size c 0 (a := a + Z) (p.add cZ))))
    fun m => (k.exists_inverse N.splits V.cell m on cZ mem p (l m p)).imp fun _ => And.left⟩

end Sites

theorem Host.lies_free {F : Type} [OpField F] [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} (h : Host A S.toTwin) (p : Placing B T) :
    ∀ x, Lies B.rowsᶜ ((h.sites p).Φ (QuaternionForms.move T.free x)) := mk₃_surjective.forall.2 fun x => by
  rw [show (h.sites p).Φ (QuaternionForms.move T.free (mk₃ x)) = UltraPower.mk tripleUltrafilter fun q => placed h.ψ p.J (QuaternionForms.move T.free (x q)) from (limHom_move ..).trans (limHom_mk ..)]
  refine UltraPower.lies_mk tripleUltrafilter fun q => h.ψ.lies_iff.2 ?_
  change Lies _ (Bunch.of (QuaternionForms.move p.J (QuaternionForms.move T.free (x q))))
  rw [move_move, show T.free.trans p.J = p.site.trans head from Function.Embedding.ext p.free, ← move_move]
  exact Bunch.incl.lies_iff.2 ((lies_move p.site (Nominal.lies (x q))).mono (by simp [p.range_site]))

end FormsAsCovers.Summit.Prime.Yoneda
