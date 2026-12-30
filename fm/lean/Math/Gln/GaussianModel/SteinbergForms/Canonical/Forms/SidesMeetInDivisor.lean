import Gln.GaussianModel.SteinbergForms.Canonical.Forms.IdealSum
import Gln.GaussianModel.SteinbergForms.Canonical.Forms.Hartogs
import Gln.GaussianModel.SteinbergForms.Canonical.Forms.LangtonFibres

noncomputable section
namespace SteinbergForms.Canonical.Forms
open GaussianFoundations RankTwoForms Filter Finset Filling Filling.FilledFibreForms
open ValuedField hiding Lies Apart vol
open GaussianFoundations.Laurent (Lies)
open SteinbergRankThree (Bop)
open Divisor (std)

set_option linter.unusedSectionVars false

variable {m : ℕ} [NeZero m] {w : Width} {t : ℝ}

theorem len_lat_sub {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] (X Y : K.Sub ι) (p : 0 ≤ t) : t * rk X ≤ t * rk Y + len (lat X) (sub Y ⊔ ball t) := by
  have e : lat X ⊓ (sub Y ⊔ ball t) = lat X ⊓ (lat Y ⊔ ball t) := by
    rw [sup_comm, lat.eq_1 Y, sup_comm (_ ⊓ _), ← sup_inf_assoc_of_le _ (ball_le_ball p), ← inf_assoc, inf_of_le_left (b := ball 0) (inf_le_left.trans (lat_le_ball _))]
  rw [len_congr_right e, ← len_lat_ball _ p, ← len_lat_ball _ p, add_comm, ← len_sup_eq (lat X) (lat Y) (ball t)]; exact len_mono_left le_sup_left _

theorem len_into [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {f : K.Map ι κ} {F Q P} (p : 0 ≤ t) (int : f.act (lat F) ≤ ball 0)
    (h : lat F ⊓ f.submodulePreimage (sub P ⊔ ball t) ≤ sub Q ⊔ ball t) : t * rk F + len (lat P) (ball t) ≤ len (lat Q) (ball t) + len (f.act (lat F) ⊔ lat P) (ball t) := by
  have near : f.act (lat F) ≲ ball t := int.trans_within (by within)
  have := Frames.len_congr (M := lat F) (X := f.submodulePreimage (lat P ⊔ ball t)) (fun _ a b => h ⟨a, preact_mono f (sup_le_sup_right inf_le_left _) b⟩)
    (near.imp fun _ h => act_le_iff.1 (le_sup_of_le_right (by simpa using h)))
  rw [len_sup_eq _ _ _ (near.sup (by within)), len_act_eq _ _ _ (near.trans_le le_sup_right), len_lat_ball Q p]; linarith [len_lat_sub F Q p]

theorem ChartWithDepth.corner {τ} (C : ChartWithDepth m τ) {c : C.strict} (nef : 0 ≤ w) (h : C.IsForm w c) (inv : letI := C.datum; Limit.Inverts C.Y (C.scaled w) c) : C.monomials.Corner c w := by
  classical
  let := C.datum
  intro s t z is v
  have off := lies_sub.1 (C.lies_strict.2 h.2)
  obtain ⟨g, fix, o⟩ := off.exists_copy C.Y.countable (Laurent.Nominal.lies z)
  let e (k : Fin 2) (i : Fin (m + 1)) := if ∃ n, (C.swap k, ⟨i, n⟩) ∈ s then (C.scale k * t).toNNReal else (C.scaled (v + w) k).toNNReal
  have single (j : Len.Var m) : Divisor.mono Wall.coord (C.exponent j.2 (Pi.single j.1 t)) = .single (.coord (C.swap.symm j.1) j.2) (C.scale (C.swap.symm j.1) * t).toNNReal := by
    rw [C.mono_exponent _ (is j).1, Fintype.sum_eq_single (C.swap.symm j.1), Real.coe_toNNReal _ (mul_nonneg (C.scale_pos _).le (Pi.single_nonneg.1 (is j).1))] <;>
      simp +contextual [scaled_apply, Equiv.eq_symm_apply]
  have takes u (j : s) := C.takes (f := g • z j) (v := u - Pi.single j.1.1 t) (u := u) (C.smul_integral g (C.monomials.mem (is j))) (o.apply _) (by simp)
  have eq u (l : u ≤ v + w) : Frames.ideal C.Y (fun j : s => C.scaled (u - Pi.single j.1.1 t)) (C.scaled u) (g • z · |>.1) = lat (Limit.corner C.Y e (std _ (C.scaled u))) := by
    rw [Frames.ideal_monomials (e := fun j : s => C.exponent j.1.2 (Pi.single j.1.1 t)) (fun j => ⟨_, by convert (is j).2.choose_spec.perm g using 1; simp⟩)
      (takes u · |>.2) fun j => by simp [C.deg_exponent _ (is j).1]]
    simp only [single]
    refine congrArg _ (le_antisymm (Finset.sup_le fun j _ => le_sup_of_le (mem_univ (C.swap.symm j.1.1, j.1.2)) (by simp [e, j.1.2.2])) (Finset.sup_le fun j _ => ?_))
    by_cases n : (C.swap j.1, j.2) ∈ s; exact le_sup_of_le (mem_univ ⟨_, n⟩) (by simp [e, j.2.2, n])
    refine (rk_eq_zero.1 (le_antisymm ?_ (rk_nonneg _))).trans_le bot_le
    grw [Frames.part, ← (Frames.Acts.one (sub_le_self _ (by simp))).image_frame, Lin.Map.rk_image_le, C.Y.rk_frame, Divisor.volume, prod_eq_zero (mem_univ j.1)]
    · simp [NeZero.ne m]
    · simp [e, n, C.scaled_mono l j.1, -map_add]
  have i u := C.row_eq' (x := fun j : s => z j) g (takes u)
  have T := C.takes (v := v) h.1 off le_rfl
  have j := C.row_eq' (v := Sum.elim (fun _ : Unit => v) fun j : s => v + w - Pi.single j.1.1 t) (x := Sum.elim (fun _ => c) (z ·)) (T := C.scaled (v + w)) g
    (by rintro (_ | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, ← val_smul, fix]; exacts [T, takes (v + w) j])
  have l := len_into C.pos.le (by simpa only [Frames.sections, C.Y.gauss_lattice] using T.le.trans ((C.Y.gauss_lattice _).trans_le inf_le_right))
    (inv.into (C.scaled_nonneg nef) (Fibre.integral_iff.2 h.1) h.2 (e := e) (D := std _ (C.scaled v)) (E := std _ (C.scaled (v + w))) (by simp))
  rw [← eq _ le_rfl, ← eq v (le_add_of_nonneg_right nef), i, i, C.rk_frame, ← C.Y.gauss_lattice] at l
  rw [Frames.ideal, ← univ_disjSum_univ, sup_disjSum, univ_unique, sup_singleton] at j
  simp only [Sum.elim_inl, Sum.elim_inr, fix] at j
  replace l := l.trans (add_le_add_right j.le _)
  exact le_of_mul_le_mul_left (by rw [Len.rest, Len.modulo]; linarith) C.unit_pos

namespace Setting
variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] (X : Setting m ι) {Z : ∀ p, (X.C p).Pt → Bool} {p : ι}

def parting (cuts : X.Q.Cuts Z) {w : ι → _} {s : ∀ _, _} (h : ∀ p, (X.C p).Separates (Z p) 1 (w p) (s p)) (z : 0 < t) (l : t ≤ 1) : X.SeparatedRationalCut Z t :=
  have mem b p : s p b ∈ (X.slab p).integral ((X.slab p).real (w p)) := by simpa [ChartWithDepth.integral] using (h p).int b
  { pos := z, le := l.trans X.τ.2, near := cuts, s b p := ⟨_, _, mem b p⟩
    low b p := let := (X.C p).datum; (Fibre.low_coe.1 ((h p).low b)).mono fun _ h e => Low.mono ⟨Bop.deep_iff.1 (by simpa [e] using! h)⟩ l
    unit p := let := (X.C p).datum; ((h p).unit _ X.pos.le).ge.trans_eq <| (X.C p).mean.congr_ae <|
      ((X.slab p).low_strict ⟨_, _, add_mem (mem true p) (mem false p)⟩).mono fun _ h => (lenIn_eq h.1 _).trans (lenIn_eq (h.mono (s := -1)).1 _).symm }

variable {X} (P : X.SeparatedRationalCut Z X.θ)

theorem SeparatedRationalCut.full (p) : IsUnit ((X.slab p).ofStrict (P.s true p + P.s false p)).1 := ChartWithDepth.unit_of _ tendsto_const_nhds fun _ => (sub_zero _).trans_le (P.unit p)

theorem SeparatedRationalCut.poles (one : X.θ = 1) (h : (X.C p).Meets (Z p)) : ∃ v, vol m v < (X.slab p).strictLen.row v ![P.s true p, P.s true p + P.s false p] := by
  let := (X.C p).datum
  obtain ⟨δ, d, joined⟩ := h.joined
  let v := (X.slab p).real (dg δ)
  refine ⟨v, not_le.1 fun le => ?_⟩
  obtain ⟨z, hz, u, hu, eq, l⟩ := (X.slab p).solve_strict v (P.s true p) v fun _ : Unit => P.s true p + P.s false p
  have V : 0 < vol m v := vol_pos fun k => mul_pos d ((X.C p).steps.pos k)
  have full : IsUnit (ChartWithDepth.ofStrict _ z).1 := ChartWithDepth.unit_of _ tendsto_const_nhds fun _ => show X.θ - 0 ≤ (X.C p).size X.θ z by
    have i := (X.slab p).le_strictLen v (P.s true p + P.s false p); have j := P.unit p
    grw [Len.sub (u := (Option.elim · v fun _ => v)) _ (v := fun _ => v) (f := .of fun _ : Unit => ![P.s true p, P.s true p + P.s false p]) id (Option.elim · 0 1)
      (by rintro _ (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)] at l
    simp only [ChartWithDepth.θ, θ] at *; simp only [one, div_one] at *; nlinarith
  have unit : IsUnit (X.scalar (X.θ - X.θ) p).1 := ChartWithDepth.unit_of _ (t := fun _ => X.θ - X.θ) (by simp) fun _ => X.size_power p (by simp)
  replace eq : (ChartWithDepth.ofStrict _ (P.s true p * z)).1 = ChartWithDepth.ofStrict _ ((P.s true p + P.s false p) * u ()) := ChartWithDepth.ofStrict_eq _ (by simpa [dotProduct] using eq.le)
  have zero b (x y : (X.slab p).strict) (e : (ChartWithDepth.ofStrict _ (P.s b p * y)).1 = ChartWithDepth.ofStrict _ ((P.s true p + P.s false p) * x)) : P.test b p * ChartWithDepth.ofStrict _ x = 0 := by
    rw [← (P.full p).mul_right_eq_zero, ← (central P.fixed _).left_comm, ← Subring.coe_mul, ← map_mul, ← e, map_mul, Subring.coe_mul, ← mul_assoc, P.test_low (P.low b p), zero_mul]
  have deep := joined (z - u ()).1 (by simpa [ChartWithDepth.integral, v] using! show _ ∈ ChartWithDepth.integral _ v from sub_mem hz (hu ())) <| by
    have := zero false (z - u ()) z (by simp only [mul_sub, map_sub, AddSubgroupClass.coe_sub, ← eq]; simp [add_mul])
    rw [test, mul_assoc, unit.mul_right_eq_zero] at this
    refine one ▸ .trans (congrArg _ (funext fun y => ?_)) (ChartWithDepth.size_zero _ (f := fun y => (if Z p y = false then 1 else 0) * (z - u ()).1 y) (fun _ => rfl) this)
    cases Z p y <;> simp
  have k : X.scalar (3 / 4) p * ChartWithDepth.ofStrict _ (z - u ()) = 0 := (map_mul (ChartWithDepth.ofStrict _) (X.strict p (X.power _)) _).symm.trans <|
    ChartWithDepth.ofStrict_low _ (deep.mono fun _ h => (((X.low_power p (t := 3 / 4) (by norm_num)).mul ⟨Bop.deep_iff.1 h⟩).mono (s := X.θ) :))
  replace k := congr(P.test true p * ($k).1)
  rw [Subring.coe_mul, (central P.fixed _).left_comm, map_sub, AddSubgroupClass.coe_sub, mul_sub, zero _ _ _ eq, sub_zero, ← mul_assoc, Subring.coe_zero, mul_zero,
    full.mul_left_eq_zero, ← (central P.fixed _).eq, test, mul_assoc, unit.mul_right_eq_zero] at k
  refine (ChartWithDepth.size_zero _ (f := fun y => (if Z p y = true then 1 else 0) * X.op p (X.power (3 / 4))) (fun _ => rfl) k).not_gt <|
    lt_of_lt_of_le (by simpa [Weight.ite_const] using h.mass) ((X.C p).mean.mono (f := fun y => if Z p y then 1 / 4 else 0) fun y => ?_)
  have := X.size_power p (t := 3 / 4) (by norm_num)
  dsimp only; split; swap; exact len_nonneg ..
  simp [Chart.size] at this ⊢; linarith

theorem SeparatedRationalCut.isIdeal (one : X.θ = 1) (h : (X.C p).Meets (Z p)) (nef : 0 ≤ w) (mem : ∀ b, P.s b p ∈ form w) (corner : (X.slab p).monomials.Corner (P.s true p + P.s false p) w) :
    Langton.IsIdeal (theory X.A) (2 * m - 1) {p | ∀ j, p.X.deg j = 0 ∧ ∃ b, P.cut.eqn b * Round.Cx.mat p.b () j = 0} := by
  obtain ⟨v, l⟩ := P.poles one h
  refine P.cut.isIdeal (X.factor p) (s := fun b p => ChartWithDepth.ofStrict _ (P.s b p)) (fun b => funext fun p => P.eqn_iff.2 (P.test_low (P.low b p)))
    (le_expect univ_nonempty fun p _ => by simpa using! (ChartWithDepth.norm_unit _ 1 (P.full p)).ge) <| (corner.big (mem _) (add_mem (mem _) (mem _)) nef l).imp fun _ h =>
      ⟨h.1, h.2.mono fun t l => l.trans (div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) (by positivity))⟩
  have le b : ((X.slab p).strictLen.row (dg t) fun _ : Unit => P.s (!b) p) ≤ ℓ.row (dg t) fun _ : Unit => P.eqn b p :=
    have u : IsUnit (X.scalar (X.θ - X.θ) p).1 := ChartWithDepth.unit_of _ (t := fun _ => X.θ - X.θ) (by simp) fun _ => X.size_power p (by simp)
    (ChartWithDepth.len_ofStrict ..).ge.trans (ChartWithDepth.formLen_kernel _ _ (.of fun _ _ => u.unit⁻¹.1) (by ext; simp [Matrix.mul_apply, eqn, ← mul_assoc, -sub_self]))
  refine (Len.le _ (v := fun _ => dg t) (f := .of fun (_ : Unit) b => P.s (!b) p) 1 (.of fun b => ![bif b then 0 else 1, 1]) (by simp [Maps, Filtered.one_mem])
    (by ext1 _ j; fin_cases j <;> simp [Matrix.mul_apply, add_comm])).trans ((Len.le_entries ..).trans ((Fintype.sum_unique _).trans_le (sum_le_sum fun b _ => le b)))

end Setting

theorem aligned {W} {C : Bool → Chart (m + 1)} [∀ p, letI := (C p).datum; HasRationals (C p).K] {Q : Rational C} (spans : Q.Spans) {Z} (cuts : Q.Cuts Z) {q : Bool → ℕ}
    [∀ p, NeZero (q p)] (apart : ∀ p, ∃ w s, (C p).Separates (Z p) 1 w s) {o} (meets : (C o).Meets (Z o))
    (wide : ∀ p, letI := (C p).datum; ∃ S, ∃ c > 0, ∀ T > 0, Nonempty ((C p).Y.Wide (Z p) S (q p) W c T)) (large : m ≤ W) : Aligned C q := by
  have pos := (NeZero.pos m).trans_le large
  obtain ⟨slab, rfl⟩ : ∃ slab : Bool → ChartWithDepth m ⟨1, le_rfl⟩, (slab · |>.toChart) = C := ⟨(⟨C ·⟩), rfl⟩
  let X : Setting m Bool := ⟨_, slab, Q, spans⟩
  have this p : letI := (slab p).datum; ∃ w s, (slab p).Separates (Z p) 1 w s ∧ (p = o → 0 ≤ w ∧ Off (slab p).sites (s true + s false) ∧ Limit.Inverts (slab p).Y w (s true + s false)) := by
    obtain rfl | n := eq_or_ne p o
    · obtain ⟨w, l, s, h, k⟩ := meets.corner; exact ⟨w, s, h, fun _ => ⟨l, k⟩⟩
    · simpa [n] using apart p
  choose w s sep corner using this
  obtain ⟨nef, off, inv⟩ := corner o rfl
  let P : X.SeparatedRationalCut Z X.θ := X.parting cuts sep one_pos le_rfl
  have mem b : P.s b o ∈ form ((X.slab o).real (w o)) := show s o b ∈ ChartWithDepth.integral _ _ by simpa [ChartWithDepth.integral, X] using (sep o).int b
  replace nef : 0 ≤ (X.slab o).real (w o) := fun k => mul_nonneg (nef _) ((slab o).steps.pos k).le
  have ideal := P.isIdeal rfl meets nef mem (ChartWithDepth.corner _ nef ⟨add_mem (mem _) (mem _), off⟩ (by rwa [ChartWithDepth.scaled_real]))
  choose S c z F using wide
  obtain ⟨T, t, big⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun p => (tendsto_natCast_atTop_atTop.atTop_mul_const (z p)).eventually_ge_atTop (W : ℝ))).exists
  lift T to ℕ+ using t
  let σ p := (slab p).steps.times T
  obtain ⟨r, r0, small⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun p => eventually_all.2 fun s =>
    (tendsto_id.atTop_div_const two_pos).eventually_ge_atTop ((W + 2) * (σ p).step s))).exists
  let one : Set.Icc (-1 : ℝ) 1 := ⟨1, by simp⟩
  obtain ⟨G, poly, ⟨μ, μ0, t, diag⟩, kills⟩ := ideal.exists_poly ((theory_extends _).cells (base _)) (by convert (theory_extends X.A).dim using 1; have := NeZero.pos m; omega)
    (r := r) (c := σ) (S := fun T => P.cut.sides (by positivity))
    (fun p U => P.fibre (p := p) (T := U * T) _ (F p _ (U * T).pos).some ((one_le_div (by positivity)).2 ((big p).trans (by have := z p; gcongr; simp [Nat.one_le_iff_ne_zero]))) one
      fun a => funext fun _ => by simp [ChartWithDepth.real, σ, X]; ring) small
    (fun p _ => Submodule.smul_mem _ _ (farSides_mem large _ _)) (fun _ p b j => ⟨b.pure.deg j, p, (b.mem j).2⟩) (2 * m)
  obtain ⟨A, B, sum, h⟩ := Langton.Scale.exists_ratio poly diag
  replace h p : (slab p).steps.slant (q p) 1 * A + (slab p).steps.slant (q p) 0 * B = 0 := mul_left_cancel₀ (a := (T : ℝ)) (by simp) <| by
    have := h (σ p) (q p) fun x l => by simpa [one, farSides] using kills p x l
    simp only [Langton.Scale.slant, σ, Langton.Scale.times_swap, Langton.Scale.times_step] at this ⊢; linarith
  exact mul_left_cancel₀ μ0.ne' (by
    rw [← sum]
    linear_combination ((slab false).steps.slant (q false) 1 - (slab false).steps.slant (q false) 0) * h true + ((slab true).steps.slant (q true) 0 - (slab true).steps.slant (q true) 1) * h false)

end SteinbergForms.Canonical.Forms
