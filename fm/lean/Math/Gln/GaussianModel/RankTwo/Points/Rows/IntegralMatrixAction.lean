import Gln.GaussianModel.RankTwo.Points.Rows.SizesAtPlaces
import Gln.GaussianModel.RankTwo.Planes.Matrices.Rank
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.TestAtPlace
import Gln.GaussianModel.RankTwo.Points.Rows.TwistMorphisms
import Gln.GaussianModel.Foundations.Motives.Reductions.Main

noncomputable section
namespace RankTwoForms.Planes.Frame
open GaussianFoundations GaussianFoundations.Motives Maass Filter Polynomial Lin.Sub
open GaussianFoundations.Reduction (Reduces)
open RankTwoForms.Points.Rows (Sends reduce reduce_eq)
open Maass.Reduction.ValuationRanks.Valuations (ord)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Q : Width τ} (F : Frame W Q) {V : L.Div} {v : L.Place}
  {d s t ε : ℝ} {κ κ' : Type} [Finite κ] [Finite κ'] {c : Qbar}

theorem sends {a} {o : ℝ} (k : HasOrder v V o) (q : 0 < o) (h : Entries (W.SizeAt V ((s - t) • V)) a) (p : 0 ≤ s) (p' : 0 ≤ t) :
    Sends v (F.act a) (s * o) (t * o) := by
  obtain ⟨E, l, h, -⟩ := h.exists_size
  let U := (E - (s - t) • V) ⊔ 0
  have d : U ⊓ V = 0 := Subtype.ext <| funext fun z => by
    have a : 0 ≤ V.1 z := k.effective z
    have b : V.1 z ≠ 0 → _ := l z
    change min (max (E.1 z - ((s - t) • V).1 z) 0) (V.1 z) = 0
    grind
  have u : HasOrder v U 0 := hasOrder_iff.2 ⟨le_sup_right, le_rfl, by
    have := ordAt_inf (V := U) le_sup_right k.effective v
    rw [d, (HasOrder.zero v).ordAt, k.ordAt] at this
    simpa [q.not_ge] using this.symm⟩
  refine ⟨_, _, (u.add (k.smul p)).congr (zero_add _), k.smul p', ((F.mor_act h).add_const (-(U + s • V))).mono (by simp) fun _ => ?_⟩
  have : E - (s - t) • V ≤ U := le_sup_left
  rw [← sub_nonneg] at this ⊢
  convert this using 1; module

variable (z : 0 ≤ V) (o : 0 < ord V v) (p : 0 < d)

include z o p in
theorem reducesAt_act {a} (h : Entries (W.Integral V) a) : Reduces (redAt v d) (F.act a) (reduce v d (F.act a)) :=
  Sends.reduces (b := 0) ((hasOrder_ord z o).regular o) p (by simpa using F.sends (s := 0) (t := 0) (hasOrder_ord z o) o (by simpa using h) le_rfl le_rfl)

def modAt : Acts Q (W.Integral V) (Loc v d) where
  act a := reduce v d (F.act a)
  act_one := reduce_eq (by rw [F.act_one]; exact .id)
  act_congr h e := by rw [F.act_congr h.adm e]
  act_add h h' := reduce_eq (by rw [F.act_add h.adm h'.adm]; exact (F.reducesAt_act z o p h).add (F.reducesAt_act z o p h'))
  act_mul h h' := reduce_eq (by rw [F.act_mul h.adm h'.adm]; exact (F.reducesAt_act z o p h).comp (F.reducesAt_act z o p h'))

theorem reducesAt {ι ι' : τ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] (A : Space Q ι κ) (B : Space Q ι' κ') {a} (h : Entries (W.Integral V) a) :
    Reduces (redAt v d) (F.op A B a) ((F.modAt z o p).op A B a) := by
  have := Fintype.ofFinite κ; have := Fintype.ofFinite κ'
  rw [funext₂ (F.op_apply A B), funext₂ ((F.modAt z o p).op_apply A B)]
  exact .blocks (u := fun l k x => F.act (A.part B a l k) (fun _ => x) ()) (u' := fun l k x => (F.modAt z o p).act (A.part B a l k) (fun _ => x) ())
    fun l k => F.reducesAt_act z o p (h.part A B l k)

theorem graph_modAt {a} (h : Entries (W.Integral V) a) : ((F.modAt z o p).act a).graph = redAt v d (F.act a).graph :=
  rel_ext fun x y => Lin.Map.rel_graph.trans ((F.reducesAt_act z o p h).rel_iff (fun _ _ => Lin.Map.rel_graph) x y).symm

theorem stable_modAt {Y : (Loc v d).Sub κ} (h : On F.sitesᶜ Y) : (F.modAt z o p).Stable Y := fun _ e _ => mem_of_rk_tens <| by
  rw [F.graph_modAt z o p e, ← tens_comm, rk_reindex, rk_tens_redAt h (by rw [compl_compl]; exact F.on_act e.adm), Spec.rk_eq, mul_comm]

theorem scalar_mem_modAt {y} (h : W.Integral V y) {Y : (Loc v d).Sub κ} {x} (m : x ∈ Y) :
    (fun k => (F.modAt z o p).act (fun i => y i • 1) (fun _ => x k) ()) ∈ Y := by
  refine mem_of_rk_tens ?_ m
  rw [F.graph_modAt z o p (.scalar h), ← tens_comm, rk_reindex, rk_tens_redAt (on_univ Y) (by simpa using F.on_scalar h.adm), Spec.rk_eq, mul_comm]

theorem range_modAt {y} (h : W.SizeAt V (-(t • V)) y) (h' : W.SizeAt V (t • V) y⁻¹) (n : ∀ i, y i ≠ 0) (q : 0 ≤ t) :
    ((F.modAt z o p).act fun i => y i • 1).range = twistAt v d (t * ord V v) := by
  have k := hasOrder_ord z o
  have a := F.sends (s := 0) (t := t) k o (.scalar (x := y) (by convert h using 2; module)) le_rfl q
  have b := F.sends (s := t) (t := 0) k o (.scalar (x := y⁻¹) (by simpa using h')) q le_rfl
  have c := F.sends (s := 0) (t := 0) (a := fun _ => 1) k o (by simp) le_rfl le_rfl
  rw [zero_mul] at a b c; rw [F.act_one] at c
  simpa [Lin.Map.range] using! Sends.range_eq (k.regular o) p a b c rfl rfl (by
    rw [← F.act_mul (.scalar h.adm) (.scalar h'.adm)]; simp [n, F.act_one])

variable [Q.Linear] [Fact (W.infty ⊓ V = 0)]

theorem reducesAt_oper {T} (h : IsOper (W.Integral V) T) : Reduces (redAt v d) (F.oper κ κ' T) ((F.modAt z o p).oper κ κ' T) := F.reducesAt z o p _ _ h.block

theorem reducesAt_jet (h : Powers (W.Integral V) c) : Reduces (redAt v d) (F.jet κ c ε) ((F.modAt z o p).jet κ c ε) := F.reducesAt_oper z o p (.jet h _)

theorem redAt_polys (q : 0 ≤ t) : redAt v d (F.polys κ t) = (F.modAt z o p).polys κ t := by
  refine (eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 ((F.reducesAt_jet z o p .zero).mapsTo (X := ⊤)
    (fun x m => Lin.Map.mem_image.2 ⟨x, m, rfl⟩) x (by simp))) ?_).symm
  exact ((redAt v d).rk_eq _).trans_le ((F.rk_polys_eq_min q).trans ((F.modAt z o p).rk_polys_eq_min q).symm).le

theorem redAt_ker_jet (h : Powers (W.Integral V) c) (q : 0 ≤ ε) (l : ε ≤ Nat.card κ) : redAt v d (F.jet κ c ε).ker = ((F.modAt z o p).jet κ c ε).ker := by
  refine eq_of_le_of_rk_le (fun x m => ?_) ?_
  · simpa using! (F.reducesAt_jet z o p h).mapsTo (fun x h => Lin.Map.mem_preimage.1 h) x m
  · simpa [Acts.kernel, Acts.polys_eq_top] using (((F.modAt z o p).rk_kernel (κ := κ) h q l le_rfl).trans (F.rk_kernel (κ := κ) (.adm c) q l le_rfl).symm).le

end RankTwoForms.Planes.Frame

namespace RankTwoForms.Points.Rows
open GaussianFoundations GaussianFoundations.Motives Maass Planes Filter Lin.Sub
open Maass.Reduction.ValuationRanks.Valuations (ord)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} {s t : ℝ} {κ : Type} [Finite κ] {p : RayPrime}

variable [Sheaves L] [Places L]

variable (W) in
structure Depth where
  p : RayPrime
  v : L.Place
  Θ : ℝ
  lies : 0 < ord (power W p 1) v
  pos : 0 < Θ

namespace Depth
variable (D : Depth W) (Φ : Frame W Q)

abbrev lin : Lin := Loc D.v (ord (power W D.p 1) D.v * D.Θ)

abbrev red : Spec L D.lin := redAt _ _

def ball (t : ℝ) : D.lin.Sub Unit := twistAt _ _ (t * ord (power W D.p 1) D.v)

def acts : Acts Q (IntegralAtPrime W D.p) D.lin := Φ.modAt power_one_nonneg D.lies (mul_pos D.lies D.pos)

def scalar (t : ℝ) : D.lin.Map Unit Unit := (D.acts Φ).act fun i => ((D.p : ℕ) : Qbar) ^ Q.len t i • 1

theorem rk_ball (p : 0 ≤ t) (l : t ≤ D.Θ) : rk (D.ball t) = 1 - t / D.Θ := by
  have := D.lies
  rw [ball, rk_twistAt _ (by positivity) (by nlinarith)]; field_simp

theorem ball_eq_bot (l : D.Θ ≤ t) : D.ball t = ⊥ := twistAt_eq_bot (mul_pos D.lies D.pos) (by nlinarith [D.lies])

@[simp] theorem on_ball (S) : On S (D.ball t) := on_twistAt

theorem stable {Y : D.lin.Sub κ} (h : On Φ.sitesᶜ Y) : (D.acts Φ).Stable Y := Φ.stable_modAt _ _ _ h

variable [Q.Linear]

theorem scalar_mem {Y : D.lin.Sub κ} {x} (m : x ∈ Y) : (fun k => D.scalar Φ t (fun _ => x k) ()) ∈ Y :=
  Φ.scalar_mem_modAt _ _ _ (Powers.nat _ (Q.short_len t)) m

theorem on_scalar (S) : (On S).HasMap (D.scalar Φ t) :=
  have h := Powers.nat (R := IntegralAtPrime W D.p) D.p (Q.short_len t)
  (congrArg (On S).Mem (Φ.graph_modAt _ _ _ (.scalar h))).mpr (on_redAt (On.mono (Φ.on_scalar h.adm) (by simp)))

theorem range_scalar (p : 0 ≤ t) : (D.scalar Φ t).range = D.ball (t * Q.scale) := by
  have r := Q.ratio_N (Q.ratio_len p)
  refine Φ.range_modAt _ _ _ ((AllFields.SizeOn.pow _ r).mono_on le_rfl fun z n => ?_) ?_ (fun _ => by simp [D.p.2.ne_zero]) (mul_nonneg p Q.scale_nonneg)
  · exact (congrArg (_ * ·) (size_prime n)).trans_le (mul_neg ..).le
  · simp only [Pi.inv_def, ← inv_pow]
    exact (AllFields.SizeOn.pow _ r).mono_on le_rfl fun z n => (congrArg (t * Q.scale * ·) (size_prime_inv n)).le

theorem kills (p : 0 ≤ t) (l : D.Θ ≤ t * Q.scale) {c} (h : Powers (IntegralAtPrime W D.p) c) : (D.acts Φ).Kills fun i => ((D.p : ℕ) * c) ^ Q.len t i := by
  have : D.scalar Φ t = 0 := Lin.Map.ext fun x => mem_bot.1 (((D.range_scalar Φ p).trans (D.ball_eq_bot l)).le (by simp))
  have e := (D.acts Φ).act_mul (.scalar (Powers.nat D.p (Q.short_len t))) (.scalar (h (Q.short_len t)))
  rw [← scalar, this, zero_mul] at e
  exact ⟨(Powers.nat _).mul h (Q.short_len t), by simpa [mul_pow, smul_smul, mul_comm] using e⟩

theorem kills_gen (p : 0 ≤ t) (l : D.Θ ≤ t * Q.scale) {c} (h : Powers (IntegralAtPrime W D.p) c) : (D.acts Φ).Kills fun i => (intEmb D.p.gen * c) ^ Q.len t i := by
  simpa [← mul_assoc, mul_div_cancel₀, D.p.2.ne_zero] using D.kills Φ p l (powers_gen_div.mul h)

theorem red_polys (p : 0 ≤ t) : D.red (Φ.polys κ t) = (D.acts Φ).polys κ t := Φ.redAt_polys _ _ _ p

theorem rk_polys_inf {Y : D.lin.Sub Unit} (y : On Φ.sitesᶜ Y) (p : 0 ≤ t) (l : t ≤ Nat.card κ) : rk ((D.acts Φ).polys κ t ⊓ Y.pow κ) = t * rk Y := by
  rw [← D.red_polys Φ p, rk_redAt_inf_pow y (by rw [compl_compl]; exact Φ.on_polys), Φ.rk_polys p l, mul_comm]

end Depth
end RankTwoForms.Points.Rows
