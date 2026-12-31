import Gln.GaussianModel.Foundations.Lines.Frobenius.InfiniteFields
import Gln.GaussianModel.Foundations.Lines.Frobenius.Exponent
import Gln.GaussianModel.Foundations.Lines.Product.Main

namespace GaussianFoundations.Lines
open Set
variable {N L : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r : N} (A : Line L r) [Infinite A.Point] {k l : Fin 8} {D : ℝ → L}
  {c q : ℝ} {p n : ℕ}

namespace Frobenius

omit [Infinite A.Point] in
theorem strip_eq (hq : 0 < q) (s t : ℝ) :
    (A.tripod 0).strip ((A.tripod 1).rescale q hq).1 s t = pl A {p | s ≤ p.1 + p.2 * q ∧ p.1 + p.2 * q < t} := by
  rw [← Graded.plane_strip _ _ mk_zero_ne_mk_one, ((A.tripod 1).maps_rescale_snd (A.tripod 0).1 mk_zero_ne_mk_one hq).eq _]; rfl

theorem rescale_rescale {i} (T : Tripod L i) (hq : 0 < q) (hc : 0 < c) (e : q * c = 1) : (T.rescale q hq).rescale c hc = T := by
  obtain ⟨⟨⟩⟩ := T
  simp [Tripod.rescale, div_div, mul_comm c, e]

omit [Infinite A.Point] in
theorem hasExponent_of_graph {hq : 0 < q⁻¹} (one : 1 ≤ q) (d : (A.tripod 0).IsGraph ((A.tripod 1).rescale q⁻¹ hq) D) {σ : A.Point → A.Point}
    (box : ∀ a, Box D ((σ a).step 0) fun v => a.step 1 (v * q)) : HasExponent σ q 1 := fun η hη => by
  have pos : 0 < q := by linarith
  have small : η * q⁻¹ ≤ η := mul_le_of_le_one_right hη.le (inv_le_one_of_one_le₀ one)
  set T := (A.tripod 1).rescale q⁻¹ hq
  refine ⟨q, D 1 ⊓ total (A.tripod 0).deg T.deg (1 + η * q⁻¹), by legs, fun e => ?_, fun p m => ?_, fun a _ => inf_le_left.trans ?_⟩
  · have := d.rk_total zero_le_one (1 + η * q⁻¹)
    rw [e, rk_bot, add_sub_cancel_left] at this
    have := (A.tripod 0).unit_pos; have := T.unit_pos
    exact absurd ‹(0 : ℝ) = _› (ne_of_lt (by positivity))
  · have : D 1 ⊓ total (A.tripod 0).deg T.deg (1 + η * q⁻¹) ≤ pl A ((fun p => p.1 + p.2 * q⁻¹) ⁻¹' Icc 1 (1 + η * q⁻¹)) :=
      (le_inf inf_le_right (inf_le_left.trans (d.le_total_x 1))).trans ((strip_eq A hq ..).le.trans (Grading.mono _ fun p m => ⟨m.1, m.2.le⟩))
    obtain ⟨a, b⟩ := ((pl A).terms_subset_iff (isClosed_Icc.preimage (by fun_prop))).2 this m
    dsimp at a b
    refine ⟨by linarith [mul_nonneg (Graded.terms_nonneg _ _ _ m).2 hq.le], abs_le.2 ?_⟩
    field_simp at a b
    constructor <;> linarith
  · refine le_total_of_total (c := 1) ((le_total_iff (by decide)).2 fun u => ?_)
    obtain l | l := le_total (1 - u) 0
    · simp [(a.flag 1).top l]
    · simpa using (box a u (1 - u)).trans (sup_le_sup_left ((a.flag 1).anti (le_mul_of_one_le_right l one)) _)

noncomputable def curve (n : ℕ) (c : ℝ) : L := ⨅ a : A.Point, total ((a ^ n).step 0) (a.step 1) c

theorem disjoint_curve : Disjoint (curve A n c) ((A.tripod 0).deg c) := by
  have mono : Monotone fun t : Iio c => (A.tripod 0).deg t := fun _ _ l => (A.tripod 0).mono l
  refine disjoint_iff_inf_le.2 <| le_of_inf_le mono.directed_le
    (inf_le_right.trans ((A.tripod 0).deg_le fun δ l => le_iSup_of_le ⟨c - δ, sub_lt_self c l⟩ le_rfl)) fun t => le_of_eq ?_
  exact Product.eq_bot_of_orders (A' := A) (l := 1) (by decide) inf_le_right t.2
    (infinite_univ.mono fun a _ => ⟨a ^ n, inf_le_left.trans (inf_le_left.trans (iInf_le _ a))⟩)

variable (hn : 0 < (n : ℝ)⁻¹)

theorem rk_curve (hc : 0 ≤ c) (s t : ℝ) : rk {(r, 0), (r, 1)} ((A.tripod 0).strip ((A.tripod 1).rescale _ hn).1 s t) ≤
    rk {(r, 0), (r, 1)} (curve A n c ⊓ (A.tripod 0).strip ((A.tripod 1).rescale _ hn).1 (c + s) (c + t)) := by
  refine Product.rk_strip_le (by decide) (fun a : A.Point => a ^ n) id hn (fun η hη => ?_) s t
  obtain ⟨Y, f⟩ := exists_monomial (1 : A.Point) n hc (half_pos hη)
  refine ne_bot_of_le_ne_bot f.ne (le_inf (le_iInf fun a => ?_) ?_)
  · simpa using le_total_of_total (u := c - η) (f.order a trivial)
  rw [strip_eq]
  refine (pl A).le_of_terms fun p m => ?_
  obtain ⟨a, b⟩ := abs_le.1 (f.terms p m).2
  have one : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.cast_pos.1 (inv_pos.1 hn))
  constructor <;> field_simp <;> nlinarith

theorem curve_le_x (hc : 0 ≤ c) : curve A n c ≤ total (A.tripod 0).x ((A.tripod 1).rescale _ hn).x c := by
  have big := rk_curve A hn hc 0
  have d := disjoint_curve A (n := n) (c := c)
  have lies : Lies {(r, 0), (r, 1)} (curve A n c) := by unfold curve; legs
  generalize curve A n c = C, (A.tripod 0).1 = G, ((A.tripod 1).rescale _ hn).1 = H at *
  have full (t) (ht : 0 ≤ t) : C ⊓ G.strip H c (c + t) ⊔ G.deg c ⊓ G.strip H c (c + t) = G.strip H c (c + t) := by
    refine eq_of_rk_le {(r, 0), (r, 1)} (sup_le inf_le_right inf_le_right) ?_
    have := big t
    rw [G.rk_strip H mk_zero_ne_mk_one le_rfl ht, add_zero] at this
    rw [rk_sup_of_disjoint _ (d.mono inf_le_left inf_le_left), G.rk_strip H mk_zero_ne_mk_one hc (by linarith), G.rk_deg_strip H mk_zero_ne_mk_one hc le_rfl (by linarith)]
    linarith
  have top : ⊤ ≤ C ⊓ total G.x H.x c ⊔ G.deg c := by
    rw [← (G.isCompl_total H mk_zero_ne_mk_one c).sup_eq_top]
    refine sup_le (le_sup_of_le_right ((G.total_deg_le H c).trans inf_le_left)) (G.le_of_inf_total H fun t => ?_)
    refine le_trans ?_ ((full _ (abs_nonneg t)).ge.trans (sup_le_sup (inf_le_inf_left _ inf_le_right) inf_le_left))
    exact le_inf (inf_le_right.trans (monotone_total _ H.mono (by linarith [le_abs_self t]))) inf_le_left
  exact inf_eq_left.1 (eq_of_le_of_inf_le_of_sup_le (z := G.deg c) inf_le_left (d.le_bot.trans bot_le) (le_top.trans top))

theorem curve_le_m (add : ∀ a : A.Point, (a + 1) ^ n = a ^ n + 1) (hc : 0 ≤ c) :
    curve A n c ≤ total (A.tripod 0).m ((A.tripod 1).rescale _ hn).m c := by
  obtain ⟨Y, -, y⟩ := exists_translate 0 1 (-1 : A.Point) (curve A n c)
  obtain ⟨Z, -, z⟩ := exists_translate 1 0 (-1 : A.Point) Y
  have key (a b : A.Point) (u v) : Z ≤ a.step 0 u ⊔ b.step 1 v ↔ curve A n c ≤ (a + 1).step 0 u ⊔ (b + 1).step 1 v := by
    rw [← (y _ (by legs)).2, sup_comm _ ((b + 1).step 1 v), ← (z _ (by legs)).2, sup_comm, add_neg_cancel_right, add_neg_cancel_right]
  have l : Z ≤ curve A n c := le_iInf fun a => (le_total_iff (by decide)).2 fun u => by
    rw [key, ← add]; exact le_sup_of_total (iInf_le _ (a + 1)) _ _
  refine le_trans (le_iInf fun u => ?_) ((A.tripod 0).flip.total_x_eq_iInf ((A.tripod 1).rescale _ hn).flip.1 mk_zero_ne_mk_one c).ge
  have := (key 0 0 u _).1 <| (l.trans (curve_le_x A hn hc)).trans <| (Graded.total_x_eq_iInf _ _ mk_zero_ne_mk_one c).le.trans (iInf_le _ u)
  rwa [zero_add] at this

end Frobenius

namespace Line
open Frobenius

theorem frobenius {hq : 0 < q} (one : 1 < q) (d : (A.tripod k).IsGraph ((A.rescale q hq).tripod l) D) :
    ∃ p n : ℕ, p.Prime ∧ CharP A.Point p ∧ q = p ^ n ∧ ∀ z : A.Point, Box D (z.step k) fun c => (z ^ p ^ n).step l (c / q) := by
  have h : A.HasGraph (A.rescale q hq) := hasGraph_of d
  set σ := (HasGraph.ringEquiv h).trans (A.rescaleRingEquiv q hq).symm
  have box {k l D} (d : (A.tripod k).IsGraph ((A.rescale q hq).tripod l) D) (z : A.Point) : Box D (z.step k) fun c => (σ z).step l (c / q) :=
    (HasGraph.box_iff h d (b := A.rescaleRingEquiv q hq (σ z))).2 ((A.rescaleRingEquiv q hq).apply_symm_apply _).symm
  obtain ⟨F, f⟩ := h (k := 1) (l := 0) (by decide)
  have f' := f.symm.rescale (inv_pos.2 hq)
  rw [rescale_tripod, rescale_rescale _ _ _ (mul_inv_cancel₀ hq.ne')] at f'
  obtain ⟨m, e, pow⟩ := (hasExponent_of_graph A one.le f' (σ := σ) fun a u v => by
    simpa [add_mul, add_comm, sup_comm, hq.ne'] using box f a (v * q) (u * q)).eq_zpow (by simp)
  have lt : 1 < m := by exact_mod_cast e ▸ one
  lift m to ℕ using by omega
  replace pow (a) : σ a = a ^ m := by
    obtain rfl | n := eq_or_ne a 0
    · rw [map_zero, zero_pow (by omega)]
    · simpa using pow a n
  obtain ⟨p, n, hp, char, rfl⟩ := eq_pow_of_additive (K := A.Point) (n := m) (by omega) fun a => by simp [← pow]
  exact ⟨p, n, hp, char, by simpa using e, fun z => pow z ▸ box d z⟩

theorem hasGraph_of_charP (hp : p.Prime) [CharP A.Point p] (hq : 0 < q) (e : q = p ^ n) : A.HasGraph (A.rescale q hq) := by
  have := Fact.mk hp
  obtain rfl : q = (p ^ n : ℕ) := by simpa using e
  have hn := inv_pos.2 hq
  have d := (A.tripod 0).isGraph_of_strips ((A.tripod 1).rescale _ hn) mk_zero_ne_mk_one fun c s t hc _ _ => (rk_curve A hn hc.le s t).trans <|
    rk_mono _ (inf_le_inf_right _ (curve_le_m A hn (fun a => by rw [add_pow_char_pow, one_pow]) hc.le)) (by unfold curve; legs)
  replace d := d.symm.rescale hq
  rw [rescale_rescale _ _ _ (inv_mul_cancel₀ hq.ne')] at d
  intro _ _ n
  exact hasGraph_of (A' := A.rescale _ hq) d n

end Line
end GaussianFoundations.Lines
