import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.GridMonomials
import Gln.GaussianModel.SteinbergForms.Crossing.Depth.DirectSums

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lifting Asymptotics
open SteinbergRankThree (Bop)
open Divisor (hodge deg Primitive)

theorem image_sups {L : Lin} {ι κ α : Type} [Finite ι] [Finite κ] (f : L.Map ι κ) (s : Finset α) (X : α → _) : f.image (s.sup X) = s.sup fun i => f.image (X i) :=
  eq_of_forall_ge_iff (by simp [Lin.Map.image_le_iff])

theorem exc_sup_le_sum₂ {L : Lin} [Ranked L] {ι α : Type} [Finite ι] (s : Finset α) (X : α → L.Sub ι) (V) : exc (s.sup X) V ≤ ∑ i ∈ s, exc (X i) V := by
  induction s using Finset.cons_induction with
  | empty => exact (excess_eq_zero₂.2 bot_le).le
  | cons _ _ _ h => grw [Finset.sup_cons, Finset.sum_cons, excess_sup_le₂, h]

theorem exists_slowly {Λ : Type} {l : Filter Λ} {ε : Λ → ℝ} (t : Tendsto ε l (𝓝[>] 0)) (C : ℕ → ℝ) :
    ∃ L : Λ → ℕ, Tendsto L l atTop ∧ Tendsto (fun j => C (L j) * ε j) l (𝓝 0) := by
  classical
  let L (j) := Nat.findGreatest (fun L => |C L * ε j| * L ≤ 1) ⌊(ε j)⁻¹⌋₊
  have big : Tendsto L l atTop := tendsto_atTop.2 fun k => by
    filter_upwards [(tendsto_nat_floor_atTop.comp t.inv_tendsto_nhdsGT_zero).eventually_ge_atTop k,
      ((((t.mono_right nhdsWithin_le_nhds).const_mul (C k)).abs.mul_const (k : ℝ)).eventually_le_const (u := 1) (by simp))] with j a b using Nat.le_findGreatest a b
  exact ⟨L, big, squeeze_zero_norm' ((big.eventually_gt_atTop 0).mono fun j p => (le_div_iff₀ (Nat.cast_pos.2 p)).2
    (Nat.findGreatest_spec (P := fun L => |C L * ε j| * L ≤ 1) (Nat.zero_le _) (by simp))) (tendsto_one_div_atTop_nhds_zero_nat.comp big)⟩

variable [SteinbergRankThree.Datum] {n q : ℕ} [n.AtLeastTwo] [NeZero q] {D D' : Divisor n}

namespace Fibre.ImageMeasurementData
section
variable {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Z : Y.Pt → Bool} {b : Y.Pt → Bop K} (m : Y.ImageMeasurementData Z q D D' b)

structure Copies (N : Piece K m.G.sides) (ι : Type) [Fintype ι] [DecidableEq ι] (L : ℕ) (ε η : ℝ) where
  (M W : Piece K m.G.sides)
  ψ : M.Hom N
  χ : M.Hom W
  φ : ι → m.piece.Hom W
  eq : χ.image = .span φ
  integral (i a) : ((φ i).app a).act (ball 0) ≤ ball 0
  free (s) : ∀ a ∈ Nets.window _ L, ∀ i ∉ s, m.piece.V a ⊓ ((φ i).app a).preimage ((Piece.span φ s).V a) = ⊥
  onto (a) : dist (ψ.image.V a) (N.V a) ≤ Fintype.card ι * Y.unit * ((ε • .std n 1 + (D + hodge n a)).volume - (1 - ε) * (D + hodge n a).volume)
  near : ∀ a ∈ Nets.window _ L, dist (ψ.kernel.V a) (χ.kernel.V a) ≤ Fintype.card ι * Y.unit * η

theorem nonempty_copies {ι : Type} [Fintype ι] [DecidableEq ι] {E ε η L X} {N : Piece K m.G.sides} {u r c : Y.Pt → Bop K} {w : ι → Y.Pt → Bop K}
    (g : N.Quotient (m.G.rep (D + ε • .std n 1 + E)) X) (narrow : Y.Narrow ε u) (ou : Off Y.sites u) (pr : r ∈ Y.forms 0 ∧ Off Y.sites r) (on : ∀ y, ((r * u) y).On m.S)
    (pw : ∀ e, Y.Integral E (w e) ∧ Off Y.sites (w e) ∧ ∀ y, (w e y).On m.S) (comm : ∀ e, Commute (w e) u ∧ c * w e = w e * b)
    (pc : Y.Acts D D' c) (oc : ∀ y, (c y).On m.S)
    (top : ∀ a, X true a = X false a ⊔ Finset.univ.sup fun e => (Y.act _ _ (r * w e)).image (Y.frame (D + ε • .std n 1 + hodge n a)))
    (free : ∀ a ∈ Nets.window _ L, ∀ s : Finset ι, ∀ e ∉ s,
      Y.frame (D' + hodge n a) ⊓ (Y.act _ (D' + E + hodge n a) (w e)).preimage (s.sup fun e => (Y.act _ _ (w e)).image (Y.frame (D' + hodge n a))) = ⊥)
    (near : ∀ a ∈ Nets.window _ L, dist (Y.frame (D + E + hodge n a) ⊓ (Y.act _ _ (r * u)).preimage (X false a)) (Y.frame _ ⊓ (Y.act _ (D' + E + hodge n a) c).ker) ≤
      Fintype.card ι * Y.unit * η) : Nonempty (m.Copies N ι L ε η) := by
  let C := D + ε • .std n 1
  let U (D e) : Y.Arrow m.S := ⟨D, D + E, w e, by simpa using (pw e).1.mem, (pw e).2.1, (pw e).2.2⟩
  let B : Y.Arrow m.S := ⟨D + E, D' + E, c, by simpa using pc.mem, pc.off, oc⟩
  let R : Y.Arrow m.S := ⟨D + E, C + E, r * u, Y.mul_mem' pr.1 narrow.mem (by simp [C]), pr.2.mul ou, on⟩
  let M := Piece.span (M := m.G.frames D) (N := m.G.frames (D + E)) fun e => m.G.hom (U D e)
  have le (a) : M.V a ≤ Y.frame _ := Finset.sup_le fun e _ => (m.G.hom (U D e)).le a
  have pu (a) : Y.Acts (D + hodge n a) (C + hodge n a) u := .of_mem narrow.mem ou (by simp [C])
  have im (a) : (R.map a).image (M.V a) = Finset.univ.sup fun e => (Y.act _ _ (r * w e)).image ((Y.act _ (C + hodge n a) u).image (Y.frame (D + hodge n a))) :=
    (image_sups ..).trans <| Finset.sup_congr rfl fun e _ => (Lin.Map.image_comp ..).symm.trans <| .trans (congrArg (Lin.Map.image · _) <|
      ((R.acts a).act_mul ((U D e).acts a)).symm.trans <| (congrArg _ ((comm e).1.right_comm r).symm).trans <|
        Frames.Acts.act_mul (.of_mem (Y.mul_mem pr.1 (pw e).1.mem) (pr.2.mul (pw e).2.1) (by simp [R])) (pu a)) (Lin.Map.image_comp ..)
  have eq (a) : N.V a = (g.π a).image (Finset.univ.sup fun e => (Y.act _ _ (r * w e)).image (Y.frame (C + hodge n a))) := by
    rw [← span_lat (N.V a), ← g.act_eq, span_act, span_lat, top, Lin.Map.image_sup, bot_unique (Lin.Map.image_le_iff.2 (g.ker_eq a).ge), bot_sup_eq]
  have sub (a) : ((g.π a).comp (R.map a)).image (M.V a) ≤ N.V a := by
    rw [Lin.Map.image_comp, im, eq]; exact Lin.Map.image_mono _ (Finset.sup_mono_fun fun _ _ => Lin.Map.image_mono _ ((pu a).image_le _))
  refine ⟨M, m.G.frames (D' + E), ⟨fun a => (g.π a).comp (R.map a), fun a d s x k l =>
    (congrArg (g.π d) ((m.G.hom R).comm k (le a l))).trans (g.comm k Lin.Sub.mem_top), sub⟩, ⟨B.map, m.G.commutes B _, fun a => (B.acts a).image_le _⟩,
    fun e => ⟨(U D' e).map, m.G.commutes (U D' e) _, fun a => ((U D' e).acts a).image_le _⟩, ?_, fun e a => Y.act_le (by simpa [U] using (pw e).1) (pw e).2.1,
    fun s a l e k => eq_bot_mono (inf_le_inf ((m.arrow.acts a).image_le _) (Lin.Map.preimage_mono _ (Finset.sup_mono_fun fun _ _ =>
      Lin.Map.image_mono _ ((m.arrow.acts a).image_le _)))) (free a l s e k), fun a => ?_, fun a l => le_trans ?_ (near a l)⟩
  · have (V V' s s') (e : V = V') : Piece.mk (V := V) (m.G.adic (D' + E)) s = .mk (V := V') (m.G.adic (D' + E)) s' := by subst e; rfl
    exact this _ _ _ _ <| funext fun a => (image_sups ..).trans <| Finset.sup_congr rfl fun e _ => (Lin.Map.image_comp ..).symm.trans <|
      .trans (congrArg (Lin.Map.image · _) <| ((B.acts a).act_mul ((U D e).acts a)).symm.trans <| (congrArg _ (comm e).2).trans <|
        ((U D' e).acts a).act_mul (m.arrow.acts a)) (Lin.Map.image_comp ..)
  · have k {ι κ : Type} [Finite ι] [Finite κ] (f : K.Map ι κ) (X V) : exc (f.image X) (f.image V) ≤ exc X V :=
      (excess_image_eq₃ ..).trans_le (excess_mono₃ le_rfl (Lin.Map.image_le_iff.1 le_rfl))
    rw [dist_eq_excess_add_excess, excess_eq_zero₂.2 (sub a), zero_add]
    refine le_of_eq_of_le (congrArg₂ exc (eq a) ((Lin.Map.image_comp ..).trans (congrArg _ (im a)))) ((k ..).trans ((exc_sup_le_sum₂ ..).trans
      ((Finset.sum_le_sum fun e l => le_trans (by exact excess_mono₃ le_rfl (Finset.le_sup_of_le l le_rfl))
        (k (Y.act _ (C + E + hodge n a) (r * w e)) (Y.frame (C + hodge n a)) ((Y.act _ _ u).image (Y.frame (D + hodge n a))))).trans ?_)))
    have := rk_nonneg (Y.frame (D + hodge n a))
    grw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, exc, sup_eq_left.2 ((pu a).image_le _), (pu a).image_frame, ← Y.gauss.le_rk_act (pu a), ← narrow.rank,
      Y.rk_frame, Y.rk_frame, add_left_comm, ← add_assoc D]
    linarith
  · have k (U V) : dist (M.V a ⊓ U) (M.V a ⊓ V) ≤ dist U V := by simp only [dist_eq_excess_add_excess, inf_comm (M.V a)]; exact add_le_add (excess_inf_right_le ..) (excess_inf_right_le ..)
    refine le_of_eq_of_le ?_ (k ..)
    rw [← inf_assoc, ← inf_assoc, inf_eq_left.2 (le a), ← g.ker_eq, ← Lin.Map.preimage_comp]

end

theorem Copies.tendsto {Λ : Type} {l : Filter Λ} {K : Λ → Lin} [∀ j, Tensor (K j)] [∀ j, ValuedField (K j)] [∀ j, HasRationals (K j)] {Y : ∀ j, Fibre n (K j)}
    {Z : ∀ j, (Y j).Pt → Bool} {b : ∀ j, (Y j).Pt → Bop (K j)} {m : ∀ j, (Y j).ImageMeasurementData (Z j) q D D' (b j)} {N : ∀ _, _} {ι : Λ → Type} [∀ j, Fintype (ι j)]
    [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)] {L ε η} (c : ∀ j, (m j).Copies (N j) (ι j) ((L : Λ → ℕ) j) ((ε : Λ → ℝ) j) ((η : Λ → ℝ) j)) (big : Tendsto L l atTop)
    (t : Tendsto ε l (𝓝 0)) (small : Tendsto η l (𝓝 0)) (reg : ∀ W, Tendsto (fun j => (Y j).defect (Z j) q D D' (b j) W) l (𝓝 0)) :
    (∀ W, Tendsto (fun j => (N j).defect W / (Fintype.card (ι j) * (Y j).unit)) l (𝓝 0)) ∧
      Tendsto (fun j => (N j).number (m j).F / (Fintype.card (ι j) * (Y j).unit) - (Y j).number (Z j) q D D' (b j)) l (𝓝 0) := by
  let u (j) := Fintype.card (ι j) * (Y j).unit
  have pu (j) : 0 < u j := mul_pos (Nat.cast_pos.2 Fintype.card_pos) (Y j).unit_pos
  have iff {f : Λ → ℝ} := isLittleO_iff_tendsto (l := l) (f := f) fun j z => ((pu j).ne' z).elim
  have o {f g : Λ → ℝ} (h : ∀ᶠ j in l, |f j| ≤ u j * g j) (t : Tendsto g l (𝓝 0)) : f =o[l] u :=
    iff.2 (squeeze_zero_norm' (h.mono fun j h => by rwa [norm_div, Real.norm_of_nonneg (pu j).le, div_le_iff₀' (pu j)]) t)
  let P (j) := Piece.span fun i => ((c j).φ i).trunc (L j)
  have like : Piece.Like l u N P := by
    refine (Piece.like_of_near (M := N) (fun j => (c j).ψ.image.stable) fun a => o (.of_forall fun j => abs_dist.trans_le ((c j).onto a)) ?_).symm.trans
      ((Piece.like_of_kernels (fun j => (c j).ψ) (fun j => (c j).χ) fun a => o ((eventually_all.2 fun k => big.eventually_ge_atTop (a k)).mono fun j m =>
        abs_dist.trans_le ((c j).near a (Nets.mem_window.2 m))) small).trans ?_)
    · simpa using (((Divisor.continuous_volume (.std n 1) (D + hodge n a)).tendsto 0).comp t).sub ((t.const_sub 1).mul_const (D + hodge n a).volume)
    · rw [funext fun j => (c j).eq]
      exact Piece.like_trunc (fun j => .span (c j).φ) u big (fun j => (P j).stable) fun j a m => by simp only [P, m, ↓reduceIte]
  have cut := (Piece.like_trunc (fun j => (m j).piece) (fun j => (Y j).unit) big (fun j => ((m j).piece.trunc (L j)).stable) fun j a m => by simp only [m, ↓reduceIte]).symm
  have r := (regular_iff m).2 reg
  have d (W) := isLittleO_unit.1 (cut.regular r W)
  obtain ⟨C, h⟩ := Piece.exists_copies n (Scheme.Cut.bound n q)
  replace h (j) := h (fun i => ((c j).φ i).trunc (L j)) (m j).long (c j).integral fun s a i k => by
    by_cases m : a ∈ Nets.window _ (L j) <;> simp only [m, ↓reduceIte, bot_inf_eq]; exact (c j).free s a m i k
  have e (j x) : Fintype.card (ι j) * x = u j * (x / (Y j).unit) := by rw [mul_assoc, mul_div_cancel₀ _ (Y j).unit_pos.ne']
  have rP : Piece.Regular l u P := fun W => o (.of_forall fun j => (abs_of_nonneg (Piece.defect_nonneg ..)).trans_le (((h j).1 W).trans_eq (e j _))) (d W)
  refine ⟨fun W => iff.1 (like.regular rP W), ?_⟩
  convert (((iff.1 (like.number rP fun j => (m j).long)).add (iff.1 (o (.of_forall fun j => (h j).2.trans_eq (e j _))
    (by simpa only [mul_div_assoc, mul_zero] using (d C).const_mul (C : ℝ))))).add (isLittleO_unit.1 (cut.number r fun j => (m j).long))).add (tendsto_number m reg) using 2 with j
  · simp only [number, u, sub_div, mul_div_mul_left _ _ (NeZero.ne (Fintype.card (ι j) : ℝ))]; ring
  · simp

end Fibre.ImageMeasurementData

theorem Fibre.height_standard {K : Lin} [Tensor K] [ValuedField K] (Y : Fibre n K) (w) : Y.gauss.height (.std n w) = 0 := by
  simp only [Divisor.std_apply, map_sum]; exact Finset.sum_eq_zero fun k _ => by rw [← Finsupp.smul_single_one, map_smul, Y.gauss_height, smul_zero]

end SteinbergForms.Filling
