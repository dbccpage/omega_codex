import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.PencilDetection
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.FibrePowerClasses

noncomputable section
namespace FormsAsCovers.Summit.Square
open Grand Grand.Limit Grand.Place FormsAsCovers.Graph Filter Topology GaussianTensorProducts.Product.Transfer Finset
open Chow (of)

variable {E E₀ : Type} [AddCommGroup E] [AddCommGroup E₀] {a N m d : ℕ} {Z : Numbers E a} {Y : Numbers (Fin 2 → E) N} {β : E₀ →+ E}

abbrev side (i : Fin 2) : E →+ Fin 2 → E := .single (fun _ => E) i

def IsNegligible (Z : Numbers E a) (m : ℕ) (bad : Set (Val E)) : Prop := ∀ A, IsFree A → ∃ F : ℕ → Val E → ℝ, (∀ k, IsToric (F k)) ∧ 0 ≤ F ∧ (Summable fun k => Z.num (of (F k) * A ^ (m + 1))) ∧
  ∀ G ∈ bad, ¬Summable (F · G)

theorem under_side {A B : Chow E} {ξ} {n : Fin 2 → ℕ} (q : IsFree B) (p : IsFree A) (u : Place.Under ξ (∏ j, Chow.map (side j) A ^ n j)) (i) :
    Place.Under (Chow.map (side i) B * ξ) (∏ j, Chow.map (side j) (B + A) ^ ((if j = i then 1 else 0) + n j)) := by
  obtain ⟨x, y⟩ := free_under q p
  have k := under_prod (s := univ) fun j => (under_map (side (E := E) j) y).pow (n j)
  simp only [pow_add, prod_mul_distrib, pow_ite, pow_one, pow_zero, prod_ite_eq', Finset.mem_univ, ite_true]
  exact (under_map (side (E := E) i) x).mul (under_trans u k)

namespace IsProduct
variable (h : IsProduct Y Z m β side)
include h

theorem exists_side {A} (p : IsFree A) (k : Fin 2 → ℕ) : ∃ i c, ∀ F, IsToric F →
    Y.num (Chow.map (side i) (of F) * ∏ j, Chow.map (side j) A ^ k j) = c * Z.num (of F * A ^ (m + 1)) := by
  have dim := h.dim; have total := Fintype.card_fin 2 ▸ h.total
  have mem (j k) := pow_mem_degree (p.map (side j)) k
  by_cases! e : 1 + (k 0 + k 1) ≠ N
  · refine ⟨0, 0, fun F t => ?_⟩
    rw [zero_mul, Fin.prod_univ_two, Chow.map_of _ t]
    exact num_degree Y (SetLike.mul_mem_graded (toric_mem (t.comp _)) (SetLike.mul_mem_graded (mem ..) (mem ..))) e
  obtain ⟨i, j, l, sum, eq⟩ : ∃ i j, m + 1 ≤ k i ∧ k i + k j = k 0 + k 1 ∧ ∀ x : Fin 2 → Chow (Fin 2 → E), ∏ j, x j = x i * x j :=
    (le_total (k 1) (k 0)).elim (fun _ => ⟨0, 1, by omega, rfl, by simp⟩) fun _ => ⟨1, 0, by omega, add_comm .., by simp [mul_comm]⟩
  obtain ⟨r, l⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨c, e⟩ := (h.covers i).exists_eq (SetLike.mul_mem_graded (mem i r) (mem j (k j))) (by omega)
  exact ⟨i, c, fun F _ => by rw [← e, eq, l, pow_add _ _ r]; simp only [map_mul, map_pow, mul_assoc]⟩

theorem exists_horizontal (m0 : 0 < m) {S} (lives : LivesOn Z S) (χ : ℕ → E₀) : ∃ G ∈ S, ∀ k, G (β (χ k)) = 0 := by
  obtain ⟨b, _, p, ⟨A, q, z, rfl⟩, k⟩ := h.exists_degree
  obtain ⟨pos, c, c0, e⟩ := k (free_of q) (.refl (of_mem_nef q)) 0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero m0.ne'
  have n := mul_mem (pow_mem (p.map β).nef 2) (pow_mem (of_mem_nef q) m)
  have null {x} (fr : IsFree x) : Z.num (Chow.map β x * (Chow.map β b ^ 2 * of A ^ m)) ≤ 0 := by
    have : Z.num (Chow.map β (x + b) ^ 3 * of A ^ m) = 0 := (mul_eq_zero_iff_left c0.ne').1 (by rw [← e, map_mul (Chow.map _), map_pow, mul_assoc, h.flat (fr.add p)])
    rw [map_add, pow_succ', mul_assoc, add_mul, map_add] at this
    linarith [(fr.map β).mul_le Z (((free_under (fr.map β) (p.map β)).2.pow 2).mul (.refl (pow_mem (of_mem_nef q) m))),
      (p.map β).mul_nonneg Z (mul_mem (pow_mem ((fr.map β).add (p.map β)).nef 2) (pow_mem (of_mem_nef q) m))]
  by_contra! no
  have t (k : ℕ) := (isPolytope_partialSum χ k).nsmul k
  refine pos.not_ge (ge_of_tendsto' (lives (fun k => (q.toric.sub ((t k).toric.comp β)).posPart) (fun _ => posPart_nonneg _) (fun i j l => posPart_mono fun G => ?_)
    (fun G m => tendsto_const_nhds.congr' ?_) n) fun k => ?_)
  · simp only [Pi.sub_apply, Pi.smul_apply, partialSum]; gcongr
  · obtain ⟨j, ne⟩ := no G m
    filter_upwards [eventually_gt_atTop j, (tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.2 ne)).eventually_ge_atTop (A G)] with k l big
    refine (posPart_eq_zero.2 (sub_nonpos.2 (big.trans ?_))).symm
    simp only [Pi.smul_apply, partialSum]
    grw [nsmul_eq_mul, ← single_le_sum (by simp) (mem_range.2 l)]; rfl
  grw [← num_mono Z (q.toric.sub ((t k).toric.comp β)) (q.toric.sub ((t k).toric.comp β)).posPart (le_posPart _) n, Chow.of_sub q.toric ((t k).toric.comp β),
    ← Chow.map_of β (t k).toric, sub_mul, map_sub, null (free_of (t k)), sub_zero, mul_left_comm, ← pow_succ']

variable [Module ℝ E] (W : Spread Y d) {w : W.Place → ℝ} (div : IsDivisor w) (pos : 0 ≤ w)
include div pos

theorem almost_of_side (m0 : 0 < m) {i j} (ne : i ≠ j) {ψ} (le : ∀ p, w p ≤ |p.val (side i ψ)|) (z : ∀ᶠ p in almost W.Place, w p = 0 ∨ p.val.comp (side j) = 0) :
    ∀ᶠ p in almost W.Place, w p ≤ 0 := almost_of_null div pos fun x made => by
  obtain ⟨κ, eq, num⟩ := exists_chow (val := fun p : W.Place => p.val) (fun _ => .rfl) W.computes
  have k {Δ : Val E → ℝ} (p : IsPolytope Δ) : κ (Chow.map (side i) (of Δ)) = cl fun p : W.Place => Δ (p.val.comp (side i)) := by rw [Chow.map_of _ p.toric, eq (p.comp _).toric]
  obtain ⟨ξ, n, e⟩ : ∃ ξ, Nef (κ (Chow.map (side i) ξ)) ∧ ∀ y, deg (cl w * (x * y)) = deg (cl w * (κ (Chow.map (side i) ξ) * y)) := by
    induction made with
    | one => exact ⟨1, by simpa using .one, by simp⟩
    | @cons _ x poly _ ih =>
      obtain ⟨⟨Δ, p, rfl⟩, ξ, n, e⟩ := And.intro ((isPoly_iff (val := fun p : W.Place => p.val) fun _ => .rfl).1 poly) ih
      have q := p.comp (Pi.evalAddMonoidHom (fun _ => E) i)
      refine ⟨of _ * ξ, by rw [map_mul, map_mul, k q]; exact n.cons (W.convex (q.comp (side i))), fun y => ?_⟩
      rw [map_mul (Chow.map _), map_mul κ, k q, mul_assoc, mul_assoc, mul_left_comm _ x, e, mul_left_comm (κ _), ← sub_eq_zero, ← map_sub, ← mul_sub, ← sub_mul, ← cl_sub]
      refine almost_apart div pos ((W.divisor p.toric).sub (W.divisor (q.comp (side i)).toric)) (z.mono fun p => .imp_right fun z => sub_eq_zero.2 (congrArg Δ ?_)) _
      refine AddMonoidHom.functions_ext _ _ _ fun l v => ?_
      obtain rfl | rfl : l = i ∨ l = j := by omega
      exacts [by simp, by simpa [ne] using DFunLike.congr_fun z v]
  replace e := e 1
  rw [mul_one, mul_one] at e
  grw [e, n.mono div (W.divisor (isPolytope_abs _).toric) le, ← (h.covers i).num_map (by linarith [h.dim, Fintype.card_fin 2 ▸ h.total]) (of (fun G => |G ψ|) * ξ),
    ← num, map_mul (Chow.map _), map_mul κ, k (isPolytope_abs ψ)]; rfl

theorem almost_of_base {bad} (small : IsNegligible Z m bad) (z : ∀ p, w p ≠ 0 → ∀ i, p.val.comp (side i) ∈ bad) {χ : E}
    (same : ∀ (p : W.Place) i, p.val (side i χ) = p.val (side 0 χ)) (on : ∀ p, w p ≠ 0 → 0 < p.val (side 0 χ)) : ∀ᶠ p in almost W.Place, w p ≤ 0 := by
  obtain ⟨κ, eq, num⟩ := exists_chow (val := fun p : W.Place => p.val) (fun _ => .rfl) W.computes
  have k (i) {D : Val E → ℝ} (t : IsToric D) : κ (Chow.map (side i) (of D)) = cl fun p : W.Place => D (p.val.comp (side i)) := by rw [Chow.map_of _ t, eq (t.comp _)]
  let Q (u : W.Place → ℝ) := ∃ i Δ, IsPolytope Δ ∧ (fun p : W.Place => Δ (p.val.comp (side i))) = u
  have poly (x) (m : Made Q x) : Made Graph.IsPoly x := by
    induction m with
    | one => exact .one
    | cons q _ ih => exact let ⟨i, _, p, e⟩ := q; ih.cons ((isPoly_iff (val := fun p : W.Place => p.val) fun _ => .rfl).2 ⟨_, p.comp (side i), e⟩)
  refine almost_of_split (ι := Fin 2) poly div pos (W.unit _) ?_ on fun x made => ?_
  · rintro _ ⟨φ, rfl⟩
    refine ⟨fun i p => p.val (side i (φ i)), fun p => (map_sum p.val ..).symm.trans (congrArg p.val (univ_sum_single φ)), fun i => ⟨W.unit _, fun c =>
      ⟨i, _, isPolytope_abs (φ i - c • χ), funext fun p => ?_⟩⟩⟩
    rw [← same p i, ← W.linear p.mem, map_sub]; simp [Pi.single_smul]
  obtain ⟨ξ, rfl, A, n, p, u⟩ : ∃ ξ, κ ξ = x ∧ ∃ (A : Chow E) (n : Fin 2 → ℕ), IsFree A ∧ Under ξ (∏ j, Chow.map (side j) A ^ n j) := by
    induction made with
    | one => exact ⟨1, map_one _, 0, 0, .zero, by simpa using .refl (one_mem _)⟩
    | cons q _ ih =>
      obtain ⟨⟨i, Δ, q, rfl⟩, ξ, rfl, A, n, p, u⟩ := And.intro q ih
      exact ⟨_, by rw [map_mul, k i (IsPolytope.toric ‹_›)], _, _, (free_of ‹IsPolytope Δ›).add p, under_side (free_of ‹IsPolytope Δ›) p u i⟩
  obtain ⟨⟨i, c, e⟩, F, t, o, s, diverges⟩ := And.intro (h.exists_side p n) (small A p)
  refine deg_barrier (poly _ made) div pos (fun j => W.divisor ((t j).comp (side i))) (fun j _ => o j _) ((s.mul_left c).of_nonneg_of_le
    (fun j => (poly _ made).nef.nonneg (W.divisor ((t j).comp (side i))) fun _ => o j _) fun j => ?_) fun p s => (not_not.1 fun ne => diverges _ (z p ne i) s).le
  rw [← k i (t j), ← map_mul, num, ← e _ (t j), Chow.map_of _ (t j)]
  exact u.le Y fun _ => o j _

omit pos in
theorem almost_nonpos (m0 : 0 < m) {bad} (small : IsNegligible Z m bad) {χ : ℕ → E} (same : ∀ k (p : W.Place) i, p.val (side i (χ k)) = p.val (side 0 (χ k)))
    (sees : ∃ ψ : ℕ → E, ∀ (p : W.Place) i, p.val.comp (side i) ≠ 0 → ∃ k, p.val (side i (ψ k)) ≠ 0)
    (z : ∀ p, 0 < w p → (∀ i, p.val.comp (side i) ≠ 0) → (∀ i, p.val.comp (side i) ∈ bad) ∧ ∃ k, p.val (side 0 (χ k)) ≠ 0) : ∀ᶠ p in almost W.Place, w p ≤ 0 := by
  have unit (ψ) := IsDivisor.of_unit (W.unit ψ)
  obtain ⟨ψ, sees⟩ := sees
  have key (k l j) (s : ℤ) := h.almost_of_base W (w := fun p => max (min (min (w p) (p.val (side 0 (s • χ k)))) (min |p.val (side 0 (ψ l))| |p.val (side 1 (ψ j))|)) 0)
    (((div.min (unit _)).min ((unit _).abs.min (unit _).abs)).max .zero) (fun _ => le_max_right ..) small (χ := s • χ k) (fun p ne => by
      simp only [ne_eq, max_eq_right_iff, not_le, lt_min_iff, abs_pos] at ne
      exact (z p ne.1.1 (Fin.forall_fin_two.2 ⟨fun e => ne.2.1 (DFunLike.congr_fun e _), fun e => ne.2.2 (DFunLike.congr_fun e _)⟩)).1)
    (fun p i => by simp only [map_zsmul, same k p i]) fun p ne => (lt_min_iff.1 (lt_min_iff.1 (not_le.1 (mt max_eq_right ne))).1).2
  have both : ∀ᶠ p in almost W.Place, 0 < w p → ∃ i, p.val.comp (side i) = 0 := by
    simp only [← eventually_countable_forall] at key
    filter_upwards [key] with p key o
    by_contra! ne
    obtain ⟨⟨k, x⟩, ⟨l, y⟩, j, y'⟩ := And.intro (z p o ne).2 (And.intro (sees p 0 (ne 0)) (sees p 1 (ne 1)))
    have a := key k l j 1; have b := key k l j (-1)
    simp only [max_le_iff, min_le_iff, o.not_ge, abs_nonpos_iff, y, y', or_false, false_or, one_smul, neg_smul, map_neg] at a b
    exact x (by linarith [a.1, b.1])
  have last (i : Fin 2) (k) := h.almost_of_side W (w := fun p => max (min (w p) |p.val (side i (ψ k))|) 0) ((div.min (unit _).abs).max .zero) (fun _ => le_max_right ..) m0
    (i := i) (j := i + 1) (by omega) (ψ := ψ k) (by simp) <| both.mono fun p e => or_iff_not_imp_left.2 fun ne => by
      simp only [max_eq_right_iff, not_le, lt_min_iff, abs_pos] at ne
      obtain ⟨j, e⟩ := e ne.1
      obtain rfl | rfl : j = i ∨ j = i + 1 := by omega
      exacts [(ne.2 (DFunLike.congr_fun e _)).elim, e]
  simp only [← eventually_countable_forall] at last
  filter_upwards [last] with p l
  obtain ⟨i, ne⟩ := not_forall.1 fun e : ∀ i, p.val.comp (side i) = 0 => p.ne_zero (AddMonoidHom.functions_ext' _ _ _ e)
  obtain ⟨k, y⟩ := sees p i ne
  simpa only [max_le_iff, min_le_iff, abs_nonpos_iff, y, or_false, le_rfl, and_true] using l i k

end IsProduct
end FormsAsCovers.Summit.Square
