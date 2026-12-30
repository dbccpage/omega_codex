import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.VerticalCycles

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Square.Vertical
open Grand Grand.Limit Grand.Place FormsAsCovers.Graph Filter Topology GaussianTensorProducts.Product.Transfer Finset
open Chow (of)

section
variable {E E₀ : Type} [AddCommGroup E] [AddCommGroup E₀] {a N m d : ℕ} {Z : Numbers E a} {Y : Numbers (Fin 2 → E) N} {β : E₀ →+ E} (h : IsProduct Y Z m β side) [Module ℝ E] (W : Spread Y d)
  {w ζ : W.Place → ℝ} (v : IsVertical ζ w)
include h v

theorem sharp_of_base {bad} (small : IsNegligible Z m bad) (z : ∀ᶠ p in almost W.Place, ζ p = 0 → w p ≠ 0 → ∀ i, p.val.comp (side i) ∈ bad) {χ : E}
    (same : ∀ (p : W.Place) i, p.val (side i χ) = p.val (side 0 χ)) (on : ∀ p, w p ≠ 0 → 0 < p.val (side 0 χ)) : ∀ᶠ p in almost W.Place, ζ p = 0 → w p ≤ 0 := by
  obtain ⟨B, hB⟩ := exists_parts v.convex v.fibre_nonneg
  obtain ⟨κ, eq, num⟩ := exists_chow (val := fun p : W.Place => p.val) (fun _ => .rfl) W.computes
  have k (i) {D : Val E → ℝ} (t : IsToric D) : κ (Chow.map (side i) (of D)) = cl fun p : W.Place => D (p.val.comp (side i)) := by rw [Chow.map_of _ t, eq (t.comp _)]
  let Q (u : W.Place → ℝ) := ∃ i Δ, IsPolytope Δ ∧ (fun p : W.Place => Δ (p.val.comp (side i))) = u
  have poly (x) (m : Made Q x) : Made Graph.IsPoly x := by
    induction m with
    | one => exact .one
    | cons q _ ih => exact let ⟨i, _, p, e⟩ := q; ih.cons ((isPoly_iff (val := fun p : W.Place => p.val) fun _ => .rfl).2 ⟨_, p.comp (side i), e⟩)
  refine sharp_of_split (ι := Fin 2) hB poly v (W.unit _) ?_ on fun x made => ?_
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
  refine eq_zero_of_isVertical_of_summable hB (poly _ made) v (fun j => W.divisor ((t j).comp (side i))) (fun j _ => o j _) ((s.mul_left c).of_nonneg_of_le
    (fun j => (poly _ made).nef.nonneg (W.divisor ((t j).comp (side i))) fun _ => o j _) fun j => ?_) 
    (z.mono fun p z o s => (not_not.1 fun ne => diverges _ (z o ne i) s).le)
  rw [← k i (t j), ← map_mul, num, ← e _ (t j), Chow.map_of _ (t j)]
  exact u.le Y fun _ => o j _

theorem sharp_of_side (m0 : 0 < m) {i j} (ne : i ≠ j) {ψ} (le : ∀ p, w p ≤ |p.val (side i ψ)|) (z : ∀ᶠ p in almost W.Place, ζ p = 0 → w p = 0 ∨ p.val.comp (side j) = 0) :
    ∀ᶠ p in almost W.Place, ζ p = 0 → w p ≤ 0 := by
  obtain ⟨B, hB⟩ := exists_parts v.convex v.fibre_nonneg
  refine sharp_of_null hB v fun x made => ?_
  obtain ⟨κ, eq, num⟩ := exists_chow (val := fun p : W.Place => p.val) (fun _ => .rfl) W.computes
  have k {Δ : Val E → ℝ} (p : IsPolytope Δ) : κ (Chow.map (side i) (of Δ)) = cl fun p : W.Place => Δ (p.val.comp (side i)) := by rw [Chow.map_of _ p.toric, eq (p.comp _).toric]
  obtain ⟨ξ, n, e⟩ : ∃ ξ, Nef (κ (Chow.map (side i) ξ)) ∧ ∀ y, B w (x * y) = B w (κ (Chow.map (side i) ξ) * y) := by
    induction made with
    | one => exact ⟨1, by simpa using .one, by simp⟩
    | @cons _ x poly _ ih =>
      obtain ⟨⟨Δ, p, rfl⟩, ξ, n, e⟩ := And.intro ((isPoly_iff (val := fun p : W.Place => p.val) fun _ => .rfl).1 poly) ih
      have q := p.comp (Pi.evalAddMonoidHom (fun _ => E) i)
      refine ⟨of _ * ξ, by rw [map_mul, map_mul, k q]; exact n.cons (W.convex (q.comp (side i))), fun y => ?_⟩
      rw [map_mul (Chow.map _), map_mul κ, k q, mul_assoc, mul_assoc, mul_left_comm _ x, e, mul_left_comm (κ _), ← sub_eq_zero, ← map_sub, ← sub_mul, ← cl_sub]
      refine part_apart hB v ((W.divisor p.toric).sub (W.divisor (q.comp (side i)).toric)) (z.mono fun p z o => (z o).imp_right fun z => sub_eq_zero.2 (congrArg Δ ?_)) _
      refine AddMonoidHom.functions_ext _ _ _ fun l v => ?_
      obtain rfl | rfl : l = i ∨ l = j := by omega
      exacts [by simp, by simpa [ne] using DFunLike.congr_fun z v]
  replace e := e 1
  rw [mul_one, mul_one] at e
  grw [e, part_le hB v n, n.mono v.divisor (W.divisor (isPolytope_abs _).toric) le, ← (h.covers i).num_map (by linarith [h.dim, Fintype.card_fin 2 ▸ h.total]) (of (fun G => |G ψ|) * ξ),
    ← num, map_mul (Chow.map _), map_mul κ, k (isPolytope_abs ψ)]; rfl

theorem sharp_nonpos (m0 : 0 < m) {bad} (small : IsNegligible Z m bad) {χ ψ : ℕ → E} (same : ∀ k (p : W.Place) i, p.val (side i (χ k)) = p.val (side 0 (χ k)))
    (sees : ∀ᶠ p : W.Place in almost _, ∀ i, p.val.comp (side i) ≠ 0 → ∃ k, p.val (side i (ψ k)) ≠ 0)
    (z : ∀ᶠ p in almost W.Place, ζ p = 0 → 0 < w p → (∀ i, p.val.comp (side i) ≠ 0) → (∀ i, p.val.comp (side i) ∈ bad) ∧ ∃ k, p.val (side 0 (χ k)) ≠ 0) :
    ∀ᶠ p in almost W.Place, ζ p = 0 → w p ≤ 0 := by
  have unit (ψ) := IsDivisor.of_unit (W.unit ψ)
  have part {u} (div : IsDivisor u) := (vertical_le v ((v.divisor.min div).max .zero) (fun _ => le_max_right ..) fun p => max_le (min_le_left ..) (v.nonneg p)).1
  have key (k l j) (s : ℤ) := sharp_of_base h W (part ((unit (side 0 (s • χ k))).min ((unit (side 0 (ψ l))).abs.min (unit (side 1 (ψ j))).abs))) small (χ := s • χ k) (z.mono fun p z o ne => by
      simp only [ne_eq, max_eq_right_iff, not_le, lt_min_iff, abs_pos] at ne
      exact (z o ne.1 (Fin.forall_fin_two.2 ⟨fun e => ne.2.2.1 (DFunLike.congr_fun e _), fun e => ne.2.2.2 (DFunLike.congr_fun e _)⟩)).1)
    (fun p i => by simp only [map_zsmul, same k p i]) fun p ne => (lt_min_iff.1 (lt_min_iff.1 (not_le.1 (mt max_eq_right ne))).2).1
  have both : ∀ᶠ p in almost W.Place, ζ p = 0 → 0 < w p → ∃ i, p.val.comp (side i) = 0 := by
    simp only [← eventually_countable_forall (ι := ℕ), ← eventually_countable_forall (ι := ℤ)] at key
    filter_upwards [key, z, sees] with p key z sees sharp o
    by_contra! ne
    obtain ⟨⟨k, x⟩, ⟨l, y⟩, j, y'⟩ := And.intro (z sharp o ne).2 (And.intro (sees 0 (ne 0)) (sees 1 (ne 1)))
    have a := key k l j 1 sharp; have b := key k l j (-1) sharp
    simp only [max_le_iff, min_le_iff, o.not_ge, abs_nonpos_iff, y, y', or_false, false_or, one_smul, neg_smul, map_neg] at a b
    exact x (by linarith [a.1, b.1])
  have last (i : Fin 2) (k) := sharp_of_side h W (part (unit (side i (ψ k))).abs) m0 (i := i) (j := i + 1) (by omega) (ψ := ψ k) (by simp) <|
    both.mono fun p e o => or_iff_not_imp_left.2 fun ne => by
      simp only [max_eq_right_iff, not_le, lt_min_iff, abs_pos] at ne
      obtain ⟨j, e⟩ := e o ne.1
      obtain rfl | rfl : j = i ∨ j = i + 1 := by omega
      exacts [(ne.2 (DFunLike.congr_fun e _)).elim, e]
  filter_upwards [eventually_all.2 fun i => eventually_countable_forall.2 (last i), sees] with p l sees o
  obtain ⟨i, ne⟩ := not_forall.1 fun e : ∀ i, p.val.comp (side i) = 0 => p.ne_zero (AddMonoidHom.functions_ext' _ _ _ e)
  obtain ⟨k, y⟩ := sees i ne
  simpa only [max_le_iff, min_le_iff, abs_nonpos_iff, y, or_false, le_rfl, and_true] using l i k o

omit h v [Module ℝ E] in
theorem exists_under {Δ : Fin d → Val E → ℝ} (top : ∀ i, IsPolytope (Δ i)) : ∃ A, IsPolytope A ∧ Under (∏ i, of (Δ i)) (of A ^ d) := by
  induction d with
  | zero => exact ⟨_, isPolytope_abs 0, by simpa using .refl (one_mem _)⟩
  | succ d ih =>
    obtain ⟨A, p, u⟩ := ih fun i => top i.succ
    refine ⟨Δ 0 + A, (top 0).add p, ?_⟩
    rw [Fin.prod_univ_succ, pow_succ', Chow.of_add (top 0).toric p.toric]
    have more := (Under.right (free_of (top 0)).nef (free_of p).nef).pow d
    exact (Under.left (free_of (top 0)).nef (free_of p).nef).mul ⟨u.1, by simpa using add_mem more.2 u.2⟩

omit h v in
theorem almost_converges {φ} (major : Major Y d φ) : ∀ᶠ p : W.Place in almost _, Converges φ p.val := fun H poly => by
  obtain ⟨⟨κ, eq, num⟩, Q, _, M, sum, below⟩ := And.intro (exists_chow (val := fun p : W.Place => p.val) (fun _ => .rfl) W.computes) major
  choose Δ top same using fun i => (isPoly_iff (val := fun p : W.Place => p.val) fun _ => .rfl).1 (poly i)
  obtain ⟨A, free, under⟩ := exists_under top
  have div (k) := (IsDivisor.of_unit (W.unit (φ k))).abs; have pos (k) := (Made.prod (s := univ) poly).nef.nonneg (div k) fun _ => abs_nonneg _
  have all := (sum.mul_right _).of_nonneg_of_le pos fun k => le_trans (by
    simp only [← same, ← eq (top _).toric, ← eq (isPolytope_abs (φ k)).toric, ← map_prod, ← map_mul, num]
    rw [(posPart_eq_self (a := fun G : Val _ => |G (φ k)|)).2 fun G => abs_nonneg (G (φ k))]; exact under.le Y fun _ => abs_nonneg _) ((below k).le free)
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt one_pos (∑' k, deg (cl (fun p : W.Place => |p.val (φ k)|) * ∏ i, cl (H i)))
  refine ⟨fun k p => ε * ∑ j ∈ range k, |p.val (φ j)|, fun _ => (IsDivisor.sum div).const_mul ε, fun _ _ => by dsimp; positivity, fun _ _ _ _ => by dsimp; gcongr, fun k => ?_,
    fun p no => ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ => abs_nonneg _).1 no).const_mul_atTop ε0⟩
  grw [← small, ← all.sum_le_tsum (range k) fun j _ => pos j, cl_mul, ← sum_fn, mul_comm _ ε]; simp [sum_mul]

end

open NumberField FormsAsCovers.Period
open GaussianFoundations (Lin World)
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (base n)} {S : Total.Surface L n} {T : Total 𝓖 𝓗 S} (h : T.HasSquare) {u : Twin T.under → ℝ}

theorem ext_eq (div : IsDivisor u) {x} {q : h.dense.Place} (e : paired (Over.val <| T.place ·) x = q.val) : h.dense.ext u q = u x := eq_of_forall_dist_le fun _ pos => by
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt pos (majorant q + x.weak)
  obtain ⟨D, -, a, b⟩ := h.dense.extends_ext div ε ε0
  exact (dist_triangle_right _ _ (D q.val)).trans ((add_le_add (b q) (e ▸ a x)).trans (by linarith only [small]))

set_option maxHeartbeats 1600000 in
theorem sharp_dense {ζ w : h.dense.Place → ℝ} (v : IsVertical ζ w) (zero : ∀ (x : Twin T.under) (q : h.dense.Place), paired (Over.val <| T.place ·) x = q.val → ζ q = 0 → w q ≤ 0) :
    ∀ᶠ q in almost h.dense.Place, ζ q = 0 → w q ≤ 0 := by
  obtain ⟨φ, major, rules, small, -, place⟩ := exists_series T
  have k := isProduct_square h.full; have m0 : 0 < 2 * frank n - 2 := by have := T.rank; omega
  have pair (p : h.dense.Place) := h.dense_spec.1 p.mem
  have mem : ∀ᶠ p : h.dense.Place in almost _, ∀ i, p.val.comp (side i) ∈ {G ∈ Over.val '' {q | q.1 ∈ allowed T} | Converges φ G} := eventually_all.2 fun i =>
    (almost_converges h.dense.toSpread ((transfers_side h.full i).major (k.covers i).big Joined.two_mul_frank major)).mono fun p c => ⟨Set.image_mono (fun q k => k.2 q.1 k.1 rfl) (pair p i).1, c⟩
  obtain ⟨⟨χ, sees⟩, ξ, all⟩ := And.intro (rules.1.exists_seq (basic n)) (rules.1.exists_seq id)
  obtain ⟨_, ⟨⟨q, hq, rfl⟩, c⟩, z⟩ := k.exists_horizontal m0 (major.livesOn Joined.two_mul_frank (T.places.lives (.of_forall T.places.mem))) χ
  replace z := sees _ ⟨⟨q, hq.1.2, rfl⟩, c⟩ z
  refine sharp_nonpos k h.dense.toSpread v m0 small (χ := (basic n <| χ ·)) (ψ := ξ) (fun _ p i => (pair p i).2 _)
    (mem.mono fun p mem i ne => not_forall.1 fun z => ne (AddMonoidHom.ext (all _ (mem i) z))) (mem.mono fun p mem sharp pos ne => ?_)
  have bad (i r) (b : r ∈ T.base) : ¬LiesOver (p.val.comp (side i)) r := fun l => by
    choose x e same using fun j => place _ (pair p j).1 (mem j).2 (ne j) r b ⟨l.1, fun χ => (((pair p j).2 χ).trans ((pair p i).2 χ).symm).trans (l.2 χ)⟩
    exact (zero ⟨x, (same 0).trans (same 1).symm⟩ p (AddMonoidHom.functions_ext' _ (paired _ _) p.val fun j => (paired_side _ j).trans (e j)) sharp).not_gt pos
  exact ⟨fun i => ⟨mem i, ne i, bad i⟩, not_forall.1 fun o => bad 0 _ hq.1.1 ⟨q.1.det_fixed, fun χ => (sees _ (mem 0) o χ).trans ((z χ).symm.trans (val_basic ..))⟩⟩

set_option maxHeartbeats 1600000 in
theorem _root_.FormsAsCovers.Summit.Total.HasSquare.fading {d} {X : Summit.Model (Twin T.under) (d + 1)} {Ω : Set (Twin T.under)} (vol : ∀ u, X.vol u = Tests.volume (h.dense.ext u)) (big : X.IsBig majorant)
    (unit : u ∈ Limit.units (Twin T.under)) (sub : ∀ p, u p ≤ 0 → p ∈ Ω) : Generic.HasNarrowDenominators X (u ⊔ 0) Ω := fun F div zero δ p => by
  obtain ⟨B, b, a⟩ := Tests.mem_span_cone.1 div
  replace big := big.smul (show 0 < δ / (d + 1 + 1) by positivity)
  have cV : IsConvex _ := Divisors.add_mem a big.1; have cU : IsConvex _ := Divisors.add_mem b big.1; have du := IsDivisor.of_unit unit
  have dF : IsDivisor F := (cV.isDivisor.sub cU.isDivisor).congr fun _ => by dsimp; ring
  have sup {u v} (a : IsDivisor u) (b : IsDivisor v) : h.dense.ext (u ⊔ v) = h.dense.ext u ⊔ h.dense.ext v := h.dense.closure.sup a b
  have plus {u} (a : IsDivisor u) : h.dense.ext (u ⊔ 0) = h.dense.ext u ⊔ 0 := (sup (v := 0) a .zero).trans (by rw [map_zero])
  have apart := sup (u := F ⊔ 0) (v := -u ⊔ 0) (dF.max .zero) (du.neg.max .zero)
  rw [show F ⊔ 0 ⊔ (-u ⊔ 0) = F ⊔ 0 + -u ⊔ 0 from funext fun x => by have := zero x ∘ sub x; dsimp; clear * - this; grind, map_add, plus dF, plus (u := -u) du.neg, map_neg] at apart
  have sign {x y : ℝ} (l : y < 0) (e : max x 0 + max (-y) 0 = max (max x 0) (max (-y) 0)) : x ≤ 0 := by clear * - l e; grind
  obtain ⟨k, lt⟩ := ((tendsto_almost (P := h.dense.Place) (u := h.dense.ext u) (U := h.dense.ext _) (V := h.dense.ext _) (h.dense.closure.unit unit) (h.dense.closure.convex cU)
    (h.dense.closure.convex cV) (fun q l => by simpa using sign l (congrFun apart q)) fun v => sharp_dense h v fun x q e z => by
      simp [ext_eq h dF e, zero x (sub x (ext_eq h du e ▸ max_eq_right_iff.1 z))]).eventually_lt_const big.3).exists
  rw [← plus du, ← map_nsmul, ← map_add, ← sup cV.isDivisor (IsConvex.isDivisor (Divisors.add_mem cU (nsmul_mem ((convex _).sup_mem (Divisors.unit_mem unit) (zero_mem _)) k :))), ← vol, ← vol,
    add_right_comm B _ (k • (u ⊔ 0)), ← sup_add, sub_lt_iff_lt_add'] at lt
  refine ⟨k, (Model.Effective.of_vol a (add_mem b (nsmul_mem ((convex _).sup_mem (Divisors.unit_mem unit) (zero_mem _)) k) :) big.1 lt).mono (le_of_eq ?_)⟩
  congr 1
  · match_scalars; field
  · congr 1; abel

end FormsAsCovers.Summit.Square.Vertical
