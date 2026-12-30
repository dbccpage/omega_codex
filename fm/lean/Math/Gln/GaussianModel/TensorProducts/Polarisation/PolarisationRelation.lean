import Gln.GaussianModel.TensorProducts.Polarisation.DeepPartBounds
import Gln.GaussianModel.TensorProducts.Polarisation.FixedData

noncomputable section
namespace GaussianTensorProducts.Polar
open Grand.Limit Filter MaxClosedConvexSet Theory Finset

variable {I P ι J : Type} {n : I → ℕ} [Fintype I] [Setting I n P] [Finite J] {R Q δ η : ι → ℝ} {𝒮 : Theory R P} {Ω M U Y : ι → P → ℝ} {g : Bool → ι → P → ℝ}
  {B : Bool → J → ι → P → ℝ} {T : Bool → J → ι → Set P} {X : Bool → J → ι → (P → ℝ) → Cls P} {s : ∀ σ, Slope 𝒮 Ω (g σ) Q (B σ) (T σ) (X σ)} {ρ : ι → Cls P}

variable (δ 𝒮 Ω U B) in
structure Separates : Prop where
  convex (i) : IsConvex (Ω i)
  zero (i) : ∀ p ∉ 𝒮.good i, Ω i p = 0
  linear : IsLinear R U
  vertical : 𝒮.Vertical U
  le (σ j i p) : Ω i p < 3 * B σ j i p → B σ j i p ≤ (bif σ then U i p else -U i p) + δ i * majorant p

variable (c : ∀ σ, (s σ).Covered δ M) (f : ∀ σ, (s σ).Fine δ η M) (h : Separates δ 𝒮 Ω U B)
include c f h

theorem exists_peakingPolynomialFilter : ∃ V u : ι → P → ℝ, IsLinear R V ∧ 𝒮.Vertical u ∧ BoundedSize R u ∧ (∀ i, IsConvex (V i) ∧ IsConvex fun p => 2 * (𝒮.hodge i p + V i p) + u i p) ∧
    ∀ Ψ, 𝒮.Vertical Ψ → BoundedSize R Ψ → ∀ᶠ ε in tiny R, ∃ (𝒦 : ι → MaxClosedConvexSet P) (χ : ι → P → ℝ), (∀ σ, Nonempty ((s σ).DominantSidePolarisations δ η M 𝒦)) ∧ 𝒮.Vertical χ ∧ BoundedSize R χ ∧
      ∀ i, (∀ p, (𝒦 i).centre p = (1 + η i + ε i) * 𝒮.hodge i p + u i p + δ i * majorant p + (Ω i p + (1 + ε i) * V i p)) ∧
        (∀ H, (𝒦 i).Mem H → ∀ p, |H p - (𝒦 i).centre p| ≤ χ i p) ∧ ∃ ℓ, IsConvex ℓ ∧
          ∀ E : P → ℝ, IsConvex (fun p => 𝒮.hodge i p + V i p + E p) → (∀ p, |E p| ≤ Ψ i p) → (𝒦 i).Mem fun p => ε i * (𝒮.hodge i p + V i p + E p) + ℓ p := by
  have k := c true
  obtain ⟨bη, iη, pη⟩ := (f true).pos
  have bK := (Bounded.const 2).mul iη
  obtain ⟨N, bN, zN, dom⟩ := (h.linear.const_mul bK).exists_dominates
  have lV := (IsLinear.fibre.add (P := P) .fibre').const_mul bN
  obtain ⟨V, hV⟩ : ∃ V : ι → P → ℝ, ∀ i p, N i * (z p + z' p) = V i p := ⟨_, fun _ _ => rfl⟩
  simp only [hV] at dom lV
  let W (σ : Bool) (i p) := 2 * (η i)⁻¹ * bif σ then U i p else -U i p
  have hW (σ) : IsLinear R (W σ) ∧ 𝒮.Vertical (W σ) ∧ ∀ i, IsConvex fun p => V i p + W σ i p := by
    cases σ
    exacts [⟨h.linear.neg.const_mul bK, h.vertical.neg.const_mul bK, fun i => (dom i).2.congr (by simp [W, sub_eq_add_neg])⟩,
      ⟨h.linear.const_mul bK, h.vertical.const_mul bK, (dom · |>.1)⟩]
  let A (σ i p) := (s σ).L i p + (s σ).U i p + W σ i p
  let top (i p) := max (M i p) (max (A true i p) (A false i p))
  have sizes (σ) := (s σ).sizes (c σ).gauge.1
  have sA (σ) : BoundedSize R (A σ) := ((sizes σ).1.add (s σ).unit.2).add (hW σ).1.size
  have cℓ (σ i) := (IsConvex.of_unit ((s σ).unit.1 i)).add ((hW σ).2.2 i)
  have cC (i) := (isConvex_majorant.const_mul (k.faint.2 i)).add ((k.convex i).1.const_mul (pη i).le)
  refine ⟨V, fun i p => top i p - 𝒮.hodge i p + η i * (M i p - 𝒮.hodge i p), lV,
    (((k.upright.add (hW true).2.1.abs).add (hW false).2.1.abs).of_le fun i p _ => ?_).add (k.upright.const_mul bη),
    ((k.size.1.max ((sA _).max (sA _))).sub k.size.2).add ((k.size.1.sub k.size.2).mul bη), fun i => ⟨(dom i).convex, ?_⟩, fun Ψ vΨ sΨ => ?_⟩
  · have le (σ) : A σ i p ≤ M i p + |W σ i p| := by simp only [A]; linarith [((c σ).le i p).2, ((s σ).size i p).1, le_abs_self (W σ i p)]
    have a := abs_nonneg (W true i p); have b := abs_nonneg (W false i p)
    rw [abs_of_nonneg (sub_nonneg.2 (le_max_of_le_left (k.le i p).1)), sub_le_iff_le_add]
    exact max_le (by linarith) (max_le (by linarith [le true]) (by linarith [le false]))
  · refine (((((k.convex i).1.add (dom i).convex).max ((((s true).convex i).1.add (cℓ true i)).max (((s false).convex i).1.add (cℓ false i)))).add
      ((k.convex i).1.const_mul (pη i).le)).add ((dom i).convex.add ((k.convex i).2.const_mul (c := 1 - η i)
        (by nlinarith only [(f true).le i, pη i, ((s true).le i).1.trans ((s true).le i).2])))).congr fun p => ?_
    simp only [show ∀ a b c : ℝ, a + (b + (V i p + c)) = a + b + c + V i p from fun _ _ _ => by ring, max_add_add_right, top, A]; ring
  filter_upwards [tiny_pos, tiny_le iη, eventually_all.2 fun σ => (tiny_of_huge (c σ).gauge.2 ((c σ).bound (k.size.2.add lV.size))).and <|
    (tiny_of_huge (c σ).gauge.2 ((c σ).bound sΨ)).and <| eventually_all.2 fun j => tiny_below ((vΨ.only _).trans ((s σ).roof j))] with ε ⟨bε, _, pε⟩ le small
  have 𝓛 (σ i) : IsCentre (𝒮.good i) (fun p => (s σ).L i p + (δ i * majorant p + η i * M i p)) (Ω i) ((s σ).ψ i) :=
    ⟨((s σ).convex i).1.add (cC i), h.convex i, k.fibre.2 i, h.zero i, ((s σ).size i · |>.1)⟩
  have 𝓔 (i) : IsCentre ∅ (fun p => ε i * (𝒮.hodge i p + V i p)) (fun _ => 0) fun p => |ε i * Ψ i p| :=
    ⟨((k.convex i).2.add (dom i).convex).const_mul (pε i).le, .zero, by simp, by simp, fun _ => abs_nonneg _⟩
  have 𝓜 (σ i) := IsCentre.mk ((𝓛 σ i).1.add (𝓔 i).1) (h.convex i) (k.fibre.2 i) (h.zero i) fun p => add_nonneg ((𝓛 σ i).room p) ((𝓔 i).room p)
  choose 𝒦 convex centre eq lifts last mem using fun i => exists_polarisation_two_graphs (fun σ => (𝓛 σ i).twoGraphConvexSet) (fun σ => (𝓜 σ i).twoGraphConvexSet) (𝓔 i).twoGraphConvexSet
    (S := fun σ => {p | 2 * (M i p - (s σ).L i p - (s σ).U i p) ≤ W σ i p}) (cℓ · i) ((((k.convex i).1.add (cC i)).add (h.convex i)).add (dom i).convex)
    (fun _ _ m => m.2.1) (fun _ m => m.2.1) (fun σ L E ⟨a, b, _, d, e, o⟩ ⟨x, y, _⟩ => ⟨a.add x, fun p => le_of_eq_of_le (by dsimp only; congr 1; ring)
      ((abs_add_le ..).trans (add_le_add (b p) (y p))), _, d.add x, fun p => le_of_eq_of_le (by dsimp only; congr 1; ring) ((abs_add_le ..).trans (add_le_add (e p) (y p))),
      fun p m => congrArg (· + _) (o p m)⟩) fun σ p m => by
        rw [Set.mem_ofPred] at m
        have : W (!σ) i p = -W σ i p := by cases σ <;> simp [W]
        simp only [IsCentre.twoGraphConvexSet]
        apply max_le <;> linarith [((c σ).le i p).2, ((c !σ).le i p).2, ((s σ).size i p).1]
  refine ⟨𝒦, _, fun σ => ⟨{
    S := _, ℓ i p := (s σ).U i p + (V i p + W σ i p), E i p := ε i * (𝒮.hodge i p + V i p), χ i p := |ε i * Ψ i p|, ε, convex, centre := 𝓛 σ, lifts i := lifts i σ
    support j i p m := not_lt.1 fun l => m ?_
    linear := ⟨(IsLinear.of_unit (s σ).unit.1 (s σ).unit.2).add (lV.add (hW σ).1), (lV.const_mul bε).congr fun _ _ => by ring⟩
    le i := ⟨(pε i).le, (div_le_one (pη i)).1 (le i)⟩
    size i p := ⟨(small σ).1 i p, (abs_abs _).trans_le ((small σ).2.1 i p)⟩
    small j := by simpa only [abs_abs] using (small σ).2.2 j
    eq i p m := by simpa [IsCentre.twoGraphConvexSet] using eq i σ p m
    mem i H m := (mem i H m).2 σ }⟩, ((s true).upright.1.add (s false).upright.1).add (vΨ.const_mul bε).abs,
    ((sizes _).2.add (sizes _).2).add ((sΨ.mul bε).of_le (by simp)), fun i => ⟨fun p => ?_, fun H m => (mem i H m).1, ?_⟩⟩
  · have a := h.le σ j i p (by linarith [(c σ).margin_nonneg (pη i).le p])
    simp only [W, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ (pη i)).2 (by unfold Slope.margin at l; linarith [k.fibre.2 i p])) zero_le_two
  · have e (σ) : (𝓛 σ i).twoGraphConvexSet.centre p + ((s σ).U i p + (V i p + W σ i p)) = A σ i p + (δ i * majorant p + η i * M i p) + Ω i p + V i p := by
      simp only [IsCentre.twoGraphConvexSet, A]; ring
    rw [centre, e, e]
    simp only [max_add_add_right, top, IsCentre.twoGraphConvexSet]; ring
  obtain ⟨ℓ, F, a, b⟩ := last i
  refine ⟨ℓ, a, fun E x y => ?_⟩
  obtain ⟨m, -, e⟩ := b _ ((𝓔 i).around (x.const_mul (pε i).le) fun p => by
    rw [← mul_sub, add_sub_cancel_left, abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left ((y p).trans (le_abs_self _)) (abs_nonneg _))
  simp only [← e _ trivial] at m
  simpa using m

theorem exists_stumps (acts : Acts 𝒮 Y ρ) : ∃ (𝒦 : ι → MaxClosedConvexSet P) (N : ι → ℝ) (L : ι → P → ℝ) (C : ι → _), (∀ σ, Nonempty ((s σ).DominantSidePolarisations δ η M 𝒦)) ∧ Bounded R N ∧ IsLinear R L ∧
    (∀ i H, (𝒦 i).Mem H → SizeLE H (N i)) ∧ (∀ i, (𝒦 i).Reach 1 (C i)) ∧ ∀ {H θ : ι → P → ℝ}, (∀ i, (𝒦 i).Mem (θ i)) → BoundedSize R H → (∀ i, C i (H i) (θ i)) →
      Admits R H ρ ∧ Based R H Y fun i => (cl (θ i) - cl (L i) - (δ i : ℂ) • cl majorant) * ρ i := by
  have k := c true
  obtain ⟨K, l, std, card, al, vl, acts⟩ := acts
  obtain ⟨V, u, lV, vu, su, cv, tents⟩ := exists_peakingPolynomialFilter c f h
  let 𝒱 := 𝒮.side V 𝒮.roof
  have cH (i) := (k.convex i).2.add (cv i).1
  have sH := k.size.2.add lV.size
  have hodge : 𝒱.Standard 𝒱.hodge := ⟨cH, sH, _, .const 1, by simpa using Below.zero⟩
  have le : 𝒮.TheoryLe 𝒱 := ⟨fun _ => le_rfl, .refl, Actual.good ⟨k.size.2, _, hodge, fun i => (k.convex i).2.dominates.add_convex (cv i).1⟩⟩
  have au : 𝒱.Actual u := ((Standard.actual ⟨(cv · |>.2), (sH.mul (.const 2)).add su, _, .const 2, Below.congr (𝒯 := 𝒱) vu (by simp [𝒱])⟩).sub
    (hodge.actual.const_mul (.const 2))).congr (by simp [𝒱])
  obtain ⟨r, needs, dom⟩ := ((std.actual.le le).ever.and (au.ever.and ((al.le (le.comp _)).ever.terms card))).out
  obtain ⟨v, Λ, vv, sv, bΛ, part⟩ := needs.1.exists_part cH sH
  simp only [𝒱, side_hodge] at part
  have abs {u : ι → P → ℝ} (h : BoundedSize R u) : BoundedSize R (|u · ·|) := h.of_le (by simp)
  obtain ⟨ε, ⟨bε, iε, pε⟩, 𝒦, χ, summit, vχ, sχ, t⟩ := (tiny_pos.and (tents (fun i p => |v i p| + (|u i p| + ∑ U ∈ l i, |U p|))
    (.add (Below.abs (𝒯 := 𝒮) vv) (vu.abs.add (.sum_finset card vl.abs))) ((abs sv).add ((abs su).add (Normed.sum_finset (u := fun _ U p => |U p|) card al.normed.abs).size)))).exists
  choose centre near ℓ cℓ mem using t
  have convex := (summit true).some.convex
  have bc := ((Bounded.const 1).add (f true).pos.1).add bε
  have lin := k.fibre.1.add (lV.const_mul ((Bounded.const 1).add bε))
  have sc := ((((k.size.2.mul bc).add su).add ((Normed.const (P := P) .majorant).size.mul k.faint.1.bounded)).add lin.size).congr fun i p => (centre i p).symm
  obtain ⟨N, bN, size⟩ := (abs sc).add sχ
  replace size (i H) (m : (𝒦 i).Mem H) : SizeLE H (N i) := fun p => by
    rw [Real.norm_eq_abs]; linarith [(size i).le p, near i H m p, abs_sub_abs_le_abs_sub (H p) ((𝒦 i).centre p)]
  obtain ⟨a, ⟨ba, ia, pa⟩, small⟩ := (tiny_pos.and (tiny_below (vχ.add vu.abs))).exists
  have pΛ (i) := one_pos.trans_le (part i).1
  have pos (i) := mul_pos (pΛ i) (inv_pos.2 (pε i))
  have member {i w} (d : Dominates (r i).K w) (b : ∀ p, |w p| ≤ |u i p| + ∑ U ∈ l i, |U p|) := mem i (fun p => v i p + w p / Λ i)
    ((((d.mono (part i).2.2).1.div_const (pΛ i).le).add ((cH i).const_mul (c := 7 / 8) (by norm_num))).congr fun _ => by have := pΛ i; field_simp; ring)
    fun p => by grw [abs_add_le, abs_div, abs_of_pos (pΛ i), div_le_self (abs_nonneg _) (part i).1, b]
  have first (i) := member (needs.1.1 i).dominates_zero fun _ => by rw [abs_zero]; positivity
  have diff {i w} (d : Dominates (r i).K w) (b) : (𝒦 i).Diff .univ (Λ i * (ε i)⁻¹) w :=
    .of_mem (member d b) (first i) (pos i).le fun _ _ => by have := pΛ i; have := pε i; field_simp; ring
  have var (i) : (𝒦 i).maps.Diff .univ (a i * (1 + Λ i * (ε i)⁻¹)) fun x => a i * (x.2 - (𝒦 i).centre x.1 + u i x.1) :=
    (Diff.add (.of_mem mem_self (mem_const (𝒦 i).mem) zero_le_one (by simp)) (diff (dom i).2.1 fun _ => le_add_of_nonneg_right (by positivity)).const).const_mul (pa i).le
  have cuts {i U} (m : U ∈ l i) := (diff (w := U) ((dom i).2.2 ⟨U, m⟩) fun p =>
    le_add_of_nonneg_of_le (abs_nonneg _) (single_le_sum (f := fun U : P → ℝ => |U p|) (by simp) m)).const
  have all (i) := Reach.and (𝒦 := 𝒦 i) (C := fun H _ => IsConvex fun p => H p - K i p) ⟨(pos i).le, _, mem_const (first i), fun _ _ _ x =>
    ((x.add (((dom i).1.mono (part i).2.2).2.add (((cH i).const_mul (c := 7 / 8) (by norm_num)).const_mul (pΛ i).le))).add ((cℓ i).const_mul (pos i).le)).congr
      fun _ => by have := pε i; field_simp; ring⟩ (Reach.all (s := l i) fun U m => ((var i).pos.min (cuts m)).reach.and ((var i).neg.pos.min (cuts m)).reach)
  obtain ⟨Z, ⟨bZ, one⟩, lZ⟩ := (huge_one.and (huge_ge (R := R) (Q := fun i => Λ i * (ε i)⁻¹ + #(l i) * (4 * (a i * (1 + Λ i * (ε i)⁻¹) + Λ i * (ε i)⁻¹))) (by bounded))).exists
  have pZ (i) := one_pos.trans_le (one i)
  refine ⟨𝒦, N, _, _, summit, bN, lin, size, fun i => (all i).unit (pZ i) (by linarith [lZ i]), fun {H θ} m b C => ?_⟩
  obtain ⟨x, y, w⟩ := acts _ (b.mul bZ) (C · |>.1)
  have nu := (((Normed.of_convex (fun i => (convex i).out (m i)) ⟨N, bN, fun i => size i _ (m i)⟩).sub (.of_convex (fun i => (convex i).out (𝒦 i).mem) sc)).add
    au.normed).const_mul ba
  obtain ⟨d, nd, d0, small⟩ := small.out
  have idle {w : ι → P → ℝ} (l : ∀ i p, |w i p| = |a i * (θ i p - (𝒦 i).centre p + u i p)|) : 𝒮.IsNegligibleAtGoodPlaces fun i p => max (max (w i p) 0 - |𝒮.roof i p|) 0 :=
    ⟨d, nd, fun i p g => (abs_of_nonneg (le_max_right ..)).trans_le (max_le (sub_le_iff_le_add'.2 (le_trans (by
      grw [max_le (le_abs_self _) (abs_nonneg (w i p)), l, abs_mul, abs_add_le, near i _ (m i), abs_of_pos (pa i)]) (le_of_abs_le (small i p g))))
      (mul_nonneg (d0 i) (majorant_pos p).le))⟩
  have same (i) : IsConvex fun p => Z i * H i p - Z i * H i p := by simpa using IsConvex.zero
  refine ⟨x.scale bZ pZ same, (((y.smul bc.ofReal).add (((w _ (nu.max (.const .zero)) (by simp) (idle fun _ _ => rfl) fun i U m => ((C i).2 U m).1).sub
    (w _ (nu.neg.max (.const .zero)) (by simp) (idle fun _ _ => abs_neg _) fun i U m => ((C i).2 U m).2)).smul ia.ofReal)).scale bZ pZ same).congr fun i => ?_⟩
  rw [← sub_mul, ← cl_parts, cl_mul, smul_mul_assoc, Complex.ofReal_inv, inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (pa i).ne')]
  simp only [centre, cl_add, cl_sub, cl_mul, Algebra.smul_def]; ring

end GaussianTensorProducts.Polar
