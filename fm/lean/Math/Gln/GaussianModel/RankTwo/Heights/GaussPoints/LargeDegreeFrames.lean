import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.GroundFieldBases
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.HullHomogeneity
import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.FrobeniusScaling.PaddingImage
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.SlopeBounds

namespace RankTwoForms.Heights.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology

variable {Ω Ω' E : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω}
  {X Y : Sys Ω} {b c ε : ℝ}

variable (S) in
structure Low (b : ℝ) (X : Sys Ω) : Prop where
  alg : S.spanning.Alg X
  deg : Bases.deg S.height X 0 ≤ b

namespace Low

theorem mono (h : Low S b X) (l : b ≤ c) : Low S c X := ⟨h.alg, h.deg.trans l⟩
theorem «over» (h : Low S b X) : X.Over S.const ⊤ := h.alg.rat.over
theorem mul (h : Low S b X) (k : Low S c Y) : Low S (b + c) (X * Y) := ⟨h.alg.mul k.alg, (h.alg.rat.deg_mul k.alg.rat 0).trans (add_le_add h.deg k.deg)⟩

theorem of_tilt (h : S.spanning.Alg X) (t : ∀ Λ ≥ 0, (S.height 0).tilt X Λ ≤ b) : Low S b X :=
  ⟨h, (Bases.rat_of_tilt (d := ![b, _]) h.rat.over (Fin.forall_fin_two.2 ⟨t, fun _ => h.rat.tilt_le 1⟩)).2 0⟩

theorem act (h : Low S b X) (r : ℝ) : Low S b ((S.act (.of 1 r)).sysMap X) :=
  ⟨S.alg_act h.alg _, (S.deg_act_le h.alg _ 0).trans (by simpa using h.deg)⟩

theorem degrees (h : Low S b X) (j : SitedFieldEmbedding S.const.lin E) : Degrees S j ![b, Bases.deg S.height X 1] ((fn S j).sysMap X) := by
  obtain ⟨e, k⟩ := exists_change S j
  rw [show (fn S j).sysMap X = e.sys X from congrArg₂ sys (k _).symm (k _).symm]
  exact .mono ⟨e.over_sys h.over, fun i Λ l => (e.tilt_sys i h.over l).trans_le (h.alg.rat.tilt_le i l)⟩ (Fin.forall_fin_two.2 ⟨h.deg, le_rfl⟩)

end Low

theorem exists_pad {V : Variety Ω' (Fin 2)} {C} (A : Bases.Spanning V.height C) (φ : Sys Ω →* Sys Ω') (prod : ∀ s, A.prod s = φ (S.prod s))
    (rank : ∀ X, (φ X).rank = X.rank) (box : ∀ {X a}, S.variety.family.Box X a → V.family.Box (φ <| X ·) a)
    (layer : ∀ s {ν ν'}, 0 < ν → 0 < ν' → layerOf V.const (φ (S.prod s)) ν ν' = φ (layerOf S.const (S.prod s) ν ν'))
    {α : Type} [Countable α] {X : α → ℕ → Sys Ω'} (x : ∀ k, V.family.Over (X k)) {a : Fin 2 → ℝ} (p : ∀ i, 0 < a i) :
    ∃ (T : ℕ → Sys Ω) (κ : _), V.family.IsPad (φ <| T ·) κ a ∧ (∀ k, V.family.Absorbed ((φ <| T ·) * X k) κ) ∧
      ∀ c > a 0, ∀ᶠ n in hyperfilter ℕ, Low S c (T n) := by
  choose v fine degree using fun n : ℕ => S.exists_box p (Nat.one_div_pos_of_nat (n := n)) (Nat.one_div_pos_of_nat (n := n))
  have small {ε : ℝ} (e : 0 < ε) := Nat.hyperfilter_le_atTop ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const e)
  have b := @box (fun n => ∏ i, S.prod (v n i)) a fun ε e => Filter.Eventually.mono (small e) fun n l =>
    ⟨_, by simp only [Variety.family_unit, mul_one]; exact (fine n).mono l l, rfl⟩
  obtain ⟨O⟩ := Bases.nonempty_layerBase (𝓕 := V.family) (fun _ => A) (X := fun k : Option α => (fun n => φ (∏ i, S.prod (v n i))) * k.elim 1 X)
    fun k => b.even.over.mul (by cases k; exacts [.one, x _])
  have eq (n) : O.O n = φ _ := (O.eq n).trans (prod _ ▸ layer (O.s n) (O.prices n).1 ((O.prices n).1.trans (O.prices n).2))
  refine ⟨fun n => layerOf S.const (S.prod (O.s n)) (O.ν n) (O.ν' n) * ∏ i, S.prod (v n i), O.κ, ?_, fun k => ?_, fun c l => ?_⟩
  · simpa only [map_mul φ (layerOf ..), ← eq, Option.elim, mul_one, Pi.mul_def] using O.isPad (j := none) (by simpa only [Option.elim, mul_one] using b) p
  · simpa only [map_mul φ (layerOf ..), ← eq, Option.elim, mul_assoc, Pi.mul_def] using O.absorbed k
  filter_upwards [O.small _ (half_pos (sub_pos.2 l)), O.box.even.over, small (half_pos (sub_pos.2 l))] with n ⟨_, w⟩ ⟨_, _, r⟩ (t : _ ≤ _)
  have ⟨p, q⟩ := O.prices n
  erw [prod] at w
  simp only [eq, rank, Variety.family_unit, mul_one] at w r
  have m {ν} (p : 0 < ν) := (isMinimiser (S.over_prod (O.s n)).source p.le (S.prod (O.s n)).kernel).mem
  have low (s) : Low S (Member.degree s 0) (S.prod s) := .of_tilt (S.spanning.alg s) fun _ => (S.exactly_prod s 0).tilt_le (S.over_prod s).pos
  rw [Fin.prod_univ_two]
  refine (Low.mul (b := (c - a 0) / 2) (.of_tilt (S.spanning.alg_sys.2 ⟨m p, Class.sup S.Formula (show S.Formula (S.prod _).kernel from (S.spanning.alg _).formula)
    (S.formula_const (m (p.trans q))),
    by simpa [layerOf] using r⟩) fun Λ l => ?_) ((low _).mul (low _))).mono (by simp [(degree n _).1] at t ⊢; linarith)
  have := Diagonals.Scale.tilt_layer S (m := 1) (O.s n) p.le (p.trans q).le l 0
  simp only [Member.one_scale, one_mul] at this
  simpa [layerOf] using this.trans ((div_le_iff₀ r).2 w)

variable (S) in
theorem exists_frame (j : SitedFieldEmbedding S.const.lin E) (t : Finset (Sys (Fun E) × ℝ)) (b0 : 0 < b) (e0 : 0 < ε) :
    ∃ N, ∃ u > 0, Low S (b + ε) N ∧ (1 - ε) * (b * u) < N.hull S.const (b * u) ∧ ∀ p ∈ t, ∀ a, Degrees S j a p.1 → 0 ≤ p.2 →
      ((fn S j).sysMap N * p.1).hull (surface S j).const (p.2 * u) ≤ (b + a 0 + ε) * u := by
  let α := {p : t // (∃ a, Degrees S j a p.1.1) ∧ 0 ≤ p.1.2}
  let 𝓕 := (surface S j).family
  have rat {X a} (h : Degrees S j a X) := Degrees.rational (fun _ => h) fun _ => tendsto_const_nhds
  have x (k : α) := (rat k.2.1.choose_spec).1
  have modest (k : α) := Variety.modest k.2.1.choose_spec.over
  obtain ⟨⟨W, w⟩, B, box⟩ := And.intro (𝓕.exists_axis 0 b0.le) (𝓕.exists_box (a := 1) (by simp))
  obtain ⟨D, D0, big⟩ := ((eventually_gt_atTop 0).and <| eventually_all.2 fun k : α =>
    eventually_hullOver_le (Finset.mem_univ 1) (w.even.over.mul (x k).over) k.2.2 (half_pos e0)).exists
  obtain ⟨V, v⟩ := 𝓕.exists_axis 1 D0.le
  obtain ⟨e, same⟩ := exists_change S j
  replace same (X) : (fn S j).sysMap X = e.sys X := congrArg₂ sys (same _).symm (same _).symm
  have pos : ∀ i, 0 < (Pi.single 0 b + Pi.single 1 D : Fin 2 → ℝ) i := by simp [b0, D0]
  obtain ⟨A, prod⟩ := exists_spanning S j
  obtain ⟨T, κ, pad, late, low⟩ := exists_pad (S := S) A (fn S j).sysMap (fun s => by rw [prod, sysMap_prod]) (by simp)
    (fun h => by simp only [same]; exact e.family.box h) (fun s _ _ p q => by simpa only [same] using Exact.layerOf_sys e (S.over_prod s) p q)
    (fun k : α × ℕ => (x k.1).over.mul (box.even.over.pow k.2)) pos
  have upper (k : α) := tendsto_hullIn (pad.box.even.over.mul (x k).over) pad.unit_pos (mul_nonneg D0.le k.2.2) |>.eventually_le_const <|
    show _ < D * (b + 𝓕.deg (fun _ => k.1.1.1) 0 + ε) by
      have l := mul_nonneg D0.le k.2.2
      rw [pad.hullIn_eq_hullAt box ((modest k).fits pad box fun m => late (k, m)) (modest k) l, (modest k).hullAt_eq (w.mul v) pos l, mul_right_comm,
        ← hullOver_univ ((w.even.over.mul (x k).over).mul v.even.over) l]
      grw [big k V v, show Finset.univ.erase (1 : Fin 2) = {0} by decide, (w.even.rational.mul (x k)).hullOver_le_deg 0 k.2.2,
        deg_mul w.even.rational (x k), w.even.deg_eq, Pi.single_eq_same]
      gcongr; exact half_lt_self e0
  have full : 𝓕.hullIn ((fn S j).sysMap <| T ·) κ (b * D) = b * D := by simpa using pad.full
  obtain ⟨n, upper, lower, low⟩ := ((eventually_all.2 upper).and <| ((tendsto_hullIn pad.box.even.over pad.unit_pos (mul_pos b0 D0).le).eventually_const_lt
    (show (1 - ε) * (b * D) < _ by linear_combination b * D * e0 - full)).and (low (b + ε) (by simpa))).exists
  have := pad.unit_pos n
  refine ⟨T n, D * κ n, by positivity, low, ?_, fun p m a h l => ?_⟩
  · rw [lt_div_iff₀ this, same] at lower
    simp only [mul_assoc] at lower; exact lower.trans_eq (e.hull_sys low.over (by positivity))
  · specialize upper ⟨⟨p, m⟩, ⟨a, h⟩, l⟩
    grw [div_le_iff₀ this, (rat h).2 0, mul_comm D, mul_assoc] at upper
    exact upper.trans_eq (by ring)

end RankTwoForms.Heights.Gauss
