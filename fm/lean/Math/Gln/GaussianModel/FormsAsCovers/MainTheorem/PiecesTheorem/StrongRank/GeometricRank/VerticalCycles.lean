import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.FiniteTestThickComplexes

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Square.Vertical
open Grand Grand.Limit Grand.Place FormsAsCovers.Graph Filter Topology GaussianTensorProducts.Product.Transfer Finset
open Chow (of)

section
variable {P α ι : Type} {d : ℕ} [Meets d P] {w z ζ u U V : P → ℝ} {x : Graph.Cycle P} {B : (P → ℝ) →ₗ[ℝ] Graph.Cycle P →ₗ[ℝ] ℝ}

open FormsAsCovers.Tests (volume) in
theorem tendsto_almost (m : u ∈ Limit.units P) (a : IsConvex U) (b : IsConvex V) (l : ∀ p, u p < 0 → V p ≤ U p)
    (most : IsVertical (u ⊔ 0) ((V - U) ⊔ 0) → ∀ᶠ p in almost P, (u ⊔ 0) p = 0 → ((V - U) ⊔ 0) p ≤ 0) :
    Tendsto (fun k : ℕ => volume (V ⊔ (U + k • (u ⊔ 0))) - volume (U + k • (u ⊔ 0))) atTop (𝓝 0) := by
  have cv {u} (m : u ∈ Limit.units P) : IsConvex (u ⊔ 0) := Divisors.sup_mem (Divisors.unit_mem m) (Divisors.unit_mem (zero_mem _))
  have null {f : P → ℝ} (h : IsDivisor f) (z : ∀ p, u p < 0 → f p = 0) : cl f * cl (u ⊔ 0) = 0 := by
    rw [show cl (u ⊔ 0) = cl (-u ⊔ 0) from sub_eq_zero.1 ((cl_parts u).symm.trans (Meets.cl_unit m))]
    exact cl_mul_cl h (cv (neg_mem m)).isDivisor fun p => (lt_or_ge (u p) 0).imp (z p) fun _ => by simpa
  let D p := max (V p - U p) 0
  have div : IsDivisor D := (b.isDivisor.sub a.isDivisor).max .zero
  have v : IsVertical (u ⊔ 0) D := ⟨cv m, le_sup_right, div, fun _ => le_max_right .., fun x => by rw [null div (by simpa [D]), zero_mul, map_zero]⟩
  obtain ⟨B, h⟩ := exists_parts (cv m) le_sup_right
  replace h := h D div v.nonneg
  have t := h (∑ i ∈ .range (d + 1), cl V ^ i * cl U ^ (d + 1 - 1 - i))
  rw [h.eq_zero v ((most v).mono fun p k z => (k z).antisymm (v.nonneg p))] at t
  refine Tendsto.congr (fun k => ?_) (zero_div ((d + 1).factorial : ℝ) ▸ (t.comp tendsto_natCast_atTop_atTop).div_const (d + 1).factorial)
  rw [volume, volume, ← sub_div, ← map_sub, ← geom_sum₂_mul, ← map_sub, mul_comm, Function.comp]
  set W := U + k • (u ⊔ 0)
  have w : IsDivisor W := (a.isDivisor.add ((cv m).isDivisor.const_mul k)).congr fun _ => by simp [W]
  have sup : IsDivisor (V ⊔ W) := b.isDivisor.max w
  have e : Graph.cut (u ⊔ 0) k D = V ⊔ W - W := funext fun p => by
    have : 0 ≤ k * max (u p) 0 := by positivity
    simp [Graph.cut, W, D]; grind
  have x : cl (V ⊔ W - W) * cl (V ⊔ W - V) = 0 := cl_mul_cl (sup.sub w) (sup.sub b.isDivisor) fun p => by dsimp only [Pi.sub_apply, Pi.sup_apply]; grind
  have y := null (f := V ⊔ W - W) (sup.sub w) fun p h => by simp [W, h.le, l p h]
  have pow {c s t : Graph.Cycle P} (h : c * (s - t) = 0) (n : ℕ) : c * s ^ n = c * t ^ n := by
    obtain ⟨q, e⟩ := sub_dvd_pow_sub_pow s t n; linear_combination q * h + c * e
  rw [map_sub cl _ V] at x
  rw [e, Finset.mul_sum, Finset.mul_sum]
  refine congrArg (deg · / _) (Finset.sum_congr rfl fun i _ => ?_)
  rw [← mul_assoc, ← pow x, mul_right_comm, ← pow (s := cl W) (t := cl U) (by rw [← map_sub, add_sub_cancel_left, map_nsmul, mul_smul_comm, y, smul_zero])]
  ring

theorem vertical_of (v : IsVertical ζ w) (div : IsDivisor u) (pos : 0 ≤ u) (c : ℝ) (le : ∀ p, u p ≤ c * w p) : IsVertical ζ u :=
  v.of_under ⟨div, c, fun p => (abs_of_nonneg (pos p)).trans_le (le p)⟩ pos

theorem vertical_le (v : IsVertical ζ w) (div : IsDivisor u) (pos : 0 ≤ u) (le : u ≤ w) : IsVertical ζ u ∧ IsVertical ζ (w - u) :=
  ⟨vertical_of v div pos 1 fun p => by simpa using le p, vertical_of v (v.divisor.sub div) (sub_nonneg.2 le) 1 fun p => by simpa using pos p⟩

variable (hB : ∀ u, IsDivisor u → 0 ≤ u → IsPart ζ u (B u))
include hB

theorem isPart (v : IsVertical ζ w) : IsPart ζ w (B w) := hB w v.divisor v.nonneg

theorem part_le_cut (v : IsVertical ζ w) (n : Nef x) (t) : B w x ≤ deg (cl (Graph.cut ζ t w) * x) := le_of_tendsto (isPart hB v x) <|
  (eventually_ge_atTop t).mono fun _ l => n.mono (v.divisor.cut v.convex _) (v.divisor.cut v.convex _) (cut_anti v.fibre_nonneg l)

theorem part_le (v : IsVertical ζ w) (n : Nef x) : B w x ≤ deg (cl w * x) :=
  (part_le_cut hB v n 0).trans (n.mono (v.divisor.cut v.convex _) v.divisor fun p => le_of_abs_le (v.abs_cut_le le_rfl p))

theorem part_mono (v : IsVertical ζ w) (v' : IsVertical ζ u) (le : u ≤ w) (n : Nef x) : B u x ≤ B w x :=
  have k := (vertical_le v v'.divisor v'.nonneg le).2; by simpa using (isPart hB k).nonneg k n

theorem part_zero (v : IsVertical ζ w) (div : IsDivisor u) (h : ∀ p, w p = 0 ∨ u p = 0) (x) : B w (cl u * x) = 0 :=
  tendsto_nhds_unique (isPart hB v _) (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t l => by
    beta_reduce
    rw [← mul_assoc, cl_mul_cl (v.divisor.cut v.convex t) div fun p => (h p).imp_left fun e => abs_nonpos_iff.1 ((v.abs_cut_le l p).trans e.le), zero_mul, map_zero]))

theorem sharp_of_null (v : IsVertical ζ w) (h : ∀ x, Made Graph.IsPoly x → B w x ≤ 0) : ∀ᶠ p in almost P, ζ p = 0 → w p ≤ 0 := by
  classical
  refine (Graph.almost_nonpos (u := fun p => if ζ p = 0 then w p else 0) fun H k ε pos => ?_).mono fun p l z => by simpa [z] using l
  obtain ⟨t, l⟩ := ((isPart hB v _).eventually_le_const ((h _ (.prod k)).trans_lt pos)).exists
  exact ⟨_, v.divisor.cut v.convex t, fun _ => le_max_right .., fun p => by split <;> simp [Graph.cut, *], l⟩

theorem part_apart (v : IsVertical ζ w) (b : IsDivisor u) (h : ∀ᶠ p in almost P, ζ p = 0 → w p = 0 ∨ u p = 0) (x) : B w (cl u * x) = 0 := by
  have key {u} (b : IsDivisor u) (h : ∀ᶠ p in almost P, ζ p = 0 → w p = 0 ∨ u p = 0) : B w (cl (fun p => max (u p) 0) * x) = 0 := by
    obtain ⟨g, r⟩ := vertical_le v (v.divisor.min (b.max .zero)) (fun p => le_min (v.nonneg p) (le_max_right ..)) fun _ => min_le_left ..
    have null := (isPart hB g).eq_zero g (h.mono fun p e z => by have : 0 ≤ w p := v.nonneg p; specialize e z; clear * - e this; grind)
    have swap : B (w - fun p => min (w p) (max (u p) 0)) ∘ₗ .mulLeft ℝ (cl fun p => min (w p) (max (u p) 0)) = 0 := ext_nef fun _ n =>
      le_antisymm (((isPart hB r).le r (isPart hB g) g n).trans (null _).le) ((null _).ge.trans ((isPart hB g).le g (isPart hB r) r n))
    have := part_zero hB r ((b.max .zero).sub g.divisor) (fun p => by dsimp; clear * -; grind) x
    rw [cl_sub, sub_mul, LinearMap.map_sub (B _), sub_eq_zero] at this
    simpa [null] using this.trans congr($swap x)
  rw [cl_parts u, sub_mul, map_sub, key b h, key b.neg (by simpa), sub_self]

theorem part_bound (v : IsVertical ζ w) (v' : IsVertical ζ u) (n : Nef x) : ∃ C, ∀ e, IsDivisor e → ∀ ε ≥ 0, (∀ p, w p ≠ 0 → |e p| ≤ ε * u p) → B w (cl e * x) ≤ ε * C := by
  obtain ⟨A, a, b⟩ : ∃ A, IsConvex A ∧ IsConvex fun p => A p - w p := v.divisor.elim fun A k => ⟨A, k.convex, k.convex_sub⟩
  refine ⟨2 * B u (cl A * x) - B w (cl u * x), fun e div ε pos le => ?_⟩
  have z (p) := mul_nonneg pos (v'.nonneg p); have du := v'.divisor
  have top := vertical_of (u := (2 * ε) • u) v' (du.const_mul _) (smul_nonneg (by positivity) v'.nonneg) _ fun _ => le_rfl
  have g := (vertical_le (u := fun p => min (max (e p + ε * u p) 0) (2 * ε * u p)) top (by fun_prop) (fun p => le_min (le_max_right ..) (top.nonneg p)) fun _ => min_le_right ..).1
  have x₁ := part_zero hB v (g.divisor.sub (div.add (du.const_mul ε))) (fun p => or_iff_not_imp_left.2 fun ne => by have := le p ne; clear * - this; grind) x
  have x₂ := (isPart hB g).nonneg g (n.cons b); have x₃ := part_mono hB top g (fun _ => min_le_right ..) (n.cons a)
  rw [cl_sub, cl_add, cl_mul] at x₁; rw [cl_sub] at x₂
  simp only [sub_mul, add_mul, smul_mul_assoc, map_sub, map_add, map_smul, LinearMap.smul_apply, smul_eq_mul] at x₁ x₂ x₃
  linarith only [x₁, x₂, x₃, (isPart hB v).le v (isPart hB g) g n]

theorem eq_zero_of_isVertical_of_summable (m : Made Graph.IsPoly x) (v : IsVertical ζ w) {F : ℕ → P → ℝ} (b : ∀ k, IsDivisor (F k)) (z : 0 ≤ F)
    (s : Summable fun k => deg (cl (F k) * x)) (h : ∀ᶠ p in almost P, ζ p = 0 → Summable (F · p) → w p ≤ 0) : B w x = 0 := by
  refine le_antisymm (le_zero_of_small (C := ∑' k, deg (cl (F k) * x)) fun ε e _ => ?_) ((isPart hB v).nonneg v m.nef)
  have a (k : ℕ) := v.divisor.cut v.convex k; have sum (k) : IsDivisor fun p => ε * ∑ j ∈ range k, F j p := by fun_prop
  have lim := tendsto_deg (fun k => ((a k).sub (sum k)).max .zero) (by simp)
    (fun i j l p => by dsimp; gcongr; exacts [cut_anti v.fibre_nonneg (mod_cast l) p, fun _ _ _ => z _ p]) (h.mono fun p h => tendsto_const_nhds.congr' ?_) m
  · refine ge_of_tendsto' (by simpa using lim.const_add (ε * ∑' k, deg (cl (F k) * x))) fun k => ?_
    grw [← s.sum_le_tsum (range k) fun j _ => m.nef.nonneg (b j) (z j), part_le_cut hB v m.nef k,
      m.nef.mono (a k) ((sum k).add (((a k).sub (sum k)).max .zero)) fun _ => sub_le_iff_le_add'.1 (le_max_left ..), cl_add, cl_mul, ← sum_fn]
    simp [add_mul, sum_mul]
  suffices ∀ᶠ k : ℕ in atTop, w p ≤ ε * ∑ j ∈ range k, F j p ∨ w p ≤ k * ζ p from this.mono fun k l => by
    have x := mul_nonneg e.le (sum_nonneg (s := range k) fun j _ => z j p); have y := mul_nonneg k.cast_nonneg (v.fibre_nonneg p)
    dsimp [Graph.cut]; clear * - l x y; grind
  obtain o | o := (v.fibre_nonneg p).lt_or_eq'
  · exact ((tendsto_natCast_atTop_atTop.atTop_mul_const o).eventually_ge_atTop _).mono fun _ => .inr
  by_cases s : Summable (F · p)
  · exact .of_forall fun _ => .inr (by simpa [o] using h o s)
  exact ((((not_summable_iff_tendsto_nat_atTop_of_nonneg (z · p)).1 s).const_mul_atTop e).eventually_ge_atTop (w p)).mono fun _ => .inl

set_option maxHeartbeats 800000 in
theorem part_sup [Fintype α] [Nonempty α] [Fintype ι] (n : Nef x) (v : IsVertical ζ w) (v' : IsVertical ζ u) (large : ∀ p, w p ≠ 0 → majorant p ≤ u p)
    (unit : z ∈ Limit.units P) {φ : α → ι → P → ℝ}
    (m : ∀ a i, φ a i ∈ Limit.units P) {k : ℕ} (le : ∀ p, w p ≠ 0 → 0 < z p ∧ ∀ a i, |φ a i p| ≤ k * z p)
    (h : ∀ a i (c : ℝ), B w (cl (fun p => |φ a i p - c * z p|) * x) = 0) : B w (cl (fun p => univ.sup' univ_nonempty fun a => ∑ i, φ a i p) * x) ≤ 0 := by
  classical
  set K := fun p => univ.sup' univ_nonempty fun a => ∑ i, φ a i p
  obtain ⟨⟨C, bound⟩, M, M0, size⟩ := And.intro (part_bound hB v v' n) (IsDivisor.of_unit unit).exists_le
  refine ge_of_tendsto (by simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 * (Fintype.card (α × ι) * M))).mul_const C) ((eventually_gt_atTop 0).mono fun N N0 => ?_)
  have : Nonempty (Icc (-(k * N : ℕ) : ℤ) (k * N : ℕ)) := ⟨⟨0, mem_Icc.2 (by omega)⟩⟩
  let T (g : α × ι → Icc (-(k * N : ℕ) : ℤ) (k * N : ℕ)) (j : α × ι) p := |φ j.1 j.2 p - (g j).1 / N * z p|
  let A g p := (univ.sup' univ_nonempty fun a => ∑ i, ((g (a, i) : Icc (_ : ℤ) _).1 / N : ℝ)) * z p + ∑ j, T g j p
  have c (g) : IsConvex (A g) := (IsConvex.of_unit (Submodule.smul_mem _ _ unit)).add <| .sum fun j _ =>
    have u := sub_mem (m j.1 j.2) (Submodule.smul_mem _ ((g j).1 / N : ℝ) unit); (IsConvex.of_unit u).max (.of_unit (neg_mem u))
  have low := map_inf'_nonpos (B w ∘ₗ LinearMap.mulRight ℝ x ∘ₗ cl) (fun u c => (isPart hB v).nonneg v (n.cons c)) c fun g => by
    change B w (cl (A g) * x) = 0
    rw [cl_add, cl_mul, cl_unit unit, smul_zero, ← sum_fn, map_sum]; simp [sum_mul, mul_sum, T, h]
  have e : IsDivisor fun p => K p - univ.inf' univ_nonempty (A · p) :=
    (IsConvex.sup' _ fun a _ => .sum fun i _ => .of_unit (m a i)).isDivisor.sub (.inf' _ (c · |>.isDivisor))
  have near (p) (ne : w p ≠ 0) : |K p - univ.inf' univ_nonempty (A · p)| ≤ 2 * (Fintype.card (α × ι) * M) / N * majorant p := by
    obtain ⟨o, le⟩ := le p ne
    have row (g a) : |∑ i, φ a i p - (∑ i, ((g (a, i) : Icc (_ : ℤ) _).1 / N : ℝ)) * z p| ≤ ∑ j, T g j p := by
      grw [sum_mul, ← sum_sub_distrib, abs_sum_le_sum_abs, Fintype.sum_prod_type, ← single_le_sum (fun _ _ => by positivity) (mem_univ a)]
    obtain ⟨g, small⟩ : ∃ g, ∀ j, T g j p ≤ z p / N := by
      have r (j : α × ι) : |φ j.1 j.2 p / z p * N| ≤ (k * N : ℕ) := by
        rw [abs_mul, abs_div, abs_of_pos o, Nat.abs_cast, Nat.cast_mul]; gcongr; exact (div_le_iff₀ o).2 (le ..)
      refine ⟨fun j => ⟨⌊φ j.1 j.2 p / z p * N⌋, mem_Icc.2 ⟨Int.le_floor.2 (mod_cast (abs_le.1 (r j)).1), Int.cast_le.1 ((Int.floor_le _).trans (mod_cast (abs_le.1 (r j)).2))⟩⟩,
        fun j => ?_⟩
      refine le_of_eq_of_le (b := |Int.fract (φ j.1 j.2 p / z p * N) * (z p / N)|) 
        (congrArg (fun t : ℝ => |t|) (by simp only [← Int.self_sub_floor]; generalize ⌊φ j.1 j.2 p / z p * N⌋ = t; field_simp)) ?_
      grw [abs_of_nonneg (by positivity), Int.fract_lt_one, one_mul]
    replace small := sum_le_card_nsmul univ _ _ fun j _ => small j
    obtain ⟨a, -, top⟩ := exists_mem_eq_sup' univ_nonempty fun a => ∑ i, ((g (a, i)).1 / N : ℝ)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (le_inf' _ _ fun g _ => sup'_le _ _ fun a _ => by
      dsimp only [A]; grw [← le_sup' _ (mem_univ a)]; linarith [(abs_le.1 (row g a)).2]))]
    grw [inf'_le _ (mem_univ g)]; dsimp only [A, K]
    grw [top, ← le_sup' _ (mem_univ a)]
    grw [nsmul_eq_mul, card_univ, le_of_abs_le (size p)] at small
    linear_combination 2 * small + (abs_le.1 (row g a)).1
  have := bound _ e (2 * (Fintype.card (α × ι) * M) / N) (by positivity) fun p ne => (near p ne).trans (by grw [large p ne])
  rw [cl_sub, sub_mul, map_sub] at this
  exact (le_sub_self_iff _).2 low |>.trans (by simpa using this)

theorem sharp_of_split [Fintype ι] {Q : (P → ℝ) → Prop} (poly : ∀ x, Made Q x → Made Graph.IsPoly x) (v : IsVertical ζ w) (unit : z ∈ Limit.units P)
    (split : ∀ u ∈ Limit.units P, ∃ φ : ι → P → ℝ, (∀ p, ∑ i, φ i p = u p) ∧ ∀ i, φ i ∈ Limit.units P ∧ ∀ c : ℝ, Q fun p => |φ i p - c * z p|)
    (on : ∀ p, w p ≠ 0 → 0 < z p) (h : ∀ x, Made Q x → B w x = 0) : ∀ᶠ p in almost P, ζ p = 0 → w p ≤ 0 := by
  suffices ∀ x, Made Graph.IsPoly x → ∀ y, Made Q y → B w (x * y) ≤ 0 from sharp_of_null hB v fun x m => by simpa using this x m 1 .one
  intro x m
  induction m with
  | one => simp +contextual [h]
  | @cons K x k m ih =>
  intro y q
  have old := m; have div := v.divisor; have m0 (p : P) := majorant_pos p
  replace m := m.mul (poly y q)
  obtain ⟨s, ne, units, e⟩ := id k
  have := ne.to_subtype
  choose φ sum mem pencil using fun u : s => split u (units u u.2)
  have b (a i) := IsDivisor.of_unit (mem a i); have b' := IsDivisor.of_unit unit; have top : IsDivisor (majorant : P → ℝ) := .majorant
  let c (k : ℕ) p := min (w p) (max (min (k * z p - ∑ j : s × ι, |φ j.1 j.2 p|) (k * w p - majorant p)) 0)
  have d (k) := vertical_le (u := c k) v (by fun_prop) (fun p => le_min (v.nonneg p) (le_max_right ..)) fun _ => min_le_left ..
  have inside (k p) (ne : c k p ≠ 0) := (lt_min_iff.1 (((d k).1.nonneg p).lt_of_ne' ne)).imp_right fun l => lt_min_iff.1 ((lt_max_iff.1 l).resolve_right (lt_irrefl _))
  refine ge_of_tendsto' (tendsto_deg (d · |>.2.divisor) (d · |>.2.nonneg) (fun i j l p => ?_) (.of_forall fun p => ?_) (m.cons k)) fun j => ?_
  · obtain e | e := eq_or_ne (w p) 0
    · simp [c, e]
    have := on p e; have : 0 ≤ w p := v.nonneg p; dsimp only [c, Pi.sub_apply]; gcongr
  · obtain e | e := eq_or_ne (w p) 0
    · simp [c, e]
    exact tendsto_const_nhds.congr' ((((tendsto_natCast_atTop_atTop.atTop_mul_const (on p e)).eventually_ge_atTop _).and
      ((tendsto_natCast_atTop_atTop.atTop_mul_const ((v.nonneg p).lt_of_ne' e)).eventually_ge_atTop _)).mono
        fun k l => (sub_eq_zero.2 (min_eq_left (le_max_of_le_left (le_min (le_sub_iff_add_le.2 l.1) (le_sub_iff_add_le.2 l.2)))).symm).symm)
  have := part_sup (k := j) hB m.nef (d j).1 (vertical_of v (div.const_mul j) (fun p => mul_nonneg j.cast_nonneg (v.nonneg p)) j fun _ => le_rfl)
    (fun p ne => (sub_pos.1 (inside j p ne).2.2).le) unit mem (fun p ne => ⟨on p (inside j p ne).1.ne', fun a i =>
      (single_le_sum (f := fun j : s × ι => |φ j.1 j.2 p|) (by simp) (mem_univ (a, i))).trans (sub_pos.1 (inside j p ne).2.1).le⟩) fun a i t => by
      have n : Nef (x * (cl _ * y)) := (old.mul (poly _ (q.cons (pencil a i t)))).nef
      rw [mul_left_comm _ x]
      exact ((part_mono hB v (d j).1 (fun _ => min_le_left ..) n).trans (ih _ (q.cons (pencil a i t)))).antisymm ((isPart hB (d j).1).nonneg (d j).1 n)
  rw [cl_congr (u := fun p => univ.sup' _ _) (v := K) fun p => eq_of_forall_ge_iff (by simp [sum, e])] at this
  grw [← part_le hB (d j).2 (m.cons k).nef]
  rwa [map_sub, LinearMap.sub_apply, mul_assoc, le_sub_self_iff]

end

end FormsAsCovers.Summit.Square.Vertical
