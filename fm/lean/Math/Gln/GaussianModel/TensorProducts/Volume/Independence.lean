import Gln.GaussianModel.TensorProducts.Volume.Positive
import Gln.GaussianModel.TensorProducts.Hodge.Product

noncomputable section
namespace GaussianTensorProducts.Volume
open Grand Grand.𝔸 Grand.Limit Real Filter Topology Theory Finset

variable {I P ι κ : Type} {n N : I → ℕ} [Fintype I] [Setting I n P] {R R' α α' B t v v' : ι → ℝ} {G G' : ι → Set P} {V V' W W' : ι → P → ℝ} {X X' Y Y' : I → ι → P → ℝ}
  {p : P} {σ ρ : ℝ}

variable (R G) in
structure Follows (W x X : ι → P → ℝ) : Prop where
  normed : Normed R X
  near : (whole R G).IsNegligibleAtGoodPlaces fun i p => min |W i p| |x i p - X i p|

theorem Follows.of_near {x X} (h : Follows R G W x X) (e : (whole R G).Near W' W) : Follows R G W' x X := ⟨h.1, ((e.max e.neg).min .refl).idle h.2⟩

theorem Follows.agree {x X X'} (h : Follows R G V x X) (k : Follows R G V x X') (prime : HasPrime R G) (b : Normed R V) :
    Agree R (fun i => cl z * cl (V i)) (cl <| X ·) (cl <| X' ·) :=
  prime.agree b h.1 k.1 (IsNegligibleAtGoodPlaces.of_le (h.2.add k.2) fun i p _ => by clear * -; grind)

variable (R α G V W X Y) in
structure Fit : Prop where
  normed : Normed R V
  near : (whole R G).Near W V
  finish (j) : Follows R G W (fun i p => finish (chain j p) (spot (α i) p)) (X j)
  onset (j) : Follows R G W (fun i p => onset (chain j p) (spot (α i) p)) (Y j)

variable (R α v G W) in
def Measures : Prop := ∃ V X Y, Fit R α G V W X Y ∧ Negligible R fun i => deg (cl z * (cl (V i) * corners X Y univ i)) - v i

theorem Fit.measures (h : Fit R α G V W X Y) : ∃ v, Measures R α v G W :=
  ⟨fun i => (deg (cl z * (cl (V i) * corners X Y univ i))).re, _, _, _, h,
    Negligible.zero.congr fun i => (sub_eq_zero.2 (Complex.conj_eq_iff_re.1 ((deg_star _).symm.trans (by simp [corners]))).symm).symm⟩

namespace Measures

theorem eq (h : Measures R α v G W) (prime : HasPrime R G) (f : Fit R α G V W X Y) : Negligible R fun i => deg (cl z * (cl (V i) * corners X Y univ i)) - v i := by
  obtain ⟨V', X', Y', g, h⟩ := h
  have one := Agree.prod (s := univ) fun j _ => ((((f.3 j).of_near f.2.symm).agree ((g.3 j).of_near f.2.symm) prime f.1).neg.mul
    (((f.4 j).of_near f.2.symm).agree ((g.4 j).of_near f.2.symm) prime f.1)).pow (n j - 1)
  refine ((one.negl.add ((prime.near f.1 g.1 (f.2.symm.trans g.2)).mul one.right)).deg.add h).congr fun i => ?_
  rw [← add_sub_assoc, ← map_add, corners, corners]; congr 2; ring

theorem unique (h : Measures R α v G W) (prime : HasPrime R G) : Measures R α v' G W → Negligible R fun i => v i - v' i
  | ⟨_, _, _, f, k⟩ => (k.sub (h.eq prime f)).mono fun i => by simp [← Complex.ofReal_sub]

theorem comp {R' : κ → ℝ} {G' : κ → Set P} (h : Measures R α v G W) (e : κ → ι) (a : Bounded R' fun k => R (e k)) (b : Bounded (fun k => R (e k)) R') (l : ∀ k, G' k ⊆ G (e k)) :
    Measures R' (α <| e ·) (v <| e ·) G' (W <| e ·) := by
  obtain ⟨V, X, Y, f, h⟩ := h
  have normed {u : ι → P → ℝ} (h : Normed R u) : Normed R' fun k => u (e k) := (h.comp e).imp fun _ => .imp_left (·.trans a)
  have idle {u : ι → P → ℝ} (h : NegligibleOn R G u) := ((h.comp e).trans b).mono l
  exact ⟨_, _, _, ⟨normed f.1, idle f.2, fun j => ⟨normed (f.3 j).1, idle (f.3 j).2⟩, fun j => ⟨normed (f.4 j).1, idle (f.4 j).2⟩⟩, (h.comp e).trans b⟩

theorem recentre (h : Measures R α v G W) (e : ∀ i, ∀ p ∈ G i, W i p ≠ 0 → spot (α i) p = spot (α' i) p) : Measures R α' v G W := by
  obtain ⟨V, X, Y, f, h⟩ := h
  have key {X} (x : P → ℝ → ℝ) (h : Follows R G W (fun i p => x p (spot (α i) p)) X) : Follows R G W (fun i p => x p (spot (α' i) p)) X :=
    ⟨h.1, h.2.congr fun i p m => by by_cases z : W i p = 0 <;> simp [z, e i p m]⟩
  exact ⟨V, X, Y, ⟨f.1, f.2, fun j => key (finish <| chain j ·) (f.3 j), fun j => key (onset <| chain j ·) (f.4 j)⟩, h⟩

protected theorem flow (h : Measures R α v G W) (b : Bounded R fun i => exp |t i|) (inv : ∀ i, ∀ p ∈ G i, flow (t i) p ∈ G i ∧ ∃ q, 0 < zp q p)
    (tube : ∀ i p, W i p ≠ 0 → ∀ j, densityTime (chain j p) (spot (α i) p) ≠ 0) :
    Measures R (fun i => α i + t i) (fun i => exp (-(half n * t i)) * v i) G fun i p => W i (flow (t i) p) := by
  obtain ⟨V, X, Y, f, h⟩ := h
  have normed {u : ι → P → ℝ} (h : Normed R u) := ((h.actual (whole R G)).flow b).normed
  have idle {u} (h : (whole R G).IsNegligibleAtGoodPlaces u) : (whole R G).IsNegligibleAtGoodPlaces _ := NegligibleOn.mono (h.flow b) fun i p m => (inv i p m).1
  have key (j) {x x' X} (h : Follows R G W x X) (e : ∀ i, ∀ p ∈ G i, W i (flow (t i) p) ≠ 0 → x' i p = x i (flow (t i) p) + Hodge.lag (chain j p) (t i)) :
      Follows R G (fun i p => W i (flow (t i) p)) x' fun i p => X i (flow (t i) p) + Hodge.lag (chain j p) (t i) :=
    have := Factors.neZero P j
    ⟨(normed h.1).add (.of_convex (fun _ => .of_unit ((chains P j).unit _)) (Hodge.boundedSize_lag ((chains P j).family R) b)),
      (idle h.2).congr fun i p m => by by_cases z : W i (flow (t i) p) = 0 <;> simp [z, e i p m]⟩
  have last (j i p) (m : p ∈ G i) (ne : W i (flow (t i) p) ≠ 0) :
      finish (chain j p) (spot (α i + t i) p) = finish (chain j (flow (t i) p)) (spot (α i) (flow (t i) p)) + Hodge.lag (chain j p) (t i) := by
    have := Factors.neZero P j
    obtain ⟨-, q, pos⟩ := inv i p m
    rw [← chain_fibreAt j] at pos
    have := (Hodge.framed_dilation (-t i)).1.finish (σ := spot (α i) (flow (t i) p)) pos (Cycle.Tube.one_away pos)
    rw [(Hodge.framed_dilation _).2, dilation_neg, inv_inv, neg_neg, ← chain_flow] at this
    rw [this (tube i _ ne j), spot_flow, sub_add_cancel]; exact (sub_add_cancel ..).symm
  refine ⟨_, _, _, ⟨normed f.1, idle f.2, fun j => key j (f.3 j) (last j), fun j => key j (f.4 j) fun i p m ne => ?_⟩,
    (((Hodge.Width.exp (a := fun i => -t i) b (by simp)).bounded.pow (half n)).ofReal.mul_negligible h).congr fun i => ?_⟩
  · rw [onset, onset, last j i p m ne, chain_flow, dwell_dilation, spot_flow, sub_add_cancel]; ring
  obtain ⟨u, d, e⟩ := (Mono.of (S := {u | IsDivisor u}) (convex_z (P := P)).isDivisor).mul ((Mono.of (f.1.divisor i)).mul
    (.prod (s := univ) fun j _ => ((Mono.of ((f.3 j).1.divisor i).neg).mul (.of ((f.4 j).1.divisor i))).pow (n j - 1)))
  have := deg_flow (t i) (prod_mem_grade (s := univ) fun a _ => d a)
  rw [e] at this
  simp only [cl_neg, map_mul, map_prod, map_pow, map_neg, IsMap.pull_cl, z_flow] at this
  simp only [corners, cl_add, Hodge.lag, cl_unit ((chains P _).unit _), add_zero, this, ← exp_nat_mul, mul_neg, Complex.ofReal_mul, mul_sub]

end Measures

theorem exists_limit {S : Set P} (prime : ∀ {κ} (R : κ → ℝ), HasPrime R fun _ => S)
    (h : ∃ v, Measures (fun x : ι × ℕ => big (R x.1) + x.2) (α ·.1) v (fun _ => S) (W ·.1)) :
    ∃ v, Measures R α v (fun _ => S) W ∧ ∀ i, Measures Nat.cast (fun _ => α i) (fun _ => v i) (fun _ => S) fun _ => W i := by
  obtain ⟨v, h⟩ := h
  have pos (i) := big_pos (R i)
  have step := (h.comp (R' := fun x : ι × ℕ => big (R x.1) + x.2) (fun x => (x.1, x.2 + 1)) ((Bounded.self.add (.const 1)).congr (by simp [add_assoc]))
    (Bounded.self.of_nonneg (fun x => by have := pos x.1; positivity) (by simp)) fun _ => .rfl).unique (prime _) h
  have count (i) : Bounded (fun k : ℕ => big (R i) + k) fun k => (k : ℝ) := Bounded.self.of_nonneg (by simp) (by simp [(pos i).le])
  have tail := Negligible.tsum (R := fun x : ι × ℕ => big (R x.1) + x.2) (f := fun x l => v (x.1, l + x.2 + 1) - v (x.1, l + x.2)) counted_nat
    (step.comp fun x : (ι × ℕ) × ℕ => (x.1.1, x.2 + x.1.2)) (Bounded.self.of_nonneg (fun x => by have := pos x.1.1; positivity) (by simp))
    (Bounded.self.of_nonneg (by simp) fun x => le_add_of_nonneg_of_le (pos _).le (by simp))
  have all : Measures (fun x : ι × ℕ => big (R x.1) + x.2) (α ·.1) (fun x => v (x.1, 0) + ∑' l, (v (x.1, l + 1) - v (x.1, l))) (fun _ => S) (W ·.1) := by
    obtain ⟨V, X, Y, f, h⟩ := h
    refine ⟨V, X, Y, f, (h.sub tail.ofReal).congr fun ⟨i, k⟩ => ?_⟩
    have := (((step.comp (i, ·)).trans (count i)).summable counted_nat).sum_add_tsum_nat_add k
    simp only [← this, sum_range_sub (fun l => v (i, l))]
    simp only [Complex.ofReal_add, Complex.ofReal_sub]; ring
  exact ⟨_, all.comp (·, 0) (by simpa using Bounded.self.big) (Bounded.self.of_abs_le (by simp [abs_le_big])) fun _ => .rfl,
    fun i => all.comp (i, ·) ((Bounded.const (big (R i))).add .self) (count i) fun _ => .rfl⟩

variable [Nonempty I] {F : ∀ j, GL (Fin (n j)) 𝔸 → ℂ} {A : ∀ j, GaussianFoundations.Ideles.Place ℚ → Fin (n j) → ℂ} {a : ι → ℝ → ℝ} {j : I}

variable (N) in
def sound : Set P := placesOver {q | ∀ j, ¬q ∣ 6 * N j}

theorem sound_le (j) : sound N ⊆ placesOver (P := P) {q | ¬q ∣ 6 * N j} := over_mono fun _ h => h j

variable (F) in
def weighted (α : ℝ) (a : ℝ → ℝ) (p : P) : ℝ :=
  a (spot α p) * (∏ j, ‖valueAt (F j) (chain j p) (spot α p)‖ ^ 2) * ⨅ j, densityTime (chain j p) (spot α p)

theorem abs_iInf_le (j) : |⨅ j, densityTime (chain j p) σ| ≤ densityTime (chain j p) σ :=
  (abs_of_nonneg (le_ciInf fun _ => FormsAsCovers.Graph.GraphBandOrders.densityTime_nonneg ..)).trans_le (Finite.ciInf_le _ j)

omit [Nonempty I] in
theorem dwell_le {q} (pos : 0 < zp q p) (j σ) : densityTime (chain j p) σ ≤ tau p σ := by
  obtain e | ne := eq_or_ne (densityTime (chain j p) σ) 0; · exact e.trans_le (tau_nonneg ..)
  obtain ⟨t, m⟩ := FormsAsCovers.Graph.GraphBandOrders.densityTime_ne_zero.1 ne
  obtain ⟨g, e, span⟩ := FormsAsCovers.Graph.GraphBandOrders.exists_stays m
  have s := FormsAsCovers.Graph.GraphBandOrders.stays_join m.1 m.2.1 span
  simpa only [position_join, e, neg_neg] using (dwell_frame s).trans_le (Hodge.duration_le (Factors.obeys j pos) s)

theorem dwell_of_weighted {α a} (h : weighted F α a p ≠ 0) (j) : densityTime (chain j p) (spot α p) ≠ 0 := ((abs_pos.2 (right_ne_zero_of_mul h)).trans_le (abs_iInf_le j)).ne'

omit [Nonempty I] in
theorem spot_of_dwell {q α} (pos : 0 < zp q p) (ne : densityTime (chain j p) σ ≠ 0) (l : |σ - α| < 1 / 4) : spot α p = σ :=
  spot_eq (((FormsAsCovers.Graph.GraphBandOrders.densityTime_nonneg ..).lt_of_ne' ne).trans_le (dwell_le pos j σ)).ne' l

omit [Nonempty I] in
theorem weight_spot {q α r} {χ : ℝ → ℂ} (pos : 0 < zp q p) (short : ∀ t, χ t ≠ 0 → |t| < 1 / 4) (f : GL (Fin (n j)) 𝔸 → ℂ) :
    weight (cuspWeight f χ r α) (chain j p) = χ (spot α p - α) * valueAt (trunc f r) (chain j p) (spot α p) := by
  have e (σ) : valueAt (cuspWeight f χ r α) (chain j p) σ = χ (σ - α) * valueAt (trunc f r) (chain j p) σ := by
    unfold valueAt; split_ifs with h; exacts [by rw [cuspWeight, h.choose_spec.2], (mul_zero _).symm]
  refine (finsum_eq_single _ _ fun σ ne => by_contra fun k => ?_).trans (e _)
  obtain ⟨h, m, rfl, z⟩ := exists_of_valueAt_ne_zero k
  exact ne (spot_of_dwell pos (m.dwell_pos (q := q) (by simpa)).ne' (short _ (left_ne_zero_of_mul z))).symm

theorem Profiles.bound {𝕜} [RCLike 𝕜] {a : ι → ℝ → 𝕜} (h : Profiles R ρ α a) : ∃ K : ι → ℝ, Bounded R K ∧ ∀ i σ, ‖a i σ‖ ≤ K i := by
  obtain ⟨K, b, lip⟩ := h.lipschitz
  refine ⟨fun i => K i * |2 * ρ + 1|, b.mul (.const _), fun i σ => ?_⟩
  have := lip i (σ + (2 * ρ + 1)) σ
  rw [add_sub_cancel_left] at this
  obtain e | ne := eq_or_ne (a i σ) 0; · exact this.trans' (by simp [e])
  rwa [not_not.1 fun k : a i (σ + (2 * ρ + 1)) ≠ 0 => by linarith [abs_le.1 (h.short k), abs_le.1 (h.short ne)], zero_sub, norm_neg] at this

omit [Nonempty I] in
theorem exists_actual {𝒯 : Theory R P} {x E} (h : 𝒯.Ends (fun _ => chain j) B α x E) : ∃ X Y, Normed R X ∧ Normed R Y ∧ 𝒯.Near x X ∧ 𝒯.Near (fun i p => x i p - E i p) Y ∧
    letI S i := 𝒯.good i ∩ {p | Reaches (B i) (chain j p) (spot (α i) p)}
    (whole R S).Near (fun i p => finish (chain j p) (spot (α i) p)) X ∧ (whole R S).Near (fun i p => onset (chain j p) (spot (α i) p)) Y := by
  obtain ⟨X, bX, eX⟩ := h.isCut.good
  obtain ⟨Y, bY, eY⟩ := h.isCut.good.sub h.slim.good
  have e (i p m) := h.eq i p m _ ((abs_spot_sub (α i) p).le.trans (by norm_num))
  exact ⟨X, Y, bX.normed, bY.normed, eX, eY, (NegligibleOn.mono eX fun _ _ => (·.1)).congr fun i p m => by simp only [e i p m.1 m.2],
    (NegligibleOn.mono eY fun _ _ => (·.1)).congr fun i p m => by simp only [e i p m.1 m.2]⟩

variable (P N α j) in
theorem exists_whole_ends (b : Bounded R B) : ∃ x E, (whole R fun _ => sound (P := P) N).Ends (fun _ => chain j) B α x E := by
  have := Factors.neZero P j
  have o := Hodge.obeying (𝒯 := whole R fun _ => sound (P := P) N) (fun _ => sound_le j) j
  obtain ⟨Q, bQ, one, ends⟩ := Hodge.exists_wide (Theory.exists_ends (P := P) (n j) b)
  obtain ⟨D, d⟩ := Hodge.exists_datum (chains P j) (bQ.add (.const 1)) fun i => by linarith [one i]
  obtain ⟨L, bL, -, ready⟩ := Hodge.exists_wide (d.ready o)
  obtain ⟨H, cv, size, near⟩ := d.cvx o.sharp
  obtain ⟨u, E, -, e⟩ := ends _ _ _ α (ready (𝒮 := whole R fun _ => sound N) rfl (hasVerticalGraphs_full (𝒯 := whole R _) (fun _ _ => z_of_over) (fun _ => Hodge.log_big_nonneg _)
    (by simpa [exp_log (big_pos _)] using bL.big)) (good_of_near (.of_convex cv size) near) bQ fun i => ⟨one_pos.trans_le (one i), le_rfl⟩)
  exact ⟨_, E, e⟩

omit [Nonempty I] in
theorem reaches_of_value {b q} {a : ℝ → ℂ} {f} (pos : 0 < zp q p) (h : HeightLE b fun h => a (position h) * f h) (ne : a σ ≠ 0) (k : valueAt f (chain j p) σ ≠ 0) :
    Reaches b (chain j p) σ := by
  obtain ⟨g, m, rfl, z⟩ := exists_of_valueAt_ne_zero k
  exact h.reaches (q := q) (by simpa) m (mul_ne_zero ne z)

variable (vec : ∀ j, IsVector (N j) (A j) (F j)) (h : Profiles R ρ α a) (legs : ∀ i, ∀ p ∈ G i, ∃ q, 0 < zp q p)
include vec h legs

theorem fit_of_truncated_weights {B : I → ι → ℝ} (height : ∀ j i, HeightLE (B j i) fun h => a i (position h) * trunc (F j) (R i) h) (bV : Normed R V)
    (e : (whole R G).Near (fun i => weighted (fun j => trunc (F j) (R i)) (α i) (a i)) V) (bX : ∀ j, Normed R (X j)) (bY : ∀ j, Normed R (Y j)) :
    letI S j i := {p : P | Reaches (B j i) (chain j p) (spot (α i) p)}
    (∀ j, (whole R fun i => G i ∩ S j i).Near (fun i p => finish (chain j p) (spot (α i) p)) (X j)) →
    (∀ j, (whole R fun i => G i ∩ S j i).Near (fun i p => onset (chain j p) (spot (α i) p)) (Y j)) →
    Fit R α G V (fun i => weighted F (α i) (a i)) X Y ∧ ∀ j, (whole R G).Below V fun i => (S j i).indicator fun p => densityTime (chain j p) (spot (α i) p) := by
  intro eX eY
  obtain ⟨K, bK, top⟩ := h.bound
  choose C bound using fun j => (vec j).bounded
  have value {j} {f : GL (Fin (n j)) 𝔸 → ℂ} {C} (h : ∀ g, ‖f g‖ ≤ C) (c σ) : ‖valueAt f c σ‖ ≤ C := by
    unfold valueAt; split; exacts [h _, (h 1).trans' (by simp)]
  have short (j r) := value fun g => (norm_trunc_le (F j) r g).trans (bound j g)
  have below (j) : (whole R G).Below V fun i => {p : P | Reaches (B j i) (chain j p) (spot (α i) p)}.indicator fun p => densityTime (chain j p) (spot (α i) p) := by
    refine .near (.of_le_mul (bK.mul (.const (∏ j, C j ^ 2))) fun i p m => ?_) e.symm
    by_cases r : Reaches (B j i) (chain j p) (spot (α i) p)
    · rw [Set.indicator_of_mem (by exact r)]
      exact norm_mul_le_of_le (α := ℝ) (norm_mul_le_of_le (top ..) (by simp only [norm_prod, norm_pow, norm_norm]; gcongr; apply short)) (abs_iInf_le j)
    obtain z | z := or_iff_not_and_not.2 fun h => r (reaches_of_value (a := (a i ·)) (legs i p m).choose_spec (height j i) h.1 h.2)
    · simp [weighted, Complex.ofReal_eq_zero.1 z, r]
    rw [weighted, prod_eq_zero (mem_univ j)] <;> simp [z, r]
  have near : (whole R G).Near (fun i => weighted F (α i) (a i)) V := by
    refine .trans ?_ e
    have small (s : Finset I) : Negligible (fun x : ι × P => R x.1) fun x =>
        ∏ j ∈ s, ‖valueAt (F j) (chain j x.2) (spot (α x.1) x.2)‖ ^ 2 - ∏ j ∈ s, ‖valueAt (trunc (F j) (R x.1)) (chain j x.2) (spot (α x.1) x.2)‖ ^ 2 := by
      have b (j) : Bounded (fun x : ι × P => R x.1) fun x => valueAt (F j) (chain j x.2) (spot (α x.1) x.2) := .of_le_const _ fun _ => value (bound j) ..
      have b' (j) : Bounded (fun x : ι × P => R x.1) fun x => valueAt (trunc (F j) (R x.1)) (chain j x.2) (spot (α x.1) x.2) := .of_le_const _ fun _ => short ..
      induction s using cons_induction with
      | empty => simpa using Negligible.zero
      | cons j s _ ih =>
        have : Negligible (fun x : ι × P => R x.1) fun x => ‖valueAt (F j) (chain j x.2) (spot (α x.1) x.2)‖ - ‖valueAt (trunc (F j) (R x.1)) (chain j x.2) (spot (α x.1) x.2)‖ :=
          ((vec j).negligible_floor _).of_abs_le fun x => (abs_norm_sub_norm_le ..).trans (by
            rw [norm_sub_rev]; unfold valueAt; split; exacts [norm_trunc_sub .., by simpa using Cusp.floor_nonneg ..])
        exact ((((b j).norm.pow 2).mul_negligible ih).add (this.mul_bounded (((b j).norm.add (b' j).norm).mul (.prod (s := s) fun j _ => (b' j).norm.pow 2)))).congr
          fun _ => by simp only [prod_cons]; ring
    obtain ⟨δ, d, -, le⟩ := (small univ).exists_uniform Prod.fst
    obtain ⟨M, z, size⟩ := exists_tau_le P
    refine Below.idle ⟨fun _ => 0, _, .const _, (bK.mul_negligible d).mul_bounded ((Bounded.const M).mul ((h.position.mul (.const (exp 1))).rpow z)), fun i p m => ?_⟩ .zero
    simp only [weighted, ← sub_mul, ← mul_sub, zero_mul, zero_add, mul_assoc _ _ (majorant p)]
    refine norm_mul_le_of_le (α := ℝ) (norm_mul_le_of_le (top ..) (le (i, p))) ((abs_iInf_le (Classical.arbitrary I)).trans ?_)
    have := majorant_pos p
    grw [dwell_le (legs i p m).choose_spec, size, ← exp_add, ← exp_mul, mul_comm _ M, mul_assoc]
    gcongr; linarith [abs_sub_abs_le_abs_sub (spot (α i) p) (α i), abs_spot_sub (α i) p]
  have key (j) {x X} (b : Normed R X) (e : (whole R fun i => G i ∩ {p | Reaches (B j i) (chain j p) (spot (α i) p)}).Near x X) : Follows R G (fun i => weighted F (α i) (a i)) x X :=
    ⟨b, negligibleOn_of_inter_of_diff _ (NegligibleOn.of_le e (by simp [abs_of_nonneg])) (NegligibleOn.of_le ((((below j).near near).shrink (𝒮 := whole R _) fun _ => Set.sdiff_subset).idle
      (.of_zero fun _ _ m => Set.indicator_of_notMem m.2 _)) (by simp [abs_of_nonneg]))⟩
  exact ⟨⟨bV, near, fun j => key j (bX j) (eX j), fun j => key j (bY j) (eY j)⟩, below⟩

end GaussianTensorProducts.Volume
