import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.CoverBases
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Automorphisms
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.HeightIndependence

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
open Grand.Volume (vol)
open Toric (points)
variable {K F J J' E σ : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] [Fintype σ] {D d : ℕ} {Y : Numbers E D} {U : Ultrafilter J}
  {P Q : Val E → ℝ} {ε : ℝ} {N : Set F} {a t : σ → ℚ}

theorem exists_tiles (p : IsPolytope P) (z : 0 ≤ P) : ∀ k : ℕ, ∃ C : Set E, C.Finite ∧ C + points P = points (((2 ^ k : ℚ) : ℝ) • P)
  | 0 => ⟨0, by simp⟩
  | k + 1 => by
    obtain ⟨C, f, e⟩ := exists_tiles p z k
    obtain ⟨s, -, h⟩ := Volume.exists_digits (p.ratCast_smul (by positivity : (0 : ℚ) ≤ 2 ^ k)) (smul_nonneg (by positivity) z)
    exact ⟨s + C, s.finite_toSet.add f, by rw [add_assoc, e, h, ← Volume.points_smul two_pos, smul_smul, ← Rat.cast_mul, pow_succ']⟩

namespace Bases
variable (B : Bases K F Y U)
theorem scalar (φ) : IsScalar (B.x φ) := ⟨B.x.val_isUnit φ, (B.fixed · φ)⟩
theorem finite_pad (Q j) : (B.pad Q j).Finite := ((B.discrete j Q).image _).mul (B.finite j)
theorem mul_mem {φ j z} (g : φ ∈ B.grid j) (m : z ∈ B.pad P j) (h : ∀ G : Val E, G φ + P G ≤ Q G) : B.x φ * z ∈ B.pad Q j := by
  obtain ⟨_, ⟨ψ, i, rfl⟩, s, k, rfl⟩ := m
  exact ⟨_, ⟨φ + ψ, ⟨add_mem g i.1, fun G => by rw [map_add]; linarith [h G, i.2 G]⟩, rfl⟩, s, k, by simp only [B.x.map_add_eq_mul, mul_assoc]⟩

def narrow : Filter (Set F) := ⨅ (Q) (_ : IsPolytope Q) (ε > 0), 𝓟 {N | B.Keeps Q ε N}
theorem tendsto_narrow {l : Filter J'} {N : J' → Set F} : Tendsto N l B.narrow ↔ ∀ Q, IsPolytope Q → ∀ ε > 0, ∀ᶠ n in l, B.Keeps Q ε (N n) := by simp [narrow]
theorem eventually_keeps (q : IsPolytope Q) (p : 0 < ε) : ∀ᶠ N in B.narrow, B.Keeps Q ε N := B.tendsto_narrow.1 tendsto_id Q q ε p

variable {B} in
theorem Keeps.mul (h : B.Keeps (P + Q) ε N) {S : Set E} (f : S.Finite) (l : S ⊆ points P) :
    ∀ᶠ j in U, excess K (B.κ j) (tens (B.x '' S * N) (B.pad Q j)) (od '' B.pad (P + Q) j) ≤ ε := by
  filter_upwards [h.2, f.eventually_all.2 fun φ _ => B.mem_grid φ] with j h g
  refine (excess_mono le_rfl (tens_subset.2 ?_) subset_rfl).trans h
  rintro _ ⟨_, ⟨φ, i, rfl⟩, s, k, rfl⟩ z m
  exact mem_tens.2 ⟨s, k, _, B.mul_mem (g φ i) m fun G => add_le_add (l i G) le_rfl, by
    simp only [map_mul, (B.scalar φ).ev_eq, (B.scalar φ).odd_eq_self, ← mul_assoc, ((B.scalar φ).commute (ev s)).eq]⟩

variable [Serves K F] (narrow : Tendsto B.base U B.narrow)
include narrow
theorem eventually_tensor_le_vol_add (p : IsPolytope P) (big : 0 < vol Y P) (z : 0 < ε) : ∀ᶠ N in B.narrow, ∀ Q, IsPolytope Q → ∀ c ≥ 1,
    ∀ᶠ j in U, excess K (B.κ j * c) (tens (1 ∪ N) (B.pad Q j)) ∅ ≤ vol Y (P + Q) / c + 5 * ε := by
  obtain ⟨m, lm⟩ := exists_nat_one_div_lt z
  obtain ⟨θ, θ0, lθ⟩ := exists_pos_mul_lt z (m + 1 + 1)
  have w0 := lt_min big one_pos
  filter_upwards [B.eventually_keeps p (half_pos (mul_pos w0 θ0))] with N ⟨f, k⟩ Q q c one
  obtain ⟨i, k, full, keeps⟩ := (k.and ((stable_lower (B.stable p) w0 (min_le_left ..) (sub_lt_self 1 z)).and (narrow.eventually (B.eventually_keeps (p.add q) z)))).exists
  have fin := finite_one.union f
  obtain ⟨s, mem, u, g, y, n, h⟩ := exists_unit_denominator (K := K) (θ := θ) fin (B.finite_pad P i) (B.finite_pad P i) (mul_pos (Nat.cast_pos.2 (B.κ_pos i)) w0) (by
    refine lt_of_mul_lt_mul_left ((mul_excess_le w0 (min_le_right ..) _).trans_lt ?_) w0.le
    rw [one_mul, mul_one, union_tens, one_tens]
    exact (excess_union ..).trans_lt (by rw [excess_eq_zero subset_span]; linarith [mul_pos w0 θ0])) m.succ_pos
  have c0 := one_pos.trans_le one
  filter_upwards [keeps.mul (B.discrete i P) fun _ h => h.2, (isStable_odd_image (B.stable (p.add q)) (B.finite_pad _) c c0).eventually_le_const
    (lt_add_of_le_of_pos (min_le_right ..) z)] with j a b
  replace a := (excess_mono (le_mul_of_one_le_right (by simp) one) subset_rfl subset_rfl).trans a
  refine (excess_le_of_denominator fin u h _).trans ((add_le_add n ((excess_triangle ..).trans (add_le_add a b))).trans ?_)
  rw [one_div] at lm; push_cast; linarith
end Bases

variable (σ d Y) in
structure Polar where
  P : ℕ → σ → Val E → ℝ
  polytope (n j) : IsPolytope (P n j)
  nonneg : 0 ≤ P
  mono : Monotone P
  v : ℝ
  v_pos : 0 < v
  tendsto {t : σ → ℚ} : Pos t → Tendsto (fun n => vol Y (∑ j, (t j : ℝ) • P n j)) atTop (𝓝 (v * monomial d t))

omit [Fintype σ] in
theorem Pos.le (p : Pos t) : 0 ≤ t := fun j => (p j).le

namespace Polar
variable (H : Polar σ d Y)
def body (n : ℕ) (t : σ → ℚ) : Val E → ℝ := ∑ j, (t j : ℝ) • H.P n j
theorem body_add (n a t) : H.body n (a + t) = H.body n a + H.body n t := by simp [body, add_smul, Finset.sum_add_distrib]
theorem body_smul (n) (c : ℚ) (t) : H.body n (c • t) = (c : ℝ) • H.body n t := by simp [body, mul_smul, Finset.smul_sum]
theorem isPolytope (z : 0 ≤ t) (n) : IsPolytope (H.body n t) := Finset.sum_induction _ _ (fun _ _ => .add) .zero fun j _ => (H.polytope n j).ratCast_smul (z j)
theorem body_nonneg (z : 0 ≤ t) (n) : 0 ≤ H.body n t := Finset.sum_nonneg fun j _ => smul_nonneg (Rat.cast_nonneg.2 (z j)) (H.nonneg n j)
theorem body_mono (z : 0 ≤ t) : Monotone (H.body · t) := fun _ _ l => Finset.sum_le_sum fun j _ => smul_le_smul_of_nonneg_left (H.mono l j) (Rat.cast_nonneg.2 (z j))

theorem exists_cover (p : Pos a) (q : Pos t) (n) : ∃ C ⊆ points (H.body n a), C.Finite ∧ points (H.body n (a + t)) ⊆ C + points (H.body n t) := by
  have lim := tendsto_atTop_add_const_right _ (-1) (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℚ)))
  obtain ⟨k, z, l⟩ := ((lim.eventually_gt_atTop 0).and (eventually_all.2 fun j => lim.eventually_ge_atTop (a j / t j))).exists
  obtain ⟨e, e0, rest, rfl⟩ : ∃ e : σ → ℚ, 0 ≤ e ∧ 0 ≤ t - e ∧ ((2 : ℚ) ^ k + -1) • e = a :=
    ⟨_, smul_nonneg (inv_pos.2 z).le p.le, fun j => sub_nonneg.2 ((inv_mul_le_iff₀ z).2 ((div_le_iff₀ (q j)).1 (l j))), smul_inv_smul₀ z.ne' a⟩
  obtain ⟨C, f, eq⟩ := exists_tiles (H.isPolytope e0 n) (H.body_nonneg e0 n) k
  refine ⟨C, fun φ m G => ?_, f, subset_of_eq ?_⟩
  · obtain ⟨s, x, y⟩ := isPolytope_iff.1 (H.isPolytope e0 n)
    obtain ⟨ψ, i, y⟩ := y G
    have := eq.le (add_mem_add m (show ψ ∈ points _ from x ψ i)) G
    rw [body_smul]
    change G _ ≤ _ * H.body n e G at this ⊢
    rw [map_add, y] at this
    rw [Rat.cast_add, add_mul, Rat.cast_neg, Rat.cast_one]; linarith
  · nth_rw 2 [← add_sub_cancel e t]
    rw [H.body_add n e, Toric.points_add (H.isPolytope e0 n) (H.isPolytope rest n), ← add_assoc, eq, ← body_smul,
      ← Toric.points_add (H.isPolytope (smul_nonneg (by positivity) e0) n) (H.isPolytope rest n), ← body_add]; congr 2; module

variable (B : Bases K F Y U) (Θ : AddChar (σ → ℚ) F)
def scalars (a : σ → ℚ) : Set F := (Θ a * B.x ·) '' {φ | 0 ≤ a ∧ ∃ n, φ ∈ points (H.body n a)}
open Classical in
def pad (t : σ → ℚ) (q : ℕ × J) : Set F := if Pos t then (Θ t * ·) '' B.pad (H.body q.1 t) q.2 else ∅
def after (U : Ultrafilter J) : Ultrafilter (ℕ × J) := late.bind fun n => U.map (n, ·)
theorem eventually_after {p : ℕ × J → Prop} (h : ∀ᶠ n in atTop, ∀ᶠ j in U, p (n, j)) : ∀ᶠ q in after U, p q := Nat.hyperfilter_le_atTop h
theorem tendsto_after : Tendsto Prod.snd (after U : Filter (ℕ × J)) U := fun _ h => eventually_after (.of_forall fun _ => h)

theorem exists_pad (p : Pos t) (q) : ∃ C ⊆ H.scalars B Θ t, C.Finite ∧ H.pad B Θ t q = C * B.base q.2 :=
  ⟨_, image_mono (s := {φ ∈ B.grid q.2 | ∀ G : Val E, G φ ≤ H.body q.1 t G}) fun _ h => ⟨p.le, q.1, h.2⟩, (B.discrete q.2 (H.body q.1 t)).image _, by
    simp only [pad, ite_eq_left p, Bases.pad, padOf, ← image2_mul, image_image2, image2_image_left, mul_assoc]⟩

variable {B Θ} [Serves K F] (narrow : Tendsto B.base U B.narrow) (scalar : ∀ t, IsScalar (Θ t))
include narrow
theorem eventually_keeps (p : Pos t) (z : 0 < ε) : ∀ᶠ N in B.narrow, ∀ᶠ n in atTop, B.Keeps (H.body n t) ε N := by
  obtain ⟨e, e0, near⟩ : ∃ e, Pos e ∧ H.v * monomial d (e + t) < H.v * monomial d t + ε / 3 := by
    have c : Continuous fun e : ℚ => H.v * monomial d (const σ e + t) := by have := Rat.continuous_coe_real; simp only [monomial, Pi.add_apply, const_apply]; fun_prop
    obtain ⟨e, p, l⟩ := (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (s := Ioi 0) ((c.tendsto 0).eventually_lt_const (u := H.v * monomial d t + ε / 3) (by simpa)))).exists
    exact ⟨_, fun _ => p, l⟩
  obtain ⟨c, one, big, small⟩ := ((eventually_ge_atTop 1).and ((eventually_gt_atTop (H.v * monomial d t)).and
    (((tendsto_inv_atTop_zero.const_add 1).mul_const (H.v * monomial d (e + t))).eventually_lt_const (lt_of_eq_of_lt (by simp) near)))).exists
  have c0 := one_pos.trans_le one
  obtain ⟨η, q, tiny⟩ := exists_pos_mul_lt (div_pos z three_pos) (5 * (c + 1))
  obtain ⟨k, pos⟩ := ((H.tendsto e0).eventually_const_lt (mul_pos H.v_pos (e0.monomial d))).exists
  filter_upwards [B.eventually_tensor_le_vol_add narrow (H.isPolytope e0.le k) pos q, B.eventually_keeps .zero one_pos] with N few f
  filter_upwards [eventually_ge_atTop k, (H.tendsto p).eventually_le_const big, (H.tendsto p).eventually_const_lt (sub_lt_self _ (div_pos z three_pos)),
    ((H.tendsto (e0.add p)).const_mul _).eventually_le_const small] with n l big low small
  have poly := H.isPolytope p.le n
  refine ⟨f.1, eventually_excess_le (w := H.v * monomial d t + ε / 3 + ε / 3) B.κ_pos (isStable_odd_image (B.stable poly) (B.finite_pad _)) c0 big
    ((few _ poly c one).mono fun j h => ?_) (by unfold body; linarith)⟩
  rw [union_tens, one_tens] at h
  grw [h, Lower.vol_mono Y ((H.isPolytope e0.le k).add poly) (H.isPolytope (e0.add p).le n) (by rw [body_add]; exact add_le_add (H.body_mono e0.le l) le_rfl)]
  exact le_of_eq_of_le (by unfold body; field_simp) (add_le_add small tiny.le)

include scalar
theorem eventually_terms (p : Pos a) (q : Pos t) (z : 0 < ε) : ∀ᶠ N in B.narrow, ∀ C ⊆ H.scalars B Θ a, C.Finite →
    ∀ᶠ i in after U, excess K (B.κ i.2) (tens (C * N) (H.pad B Θ t i)) (od '' H.pad B Θ (a + t) i) ≤ ε := by
  refine (H.eventually_keeps narrow (p.add q) z).mono fun N k C sub f => eventually_after ?_
  obtain ⟨S, mem, fin, rfl⟩ := f.exists_subset_finite_image_eq sub
  filter_upwards [k, fin.eventually_all.2 fun φ m => show ∀ᶠ n in atTop, φ ∈ points (H.body n a) from let ⟨_, n, h⟩ := mem m
    (eventually_ge_atTop n).mono fun m l (G : Val E) => (h G).trans (H.body_mono p.le l G)] with n k l
  rw [body_add] at k
  refine (k.mul fin l).mono fun j h => ?_
  rw [← (scalar (a + t)).excess_eq, ← (scalar _).odd_image_mul] at h
  simp only [pad, ite_eq_left q, ite_eq_left (p.add q), body_add]
  convert h using 2
  rw [(scalar t).tens_right, ← (scalar t).tens_left, ← (scalar _).tens_left]
  simp only [← image2_mul, image_image2, image2_image_left, add_comm a, Θ.map_add_eq_mul, mul_assoc]

def tower : Tower K F (after U) σ d where
  pad := H.pad B Θ
  finite t q := by unfold pad; split; exacts [(B.finite_pad ..).image _, finite_empty]
  empty z _ := ite_eq_right z
  κ q := B.κ q.2
  κ_pos _ := B.κ_pos _
  v := H.v
  v_pos := H.v_pos
  stable {t} p Λ z V m := eventually_after <| ((tendsto_const_nhds.min ((H.tendsto p).div_const Λ)).eventually (eventually_mem_nhds_iff.2 m)).mono fun n m =>
    ((B.stable (H.isPolytope p.le n) Λ z).eventually_mem m).mono fun j h => by rw [← (scalar t).excess_eq, image_empty] at h; simpa [pad, p] using h
  mul p q z := ((narrow.comp tendsto_after).eventually (H.eventually_terms narrow scalar p q z)).mono fun n h =>
    let ⟨C, s, f, e⟩ := H.exists_pad B Θ p n; e ▸ h C s f
  scalars := H.scalars B Θ
  scalar := by rintro a _ ⟨φ, -, rfl⟩; exact (scalar a).mul (B.scalar φ)
  smul := by
    rintro a t _ p ⟨φ, ⟨z, k, h⟩, rfl⟩
    refine eventually_after ((eventually_ge_atTop k).mono fun n l => (B.mem_grid φ).mono fun j g => ?_)
    simp only [pad, ite_eq_left p, ite_eq_left (show Pos (a + t) from fun j => add_pos_of_nonneg_of_pos (z j) (p j)), body_add]
    rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩
    exact ⟨_, B.mul_mem g m fun G => add_le_add ((h G).trans (H.body_mono z l G)) le_rfl, by simp only [Θ.map_add_eq_mul, mul_assoc, ((scalar t).commute (B.x φ)).left_comm]⟩
  generate {a t u} p q z l := by
    obtain ⟨k, l⟩ := ((H.tendsto (p.add q)).eventually_const_le l).exists
    obtain ⟨C, sub, f, cover⟩ := H.exists_cover p q k
    refine ⟨_, image_mono fun _ m => ⟨p.le, k, sub m⟩, f.image _, fun c lt => eventually_after ((eventually_ge_atTop k).mono fun n le => ?_)⟩
    filter_upwards [stable_lower (B.stable (H.isPolytope (p.add q).le k)) z l lt, f.eventually_all.2 fun φ _ => B.mem_grid φ] with j h g
    rw [← (scalar (a + t)).excess_eq, image_empty] at h
    refine h.trans (excess_mono le_rfl ?_ subset_rfl)
    rintro _ ⟨_, ⟨_, ⟨χ, i, rfl⟩, s, m, rfl⟩, rfl⟩
    obtain ⟨φ, x, ψ, y, rfl⟩ := cover i.2
    rw [pad, ite_eq_left q]
    exact ⟨_, ⟨φ, x, rfl⟩, _, ⟨_, ⟨_, ⟨ψ, ⟨(add_mem_cancel_left (g φ x)).1 i.1, fun G => (y G).trans (H.body_mono q.le le G)⟩, rfl⟩, s, m, rfl⟩, rfl⟩, by
      simp only [AddChar.map_add_eq_mul, mul_assoc, ((scalar t).commute (B.x φ)).left_comm]⟩

theorem above {γ : F →ₒ F} {c : ℚ} (h : IsAuto K γ) (z : 0 < c) (eq : ∀ a, Pos a → γ '' H.scalars B Θ (c • a) = H.scalars B Θ a) (keeps : Tendsto (γ '' B.base ·) U B.narrow) :
    (H.tower narrow scalar).Above ((H.tower narrow scalar).map h z) :=
  ⟨fun {a} p t ε q e => ((keeps.comp tendsto_after).eventually (H.eventually_terms narrow scalar p q e)).mono fun n k => by
    obtain ⟨C, s, f, e⟩ := H.exists_pad B Θ ((pos_smul z).2 p) n
    simpa only [Tower.map, tower, e, image_mul, comp_apply] using k _ ((image_mono s).trans (eq a p).le) (f.image γ), fun p => (eq _ p).ge⟩

end Polar
end FormsAsCovers.Blur.True
