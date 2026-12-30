import Gln.GaussianModel.TensorProducts.Polarisation.MildPart

noncomputable section
namespace GaussianTensorProducts.Theory.Seed
open Grand.Limit Filter Finset Polar

variable {I P ι J : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R : ι → ℝ} {𝒯 : Theory R P} {s : 𝒯.Seed J} {H Υ Γ Ω u : ι → P → ℝ} (m : s.Mild)

variable (s Ω) in
def inner (j : J) (i : ι) : Set P := s.tube j i ∩ {p | Ω i p < s.ϑ j i p}

namespace Fits
variable (f : s.Fits ⟨𝒯.good, H, Υ⟩ Γ Ω) (cH : ∀ i, IsConvex (H i)) (sH : BoundedSize R H)

include f in
theorem below (j) (h : 𝒯.Below u Υ) : (𝒯.only (s.inner Ω j)).Below u (s.B j) :=
  let ⟨_, b, l⟩ := f.deep
  ((h.only _).trans (.of_le_mul b fun i p m => (l j i p m.1 m.2.1 m.2.2).2)).trans ((Below.refl.near (s.cycle j).near).only _)

include f cH sH

theorem actual : 𝒯.TheoryLe (𝒯.side H Γ) ∧ (𝒯.side H Γ).Actual H :=
  have h : (𝒯.side H Γ).Standard fun i p => 𝒯.hodge i p + H i p := ⟨fun i => (s.convex i).add (cH i), s.size.add sH, _, .const 1, by simpa using Below.zero⟩
  ⟨⟨fun _ => le_rfl, f.mild, Actual.good ⟨s.size, _, h, fun i => (s.convex i).dominates.add_convex (cH i)⟩⟩, sH, _, h, fun i => (s.convex i).add_dominates (cH i).dominates⟩

theorem exists_compare (j) : ∃ (c : s.K → ι → ℝ) (u : Bool → ι → P → ℝ), (∀ k, Bounded R (c k)) ∧
    (∀ i, cl (H i) = ∑ k, (c k i : ℂ) • cl (m.y j (some k) i) + cl (u true i) - cl (u false i)) ∧
    ∀ σ, (𝒯.side H Γ).Actual (u σ) ∧ (∀ i p, 0 ≤ u σ i p) ∧ (𝒯.only (s.inner Ω j)).Below (u σ) (s.B j) := by
  obtain ⟨le, aH⟩ := f.actual cH sH
  obtain ⟨F, u, v, c, unit, sF, bc, gu, gv, z, up, eq⟩ := f.compare j
  obtain ⟨u', au, eu, zu⟩ := gu.exists_nonneg fun i p m => (z i p m).1
  obtain ⟨v', av, ev, zv⟩ := gv.exists_nonneg fun i p m => (z i p m).2
  have a := (((aH.sub (.unit unit sF)).sub (.sum (s := univ) fun k _ => ((m.near j k).1.le le).const_mul (bc k))).sub au).add av
  have vert := eq.near (((Near.refl.sub (.sum (s := univ) fun k _ => (m.near j k).2.const_mul (bc k))).sub (𝒯 := 𝒯) eu).add (𝒯 := 𝒯) ev).symm
  have up := (f.below j up).congr fun i p m => Set.indicator_of_mem m.2.1 _
  have part {u u' r} (a : (𝒯.side H Γ).Actual u') (e : 𝒯.Near u u') (z : ∀ i p, 0 ≤ u' i p) (l : (𝒯.only (s.inner Ω j)).Below u (s.B j))
      (b : (𝒯.side H Γ).Actual r) (v : 𝒯.Below r Γ) := And.intro (a.add (b.max .zero (v.max .zero))) <| And.intro (fun i p => add_nonneg (z i p) (le_max_right (r i p) 0)) <|
    (l.near (NegligibleOn.mono e.symm fun _ => Set.inter_subset_left)).add (f.below j ((v.max .zero).trans (𝒯 := 𝒯) f.upright))
  refine ⟨c, Bool.rec _ _, bc, fun i => ?_, Bool.rec (part av ev zv (up.of_le fun i p m => by simp [abs_of_nonneg, z i p m.1]) a.neg vert.neg)
    (part au eu zu (up.of_le fun i p m => by simp [abs_of_nonneg, z i p m.1]) a vert)⟩
  rw [← sub_zero (cl (H i)), ← cl_unit (unit i)]
  simp only [← cl_mul, ← cl_sum, ← cl_add, ← cl_sub]
  exact cl_congr fun p => by rw [add_sub_assoc, add_sub_add_comm, max_zero_sub_max_neg_zero_eq_self]; ring

end Fits

def Mild.bound (i : ι) : ℝ := m.Q i * big (s.ratio i) + 1

theorem Mild.bounded_bound : Bounded R m.bound := (m.bounded.1.mul s.bounded.big).add (.const 1)

set_option maxHeartbeats 800000 in
theorem Mild.nonempty_slope [Fintype J] {𝒮} (f : s.Fits 𝒮 Γ Ω) (cH : ∀ i, IsConvex (𝒮.hodge i)) (sH : BoundedSize R 𝒮.hodge) :
    Nonempty (Slope 𝒮 Ω (fun _ => majorant) m.bound s.B s.tube fun j i W => eval W (m.Y j i)) := by
  obtain ⟨G, H, Υ⟩ := 𝒮
  obtain rfl : G = _ := f.good
  have le := (f.actual cH sH).1
  dsimp only at cH sH
  choose c u bc eq hu using f.exists_compare m cH sH
  obtain ⟨F, unit, sF, low, gap⟩ := f.gap
  choose b Y N δ bN pN nδ slim gap lives null using gap
  choose b' band near using fun j => (slim j).exists_isBand_near
  have bB (j) : (𝒯.side H Γ).IsBand (s.B j) := let b := (s.cycle j).isBand; ⟨b.1.le le, le.vertical b.2, b.3⟩
  have bb (j) := (bB j).min (band j).1 (band j).3
  have off (j) : (𝒯.side H Γ).NullOff _ fun i => cut (fun p => min (b' j i p) (s.B j i p)) * m.Y j i :=
    (((NullOff.sub ⟨_, lives j, null j⟩ (((m.shown j).null.le le).mul (.cut (slim j))).off).sub
      ((Null.layer (slim j) (band j).isCuttingDivisor_of_isBand (near j)).mul ((m.shown j).solid.tame.le le)).off).mul (.cut (bB j).isCuttingDivisor_of_isBand)).congr fun _ => by rw [cut_min]; ring
  choose Q bQ cert using fun j => (((m.shown j).solid.le le).cert (bb j).isCuttingDivisor_of_isBand (off j)).ever (bB j) 0
  have old : (𝒯.side H Γ).Ever fun i r => (m.r i).F ⊆ r.F := ⟨fun i => ⟨fun _ => 0, 0, (m.r i).F⟩, ⟨.zero, .zero, fun _ => le_rfl, m.needs.flat⟩, fun _ _ l => l.2.2⟩
  obtain ⟨r, needs, h⟩ := (old.and (Ever.all fun j => (cert j).and ((bb j).1.ever.and (Ever.all fun σ => (hu j σ).1.ever)))).out
  obtain ⟨v, Λ, vv, sv, bΛ, k⟩ := needs.1.exists_part (fun i => (s.convex i).add (cH i)) (s.size.add sH)
  simp only [side_hodge] at k
  have upv : 𝒯.Below v Υ := Below.trans (𝒯 := 𝒯) vv f.upright
  have upψ : 𝒯.Below m.ψ Υ := (m.vertical.trans f.mild).trans f.upright
  have abs {u : ι → P → ℝ} (h : BoundedSize R u) : BoundedSize R (|u · ·|) := h.of_le (by simp)
  obtain ⟨ε, ⟨bε, iε, pε⟩, half, size, small⟩ := (tiny_pos.and <| (tiny_le (.const 2)).and <| (tiny_size (((abs sH).add (abs sv)).add (abs sv))).and <| eventually_all.2 fun j =>
    (tiny_below (f.below j upv)).and <| (eventually_all.2 fun k => tiny_le ((Bounded.const 2).mul (bc j k).abs)).and <| eventually_all.2 fun σ =>
      (tiny_size ((hu j σ).1.size.mul ((Bounded.const 4).mul bΛ))).and (tiny_below ((hu j σ).2.2.const_mul (.const 2)))).exists
  obtain ⟨_, bF, lF⟩ := needs.flat.1.size
  obtain ⟨_, bF, -, uF⟩ := bF.exists_uniform Sigma.fst
  obtain ⟨Q', bQ', l₁, l₂, l₃, l₄, l₅⟩ := (huge_one.and <| (huge_ge m.bounded_bound).and <| (huge_ge bΛ).and <| (huge_ge bF).and <|
    (huge_ge (iε.mul ((Bounded.const 2).mul bΛ))).and <| eventually_all.2 fun j => huge_ge (bQ j)).exists
  replace l₄ (i) := (inv_mul_le_iff₀ (pε i)).1 (l₄ i)
  have one := m.bounded.2
  have q (i) : m.Q i + 1 ≤ m.bound i := add_le_add_left (le_mul_of_one_le_right (zero_le_one.trans (one i)) (one_le_big _)) 1
  have e0 (i) : 0 ≤ 1 - ε i := by linarith [half i]
  have e1 (i) : |1 - ε i| ≤ 1 := by rw [abs_of_nonneg (e0 i)]; linarith [pε i]
  let L (i p) := (1 - ε i) * 𝒯.hodge i p + ε i * H i p + (m.v i p + ε i * v i p)
  have rest (i) {a x y w : ℝ} (z : 0 ≤ a) (hx : x ≤ a) (hy : y ≤ ε i * a) (hw : 2 * w ≤ ε i * a) :
      IsConvex fun p => a * L i p - (x * (𝒯.hodge i p / 8 + m.v i p) + y * ((𝒯.hodge i p + H i p) / 8 + v i p) + w * H i p) :=
    (((((m.convex i).1.const_mul (sub_nonneg.2 hx)).add ((k i).2.1.const_mul (sub_nonneg.2 hy))).add
      ((cH i).const_mul (c := 7 / 8 * (ε i * a) - w) (by linarith [mul_nonneg (pε i).le z]))).add
      (((s.convex i).const_mul (c := (7 - 9 * ε i) / 8) (by linarith [half i])).const_mul z)).congr fun _ => by simp only [L]; ring
  have z₀ (i) : 0 ≤ m.bound i := by linarith [q i, one i]
  have z₁ (i) := zero_le_one.trans (bQ'.2 i)
  have cL (i) : IsConvex (L i) := by simpa using rest i (w := 0) zero_le_one zero_le_one (y := 0) (by linarith [pε i]) (by linarith [pε i])
  have mild (i) : IsConvex fun p => m.bound i * L i p - (m.r i).K p := have := mul_nonneg (pε i).le (z₀ i)
    ((rest i (x := m.Q i) (w := 0) (z₀ i) (by linarith [q i]) this (by linarith)).add (m.convex i).2.1).congr fun _ => by ring
  have wide (i) : IsConvex fun p => Q' i * L i p - (r i).K p :=
    ((rest i (y := Λ i) (w := 0) (z₁ i) (z₁ i) (by linarith [l₄ i, (k i).1]) (by linarith [l₄ i, (k i).1])).add (k i).2.2).congr fun _ => by ring
  have upL : 𝒯.Below (fun i p => m.v i p + ε i * v i p) Υ := ((upψ.const_mul (.const 2)).of_le fun i p _ => (m.room i p).1).add (upv.const_mul bε)
  have b0 (j) := (bB j).3
  have av (i p) : |ε i * v i p| = ε i * |v i p| := by rw [abs_mul, abs_of_pos (pε i)]
  have deep (j) {w : ι → P → ℝ} (a : AtMost R (|w · ·|) (fun i p => m.Q i * |𝒯.roof i p|) 𝒯.good) :
      AtMost R w (fun i p => (m.bound i - 1) * s.B j i p) (𝒯.only (s.inner Ω j)).good := by
    obtain ⟨d, nd, a, e⟩ := (faint_zero.and (a.and (s.cycle j).near.atMost)).exists
    obtain ⟨_, -, l⟩ := f.deep
    refine atMost_of (m.bounded_bound.mul_negligible nd.1) fun i p g => (le_of_abs_le (a i p g.1)).trans ?_
    have := zero_le_one.trans (one i); have := (s.cycle j).test.1.3 i p g.1; have := big_pos (s.ratio i)
    dsimp only
    grw [(l j i p g.1 g.2.1 g.2.2).1, le_big (s.ratio i), sub_le_iff_le_add.1 (le_of_abs_le (e i p g.1))]
    exact le_of_eq (by unfold bound; ring)
  refine ⟨{
    L, ψ i p := m.ψ i p + |ε i * v i p|, U i p := (1 - ε i) * F i p, Q', Λ, F i := (m.r i).F, F' i := (r i).F, deep := s.inner Ω
    keep j i := {p | ∃ q : ℕ, q.Prime ∧ q ≤ N j i ∧ 0 < zp q p}ᶜ, b j i p := min (b' j i p) (s.B j i p)
    bounded := bQ'.1, le i := ⟨by linarith [q i, one i], l₁ i⟩, ratio i := ⟨(k i).1, l₂ i⟩
    unit := ⟨fun i => Submodule.smul_mem _ _ (unit i), sF.mul ((Bounded.const 1).sub bε)⟩
    convex i := ⟨cL i, ?_, by simpa using rest i (w := 1) (z₁ i) (z₁ i) (mul_nonneg (pε i).le (z₁ i)) (by linarith [l₄ i, (k i).1])⟩
    size i p := ⟨by linarith [(m.room i p).1, abs_nonneg (m.v i p), abs_nonneg (ε i * v i p)], ?_⟩
    upright := ⟨upψ.add (upv.const_mul bε).abs, (upL.abs.sub low).of_le fun i p _ => ?_⟩
    flat := needs.flat
    flats i := ⟨(h i).1, fun f x => SizeLE.mono (u := f.2) (fun p => (m.size i p).2 f x) (by linarith [q i]), fun f x => (lF ⟨i, f, x⟩).mono ((le_of_abs_le (uF _)).trans (l₃ i))⟩
    band j i := ⟨(m.dominates j i).1.mono (mild i), fun p => ((m.room i p).2 j).trans
      (mul_le_mul (by linarith [q i]) (le_add_of_nonneg_right (abs_nonneg _)) (by linarith [(m.room i p).1, abs_nonneg (m.v i p)]) (z₀ i))⟩
    operator j := (m.shown j).operator
    machine j := ((faint_ge m.needs.2).and (faint_ge needs.2)).mono fun _ d i =>
      ⟨(m.machine j i).mono (mild i) (by linarith [q i]) (d.1 i), ((h i).2 j).1.mono (wide i) (l₅ j i) (d.2 i) le_rfl⟩
    horocycles j i := ⟨((h i).2 j).2.1.mono (wide i), fun p => ⟨(bb j).3 i p, min_le_right ..⟩⟩
    kills j := s.fibres (bN j) j
    vanishes j := (m.shown j).vanishes ((bb j).only ..) (bb j).1.normed (bb j).3 (off j).only
    shallow j := (s.cycle j).near.symm.atMost.mono fun _ e i p g => by linarith [le_of_abs_le (e i p g.1.1), not_lt.1 fun l : Ω i p < _ => g.2 ⟨g.1.2, l⟩]
    roof j := f.below j .refl
    room j := let ⟨_, d, x, y⟩ := (faint_zero.and ((deep j m.roof.1).and (small j).1)).exists
      atMost_of (d.1.add d.1) fun i p g => by linarith [x i p g, y i p g, abs_of_nonneg (b0 j i p)]
    gap j := ?_
    reduces j e he := ?_ }⟩
  · refine ((((m.convex i).2.2.add ((((k i).2.1.max (((s.convex i).add (cH i)).div_const (c := 8) (by simp))).const_mul zero_le_two).add
      ((cH i).const_mul (c := 3 / 4) (by norm_num)) |>.const_mul (pε i).le)).add ((s.convex i).const_mul (c := (3 - 5 * ε i) / 4) (by linarith [half i])))).congr fun p => ?_
    rw [show ∀ a : ℝ, max (a + v i p) a = a + (v i p + |v i p|) / 2 by clear * -; grind, av]
    simp only [L]; ring
  · have := abs_add_le (m.v i p) (ε i * v i p)
    simp only [L]
    grw [abs_add_three, abs_mul (1 - ε i), e1, abs_mul (ε i) (H i p), abs_of_pos (pε i)]
    linarith [le_of_abs_le (size i p), (m.size i p).1, av i p, mul_le_mul_of_nonneg_right (q i) (majorant_pos p).le]
  · have a := min_le_right (H i p - 𝒯.hodge i p - F i p) 0
    rw [abs_of_nonneg (le_max_right ..)]
    refine max_le ?_ (sub_nonneg.2 (a.trans (abs_nonneg _)))
    simp only [L]
    linarith [le_abs_self (m.v i p + ε i * v i p), mul_le_mul_of_nonneg_left (min_le_left (H i p - 𝒯.hodge i p - F i p) 0) (e0 i), mul_nonpos_of_nonneg_of_nonpos (pε i).le a]
  · filter_upwards [tiny_pos, tiny_le (bN j), tiny_below (f.below j ((((Below.refl (u := Υ)).abs.const_mul (bN j)).sub upL).const_mul (.const 2)))] with η pos l w
    obtain ⟨d, nd, w, x, y, o⟩ := (faint_zero.and <| w.and <| (s.cycle j).near.symm.atMost.and <| (near j).atMost.and (faint_ge (nδ j))).exists
    refine atMost_of ((Bounded.const 3).mul_negligible nd.1) fun i p g => ?_
    have d0 := mul_nonneg (nd.2 i) (majorant_pos p).le
    have y := le_of_abs_le (y i p g.1)
    rw [← min_add_add_right]
    refine le_min (min_le_iff.2 ((min_le_iff.1 ((gap j i p g.1 g.2.1).trans (add_le_add_right (mul_le_mul_of_nonneg_right (o i) (majorant_pos p).le) _))).imp
      (fun _ => by linarith [le_of_abs_le (x i p g.1)]) fun t => ?_)) (min_le_of_left_le (by linarith))
    rw [sub_le_iff_le_add, div_le_iff₀' (pN j i)] at t
    have z := add_nonneg ((slim j).3 i p g.1) d0
    replace t := (mul_le_mul_of_nonneg_left t (e0 i)).trans (mul_le_of_le_one_left (mul_nonneg (pN j i).le (add_nonneg z (abs_nonneg _))) (le_of_abs_le (e1 i)))
    dsimp only [L] at t ⊢
    linarith [mul_le_mul_of_nonneg_left t (pos.2.2 i).le, mul_le_of_le_one_left z (l i), le_of_abs_le (w i p g), abs_of_nonneg (b0 j i p)]
  have a0 (i) := add_nonneg (pε i).le (he i).1
  have a1 (i) : ε i + e i ≤ ε i * 2 := by
    linarith [le_of_mul_le_mul_right (b := e i) (c := ε i) (by linarith [(he i).2, l₄ i, (k i).1]) (one_pos.trans_le (bQ'.2 i))]
  have pΛ (i) := one_pos.trans_le (k i).1
  let a (i) (o : Option s.K) := o.elim (1 - ε i) fun k => (ε i + e i) * c j k i
  let Ok (w : ι → P → ℝ) := (∀ i, Dominates (fun p => m.bound i * L i p) (w i) ∧ ∀ p, 0 ≤ w i p) ∧
    AtMost R w (fun i p => m.bound i * s.B j i p) (𝒯.only (s.inner Ω j)).good
  have first (σ) : Ok fun i p => (1 - ε i) * m.w j σ i p := have d (i) := (m.dominates j i).2 σ
    ⟨fun i => ⟨((d i).1.mono (mild i)).shrink (e1 i), fun p => mul_nonneg (e0 i) ((d i).2 p)⟩,
      (deep j (m.roof.2 j σ)).mono fun _ l i p g => by linarith [l i p g, b0 j i p, mul_nonneg (pε i).le ((d i).2 p)]⟩
  have second (σ) : Ok fun i p => (Λ i)⁻¹ * ((ε i + e i) * u j σ i p) := by
    refine ⟨fun i => ⟨((((((h i).2 j).2.2 σ).mono (k i).2.2).const_mul (a0 i)).const_mul (inv_pos.2 (pΛ i)).le).mono
      ((rest i (y := ε i + e i) (w := 0) (z₀ i) (z₀ i) ((a1 i).trans (mul_le_mul_of_nonneg_left (by linarith [q i, one i]) (pε i).le))
        (by simpa using mul_nonneg (pε i).le (z₀ i))).congr fun _ => by have := pΛ i; field_simp; ring),
      fun p => mul_nonneg (inv_pos.2 (pΛ i)).le (mul_nonneg (a0 i) ((hu j σ).2.1 i p))⟩, ((small j).2.2 σ).2.mono fun _ l i p g => ?_⟩
    have z := (hu j σ).2.1 i p
    refine (mul_le_of_le_one_left (mul_nonneg (a0 i) z) (inv_le_one_of_one_le₀ (k i).1)).trans ?_
    linarith [mul_le_mul_of_nonneg_right (a1 i) z, le_of_abs_le (l i p g), abs_of_nonneg (b0 j i p), le_mul_of_one_le_left (b0 j i p) (a := m.bound i) (by linarith [q i, one i])]
  refine ⟨fun i p => ∑ o, a i o * m.y j o i p, _, _, _, _, fun i p => m.v i p + ε i * v i p, fun i => ?_, fun i p => ?_,
    (faint_ge m.needs.2).mono fun _ d i => (m.kills j i (a i) (Option.rec (e1 i) fun k => ?_)).mono (mild i) (by linarith [q i]) (d i) le_rfl,
    fun i => ⟨((((cL i).const_mul (c := m.bound i - 1) (by linarith [q i, one i])).add ((s.convex i).const_mul (e0 i))).add ((cH i).const_mul (pε i).le)).congr
      fun _ => by simp only [L]; ring, fun p => (abs_add_le ..).trans (by linarith [(m.room i p).1, abs_nonneg (ε i * v i p)])⟩,
    (List.forall_iff_forall_mem (p := Ok) (l := [_, _, _, _])).1 ⟨first true, first false, second true, second false⟩⟩
  · simp only [cl_mul (Λ i)⁻¹, ← smul_sub, Complex.ofReal_inv, smul_inv_smul₀ (Complex.ofReal_ne_zero.2 (pΛ i).ne')]
    simp only [L, a, Fintype.sum_option, Option.elim, mul_assoc, ← mul_sum, cl_add, cl_mul, cl_sum, eq j i, m.hodge j i, Complex.ofReal_add]
    module
  · have each (σ) : Λ i ^ 2 * ((Λ i)⁻¹ * ((ε i + e i) * u j σ i p)) ≤ majorant p / 2 := by
      have := pΛ i; have := (hu j σ).2.1 i p
      grw [sq, mul_assoc, mul_inv_cancel_left₀ (pΛ i).ne', a1 i]
      linarith [le_of_abs_le (((small j).2.2 σ).1 i p)]
    linarith [each true, each false]
  · simp only [a, Option.elim]
    grw [abs_mul, abs_of_nonneg (a0 i), a1 i, mul_assoc, (small j).2.1 k i]

end GaussianTensorProducts.Theory.Seed
