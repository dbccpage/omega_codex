import Gln.GaussianModel.RankTwo.Descent.Frames.AbsorbedHull
import Gln.GaussianModel.RankTwo.Descent.Frames.GenericSurface
import Gln.GaussianModel.RankTwo.Descent.DirectImage.AuxiliarySystems.DegreeAdditivity
import Gln.GaussianModel.RankTwo.Descent.DirectImage.AuxiliarySystems.RelativeError

namespace RankTwoForms.Descent.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {V : Variety Ω (Fin 2)} {V' : Variety Ω' (Fin 2)} {B Z : ℕ → Sys Ω} {a y Λ : ℝ}

theorem _root_.RankTwoForms.Change.exists_absorbed (e : Change V V') {Z} (z : V'.family.Over Z) : ∃ Y, V.family.Over Y ∧ ∀ {T κ a}, V.family.IsPad T κ a →
    V.family.Absorbed (T * Y) κ → V'.family.IsPad (e.family.sys T) κ a ∧ V'.family.Absorbed (e.family.sys T * Z) κ := by
  obtain ⟨η, e0, lim, -⟩ := exists_slow_pos (l := (V.family.𝒰 : Filter ℕ)) (p := fun _ _ => True) (by simp)
  obtain ⟨P, h⟩ := Filter.skolem.1 (show ∀ᶠ n in V.family.𝒰, ∃ P : Sys Ω, P.Over V.const V.field ∧ Sys.Covers V'.const (2 * η n) (e.sys P) (Z n) from z.mono fun n o => by
    obtain ⟨δ, d, h⟩ := exists_embeds_small (e0 n)
    obtain ⟨z, p, t⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => (V'.height i).eventually_tilt_lt (Z n) d)).exists
    have := V.pads_neBot p
    obtain ⟨P, v, m⟩ := ((V.pads_over z).and ((e.tendsto_pads p).eventually (h V' p o fun i => (t i).le))).exists
    exact ⟨_, v.1, m.covers V'.rich o (e.over_sys v.1)⟩)
  have o : V.family.Over P := h.mono fun _ h => h.1
  have covers : V'.family.Covers (e.family.sys P) Z := fun ε p => (h.and (lim.eventually_le_const (half_pos p))).mono fun _ h => h.1.2.mono (by linarith [h.2])
  obtain ⟨Y, y, s⟩ := exists_swallows o
  refine ⟨_, o.mul y, fun {T κ a} t ab => ?_⟩
  have ot := t.box.even.over
  have t' := e.family.isPad t ((s t ab).of_mul ot o t.unit_pos)
  obtain ⟨k, B, k0, b, few⟩ := e.family.absorbs_baseChange (ot.mul o) t.unit_pos (s t ab)
  have ob : V'.family.Over B := (b.box k0).even.over
  have ot' := t'.box.even.over
  refine ⟨t', t'.absorbed_of_swallows z ⟨k, B, k0, b, fun Λ l => le_trans ?_ (few Λ l)⟩⟩
  exact (((covers.mul_left ot').mul_right ob).hullIn_le ((ot'.mul (e.family.over o)).mul ob) ((ot'.mul z).mul ob) (fun n => by have := t.unit_pos n; have := k0 n; positivity) l).trans_eq
    (hullIn_congr ((e.family.sys_mul ot o).mono fun n h => congrArg (· * B n) h.symm) (.of_forall fun _ => rfl))

omit [Complete Ω] in
private theorem tendsto_hull (z : V.family.Over Z) (p : 0 < a) (l : 0 ≤ Λ) : Tendsto (fun n => V.hull (Z n) (fun _ => a) Λ) V.family.𝒰 (𝓝 (V.family.hullAt Z (fun _ => a) Λ)) :=
  (V.family.tendsto_lim (z.mono fun _ o => termHull_mem o p l)).congr (by simp [Stable.termHull])

private theorem hullAt_mul (b : V.family.Box B fun _ => a) (z : V.family.Over Z) (p : 0 < a) (q : 0 < y) (l : 0 ≤ Λ) :
    V.family.hullAt (B * Z) (fun _ => y) Λ = V.family.hullAt Z (fun _ => a + y) Λ := by
  refine eq_of_abs_sub_nonpos (Degree.le_of_small (· * Λ) fun γ g => ?_)
  obtain ⟨η, e, h⟩ := Image.exists_hull_add V p q g
  refine le_of_tendsto ((tendsto_hull (b.even.over.mul z) q l).sub (tendsto_hull z (add_pos p q) l)).abs ?_
  filter_upwards [b η e, z] with n ⟨W, w, e⟩ o
  simpa only [e] using! h (B := W) (by simpa using! w) o l

private theorem hullAt_le (z : V.family.Over Z) (p : 0 < y) (lt : y < a) (l : 0 ≤ Λ) : V.family.hullAt Z (fun _ => a) Λ ≤ (a / y) ^ 2 * V.family.hullAt Z (fun _ => y) Λ :=
  le_of_tendsto_of_tendsto (tendsto_hull z (p.trans lt) l) ((tendsto_hull z p l).const_mul _) (z.mono fun n o => by
    simpa [sub_div, p.ne'] using Image.hull_add_le V o p (sub_pos.2 lt) l)

theorem exists_hullIn_eq (z : V.family.Rational Z) (p : 0 < a) : ∃ Y, V.family.Over Y ∧ ∀ {T κ}, V.family.IsPad T κ (fun _ => a) → V.family.Absorbed (T * Y) κ →
    ∀ Λ ≥ 0, V.family.hullIn (T * Z) κ Λ = V.family.hullAt Z (fun _ => a) Λ := by
  have o := z.over
  obtain ⟨b, -, m, lim⟩ := exists_seq_strictMono_tendsto' p
  choose B v using fun j => V.family.exists_box fun _ => (m j).1.le
  choose X x h using fun j => (v j).exists_houses fun _ => (m j).2
  obtain ⟨W, w⟩ := V.family.exists_box (a := 1) (by simp)
  obtain ⟨Y, y, all⟩ := exists_absorbed_all (X := Sum.elim X fun m : ℕ => Z * W ^ m) (Sum.rec x fun m => o.mul (w.even.over.pow m))
  refine ⟨Y, y, fun {T κ} t ab Λ l => ?_⟩
  have zero {f : ℝ → ℝ} (c : ContinuousAt f 0) := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have first {Λ} (l : 0 ≤ Λ) : V.family.hull (T * Z) Λ ≤ V.family.hullAt Z (fun _ => a) Λ := by
    simpa [p.ne'] using ge_of_tendsto (zero (f := fun y => ((a + y) / a) ^ 2 * V.family.hullAt Z (fun _ => a) Λ) (by fun_prop)) (eventually_mem_nhdsWithin.mono fun y q =>
      ((hull_le_hullAt (t.box.even.over.mul o) (fun _ => q) l).trans_eq (hullAt_mul t.box o p q l)).trans (hullAt_le o p (lt_add_of_pos_right a q) l))
  have second {Λ} (l : 0 ≤ Λ) : V.family.hullAt Z (fun _ => a) Λ ≤ V.family.hullIn (T * Z) κ Λ := by
    refine le_trans (ge_of_tendsto' ((((tendsto_const_nhds (x := a)).div lim p.ne').pow 2).mul_const (V.family.hullIn (T * Z) κ Λ)) fun j => ?_) (by simp [p.ne'])
    grw [← t.hull_le_of_houses (v j).even.over (h j t (all t ab (.inl j))) o l]
    have small : Tendsto (fun (y : ℝ) (_ : Fin 2) => y) (𝓝[>] 0) (𝓝[{a | ∀ i, 0 < a i}] 0) := (Continuous.continuousWithinAt (by fun_prop)).tendsto_nhdsWithin fun _ h _ => h
    refine (ge_of_tendsto ((zero (f := fun y => (a / (b j + y)) ^ 2) (by fun_prop (disch := simp [(m j).1.ne']))).mul ((tendsto_hullAt ((v j).even.over.mul o) l).comp small)) ?_).trans (by simp)
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (m j).2)] with y ⟨q, lt⟩
    rw [Function.comp, hullAt_mul (v j) o (m j).1 q l]
    exact hullAt_le o (add_pos (m j).1 q) (by linarith) l
  exact ((hullIn_le_hull t w (fits_of_rational z t w fun m => all t ab (.inr m)) o (fun l => (first l).trans (second l)) l).trans (first l)).antisymm (second l)

variable {k : Lin} [Tensor k] [Complete k] [IsRich k] (S : GenericSurface Ω) (f : SitedFieldEmbedding S.const.lin k) {ε : ℝ}

theorem _root_.RankTwoForms.GenericSurface.eventually_base (p : 0 < a) (q : 0 < ε) (l : 0 ≤ Λ) (D : ℝ) : letI V := (S.surf.map f).V
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ Z : Sys (Fun k), Z.Over V.const V.field → (∀ i, (V.height i).tilt Z e⁻¹ ≤ D) → ∀ᶠ t in atTop, ∀ T₀ (O : Descent.Base S T₀ t a e),
      |((S.toMap f).sys (Maass.sys O.N O.A) * Z).hull V.const (Λ * O.κ) / O.κ - V.hull Z (fun _ => a) Λ| ≤ ε := by
  classical
  by_contra bad
  have pick (n : ℕ) := ((not_eventually.1 bad).and_eventually (Ioo_mem_nhdsGT (Nat.one_div_pos_of_nat (n := n)))).exists
  simp only [not_forall, eventually_atTop, not_exists, exists_prop] at pick
  choose e bad m using pick
  choose Z o tilt bad using bad
  have z := (Over.rational (𝓕 := (S.surf.map f).V.family) (a := fun _ => D) (.of_forall o) fun i L => Over.tilt_le (.of_forall o) L.cast_nonneg
    (Nat.hyperfilter_le_atTop ((eventually_ge_atTop L).mono fun n h => by
      simpa using! (Height.tilt_mono _ _ L.cast_nonneg (le_trans (by simp; exact_mod_cast h.step) (inv_anti₀ (m n).1 (m n).2.le))).trans (tilt n i)))).1
  obtain ⟨X, x, exact⟩ := exists_hullIn_eq z p
  obtain ⟨Y, y, absorbs⟩ := (S.toMap f).exists_absorbed x
  obtain ⟨s, late⟩ := Image.exists_lists y p
  choose t le T O bad using fun n => bad n (s n)
  obtain ⟨pad, ab⟩ := late (.of_terms fun n => Image.IsPadAt.weaken ⟨(O n).pos, (O n).box, (O n).tilt, (O n).hull⟩ (le n) (m n).2.le)
  obtain ⟨pad, ab⟩ := absorbs pad ab
  obtain ⟨n, h⟩ := ((((exact pad ab Λ l ▸ tendsto_hullIn (pad.box.even.over.mul z.over) pad.unit_pos l).sub (tendsto_hull z.over p l)).abs).eventually_le_const (u := ε) (by simpa)).exists
  exact bad n h

end RankTwoForms.Descent.Frames
