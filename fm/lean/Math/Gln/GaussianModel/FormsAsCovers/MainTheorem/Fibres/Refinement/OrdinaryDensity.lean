import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.DivisorCondition

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Transport Filter Topology
open Grand.Limit (Divisors)
open FormsAsCovers.Tests (Cox RegularFrom)
open FormsAsCovers.Tests.Cox (IsomorphismClass ob ob_eq_ob_iff_nonempty_iso isoClass_out)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] {X Y Z M : IsomorphismClass 𝔸 R} {x y : Axes.Form 𝒜}

theorem Annihilates₂.isZero (k : Annihilates₂ 1 X) : IsZero X.out := FinPart.isZero_iff.2 <|
  have : IsIso (X.out.obj.times (1 : Axes.Form 𝒜).cen (1 : Axes.Form 𝒜).g) := Tests.Mods.avoids_one _
  .of_mono_eq_zero _ (kills_id.1 k)

theorem Annihilates₂.left (k : Annihilates₂ 1 X) (t : X.Ext Y Z) : Y = Z := by simpa only [isoClass_out] using ob_eq_ob_iff_nonempty_iso.2 (IsExt.nonempty_iso₂₃ t k.isZero)
theorem Annihilates₂.right (k : Annihilates₂ 1 Z) (t : X.Ext Y Z) : X = Y := by simpa only [isoClass_out] using ob_eq_ob_iff_nonempty_iso.2 (IsExt.nonempty_iso₁₂ t k.isZero)

theorem cone_unit (k : x ∣ 1) : M.cone (x * y) = M.cone y := (((sq_annihilates_cone x M).dvd (by simpa using pow_dvd_pow_of_dvd k 2)).twist _).left (cone_mul ..)

theorem dvd_one_of (u : IsUnit x.x) : x ∣ 1 := by
  have e := DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (b := u.unit⁻¹.1) (j := -x.g) x.mem
  rw [u.mul_val_inv, DirectSum.decompose_of_mem_same 𝒜 (add_neg_cancel x.g ▸ SetLike.one_mem_graded 𝒜)] at e
  exact ⟨⟨-x.g, u.unit⁻¹.1, u.mul_left_cancel (u.mul_val_inv.trans e) ▸ SetLike.coe_mem _, fun b => Commute.units_inv_left (u := u.unit) (x.central b)⟩,
    form_ext (add_neg_cancel _).symm u.mul_val_inv.symm⟩

theorem IsMultiple.cone_eq {O : Over 𝒜} {𝓡} {y x : Axes.Form O.deg} {M : IsomorphismClass (O.axes 𝔸) R} (tied : ∀ ρ ∈ 𝓡, Annihilates₂ ρ M) : IsMultiple 𝓡 y x → M.cone y = M.cone x := by
  rintro ⟨ρ, m, u, c, unit, a, b, e⟩
  have zero := kills_id.1 ((tied ρ m).dvd (dvd_mul_left ρ c))
  rw [← cone_unit (y := y) (dvd_one_of unit)]
  rw [show (c * ρ).g = x.g from b] at zero
  have key (g) (e : g = x.g) : Descent.cone (M.out.obj.times (u * y).cen g) = Descent.cone (M.out.obj.times ((u * y).cen + (c * ρ).cen) x.g) := by
    subst e; exact congrArg _ (.symm (by rw [Large.times, toTwist_add]; exact add_eq_left.2 zero))
  rw [show (u * y).cen + (c * ρ).cen = x.cen from Subtype.ext e] at key
  exact congrArg₂ (IsomorphismClass.twist <| -·) a (ob_eq_ob_iff_nonempty_iso.2 ⟨ObjectProperty.isoMk _ (eqToIso (key _ a))⟩)

variable [Algebra ℚ R] [NeZero r] {P : Type} {K : Cox 𝔸 P} {reg : RegularFrom 𝔸 0}

local notation "𝕋" => K.sheaves reg R

theorem size_cone {A : Language.Rich 𝔸} {h} (nef : h ∈ A.nef) (d : Dom A ((1 : ℝ) • h) y.g) {E : 𝔸.Mod R} : size h ((ob E).cone y).out ≤ cost r 1 * loss h y.g y.x E := by
  grw [← obj_cut_eq_cone, (isSize_size h).iso (Cox.outIso _), ← loss_tw nef d.neg, size_eq_sum]
  exact Finset.sum_le_sum fun n _ => by rw [row_cut, (hasSum_lossAt ..).tsum_eq, lossAt_tw, add_neg_cancel_right, sub_eq_add_neg]

theorem exists_rest {A : Language.Rich 𝔸} {D U E e h} {Λ : ℝ} (on : (𝕋).LiesOn (K.ord D) M) (low : AtMost K (K.ord D) (K.ord U) E)
    (high : AtMost K (K.ord D) (K.ord E - K.ord U) e) (pos : 0 ≤ K.ord U ∧ 0 ≤ K.ord E ∧ 0 ≤ K.ord e) (nef : h ∈ A.nef) (dU : Dom A (Λ • h) U) (dE : Dom A (Λ • h) E) :
    ∃ I, IsomorphismClass.Ext I (M.cone (K.form E)) (M.cone (K.form U)) ∧ size h I.out ≤ 2 * cost r Λ * size h (M.cone (K.form ((2 : ℝ) • e))).out := by
  obtain ⟨x, a, low⟩ := low; obtain ⟨y, b, high⟩ := high
  obtain ⟨x0, D0⟩ := le_inf_iff.1 a.ge
  have cone {M} (on : (𝕋).LiesOn (K.ord D) M) (y) : (𝕋).LiesOn (K.ord D) (IsomorphismClass.cone y M) := (liesOn_iff D0).2 (((liesOn_iff D0).1 on).cone y)
  have null {M} (on : (𝕋).LiesOn (K.ord D) M) : Annihilates₂ 1 (IsomorphismClass.cone (K.form x) M) := by
    simpa [K.form_zero] using (AtMost.smul (g := 0) two_pos ⟨x, a, by simp⟩).annihilates_form_of_atMost ⟨D, rfl⟩ (by simp) (cone on _) (killed_of x0 (sq_annihilates_cone ..) (c := 2) le_rfl)
  have rest : 0 ≤ K.ord (x + E - U) := by simpa [add_comm] using low
  have t := cone_mul (K.form (x + E - U)) (K.form U) M
  rw [← K.form_add rest pos.1, sub_add_cancel, K.form_add x0 pos.2.1, ((null on).twist _).left (cone_mul ..)] at t
  have dead := mem_annihilated (((AtMost.smul (g := e) two_pos ⟨x + y, funext fun p => by
    have := congrFun a p; have := congrFun b p; simp only [map_add, Pi.inf_apply, Pi.add_apply, Pi.zero_apply] at *; grind, fun p => by
      have := high p; simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply] at *; linarith⟩).annihilates_form_of_atMost ⟨D, rfl⟩ (by rw [map_smul]; exact smul_nonneg two_pos.le pos.2.2) (cone on _)
        (killed_of rest (sq_annihilates_cone ..) (c := 2) le_rfl)).twist (-U))
  refine ⟨_, t, le_trans (b := size h (((M.cone (K.form (x + E - U))).twist (-U)).cone (K.form ((2 : ℝ) • e))).out) ?_ ?_⟩
  · simp only [size_eq_sum]
    exact Finset.sum_le_sum fun n _ => (hasSum_le (fun j => by simp only [isoError_eq, dead j _ _]; simp [len_nonneg]) (hasSum_row ..) (hasSum_lossAt ..)).trans_eq lossAt_eq
  have tw {g} (d : Dom A (Λ • h) g) (M : IsomorphismClass 𝔸 R) : size h (M.twist (-g)).out ≤ cost r Λ * size h M.out := ((isSize_size h).iso (Cox.outIso _)).trans_le (size_tw nef d.neg _)
  grw [IsomorphismClass.cone_twist, cone_comm, (isSize_size h).1.le₃ (ext_twist _ (ext_cone ..)), IsomorphismClass.twist_twist, show -U + -(K.form (x + E - U)).g = -E + -(K.form x).g by simp only [Cox.form_g]; abel,
    ← IsomorphismClass.twist_twist, (null (cone on _)).right (ext_cone ..), tw dE, tw dU]
  linarith

variable {P' A' k ι : Type} [Divisors P'] [Ring A'] {d : ℕ} {F : Tests.Filtration (convex P') d A'} {w w' : P' → ℝ} {O : Over 𝒜} {z z' h : G} {α : Acts F w w' O K z z'}
  {A : Language.Rich (O.axes 𝔸)} {𝓡 : Set (Axes.Form O.deg)} [Field k] [NumberField k] {Y : GaussianFoundations.Flow} {𝓑 : Period.Boxes k Y ι} {𝒯 : AddSubmonoid (Y → ℝ)}

local notation "𝐅" => low (O.map 𝔸)
local notation "𝕊" => Cox.sheaves (O.cox K) A.regular R

omit [Algebra ℚ R] [NeZero r] in
theorem Acts.cone_eq {E E' : eqns F w w'} (a : degrees E = degrees E') (b : zeros E = zeros E') (M : IsomorphismClass (O.axes 𝔸) R) : M.cone (α.form E) = M.cone (α.form E') := by
  have mem {E E' : eqns F w w'} (a : E.1.1 = E'.1.1) (b : E.1.2.1 = E'.1.2.1) : E.1 - E'.1 ∈ eqns F w w' := ⟨by simp [a, b], by simp [a, b],
    sec_congr (F.mul E.2.2.2.1 E'.2.2.2.2) (by simp [a, b]), sec_congr (F.mul E'.2.2.2.1 E.2.2.2.2) (by simp [a, b])⟩
  rw [show E = ⟨_, mem a b⟩ + E' from Subtype.ext (sub_add_cancel ..).symm, AddChar.map_add_eq_mul]
  exact cone_unit ⟨α.form ⟨_, mem a.symm b.symm⟩, by rw [← AddChar.map_add_eq_mul, ← α.form.map_zero_eq_one]; exact congrArg _ (Subtype.ext (by simp))⟩

set_option maxHeartbeats 600000 in
theorem Cover.exists_ordinary_density_approx (X : Cover R α A 𝓡 𝓑 𝒯) (J) (am : IsAmple A h) (Λ : ℝ) : ∃ C, ∀ ⦃p : ℕ⦄ ⦃𝒰 V μ ν a δ φ v E U g e⦄ ⦃ε : ℝ⦄ (k : IsLight A 𝓡 𝒰 (h + (4 * p) • z) (μ * p) V ν),
    letI f := X.toFibre k.tied J; letI N := 𝐅 (((ob V).cone f.j).cone ((O.cox K).form U))
    0 < p → ε ≤ 1 → (𝕋).IsTest ((𝕋).LiesOn f.special) a δ → (X.system k.tied).Has reg J φ δ v → f.Meets ((O.cox K).form U) → (𝕋).LiesOn f.special N →
    E ∈ milds X.Ω → X.IsOver φ ε E → IsMultiple 𝓡 (α.form E) ((O.cox K).form g) → 0 ≤ K.ord U ∧ 0 ≤ K.ord g ∧ 0 ≤ K.ord e →
    ∀ ⦃D⦄, (𝕊).LiesOn (K.ord D) ((ob V).cone (f.j ^ p)) → AtMost K (K.ord D) (K.ord U) g → AtMost K (K.ord D) (K.ord g - K.ord U) e →
    Dom A (Λ • (h + (4 * p) • z)) U → Dom A (Λ • (h + (4 * p) • z)) g → Dom A (ε • (h + (4 * p) • z)) ((2 : ℝ) • e) → ((O.cox K).form ((2 : ℝ) • e)).x ∈ 𝒰 →
      |v - δ N| ≤ a * C * ν ε * μ := by
  obtain ⟨c, c0, grows⟩ := (X.spot (𝓑.prime J)).grows 𝕊 rfl
  obtain ⟨κ, κ0, polar⟩ : ∃ κ ≥ (0 : ℝ), κ • h - 𝔸.h ∈ A.nef := let ⟨c, p, n⟩ := am; ⟨c⁻¹, by positivity, by simpa [smul_sub, p.ne'] using A.nef.smul_mem (inv_nonneg.2 p.le) n⟩
  refine ⟨(1 + 4 * (𝕋).cost 1) * cost r κ * (1 + cost r 1) * (2 * cost r Λ * cost r 1 + c), ?_⟩
  rintro p 𝒰 V μ ν a δ φ v E U g e ε k p0 small test ⟨y, x, s, rep, mean⟩ meets on mild ⟨near, le⟩ tie pos D lies low high dU dg de mem
  have nz : z ∈ A.nef := X.nef ▸ (X.spot (𝓑.prime J)).nef; have nef := add_mem am.nef (nsmul_mem nz (4 * p)); have ε0 := near.1.trans near.2.le
  have := cost_twist_constant_pos r κ; have := cost_twist_constant_pos r 1; have := cost_twist_constant_pos r Λ; have := test.nonneg; have := Tests.Sheaves.cost_cut_constant_pos (T := 𝕋) le_rfl; have μ0 := (size_nonneg ..).trans k.size
  let f := X.toFibre k.tied J
  have mass (N : IsomorphismClass (O.axes 𝔸) R) : N.mass ≤ cost r κ * size (h + (4 * p) • z) N.out := (size_polar N.out).ge.trans
    (Transport.size_le nef (.of_nef A.mem (by rw [smul_add, add_sub_right_comm]; exact add_mem polar (A.nef.smul_mem κ0 (nsmul_mem nz _)))) _)
  have long := k.cut nef (y := f.j ^ p) (by rw [pow_g, f.deg]; exact .of_nef (nsmul_mem nz p) (by convert add_mem am.nef (nsmul_mem nz (3 * p)) using 1; module))
  obtain ⟨I, ext, tiny⟩ := exists_rest (K := O.cox K) lies low high pos nef dU dg
  rw [cone_comm _ ((O.cox K).form g), ← tie.cone_eq k.tied, cone_comm (α.form E)] at ext
  grw [← obj_cut_eq_cone, size_cone nef (y := (O.cox K).form _) (de.of_le nef small), long.loss mem (Axes.Form.mem _) ε0 small de] at tiny
  obtain ⟨_, rot, -, same⟩ := (𝕊).rotate ext
  have bad := ((Tests.Sheaves.thick_liesOn _).ext₃ rot ((X.meets k.tied J mild).long p) (meets.long p)).imp fun _ => (same _).1
  have good := Fibre.near_pow (reg := reg) meets ⟨0, .good _, by simpa using! on, by simp, le_refl 0⟩ p0
  rw [cone_comm _ (f.j ^ p)] at good
  obtain ⟨e, zero, leads⟩ := Cover.exists_leads k.tied (J := J) (E' := fun _ => E) ⟨fun _ => mild, tendsto_const_nhds⟩ (sub_nonneg.1 near.1) one_pos
    (fun _ p z => (min_le_right ..).trans (le p z)) x
  have value := leads.value (c := c * (cost r κ * ((1 + cost r 1) * (μ * p)))) ((X.system k.tied).seq J x) (by simpa using! (X.system k.tied).seq J zero) (X.meets k.tied J mild)
    (α.slow E) p0 one_pos (by
      rintro _ b ⟨b0, a, rfl⟩
      have := grows _ (f.lies (f.fades _) (fades_cone (f.j ^ p) _).of_pow) a b b0
      rw [twist_ord] at this
      exact this.trans (by gcongr; exact (mass _).trans (by grw [← obj_cut_eq_cone, (isSize_size _).iso (Cox.outIso _), long.size]))) test rep mean
    ((congrArg (fun y => Near 𝕋 _ _ _ _ (𝐅 (((ob V).cone (f.j ^ p)).cone y))) (pow_one (α.form E))).mpr (Near.ext (low_ext _ ext) (near_bad (liesOn_low reg bad)) good))
  grw [zero_add, tot_nsmul, tot_one, Nat.cast_one, one_mul, ← mul_sub, abs_mul, Nat.abs_cast, show (𝕋).mass _ = _ from mass_low _, mass, tiny, near.2.le.trans (k.le ε0)] at value
  rw [← mul_le_mul_iff_right₀ (Nat.cast_pos.2 p0 : (0 : ℝ) < p)]
  exact value.trans_eq (by ring)

end FormsAsCovers.Summit.Fibres.Finer
