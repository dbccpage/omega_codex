import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Restriction.Values
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Restriction.GraphSections

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Filter Topology Rules Lin.Sub MeasureTheory Cutting FlatSheaf
open scoped ENNReal RealInnerProductSpace
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι κ : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] [Finite κ] {W : Stages c U I} {M : Master W} {𝒰 : Ultrafilter I} {N : Submodule ℝ c.spectrum.N} [IsProbeSpace N]
  {A a m : ℝ} {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k] {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {F : FlatSheaf k U K}
  {Λ : W.Limit 𝒰 k K} {G : F.Untwisted M.x N A} {X : W.Family ι} {Y Y' : K.Sub ι} {ψ : Z → ℝ} {B : ℝ≥0∞} {v : U} {φ : N}

theorem class_zero_or_mass_pos (s : c.spectrum.Divisor ψ) (e : c.spectrum.classOf ψ = φ) : φ = 0 ∨ 0 < mass ψ := s.profile.mass_nonneg.eq_or_lt.imp_left fun h => by
  have := finite_graphs s
  have z : graphs ψ = 0 := Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 ((graphs_univ s).trans h.symm))
  simpa [z, e] using integral_affine s 0 φ.1 0

theorem Cutting.Setting.Slice.cuts_self {C : Setting M 𝒰 N A} (t t' : C.Slice) (g : Λ.Gives F) (s : c.spectrum.Divisor ψ) (e : t'.ξ = t.ξ + ψ) (h : Λ.To X Y) (f : W.Fin X)
    (b : W.BestOn 𝒰 X (Probe.span {M.x, C.v})) (z : F.h1 M.x ⊥ Y t'.a = 0) :
    C.scale.Cuts C.filter (C.start.H W.bot) (C.start.H X) (C.start.H X) (C.start.H W.top) t.K t'.K 0
      ((comass ψ * F.h0 M.x ⊥ Y t'.a - 2 * (F.form Y).bil (Probe.mul M.x (c.spectrum.classOf ψ)) C.v - mass ψ * F.form Y C.v +
        rk Y * (‖t'.φ.1‖ ^ 2 - ‖t.φ.1‖ ^ 2 - comass t.ξ * mass ψ)) / A) := by
  have : IsProbeSpace (Probe.span {M.x, C.v}) := ⟨inferInstance, fun z _ => Probe.shift_mem_span z⟩
  have hx : M.x ∈ Probe.span {M.x, C.v} := Probe.subset_span (.inl rfl)
  have hv : C.v ∈ Probe.span {M.x, C.v} := Probe.subset_span (.inr rfl)
  have fin := g.fin_of_best h f (b.best hx)
  have μ := t.divisor.test.mass_add s.test
  have ea : t.a = t'.a + mass ψ := by linarith [t.width, e ▸ t'.width]
  have count {a} (l : t'.a ≤ a) : F.h0 M.x ⊥ Y a = a * rk Y - F.form Y M.x := by
    have := FlatSheaf.h0_sub_h1 _ (FlatSheaf.isBundleQuotientAlong_bot _ fin) a
    simp only [FlatSheaf.ht_bot, rk_bot, ← form_eq _ fin] at this
    linarith [FlatSheaf.h1_anti _ (FlatSheaf.isBundleQuotientAlong_bot _ fin) l, FlatSheaf.h1_nonneg _ (FlatSheaf.isBundleQuotientAlong_bot _ fin) a]
  have self (n p) : (W n).h0 p (X n) (X n) 0 = 0 := ((W n).sum_congr fun j => GaussianFoundations.h0_self ((f.piece n j).bundle_stage_eval p) _).trans (W n).sum_zero
  convert t.cuts s e f f le_rfl b b (fun z => add_mem (IsProbeSpace.shift_mem z hx) hv) h.tendsto_rk h.tendsto_rk
    (by convert tendsto_count g h f (b.best hx) t.a using 2; rw [count le_rfl, count (by linarith [s.profile.mass_nonneg]), ea]; ring) (tendsto_count g h f (b.best hx) t'.a)
    (fun ε p => by simpa only [self, zero_sub, integral_neg] using (g.tendsto_mean s h f b hx hv).neg.eventually_le_const (lt_add_of_pos_right _ p)) 0 using 2
  simp only [layerSlope, add_zero, integral_affine s, integral_form s, count le_rfl, ← t.classOf, ← t'.classOf, e, μ, t.divisor.test.comass_add s.test,
    c.spectrum.classOf_add t.divisor.fin s.fin, norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq, ← t.width, ea]
  ring

namespace Master.Realises
variable (R : M.Realises Λ G.toValues A) (g : Λ.Gives F) (flat : W.IsFlat 𝒰 B) (rounds : W.Rounds 𝒰 M.round)
include R g flat rounds

theorem ht_twist_le (pos : 0 < m) (h : F.Safe M.x A a m Y) (f : F.Fin v Y) (φ : N) :
    A * G.sheaf.ht (v, φ) (G.Ψ a Y) ≤ A * G.sheaf.ht (v, 0) (G.Ψ a Y) - 2 * (F.form Y).bil (Probe.mul M.x φ.1) v + rk Y * ‖φ.1‖ ^ 2 := by
  have hA := G.pos
  have l : a ≤ A := by linarith [h.le']
  let C : Setting M 𝒰 N A := ⟨a, v, B, flat, rounds, hA, pos.le.trans h.le, l⟩
  obtain ⟨X, t, fin, b⟩ := g.exists_best Y
  have all (φ) := G.fin_Ψ φ h.fin f l (by simpa using (h.mono (a' := a) (m' := 0) (by linarith) (by linarith)).h0)
  refine (le_div_iff₀' hA).1 (fin_of_approx _ fun ε p => ?_).2
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt (mul_pos hA p) (rk Y)
  obtain ⟨ψ, s, e, tiny, -⟩ := c.spectrum.exists_divisor_high φ.1 0 (lt_min pos hδ)
  obtain ⟨_, tiny⟩ := le_min_iff.1 tiny
  have μ := s.profile.mass_nonneg
  have l' : a - mass ψ ≤ a := by linarith
  let u : C.Slice := ⟨ψ, φ, a - mass ψ, s, e, sub_add_cancel .., by linarith [h.le]⟩
  have fin' := G.fin_Ψ_of_le (all φ) l'
  have key := C.loss_le g R u t t fin fin fin (b.best h.fin) (b.best h.fin) le_rfl ⟨all 0, all 0, le_rfl⟩ ⟨fin', fin', le_rfl⟩
    (C.start.cuts_self u g s (zero_add _).symm t fin (b.mono fun _ => fin_of_span _ (by simp [h.fin, f, C]))
      (by simpa using (h.mono (a' := a - mass ψ) (m' := 0) (by linarith) (by linarith)).h1))
  simp only [u, C, FlatSheaf.h0_self _ (all 0), FlatSheaf.h0_self _ fin', e, show comass (0 : Z → ℝ) = 0 by simp [comass], ZeroMemClass.coe_zero, norm_zero, le_div_iff₀' hA] at key
  have r := G.rk_Ψ h.fin (l'.trans l)
  refine ⟨_, fin', le_of_mul_le_mul_left ?_ hA, le_add_of_le_of_nonneg ((le_div_iff₀' hA).2 ?_) p.le⟩
  · rw [dist_of_le (G.Ψ_le_Ψ l'), mul_sub, r, G.rk_Ψ h.fin l]
    have := FlatSheaf.h0_le_add _ (FlatSheaf.isBundleQuotientAlong_bot _ h.fin) l'
    rw [rk_bot] at this; linarith [mul_le_mul_of_nonneg_left tiny (rk_nonneg Y)]
  · rw [← r] at key; linarith [mul_nonneg μ (F.form_nonneg Y v)]

theorem le_ht_twist (pos : 0 < m) (h' : F.Safe M.x A a m Y') (h : F.Safe M.x A a m Y) (l : Y' ≤ Y) (φ : N) :
    (rk Y - rk Y') * ‖φ.1‖ ^ 2 ≤ A * G.sheaf.ht (0, φ) (G.Φ Y' ⊔ G.Ψ a Y) := by
  have hA := G.pos
  obtain ⟨ξ, s, e, tiny, -⟩ := c.spectrum.exists_divisor_high φ.1 0 pos
  obtain ⟨ψ, s', e', tiny', -⟩ := c.spectrum.exists_divisor_high (-φ.1) 0 pos
  have μ := s.profile.mass_nonneg
  have μ' := s'.profile.mass_nonneg
  have ⟨_, _⟩ := And.intro h.le h.le'
  let C : Setting M 𝒰 N A := ⟨a + mass ξ, 0, B, flat, rounds, hA, by linarith, by linarith⟩
  let u : C.Slice := ⟨ξ, φ, a, s, e, rfl, by linarith⟩
  let u' : C.Slice := ⟨ξ + ψ, 0, a - mass ψ, s.add s', by simp [c.spectrum.classOf_add s.fin s'.fin, e, e'], by simp only [C, s.test.mass_add s'.test]; ring, by linarith⟩
  have span {Y : K.Sub ι} (f : F.Fin M.x Y) : ∀ p ∈ Probe.span {M.x, 0}, F.Fin p Y := fun _ => fin_of_span _ (by simp [f, F.fin_zero])
  obtain ⟨X, t, f, b⟩ := g.exists_best Y
  have b := b.mono (span h.fin)
  obtain ⟨X', le, t', f', b'⟩ := g.exists_best_le t f b l (span h'.fin)
  have hx : M.x ∈ Probe.span {M.x, 0} := Probe.subset_span (.inl rfl)
  have safe {Y : K.Sub ι} (h : F.Safe M.x A a m Y) (a') (l : a - m ≤ a') (l' : a' ≤ a + m) : F.h1 M.x ⊥ Y a' = 0 ∧ F.h0 M.x Y ⊤ (a' - A) = 0 := by
    have := h.mono (a' := a') (m' := 0) (by linarith) (by linarith)
    simpa using And.intro this.h1 this.h0
  have z' := safe h' a (by linarith) (by linarith)
  have z := (safe h (a - mass ψ) (by linarith) (by linarith)).1
  have key := C.le_ht g R u u' rfl (le_add_of_nonneg_right s'.nonneg) t' t f' f (b'.best hx) (b.best hx) le (safe h' (a + mass ξ) (by linarith) (by linarith)).2
    (C.start.cuts_self u g s (zero_add _).symm t' f' b' z'.1) (u.cuts_self u' g s' rfl t f b z)
  have low : a ≤ A := by linarith
  have r := rk_sup_add_inf (G.Φ Y') (G.Ψ a Y)
  rw [show G.Φ Y' ⊓ G.Ψ a Y = G.Ψ a Y' from le_antisymm ((inf_le_inf_left _ inf_le_right).trans (G.Ψ_eq h'.fin low z'.2).ge)
    (le_inf G.Ψ_le_Φ (inf_le_inf_right _ (G.Γ.mono l))), G.Φ.rk_eq] at r
  simp only [u, u', C, show comass (0 : Z → ℝ) = 0 by simp [comass], ZeroMemClass.coe_zero, norm_zero, map_zero, Form.apply_zero, s.test.comass_add s'.test,
    ← G.rk_Ψ h'.fin low, G.rk_Ψ_eq h'.fin low z'.1, ← G.rk_Ψ h.fin (show a - mass ψ ≤ A by linarith), G.rk_Ψ_eq h.fin (show a - mass ψ ≤ A by linarith) z] at key
  field_simp at key
  linear_combination key + comass ξ * (A * r + G.rk_Ψ_eq h.fin low (safe h a (by linarith) (by linarith)).1 - G.rk_Ψ_eq h'.fin low z'.1)

theorem ht_twist_of (pos : φ = 0 ∨ 0 < m) (h : F.Safe M.x A a m Y) (f : F.Fin v Y) :
    A * G.sheaf.ht (v, φ) (G.Ψ a Y) = A * G.sheaf.ht (v, 0) (G.Ψ a Y) - 2 * (F.form Y).bil (Probe.mul M.x φ.1) v + rk Y * ‖φ.1‖ ^ 2 := by
  obtain rfl | pos := pos
  · simp
  have k := h.mono (a' := a) (m' := 0) (by linarith) (by linarith)
  have all {v} (f : F.Fin v Y) (φ) := form_eq _ (G.fin_Ψ (a := a) φ h.fin f (by linarith [k.le']) (by simpa using k.h0))
  have low := R.le_ht_twist g flat rounds pos (safe_of_neutral (Class.bot _) h.le h.le') h bot_le φ
  have up := R.ht_twist_le g flat rounds pos h f (-φ)
  have e := (G.sheaf.form (G.Ψ a Y)).parallelogram (v, 0) (0, φ)
  simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, zero_add, sub_zero, zero_sub, all f, all (F.fin_zero Y)] at e
  simp only [Lax.map_bot, bot_sup_eq, rk_bot, Submodule.coe_neg, map_neg, norm_neg, LinearMap.neg_apply] at low up
  exact le_antisymm (R.ht_twist_le g flat rounds pos h f φ) (by linear_combination up + 2 * low - A * e)

theorem ht_twist (room : Room φ.1 m) (h : F.Safe M.x A a m Y) (f : F.Fin v Y) :
    A * G.sheaf.ht (v, φ) (G.Ψ a Y) = A * G.sheaf.ht (v, 0) (G.Ψ a Y) - 2 * (F.form Y).bil (Probe.mul M.x φ.1) v + rk Y * ‖φ.1‖ ^ 2 :=
  let ⟨_, _, u⟩ := room.1
  R.ht_twist_of g flat rounds ((class_zero_or_mass_pos (u true).1 (u true).2.1).imp_right fun _ => by linarith [(u true).2.2.1]) h f

theorem cut {X : K.Sub κ} (emb : F.Embeds Y' Y X) (n : F.Neutral M.x Y') (fin : G.sheaf.Fin (v, 0) (G.Γ Y)) (s : c.spectrum.Divisor ψ) (e : c.spectrum.classOf ψ = φ)
    (lt : mass ψ < a) (l : a ≤ A) (b : ℝ) :
    let Ψ := G.Ψ (ι := ι)
    let a' := a - mass ψ
    let bound := ∫ z, ψ z * ((rk Y - rk Y') * max (a * Z.exp z + 2 * |φ.1.eval z| + b) 0 + F.form X (Probe.shift z M.x + v))
    A * ((G.sheaf.ht (v, 0) (Ψ a Y') - G.sheaf.ht (v, 0) (Ψ a Y) + b * (rk (Ψ a Y) - rk (Ψ a Y'))) -
      (G.sheaf.ht (v, φ) (Ψ a' Y') - G.sheaf.ht (v, φ) (Ψ a' Y) + (b - comass ψ) * (rk (Ψ a' Y) - rk (Ψ a' Y')))) ≤ bound ∧
    A * (G.sheaf.h0 (v, 0) (Ψ a Y') (Ψ a Y) b - G.sheaf.h0 (v, φ) (Ψ a' Y') (Ψ a' Y) (b - comass ψ)) ≤ bound := by
  have hA := G.pos
  have μ := s.profile.mass_nonneg
  have := finite_graphs s
  let C : Setting M 𝒰 N A := ⟨a, v, B, flat, rounds, hA, by linarith, l⟩
  let u : C.Slice := ⟨ψ, φ, a - mass ψ, s, e, sub_add_cancel .., by linarith⟩
  have le : Y' ≤ Y := let ⟨_, _, _, _, _, _, _, h, _⟩ := emb.out; h ▸ le_sup_right
  obtain ⟨E, t, f, best⟩ := g.exists_best Y
  have best := best.mono (B' := .univ) fun p _ => (emb.fin p).2.1
  obtain ⟨E', sub, t', f', best'⟩ := g.exists_best_le t f best le fun p _ => (emb.fin p).1
  have fx := (emb.fin M.x).1
  have zero {a} (p : 0 ≤ a) (l : a ≤ A) : F.h1 M.x ⊥ Y' a = 0 := by simpa using (safe_of_neutral (A := A) (m := 0) n p (by linarith)).h1
  have rank {a} (p : 0 ≤ a) (l : a ≤ A) : A * rk (G.Ψ a Y') = a * rk Y' := by rw [G.rk_Ψ_eq fx l (zero p l), ht_of_neutral _ n, sub_zero]
  have height {a} (p : 0 ≤ a) (l : a ≤ A) : A * G.sheaf.ht (v, 0) (G.Ψ a Y') = a * F.form Y' v := by
    simpa [← G.Ψ_sup_eq le_rfl p l fx (zero le_rfl hA.le), G.T_of_nonpos le_rfl, form_eq _ (emb.fin v).1] using G.ht_layer le_rfl p l (emb.fin v).1
  have count {a} (p : 0 ≤ a) (l : a ≤ A) := (G.rk_Ψ fx l).symm.trans (rank p l) ▸ Setting.tendsto_count g t' f' (best'.best (x := M.x) trivial) a
  have l' : a - mass ψ ≤ A := by linarith
  have cuts := C.start.cuts (t' := u) s (zero_add _).symm f' f sub best' best (fun _ => trivial) t'.tendsto_rk t.tendsto_rk
    (by convert count C.nonneg l using 2; simp only [C, u]; ring) (count u.nonneg l') (fun _ => g.mean_embeds s emb t' t f' f sub best M.x v) b
  have fY (φ a) := G.fin_Ψ_twist φ (G.fin_Ψ_of_Γ fin a)
  have fY' (φ a) := G.fin_Ψ_of_Γ (G.Γ_eq_Φ n ▸ G.fin_Φ φ (emb.fin v).1) a
  have q (φ a) : G.sheaf.IsBundleQuotientAlong (v, φ) (G.Ψ a Y') (G.Ψ a Y) := ⟨fY' φ a, fY φ a, inf_le_inf_right _ (G.Γ.mono le)⟩
  have k₁ := C.loss_le g R u t t f' f f (best.best trivial) (best.best trivial) sub ⟨fY .., fY .., le_rfl⟩ ⟨fY .., fY .., le_rfl⟩ cuts
  have k₂ := C.loss_le g R u t' t f' f' f (best'.best trivial) (best.best trivial) le_rfl (q ..) (q ..) cuts
  have twist := R.ht_twist_of g flat rounds ((class_zero_or_mass_pos s e).imp_right fun h => lt_min h (sub_pos.2 lt))
    (safe_of_neutral (a := a - mass ψ) n (min_le_right ..) (by linarith [min_le_left (mass ψ) (a - mass ψ)])) (emb.fin v).1
  have i : Integrable (fun z => max (a * Z.exp z + 2 * |φ.1.eval z| + b) 0) (graphs ψ) := by
    simpa [Zeros.Spectrum.N.eval] using (((integrable_affine s a 0 0).fun_add (integrable_affine s 0 φ.1 0).abs).fun_add (integrable_const b)).pos_part
  have bound (ξ) (h : ∀ z, layerSlope c a ξ z ≤ a * Z.exp z + 2 * |φ.1.eval z|) := mul_le_mul_of_nonneg_right (integral_mono (f := fun z => max (layerSlope c a ξ z + b) 0)
    ((integrable_affine s ..).fun_add (integrable_const b)).pos_part i fun z => max_le_max (add_le_add (h z) le_rfl) le_rfl) (sub_nonneg.2 (rk_mono le))
  have b₀ := bound 0 fun z => by simp [layerSlope, mass, comass, Zeros.Spectrum.N.eval]
  have b₁ := bound ψ fun z => by rw [layerSlope, e]; linarith [le_abs_self (φ.1.eval z), s.profile.comass_nonneg, mul_nonneg μ (Z.exp_pos z).le]
  have mean : (∫ z, layerSlope c a 0 z + b ∂graphs ψ) + ∫ z, layerSlope c a ψ z + b ∂graphs ψ = 2 * ((a - mass ψ) * comass ψ + ‖φ.1‖ ^ 2 + b * mass ψ) := by
    simp only [layerSlope, add_assoc _ (-_) b, integral_affine s, e, real_inner_self_eq_norm_sq, Zeros.Spectrum.classOf_zero, inner_zero_left,
      show comass (0 : Z → ℝ) = 0 by simp [comass], show mass (0 : Z → ℝ) = 0 by simp [mass]]; ring
  simp only [u, C, FlatSheaf.h0_self _ (fY ..), le_div_iff₀' hA, integral_form s (F.form Y'), form_eq _ fx, ht_of_neutral _ n, e] at k₁ k₂
  simp only [← integral_graphs s, integral_add (i.const_mul _) (integrable_form s ..), integral_const_mul]
  have r₀ := rank (a := a) C.nonneg l
  have r₁ := rank (a := a - mass ψ) u.nonneg l'
  have h₀ := height (a := a) C.nonneg l
  have h₁ := height (a := a - mass ψ) u.nonneg l'
  exact ⟨by linear_combination k₁ + (b₀ + b₁) / 2 + rk Y' / 2 * mean + h₀ - h₁ - twist - b * r₀ + (b - comass ψ) * r₁,
    by linear_combination k₂ + (b₀ + b₁) / 2 + rk Y' / 2 * mean + h₀ - h₁ - twist - b * r₀ + (b - comass ψ) * r₁⟩

end Master.Realises
end GaussianFoundations.Points.Construction.Flat
