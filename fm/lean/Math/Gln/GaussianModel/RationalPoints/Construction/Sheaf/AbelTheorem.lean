import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Evaluation

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Rules Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {c : Curve L Z}
  {V : Vars c} {F : Axis c} {D D' : Axis c → Z → ℝ} {A A' B B' X X' Y Y' : L.Sub ι} {R ψ : Z → ℝ} {r s t : ℝ}

namespace Vars

structure Shifted (s t : ℝ) (A' A B' B : L.Sub ι) : Prop where
  bdl : Bdl A ↔ Bdl B
  subq : GaussianFoundations.IsSubbundlePair A' A ↔ GaussianFoundations.IsSubbundlePair B' B
  deg : Bdl A → s * rk A - ht A = t * rk B - ht B
  h0_bot (a) : GaussianFoundations.h0 ⊥ A (a + s) = GaussianFoundations.h0 ⊥ B (a + t)
  h0 : GaussianFoundations.IsSubbundlePair A' A → ∀ a, GaussianFoundations.h0 A' A (a + s) = GaussianFoundations.h0 B' B (a + t)

theorem Shifted.refl : Shifted s s A' A A' A := ⟨.rfl, .rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Shifted.symm (h : Shifted s t A' A B' B) : Shifted t s B' B A' A :=
  ⟨h.1.symm, h.2.symm, fun b => (h.3 (h.1.2 b)).symm, fun a => (h.4 a).symm, fun q a => (h.5 (h.2.2 q) a).symm⟩

theorem Shifted.trans (h : Shifted s t A' A B' B) (k : Shifted t r B' B X' X) : Shifted s r A' A X' X :=
  ⟨h.1.trans k.1, h.2.trans k.2, fun b => (h.3 b).trans (k.3 (h.1.1 b)), fun a => (h.4 a).trans (k.4 a), fun q a => (h.5 q a).trans (k.5 (h.2.1 q) a)⟩

theorem map_slopes_eq (p : GaussianFoundations.IsSubbundlePair A' A) (q : GaussianFoundations.IsSubbundlePair B' B) (h : ∀ a, GaussianFoundations.h0 A' A (a + s) = GaussianFoundations.h0 B' B (a + t)) :
    (GaussianFoundations.slopes A' A).map (· + s) = (GaussianFoundations.slopes B' B).map (· + t) := by
  have e := measurableEmbedding_addRight (t - s)
  rw [GaussianFoundations.slopes_eq p (m := (GaussianFoundations.slopes B' B).map (· + (t - s))) (e.integrable_map_iff.2 ((integrable_slopes q).add (integrable_const _))) fun a => ?_,
    Measure.map_map (by fun_prop) (by fun_prop)]
  · congr 1; ext; simp [add_assoc]
  · rw [e.integral_map, ← sub_add_cancel a s, h, h0_eq_integral q]; congr! 3; ring

theorem h1_eq_map (p : GaussianFoundations.IsSubbundlePair A' A) (a s : ℝ) : GaussianFoundations.h1 A' A (a + s) = ∫ x, max (-x - a) 0 ∂(GaussianFoundations.slopes A' A).map (· + s) := by
  rw [(measurableEmbedding_addRight s).integral_map, h1_eq_integral p]; congr! 3; ring

theorem Fits.update (f : V.Fits D) (s : Smooth ψ) (l : F ∈ V.axes → V.w F + mass ψ < F.width) : V.Fits (Function.update D F ψ) := by
  constructor <;> intro G m <;> obtain rfl | e := eq_or_ne G F <;> simp [*, f.smooth m, f.lt m]

variable [c.Spectral] [c.spectrum.Growth]

section
variable (h' : V.Mov Y') (h : V.Mov Y) (l' : Y' ≤ Y) (l : Y ≤ V.amb.pow ι)
include h' h l' l

local notation "Same" D:max D':max => Shifted (V.ν D) (V.ν D') (V.ev D Y') (V.ev D Y) (V.ev D' Y') (V.ev D' Y)

theorem shifted_principal (f : V.Fits D) (m : F ∈ V.axes) (s : Smooth R) (p : c.spectrum.Principal R) (room : V.w F + mass (D F) + mass R < F.width) :
    Same (Function.update D F (D F + R)) D := by
  rw [← f.wide_w m] at room
  have k := f.wide.fits_zero.update s fun _ => room
  have e : Function.update D F (D F + R) = D + Function.update (0 : Axis c → Z → ℝ) F R := by ext1 G; by_cases e : G = F <;> simp [e]
  have ν : V.ν (Function.update D F (D F + R)) = V.ν D + comass R := by
    rw [Vars.ν, Vars.ν, ← Finset.add_sum_erase _ _ m, ← Finset.add_sum_erase _ _ m, Function.update_self, (f.profile m).comass_add s.profile, add_right_comm]
    congr! 3 with G n; rw [Function.update_of_ne (Finset.ne_of_mem_erase n)]
  have abel {X : L.Sub ι} (h : V.Mov X) (l : X ≤ V.amb.pow ι) : Matched F F R (f.wide.w F) (V.ev (Function.update D F (D F + R)) X) (V.ev D X) := by
    simpa only [Function.update_self, f.ev_ev k h, e] using k.matched m (by simp +contextual) (f.moving_eval h) ((f.ev_le h l).trans (pow_mono (ambient_le_T m)))
  have a := abel h l; have a' := abel h' (l'.trans l); have w := (f.wide.lt m).le
  have b := a.bundle_iff_of_matched s p room.le w; have b' := a'.bundle_iff_of_matched s p room.le w
  rw [ν]
  refine ⟨b, ⟨fun q => ⟨b'.1 q.1, b.1 q.2, PHom.mono _ h' h l'⟩, fun q => ⟨b'.2 q.1, b.2 q.2, PHom.mono _ h' h l'⟩⟩, fun q => ?_, fun t => ?_, fun q t => ?_⟩
  · rw [mul_left_cancel₀ F.width_pos.ne' (a.ht_eq s p room.le w (b.1 q)), PartialRankEmbedding.rk_eq _ h, PartialRankEmbedding.rk_eq _ h]; ring
  · exact add_assoc t .. ▸ mul_left_cancel₀ F.width_pos.ne' (a.h0_bot_eq s p room.le w _)
  · exact add_assoc t .. ▸ mul_left_cancel₀ F.width_pos.ne' (a'.h0_eq s p room.le w a ⟨b'.1 q.1, b.1 q.2, PHom.mono _ h' h l'⟩ _)

theorem shifted_update (f : V.Fits D) (m : F ∈ V.axes) (s : Smooth ψ) (p : c.spectrum.Principal (ψ - D F)) (room : V.w F + mass ψ < F.width) :
    Same (Function.update D F ψ) D := by
  obtain ⟨R, r, q, large⟩ := c.spectrum.exists_principal_ge (s.test.sub (f.smooth m).test)
  have r' : Smooth (R - (ψ - D F)) := ⟨r.test.sub (s.test.sub (f.smooth m).test), fun z => sub_nonneg.2 (le_of_abs_le (large z))⟩
  have small {ε : ℝ} (p : 0 < ε) := (tendsto_const_div_atTop_nhds_zero_nat (mass R)).eventually_lt_const p
  obtain ⟨n, pos, a, b⟩ := ((eventually_gt_atTop 0).and <| (small (sub_pos.2 room)).and (small (sub_pos.2 (f.lt m)))).exists
  let φ (j : ℕ) := (1 - j / n : ℝ) • D F + (j / n : ℝ) • ψ
  have inv : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  have ok {j} (l : j ≤ n) : Smooth (φ j) ∧ V.w F + mass (φ j) + mass ((n : ℝ)⁻¹ • R) < F.width := by
    have t : (0 : ℝ) ≤ j / n := by positivity
    have t' : (0 : ℝ) ≤ 1 - j / n := sub_nonneg.2 (div_le_one_of_le₀ (by simpa) n.cast_nonneg)
    refine ⟨((f.smooth m).smul t').add (s.smul t), ?_⟩
    rw [((f.smooth m).smul t').profile.mass_add (s.smul t).profile, mass_smul, mass_smul, mass_smul, inv_mul_eq_div]
    rcases le_total (mass ψ) (mass (D F)) with _ | _ <;> nlinarith
  have fits {j} (l : j ≤ n) := f.update (F := F) (ok l).1 fun _ => by linarith [(ok l).2, (r.smul inv).profile.mass_nonneg]
  suffices ∀ j ≤ n, Same (Function.update D F (φ j)) D by simpa [φ, pos.ne'] using this n le_rfl
  intro j k
  induction j with
  | zero => simpa [φ] using Shifted.refl
  | succ j ih =>
    have k' := Nat.le_of_succ_le k
    have e : φ (j + 1) + (n : ℝ)⁻¹ • (R - (ψ - D F)) = φ j + (n : ℝ)⁻¹ • R := by ext; simp [φ]; ring
    have u := shifted_principal h' h l' l (fits k') m (r.smul inv) (q.smul _) (by simpa only [Function.update_self] using (ok k').2)
    have v := shifted_principal h' h l' l (fits k) m (r'.smul inv) ((q.sub p).smul _) (by
      rw [Function.update_self, add_assoc, ← (ok k).1.profile.mass_add (r'.smul inv).profile, e, (ok k').1.profile.mass_add (r.smul inv).profile]
      linarith [(ok k').2])
    simp only [Function.update_self, Function.update_idem, e] at u v
    exact v.symm.trans (u.trans (ih k'))

theorem Lifts.shifted {x} (d : V.Lifts x D) (d' : V.Lifts x D') : Same D D' := by
  have : Same (V.axes.piecewise D D') D' := by
    refine V.axes.induction_on' (motive := fun s => Same (s.piecewise D D') D') (by simpa using Shifted.refl) fun F s m _ n ih => .trans ?_ ih
    rw [Finset.piecewise_insert]
    refine shifted_update h' h l' l ?_ m (d.fits.smooth m) ?_ (d.lt m)
    · constructor <;> intro G m <;> by_cases n : G ∈ s <;> simp [n, d.fits.smooth m, d'.fits.smooth m, d.lt m, d'.lt m]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ n]
      exact ((d.divisor m).fin.sub (d'.divisor m).fin).principal (by
        rw [Zeros.Spectrum.classOf_sub (d.divisor m).fin (d'.divisor m).fin, d.classOf m, d'.classOf m, sub_self])
  rwa [ev_congr fun _ => Finset.piecewise_eq_of_mem V.axes D D', show V.ν (V.axes.piecewise D D') = V.ν D from
    Finset.sum_congr rfl (by simp +contextual)] at this

end

variable {x v : Axis c → c.spectrum.N}

theorem exists_lifts {η : ℝ} (x : Axis c → c.spectrum.N) (p : 0 < η) :
    ∃ D : Axis c → Z → ℝ, ∀ F, c.spectrum.Divisor (D F) ∧ c.spectrum.classOf (D F) = x F ∧ mass (D F) ≤ η ∧ (x F = 0 → D F = 0) := by
  refine Classical.skolem (p := fun F ψ => c.spectrum.Divisor ψ ∧ c.spectrum.classOf ψ = x F ∧ mass ψ ≤ η ∧ (x F = 0 → ψ = 0)) |>.1 fun F => ?_
  by_cases e : x F = 0
  · exact ⟨0, by simp [e, p.le]⟩
  · exact (Zeros.Spectrum.exists_divisor_high (x F) 0 p).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, (absurd · e)⟩

theorem exists_lifts_zero (V : Vars c) (x : Axis c → c.spectrum.N) : ∃ D, V.Lifts x D ∧ ∀ F, x F = 0 → D F = 0 := by
  obtain ⟨η, p, r⟩ := V.exists_room
  obtain ⟨D, h⟩ := exists_lifts x p
  exact ⟨D, ⟨fun _ => (h _).1, fun _ => (h _).2.1, fun {F} m => by linarith [r F m, (h F).2.2.1]⟩, fun F => (h F).2.2.2⟩

theorem lifts (V : Vars c) (x : Axis c → c.spectrum.N) : V.Lifts x (V.lift x) := Classical.epsilon_spec ((V.exists_lifts_zero x).imp fun _ => And.left)

theorem sh_of_fin (h : V.Fin x Y) : V.SubsheafClass Y := h.1
theorem moving_of_finite (h : V.Fin x Y) : V.Mov Y := h.2.1
theorem bundle_eval_of_finite (h : V.Fin x Y) : Bdl (V.ev (V.lift x) Y) := h.2.2
theorem subquotient_eval_lift (h : V.IsFiniteDegreeSubquotient x Y' Y) : GaussianFoundations.IsSubbundlePair (V.ev (V.lift x) Y') (V.ev (V.lift x) Y) := ⟨h.1.2.2, h.2.2.2, PHom.mono _ h.1.2.1 h.2.2.1 h.3⟩

namespace Lifts
variable (d : V.Lifts x D)
include d

theorem of_le {V' : Vars c} (l : V' ≤ V) : V'.Lifts x D := ⟨fun m => d.divisor (l m).1, fun m => d.classOf (l m).1, (d.fits.mono l).lt⟩

theorem same (h : V.IsFiniteDegreeSubquotient x Y' Y) : Shifted (V.ν (V.lift x)) (V.ν D) (V.ev (V.lift x) Y') (V.ev (V.lift x) Y) (V.ev D Y') (V.ev D Y) :=
  shifted h.1.2.1 h.2.2.1 h.3 h.4 (V.lifts x) d

theorem fin_iff (h : V.SubsheafClass Y) (l : Y ≤ V.amb.pow ι) : V.Fin x Y ↔ Bdl (V.ev D Y) :=
  .trans ⟨bundle_eval_of_finite, fun b => ⟨h, moving_of_subsheaf h, b⟩⟩ (shifted (Class.bot _) (moving_of_subsheaf h) bot_le l (V.lifts x) d).bdl

theorem deg_eq (h : V.Fin x Y) (l : Y ≤ V.amb.pow ι) : V.deg x Y = V.ν D * rk Y - ht (V.ev D Y) := by
  simpa only [PartialRankEmbedding.rk_eq _ (moving_of_finite h), deg] using (d.same ⟨h, h, le_rfl, l⟩).deg (bundle_eval_of_finite h)

theorem isFiniteDegreeSubquotient_eval (h : V.IsFiniteDegreeSubquotient x Y' Y) : GaussianFoundations.IsSubbundlePair (V.ev D Y') (V.ev D Y) := (d.same h).subq.1 (subquotient_eval_lift h)
theorem h0_eq (h : V.IsFiniteDegreeSubquotient x Y' Y) (a : ℝ) : V.h0 x Y' Y a = GaussianFoundations.h0 (V.ev D Y') (V.ev D Y) (a + V.ν D) := (d.same h).h0 (subquotient_eval_lift h) a

theorem slopes_eq (h : V.IsFiniteDegreeSubquotient x Y' Y) : V.slopes x Y' Y = (GaussianFoundations.slopes (V.ev D Y') (V.ev D Y)).map (· + V.ν D) :=
  map_slopes_eq (subquotient_eval_lift h) (d.isFiniteDegreeSubquotient_eval h) (d.h0_eq h)

theorem h1_eq (h : V.IsFiniteDegreeSubquotient x Y' Y) (a : ℝ) : V.h1 x Y' Y a = GaussianFoundations.h1 (V.ev D Y') (V.ev D Y) (a + V.ν D) := by
  rw [h1, h1_eq_map (subquotient_eval_lift h), h1_eq_map (d.isFiniteDegreeSubquotient_eval h), ← d.slopes_eq h, slopes]

theorem h0_bot_eq (h : V.SubsheafClass Y) (l : Y ≤ V.amb.pow ι) (a : ℝ) : V.h0 x ⊥ Y a = GaussianFoundations.h0 ⊥ (V.ev D Y) (a + V.ν D) := by
  simpa only [h0, PHom.map_bot] using (shifted (Class.bot _) (moving_of_subsheaf h) bot_le l (V.lifts x) d).h0_bot a

protected theorem shift (z : Z) : V.Lifts (fun F => (x F).shift z) fun F => Z.shift z (D F) :=
  ⟨fun m => (d.divisor m).shift z, fun m => by rw [Zeros.Spectrum.classOf_shift (d.divisor m).fin, d.classOf m], (d.fits.shift z).lt⟩

end Lifts
end Vars
end GaussianFoundations.Points.Construction
