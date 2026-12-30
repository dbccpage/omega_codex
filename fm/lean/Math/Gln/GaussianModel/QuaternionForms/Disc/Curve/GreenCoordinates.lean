import Gln.GaussianModel.QuaternionForms.Disc.Curve.Variety
import Gln.GaussianModel.QuaternionForms.Disc.GreenMeasure.Theorems
import Gln.GaussianModel.QuaternionForms.Disc.Equation.Theorems

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal PowerSeries

variable {F D B B' R R' ι : Type} [VField F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing B] [NRing B'] [NRing R] [NRing R']
  {c : Const F →ᵣ B} {c' : Const F →ᵣ B'} {d : Const F →ᵣ R} {d' : Const F →ᵣ R'} {y : Pt B} {s s' : ℝ}

private theorem exists_subst [Fintype ι] (T : SeriesSpace F) (Z : Variety B R ι) (alg : ∀ a, Z.alg (c a) = d a) {x w : Point d} {i : ι} {g : 𝔖}
    {z : Frame} {ρ : Act (𝒪 F) (MvPowerSeries ι B)} (h : g • T.act ⫫ ρ)
    (hx : ∀ a, a ⫫ z → Z.act (x a) = Series.inVar i (c.series ((g • T.act) a))) (hw : ∀ a, a ⫫ z → Z.act (w a) = ρ a) :
    ∃ (u : Frame) (g : 𝔖), (∀ a : Pair F, a ⫫ u → a ⫫ Z.act ∧ g • a ⫫ T.frames) ∧
      ∀ a, Z.act (x.pair w (fresh u 0 a)) = ρ.subst (.punit i) (g⁻¹ • T.pair (g • fresh u 0 a)) := by
  have const {a : Const F} (k : a ⫫ ρ) : ρ (𝒪.ofConst F a) = .C (c a) :=
    Act.agrees_of_apart (ρ := ρ.comp (𝒪.ofConst F).toAct) (τ := ((Series.constHom ι B).comp c).toAct) (z, Z.act) (fun a k => by
      obtain ⟨k, l⟩ := apart_prod.1 k
      simpa [← alg, Z.act_alg (c.apart l)] using (hw (𝒪.ofConst F a) (by apart)).symm) (by apart) (by apart)
  obtain ⟨u, -, l⟩ := (apart_unit (z := (z, Z.act, ρ, g • T.frames))).exists_frame
  have off {α : Type} [MulAction 𝔖 α] {a : α} (k : a ⫫ u) : a ⫫ z ∧ a ⫫ Z.act ∧ a ⫫ ρ ∧ g⁻¹ • a ⫫ T.frames := by
    rw [← smul_apart_smul (g := g) (y := T.frames), smul_inv_smul]
    simpa using (l.apart (Frame.apart_iff.1 k.symm) disjoint_compl_right).symm
  refine ⟨u, g⁻¹, fun a k => ⟨(off k).2.1, (off k).2.2.2⟩, fun a => ?_⟩
  rw [inv_inv, ← Act.smul_apply]
  have : ρ.Unital := ⟨by simp [← hw]⟩
  have : (g • T.pair).Unital := ⟨by simp [Act.smul_apply]⟩
  let Q := ((Z.act.comp (x.pair w).toAct).toRingHom.eqLocus ((ρ.subst (.punit i)).comp (g • T.pair)).toRingHom).comap (freshHom u 0)
  have var (j a) : ConfigurationRing.var F j a ∈ Q := by
    change Z.act (x.pair w (fresh u 0 _)) = ρ.subst _ (g • T.pair (g⁻¹ • fresh u 0 _))
    rw [← map_fresh, ← map_smul (ConfigurationRing.var F j).hom]
    obtain ⟨k, -, r, f⟩ := off (fresh_apart u 0 a)
    generalize fresh u 0 a = a at *
    replace f := (f.symm.apply 0).symm
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [T.pair_fst f, T.actOver_apply, ← map_smul, ← Act.smul_apply, ConfigurationRing.lift_var]
      refine (hx a k).trans (MvPowerSeries.ext fun n => ((Series.coeff_subst ..).trans (Finset.sum_congr rfl fun m _ => ?_)).trans
        (Series.coeff_subst ..).symm)
      exact congrArg _ (const (a := MvPowerSeries.coeff m ((g • T.act) a)) (by apart)).symm
    · rw [T.pair_snd f]; simp [hw a k]
  exact RTensor.mem (Q := Q) (fun a => show ConfigurationRing.base F _ a ∈ Q by simpa using var 0 (𝒪.ofConst F a)) var a

variable [VComplete F] {S : Scaling F D} (Δ : Disc S)

private theorem coord [Fintype ι] (Z : Variety B R ι) (alg : ∀ a, Z.alg (c a) = d a) {x w : Point d} {i : ι} {g : 𝔖}
    {z : Frame} {ρ : Act (𝒪 F) (MvPowerSeries ι B)} (h : g • Δ.act ⫫ ρ)
    (hx : ∀ a, a ⫫ z → Z.act (x a) = Series.inVar i (c.series ((g • Δ.act) a))) (hw : ∀ a, a ⫫ z → Z.act (w a) = ρ a)
    (t : ∀ p ∈ Z.space y, x.depthAt p ≠ 0 ∧ w.depthAt p ≠ 0) (P : Profile D) : Z.Coord y (Δ.GAt P x w) := by
  obtain ⟨A, -, step, inside, lim⟩ := P.exists_seq_inside
  choose f _ eqn using fun n => Δ.exists_eqn (step (2 * n)) ()
  refine (Variety.Coord.divisor (b := fun n => x.pair w (f n)) ⟨fun n => ?_, fun n p m => ?_⟩).congr fun p m => ?_
  · obtain ⟨u, g, off, e⟩ := exists_subst Δ.toSeriesSpace Z alg h hx hw
    obtain ⟨k, a⟩ := exists_apart_copy (f (n + 1)) (f n)
    obtain ⟨j, q⟩ := exists_fresh_eq u 0 (f n, k • f (n + 1))
    simp only [fresh_pair, Prod.smul_mk, Prod.mk.injEq] at q
    have o := off _ (q.1 ▸ fresh_apart u 0 _)
    have o' := off _ (q.2 ▸ fresh_apart u 0 _)
    obtain ⟨b, r⟩ : Z.act (x.pair w (fresh u 0 (f n))) ∣ Z.act (x.pair w (fresh u 0 (k • f (n + 1)))) := by
      simp only [e]
      simp only [q, smul_smul] at o o' ⊢
      exact map_dvd _ (map_dvd (MulSemiringAction.toRingHom 𝔖 _ g⁻¹) (mem_img.1 ((eqn n).spans _ o.2
        (Δ.anti (step _).le ((eqn (n + 1)).vanishes _ o'.2)))))
    refine ⟨j, j * k, ?_, ?_, ?_, fun E _ φ _ N => ⟨φ.series b, ?_⟩⟩ <;> simp only [mul_smul, ← map_smul (x.pair w)]
    · have := a.smul j; apart
    · exact NHom.apart _ o.1
    · exact NHom.apart _ o'.1
    · rw [← q.1, ← q.2, r]; simp
  · have k := Δ.G_le_v (x := x.map p.hom) (y := w.map p.hom) (eqn (n + 1)).vanishes
    have l := Δ.within_of_spans (x := x.map p.hom) (y := w.map p.hom) (eqn n).spans (step _) (t p m).1 (t p m).2
    rw [show (x.map p.hom).pair (w.map p.hom) = p.hom.comp (x.pair w) by ext i <;> [simp; fin_cases i <;> simp]] at k l
    by_cases e : Δ.G (A (2 * (n + 1))) (x.map p.hom) (w.map p.hom) = ∞
    · have : p (x.pair w (f (n + 1))) = 0 := by simpa [e] using k
      exact fun s => .inr (by simp [this])
    · exact .of_within (l e) ((EReal.coe_ennreal_toReal e).trans_le k)
  · have e (a) : p.len (x.pair w a) = len ((x.map p.hom).pair (w.map p.hom) a : p.Field) := by
      rw [show (x.map p.hom).pair (w.map p.hom) = p.hom.comp (x.pair w) by ext i <;> [simp; fin_cases i <;> simp]]; simp
    simp only [e, Δ.greenAt_eq_green_map]
    refine le_antisymm (iSup_le fun n => Δ.len_le_G (eqn n).spans (inside _) (t p m).1 (t p m).2) (le_of_forall_lt fun r l => ?_)
    obtain ⟨n, k⟩ := eventually_atTop.1 (lim.eventually (Profile.lowerSemicontinuous_lintegral _ P r l))
    exact (k (2 * n) (by omega)).trans_le (le_iSup_of_le n (Δ.G_le_len (eqn n).vanishes))

variable [HasConst B] [Fintype ι] (V : Vars c d ι) [y.IsAnchored] (P : Profile D)
set_option linter.unusedSectionVars false

theorem Disc.coord_GAt_var_extendedPoint (i) (z : Point c) : (Δ.variety V).Coord y (Δ.GAt P (V.var i) (V.old z)) := by
  have t {p} (m : p ∈ (Δ.variety V).space y) : (V.var i).depthAt p ≠ 0 ∧ (V.old z).depthAt p = z.depthAt y := by
    obtain ⟨rfl, k⟩ := V.mem_space.1 (by simpa using m)
    exact ⟨(k i).ne', (z.depthAt_comap ..).symm⟩
  by_cases n : z.depthAt y = 0
  · exact Variety.Coord.zero.congr fun p m => by
      rw [Δ.greenAt_eq_green_map, PreDisc.G, Δ.green_of_depth (.inr ((t m).2.trans n)), lintegral_zero_measure]
  obtain ⟨g, u, -, e⟩ := (Δ.isPower V).act
  obtain ⟨w, -, l⟩ := (apart_unit (z := (u, (Δ.variety V).act))).exists_frame
  have off {a : 𝒪 F} (k : a ⫫ w) := apart_prod.1 (l.apart (Frame.apart_iff.1 k.symm) disjoint_compl_right).symm
  exact coord Δ _ (by simp) (ρ := ((Series.constHom ι B).comp z.hom).toAct) (by apart) (fun a k => e i a (off k).1)
    (fun a k => by simpa using (Δ.variety V).act_alg (z.hom.apart (off k).2)) (fun p m => ⟨(t m).1, (t m).2 ▸ n⟩) P

theorem Disc.coord_var {i j} (h : i ≠ j) : (Δ.variety V).Coord y (Δ.GAt P (V.var i) (V.var j)) := by
  obtain ⟨g, u, k, e⟩ := (Δ.isPower V).act
  have : g i • Δ.act ⫫ g j • Δ.act := k h
  refine coord Δ _ (by simp) (ρ := ((Series.inVarHom j).comp c.series).toAct.comp (g j • Δ.act)) (by apart) (e i) (e j) (fun p m => ?_) P
  rw [Δ.variety_space] at m
  exact ⟨(m.2 i).ne', (m.2 j).ne'⟩

end QuaternionForms
