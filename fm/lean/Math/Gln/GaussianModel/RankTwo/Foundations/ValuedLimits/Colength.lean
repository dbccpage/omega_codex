import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Determinant
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.IntegralImage

noncomputable section
namespace RankTwoForms.Prevaluation
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Topology Maass.Reduction.ValuationRanks.Valuations
open Filter hiding mem_bot mem_top mem_map mem_comap mem_sup map comap ker map_mono comap_mono
open Maass.Adic (Scalars)
open MeasureTheory
open Set (Iic Ioi)

theorem ae_eq_of_interlace {f g : ℝ → ℝ} (m : Monotone f) (h : ∀ ⦃s t⦄, s < t → f s ≤ g t ∧ g s ≤ f t) : ∀ᵐ s, g s = f s :=
  (m.countable_not_continuousAt.ae_notMem volume).mono fun s c =>
    have c : ContinuousAt f s := not_not.1 c
    le_antisymm (ge_of_tendsto (x := 𝓝[>] s) (c.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun _ l => (h l).2))
      (le_of_tendsto (x := 𝓝[<] s) (c.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun _ l => (h l).1))

variable {L : Lin} [Tensor L] {ι : Type} [Finite ι] {s t : ℝ} (ϖ : Prevaluation L) {a b : L.Map ι ι} {τ : L.Map Unit Unit}

def colen (a : L.Map ι ι) : ℝ := ∫ s in Ioi 0, (Nat.card ι - ϖ.r s a)

theorem exists_bounded (i : ϖ.Integral τ) (h : 1 ≤ ϖ.r t τ) : (∃ σ ∈ ϖ.bounded, σ.1 = τ) ∧ ϖ.len τ = ϖ.colen τ := by
  have s := τ.surjective_iff.2 (eq_of_le_of_rk_le le_top (by simpa using h.trans (ϖ.r_le_rk ..)))
  obtain ⟨σ, rfl⟩ := Lin.Map.isUnit_iff.2 ⟨(τ.injective_iff_surjective rfl).2 s, s⟩
  have lo := (ϖ.r_at_zero _).trans_le i
  have m : σ ∈ ϖ.bounded := ⟨0, t, lo, by linarith [ϖ.r_add_inv_le σ t]⟩
  have := isProbability m
  refine ⟨⟨σ, m, rfl⟩, ((Bounded.of_mem m).integrable.integral_eq_integral_meas_lt ?_).trans (setIntegral_congr_ae measurableSet_Ioi ?_)⟩
  · exact (ae_const_le_iff_forall_lt_measure_zero _ (0 : ℝ)).2 fun t l => by simpa [ae_iff] using ae_lt lo l
  · exact (ae_eq_of_interlace (ϖ.monotone_r _) (ϖ.hasLaw lo)).mono fun s e _ => by
      rw [← e, Nat.card_unique, Nat.cast_one, ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]; rfl

variable [Complete L]

theorem r_diag_le {d : L.Map Unit Unit} (i : Indep a.graph d.graph) (h : ϖ.Integral d) (s) : ϖ.r s ((diag ι d).comp a) ≤ ϖ.r s a * rk d.range := by
  obtain ⟨c, j, k⟩ := ϖ.exists_smith_indep i s
  have j : (GaussianFoundations.Apart d.graph).HasMap (a.comp (c.comp a)) := .comp i (.comp j i)
  rw [← k.rk_eq, ← rk_inf_pow (Indep.symm (Class.HasMap.image (P := GaussianFoundations.Apart _) (Indep.symm (j.image (Class.top _))) (Class.top _))),
    show (diag ι d).comp a = (diag ι d).comp (a.comp (c.comp a)) + (diag ι d).comp (a.comp (1 - c.comp a)) by simp [← Lin.Map.comp_add]]
  grw [ϖ.r_add, ϖ.r_le_rk, ϖ.r_comp_left _ (pol_diag h).le, k.rest, add_zero]
  exact rk_mono (Lin.Map.image_le_iff.2 fun u _ => Lin.Map.mem_preimage.2 (mem_inf.2 ⟨Lin.Map.mem_image.2 ⟨_, mem_top, apply_diag j u⟩,
    mem_pow.2 fun i => Lin.Map.mem_image.2 ⟨fun _ => a (c (a u)) i, mem_top, by simp [diag_apply]⟩⟩))

variable (ι) in
theorem exists_pack [Nonempty ι] : ∃ (g : L.Map ι Unit) (j : L.Map Unit ι) (d : L.Map Unit Unit), ϖ.Integral g ∧ ϖ.Integral j ∧ ϖ.Integral d ∧
    (∀ u, d (d u) = d u) ∧ rk d.range = (Nat.card ι : ℝ)⁻¹ ∧ (∀ u, g (j u) = u) ∧ ∀ u, j (g u) = diag ι d u := by
  obtain ⟨Φ, p, n⟩ := ϖ.constants.rich.packings ι
  obtain ⟨C, c, i⟩ := ϖ.constants.rich.exists_isCompl (ϖ.constants.old (packBase Φ))
  have m := hasMap_projAlong i (Class.packBase _ n) c
  have k : ϖ.IsProj (packBase Φ) (projAlong i) := ⟨Integral.of_const m, by simp, by simp⟩
  generalize projAlong i = d at m k
  let j := Lin.Map.ofGraph Φ.relSymm (top_unique fun y _ => mem_map_fst.2 ((p.packs.target y).imp fun _ => rel_relSymm.2))
    (le_bot_iff.1 fun x m => mem_bot.2 ((p.packs.zero_iff (rel_relSymm.1 (mem_comap_inr.1 m))).2 rfl))
  let g := Lin.Map.ofGraph (Φ.relComp (diag ι d).graph) (top_unique fun x _ => mem_map_fst.2
    (((p.packs.source (diag ι d x)).2 (mem_pow.2 fun i => by simpa [diag_apply] using k.mem _)).imp fun _ m => by simpa))
    (le_bot_iff.1 fun x m => mem_bot.2 ((p.packs.zero_iff (show Φ.Rel 0 x by simpa using mem_comap_inr.1 m)).1 rfl))
  have eg (x y) : g x = y ↔ Φ.Rel (diag ι d x) y := by rw [← Lin.Map.rel_graph]; simp [g]
  have ej (x y) : j y = x ↔ Φ.Rel x y := by rw [← Lin.Map.rel_graph]; simp [j]
  refine ⟨g, j, d, .of_const (by simpa [g, Class.HasMap] using Class.relComp _ n (hasMap_diag m)), .of_const (by simpa [j, Class.HasMap] using Class.relSymm _ n),
    k.pol, fun _ => k.fix (k.mem _), k.range ▸ p.rk_base, fun u => (eg ..).2 ?_, fun u => (ej ..).2 ((eg ..).1 rfl)⟩
  have r := (ej _ u).1 rfl
  convert r using 1; ext i; simp [diag_apply, k.fix (mem_pow.1 ((p.packs.source _).1 ⟨_, r⟩) i)]

theorem colen_comp (ha : ϖ.Integral a) (hb : ϖ.Integral b) (h : Nat.card ι ≤ ϖ.r t (a.comp b)) : ϖ.colen (a.comp b) = ϖ.colen a + ϖ.colen b := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · simp [colen, fun s (a : L.Map ι ι) => show ϖ.r s a = 0 from le_antisymm (by simpa using ϖ.r_le_card s a) (by simp)]
  obtain ⟨g, j, d, hg, hj, hd, dd, r, gj, jg⟩ := ϖ.exists_pack ι
  have n : (0 : ℝ) < Nat.card ι := mod_cast Nat.card_pos
  wlog i : Indep a.graph d.graph ∧ Indep b.graph d.graph generalizing a b
  · obtain ⟨S, c, o⟩ := exists_on d.graph; obtain ⟨p, o'⟩ := exists_on_compl c (a.graph.prod b.graph)
    simp only [Lax.map_prod, Reduction.ValuationRanks.Valuations.mem_prod_iff, Hom.map_graph] at o'
    simpa only [colen, ← Hom.onMap_comp, r_perm] using this ((ϖ.integral_perm p).2 ha) ((ϖ.integral_perm p).2 hb)
      (by rwa [← Hom.onMap_comp, r_perm]) ⟨Indep.symm ⟨S, o, o'.1⟩, Indep.symm ⟨S, o, o'.2⟩⟩
  have key {a : L.Map ι ι} (ha : ϖ.Integral a) (i : Indep a.graph d.graph) (h : Nat.card ι ≤ ϖ.r t a) :
      (∃ σ ∈ ϖ.bounded, σ.1 = g.comp (a.comp j)) ∧ ϖ.len (g.comp (a.comp j)) = ϖ.colen a / Nat.card ι := by
    have e (s) : ϖ.r s (g.comp (a.comp j)) = ϖ.r s ((diag ι d).comp a) := le_antisymm
      (le_of_eq_of_le (by congr 1; ext1; simp [← jg, gj]) ((ϖ.r_comp_left s hg).trans (ϖ.r_comp_right s hj)))
      (le_of_eq_of_le (by congr 1; ext1 u; simp only [Lin.Map.comp_apply]; rw [jg u, apply_diag i, ← jg, gj]) ((ϖ.r_comp_left s hj).trans (ϖ.r_comp_right s hg)))
    have k ⦃s t : ℝ⦄ (l : s < t) : ϖ.r s a / Nat.card ι ≤ ϖ.r t (g.comp (a.comp j)) ∧ ϖ.r s (g.comp (a.comp j)) ≤ ϖ.r t a / Nat.card ι := by
      simp only [e, div_eq_mul_inv, ← r]
      exact ⟨by grw [← ϖ.r_proj hd dd (sub_pos.2 l), ϖ.le_r_tens i, sub_add_cancel], (ϖ.r_mono _ l.le).trans (ϖ.r_diag_le i hd t)⟩
    refine (ϖ.exists_bounded (hg.comp (ha.comp hj)) (((one_le_div n).2 h).trans (k (lt_add_one t)).1)).imp_right fun e => ?_
    rw [e, colen, colen, ← integral_div]
    exact setIntegral_congr_ae measurableSet_Ioi ((ae_eq_of_interlace ((ϖ.monotone_r a).div_const n.le) k).mono fun s e _ => by
      rw [e, sub_div, div_self n.ne']; simp)
  obtain ⟨⟨σ, x, eσ⟩, p⟩ := key ha i.1 (h.trans (ϖ.r_comp_right t hb))
  obtain ⟨⟨τ, y, eτ⟩, q⟩ := key hb i.2 (h.trans (ϖ.r_comp_left t ha))
  rw [← div_left_inj' n.ne', add_div, ← p, ← q, ← (key (ha.comp hb) (Class.HasMap.comp (P := GaussianFoundations.Apart _) i.1 i.2) h).2, ← eσ, ← eτ, ← len_mul x y]
  congr 1; ext1 u
  simp only [Units.val_mul, eσ, eτ, Lin.Map.mul_apply, Lin.Map.comp_apply]; rw [jg, ← apply_diag i.2, ← jg, gj]

end RankTwoForms.Prevaluation
