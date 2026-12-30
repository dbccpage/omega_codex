import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Roof.Rescaling
import Gln.GaussianModel.MaassForms.Variety.Limit.VolumeSemicontinuity
import Gln.GaussianModel.MaassForms.Variety.RiemannRoch.LineBundles

namespace RankTwoForms.Hybrid.BallRoof
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology NS
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι} {P : ℕ → (I → ℕ) → Prop}

variable (𝓕) in
def slowUnitSequences : Filter (ℕ → I → ℕ) := 𝓕.slow.smallSets.comap .range

theorem eventually_slowUnitSequences {Q : (ℕ → I → ℕ) → Prop} : (∀ᶠ u in slowUnitSequences 𝓕, Q u) ↔ ∃ s ∈ 𝓕.slow, ∀ u, (∀ m, u m ∈ s) → Q u :=
  (𝓕.slow.hasBasis_smallSets.comap _).eventually_iff.trans (by simp [Set.range_subset_iff])

theorem slowUnitSequences_all (h : ∀ m, ∀ᶠ k in 𝓕.slow, P m k) : ∀ᶠ u in slowUnitSequences 𝓕, ∀ m, P m (u m) :=
  eventually_slowUnitSequences.2 ⟨_, eventually_countable_forall.2 h, fun _ h m => h m m⟩

theorem frequently_slowUnitSequences (h : ∀ m, ∃ᶠ k in 𝓕.slow, P m k) : ∃ᶠ u in slowUnitSequences 𝓕, ∀ m, P m (u m) := fun e => by
  obtain ⟨s, m, e⟩ := eventually_slowUnitSequences.1 e
  choose u p q using fun i => ((h i).and_eventually m).exists
  exact e u q p

theorem slowUnitSequences_diag {Q : (I → ℕ) → Prop} (h : ∀ᶠ k in 𝓕.slow, Q k) : ∀ᶠ u in slowUnitSequences 𝓕, ∀ᶠ j in 𝓕.slow, Q fun n => u (j n) n := by
  obtain ⟨f, t, h⟩ := eventually_slow.1 h
  filter_upwards [slowUnitSequences_all fun _ => slow_pos.and (slow_tendsto.and (slow_le t))] with u e
  filter_upwards [slow_tendsto, slow_of_eventually (.of_forall fun m => ((e m).2.1.eventually_ge_atTop m).and (e m).2.2)] with j t l
  exact h _ (fun n => (e _).1 n) (tendsto_atTop_mono' _ (l.mono fun _ => And.left) t) (l.mono fun _ => And.right)

variable [∀ n, Complete (Ω n)] [Nonempty ι] {ξ η : NS 𝓕} {X Y : ℕ → ∀ n, Sys (Ω n)}

theorem vol_diag_le {ζ : ℕ → NS 𝓕} (n : ∀ m, (ζ m).Nef) (t : Tendsto ζ atTop (𝓝 ξ)) : ∀ᶠ u in slowUnitSequences 𝓕, ∀ Z : ℕ → _,
    (∀ m, (𝓕.scale (u m)).Rational (Z m) ∧ cls (𝓕.scale (u m)) (Z m) ≤ rescale _ (u m) (ζ m)) → ∀ᶠ j in 𝓕.slow,
      letI 𝓖 := 𝓕.scale fun n => u (j n) n; (𝓖.Rational fun n => Z (j n) n) ∧ (cls 𝓖 fun n => Z (j n) n).vol ≤ ξ.vol := by
  filter_upwards [slowUnitSequences_all fun m => (n m).rescale.and ((vol_rescale (ζ m)).and (degree_rescale (ζ m)))] with u e Z z
  have (r : ℕ) := 𝓕.vol_diagonal (X := Z) (u := u) (a := fun i => degree i ξ + 1) (v := ξ.vol + 1 / (r + 1)) <| by
    filter_upwards [eventually_all.2 fun i => (((continuous_degree i).tendsto _).comp t).eventually_le_const (lt_add_one _),
      (tendsto_vol (.of_forall n) t).eventually_le_const (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := r)))] with m a v
    refine ⟨(z m).1, fun i => ?_, ?_⟩
    · rw [← Varieties.degree_cls (z m).1, ← degree_mk]; exact ((degree_mono i (z m).2).trans_eq ((e m).2.2 i)).trans (a i)
    · rw [← vol_mk]; exact (((nef_cls _).vol_mono (e m).1 (z m).2).trans_eq (e m).2.1).trans v
  filter_upwards [eventually_countable_forall.2 this] with j h
  exact ⟨(h 0).1, ge_of_tendsto' (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add ξ.vol) fun r => (vol_mk _).trans_le (h r).2.2⟩

theorem le_vol_diag (x : ∀ m, 𝓕.Rational (X m)) (t : Tendsto (fun m => cls 𝓕 (X m)) atTop (𝓝 ξ)) (p : 0 < ξ.vol) : ∀ᶠ u in slowUnitSequences 𝓕, ∀ᶠ j in 𝓕.slow,
    letI 𝓖 := 𝓕.scale fun n => u (j n) n; letI Z (n) := X (j n) n ^ u (j n) n; 𝓖.Rational Z ∧ ξ.vol ≤ (cls 𝓖 Z).vol := by
  filter_upwards [slowUnitSequences_all fun m => (Varieties.Growth.isLine (x m)).and ((rescale_cls (x m)).and (vol_rescale (cls 𝓕 (X m)))),
    vol_diag_le (fun _ => nef_cls _) t] with u e h
  have pos (r : ℕ) (_ : ι) : (0 : ℝ) < 1 / (r + 1) := by positivity
  have lt (r : ℕ) := sub_lt_self ξ.vol (Nat.one_div_pos_of_nat (n := r))
  have (r : ℕ) := slow_of_eventually (l := (𝓕.𝒰 : Filter I)) <| ((tendsto_vol (.of_forall fun _ => nef_cls _) t).eventually_const_lt (lt r)).mono fun m l =>
      (Varieties.Volume.tendsto_term_hull (e m).2.1.1.over (pos r) p.le).eventually_const_le (u := ξ.vol - 1 / (r + 1)) <| by
        refine lt_of_lt_of_le ?_ (Varieties.hull_le_hullAt (e m).2.1.1.over (pos r) p.le)
        rw [(e m).1.hull p.le, ← vol_mk, ← cls, (e m).2.1.2, (e m).2.2]; exact lt_min l (lt r)
  filter_upwards [eventually_countable_forall.2 this, h _ fun m => (e m).2.1.imp_right le_of_eq] with j l ⟨z, _⟩
  have o := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have := le_of_tendsto_of_tendsto' (o.const_sub ξ.vol) ((Varieties.tendsto_hullAt z.over p.le).comp
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_pi_nhds.2 fun _ => o, .of_forall pos⟩)) fun r => ge_of_tendsto (Varieties.Volume.tendsto_term_hull z.over (pos r) p.le) (l r)
  rw [sub_zero] at this
  have := (pow_le_pow_left₀ p.le this _).trans (Varieties.hull_pow_le z p.le)
  rw [← mul_pow_sub_one Fintype.card_ne_zero, Varieties.volume_eq_vol (.cls _), ← vol_mk] at this
  exact ⟨z, le_of_mul_le_mul_right this (by positivity)⟩

theorem vol_add_le (x : ξ.Nef) (y : η.Nef) (l : η.vol ≤ ξ.vol) {s : ℝ} (p : 0 ≤ s) : (η + s • η).vol ≤ (ξ + s • η).vol := by
  have v := y.vol_nonneg
  have e {s : ℝ} (p : 0 ≤ s) : (s • η).vol ^ (Fintype.card ι : ℝ)⁻¹ = s * η.vol ^ (Fintype.card ι : ℝ)⁻¹ := by
    rw [vol_smul, Real.mul_rpow (by positivity) v, Real.pow_rpow_inv_natCast p Fintype.card_ne_zero]
  refine (Real.rpow_le_rpow_iff (y.add (y.smul p)).vol_nonneg (x.add (y.smul p)).vol_nonneg (by positivity)).1 (le_trans ?_ (minkowski x (y.smul p)))
  rw [show η + s • η = (1 + s) • η by module, e p, e (by positivity), one_add_mul]
  gcongr

theorem cls_diag_of_pos (x : ∀ m, 𝓕.Rational (X m)) (t : Tendsto (fun m => cls 𝓕 (X m)) atTop (𝓝 ξ)) (p : 0 < ξ.vol) : ∀ᶠ u in slowUnitSequences 𝓕, ∀ᶠ j in 𝓕.slow,
    (cls (𝓕.scale fun n => u (j n) n) fun n => X (j n) n ^ u (j n) n) = rescale _ (fun n => u (j n) n) ξ := by
  have n : ξ.Nef := .of_tendsto t (by simp)
  have (q : ℕ × ℕ) := eventually_slowUnitSequences.1 <| (vol_diag_le (fun m => nef_cls (X m * X q.1 ^ q.2)) (ξ := ξ + (q.2 : ℝ) • cls 𝓕 (X q.1))
    (by simpa only [cls_mul (x _) ((x _).pow _), cls_pow (x _)] using t.add_const _)).and (slowUnitSequences_all fun m => rescale_cls ((x m).mul ((x q.1).pow q.2)))
  choose S mem h using this
  filter_upwards [slowUnitSequences_all (P := fun _ k => ∀ q, k ∈ S q) fun _ => eventually_countable_forall.2 mem, le_vol_diag x t p, slowUnitSequences_diag <| n.rescale.and <| (vol_rescale ξ).and <|
    (tendsto_rescale (fun _ => .cls _) t).and (eventually_countable_forall.2 fun m => rescale_cls (x m))] with u m lo d
  replace h q := h q u (m · q)
  filter_upwards [lo, d, eventually_countable_forall.2 fun q => (h q).1 _ fun m => ((h q).2 m).imp_right le_of_eq] with j ⟨z, lo⟩ ⟨n', v, t', e⟩ hi
  refine (tendsto_const_nhds_iff (l := (atTop : Filter ℕ))).1 (tendsto_of_vol_nat (by simp) n' (v ▸ p) fun s => tendsto_const_nhds_iff.2 ?_)
  refine le_antisymm ?_ (vol_add_le (nef_cls _) n' (v ▸ lo) s.cast_nonneg)
  refine (le_of_tendsto_of_tendsto' (tendsto_vol (.of_forall fun m => (nef_cls _).add (.smul s.cast_nonneg ((e m).2 ▸ nef_cls _))) ((t'.const_smul (s : ℝ)).const_add _))
    (tendsto_vol (.of_forall fun m => n.add ((nef_cls _).smul s.cast_nonneg)) ((t.const_smul (s : ℝ)).const_add _)) fun m => le_of_eq_of_le ?_ (hi (m, s)).2).trans_eq ?_
  · rw [← (e m).2, ← cls_pow (e m).1, ← cls_mul z ((e m).1.pow _)]
    congr! 2; funext i; simp [mul_pow, pow_right_comm]
  · have {𝓖 : Varieties Ω ι} (η : NS 𝓖) : η + (s : ℝ) • η = (1 + s : ℝ) • η := by module
    rw [this, this, vol_smul, vol_smul, v]

theorem vol_add_H_pos (x : ξ.Nef) : 0 < (ξ + H 𝓕).vol :=
  lt_of_lt_of_le (by rw [vol_H]; exact one_pos) (nef_H.vol_mono (x.add nef_H) (le_add_of_nonneg_left x.nonneg))

theorem cls_diag (x : ∀ m, 𝓕.Rational (X m)) (t : Tendsto (fun m => cls 𝓕 (X m)) atTop (𝓝 ξ)) : ∀ᶠ u in slowUnitSequences 𝓕, ∀ᶠ j in 𝓕.slow,
    letI 𝓖 := 𝓕.scale fun n => u (j n) n; letI Z (n) := X (j n) n ^ u (j n) n; 𝓖.Rational Z ∧ cls 𝓖 Z = rescale _ (fun n => u (j n) n) ξ := by
  obtain ⟨F, f, e⟩ := 𝓕.nef_rulings.exists_cls
  replace e : cls 𝓕 F = H 𝓕 := congrArg NS.mk e
  filter_upwards [cls_diag_of_pos (fun m => (x m).mul f) (by simpa only [cls_mul (x _) f, e] using t.add_const _) (vol_add_H_pos (.of_tendsto t (by simp))),
    slowUnitSequences_all fun m => rescale_cls (x m), vol_diag_le (fun _ => nef_cls _) t, slowUnitSequences_diag (rescale_cls f)] with u a b c d
  filter_upwards [a, c _ fun m => (b m).imp_right le_of_eq, d] with j a ⟨z, _⟩ d
  refine ⟨z, add_right_cancel ((cls_mul z d.1).symm.trans ?_)⟩
  rw [d.2, e, ← map_add, ← a]; simp only [Pi.mul_def, mul_pow]

theorem incl_diag (h : ∀ m, 𝓕.Incl (X m) (Y m)) : ∀ᶠ j in 𝓕.slow, 𝓕.Incl (fun n => X (j n) n) fun n => Y (j n) n :=
  slow_forall_pos (fun ε e => slow_of_eventually (.of_forall fun m => h m ε e)) fun _ _ _ _ l h => h.mono fun _ h => h.mono l

theorem exists_exact_roof (x : ∀ m, 𝓕.Rational (X m)) (y : ∀ m, 𝓕.Rational (Y m)) (t : Tendsto (fun m => cls 𝓕 (Y m)) atTop (𝓝 η))
    (h : ∀ m, 𝓕.Precedes (X m) (Y m)) : ∃ᶠ u in slowUnitSequences 𝓕, ∀ᶠ j in 𝓕.slow, letI 𝓖 := 𝓕.scale fun n => u (j n) n
    ∃ R, 𝓖.Rational R ∧ 𝓖.Incl (fun n => X (j n) n ^ u (j n) n) R ∧ 𝓖.Incl (fun n => Y (j n) n ^ u (j n) n) R ∧ cls 𝓖 R = rescale _ (fun n => u (j n) n) η := by
  obtain ⟨F, f, e⟩ := 𝓕.nef_rulings.exists_cls
  replace e : cls 𝓕 F = H 𝓕 := congrArg NS.mk e
  have n (m : ℕ) := (nef_cls (𝓕 := 𝓕) (Y m)).add (nef_H.smul (Nat.one_div_pos_of_nat (n := m)).le)
  have t' := t.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (H 𝓕))
  rw [zero_smul, add_zero] at t'
  have g := (rescale_cls f).and (rescale_H 𝓕)
  refine (frequently_slowUnitSequences fun m => (h m).frequently (Nat.one_div_pos_of_nat (n := m))).mp ?_
  filter_upwards [cls_diag y t, vol_diag_le n t', vol_diag_le (fun m => (n m).add nef_H) (t'.add_const _), slowUnitSequences_all fun m => (rescale_cls (y m)).and g,
    slowUnitSequences_diag (g.and (vol_rescale (η + H 𝓕)))] with u a b c l d roof
  choose R r i i' le using roof
  replace le m : cls _ (R m) ≤ rescale (𝓕.scale (u m)) (u m) (cls 𝓕 (Y m) + (1 / (m + 1) : ℝ) • H 𝓕) := by
    rw [map_add, map_smul, ← (l m).1.2, (l m).2.2]; exact (mk_mono (le m)).trans_eq (by rw [map_add, map_smul]; try rfl)
  filter_upwards [a, b R fun m => ⟨r m, le m⟩, d, incl_diag (𝓕 := 𝓕) i, incl_diag (𝓕 := 𝓕) i', c _ fun m => ⟨(r m).mul (l m).2.1.1, by
    rw [cls_mul (r m) (l m).2.1.1, (l m).2.1.2, e, map_add]; exact add_le_add (le m) le_rfl⟩] with j a ⟨r, _⟩ ⟨⟨f, o⟩, v⟩ i i' ⟨_, hi⟩
  refine ⟨_, r, i, i', .trans (.symm ?_) a.2⟩
  refine add_right_cancel (eq_of_le_of_vol ((nef_cls _).add nef_H) ((nef_cls _).add nef_H) (vol_add_H_pos (nef_cls _))
    (add_le_add (mk_mono (Varieties.Incl.cls_le i' a.1.over r)) le_rfl) ?_)
  rw [a.2, ← o, ← map_add, v]
  exact le_of_eq_of_le (by rw [← e, ← f.2, ← cls_mul r f.1]; rfl) hi

end RankTwoForms.Hybrid.BallRoof
