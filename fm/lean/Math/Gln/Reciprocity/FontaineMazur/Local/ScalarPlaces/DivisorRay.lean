import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.SmallExcessPairs
import Gln.Reciprocity.FontaineMazur.Local.Kernel.ThinPairLimits.Main

noncomputable section

open MetricLattice Topology
open Filter hiding map_sup map_inf map_top map_bot

namespace FontaineMazurTheory.Local.NewPlaces.Divisible

open Cover Kernel Kernel.Value

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {G : Ground Λ} {V : Cover.Places P law} {Q : Form K} {L f g : Pt K → ℝ} {ε t : ℝ} {I : Ideals G} {a b : I.Lat}

variable (G V Q) in
def lack (f : Pt K → ℝ) : ℝ := Q f 1 - size (value G V Q f)

variable (G V Q) in
def pairs (L f : Pt K → ℝ) : Filter (G.Sub × G.Sub) := (jets G V Q).map fun j => (j.S (L + f), j.S (L + j.ξ))

theorem pairs_finDeg (hL : IsTestDivisor L) (hf : IsTestDivisor f) : ∀ᶠ p in pairs G V Q L f, p.1.FinDeg ∧ p.2.FinDeg := by
  rw [pairs, eventually_map]
  filter_upwards [jets_finDeg (hL.add hf), jets_admissible hL.isBump] with j h adm
  exact ⟨h.1, j.curve.finDeg (hL.add j.tame.1) adm⟩

theorem jets_sup (hf : Off f) : ∀ᶠ j in jets G V Q, j.S f ⊔ j.S j.ξ = ⊤ := by
  filter_upwards [jets_thin (eventually_apart hf.2), jets_admissible hf.1] with j apart adm
  simpa [j.curve.map_zero] using pair_sup j.curve IsTestDivisor.zero.isDivisor hf.isDivisor j.tame.isDivisor apart (by simpa)

theorem jets_le_gap (hf : Off f) (tf : IsTest f) (lt : t < Q f 1) : ∀ᶠ j in jets G V Q, t * j.dim ≤ gap (j.S f) (j.S j.ξ) := by
  filter_upwards [jets_thin (eventually_apart hf.2), jets_admissible hf.1,
    jets_thin (eventually_support (((Q.continuous tf).tendsto 1).eventually (le_mem_nhds lt)))] with j apart adm le
  have := pair_gap j.curve .zero ⟨tf, hf.nonneg⟩ j.tame.1 apart (by simpa)
  rw [zero_add, zero_add] at this
  rw [Jet.dim, ← mul_div_assoc, div_le_iff₀' j.curve.pos, this]
  exact j.tame.isDivisor.le_integral_mul (j.tame.integrable_mul (Q.continuous tf)) le

variable [G.SplitPlaces] (h : G.HasCurve V Q) (hf : Off f) (tf : IsTest f)
include h hf tf

theorem lack_nonneg : 0 ≤ lack G V Q f := sub_nonneg.2 (size_value_le h hf tf)

theorem lack_add (hg : Off g) (tg : IsTest g) : lack G V Q (f + g) = lack G V Q f + lack G V Q g := by
  simp only [lack, value_add h hf hg, size_add, Q.map_add tf tg]; ring

theorem lack_smul (ht : 0 ≤ t) : lack G V Q (t • f) = t * lack G V Q f := by
  simp only [lack, value_smul h hf ht, size_smul, Q.map_smul tf]; ring

theorem lack_reflect : lack G V Q (reflect f) = lack G V Q f := by
  rw [lack, lack, value_reflect h hf, ← form_reflect_right Q tf 1, right_one]

omit tf in
theorem jets_le_contact (pos : 0 < ε) :
    ∀ᶠ j in jets G V Q, (size (value G V Q f) - ε) * j.dim ≤ contact (value G V Q f) (j.S f) (j.S j.ξ) := by
  filter_upwards [(isValue h hf).near ε pos, jets_relVal hf] with j near dim
  have := (abs_le.1 (near _ (isValue h hf).nonneg)).1
  rw [inf_idem, dim] at this; linarith

theorem jets_missing_le (pos : 0 < ε) : ∀ᶠ j in jets G V Q, missing (j.S f) (j.S j.ξ) ≤ (lack G V Q f + ε) * j.dim := by
  filter_upwards [jets_le_contact h hf (half_pos pos), jets_gap hf tf (lt_add_of_pos_right _ (half_pos pos)),
    jets_finDeg ⟨tf, hf.nonneg⟩] with j con le fin
  rw [gap] at le
  rw [lack]; linarith [missing_add_contact_le fin.1 fin.2 (isValue h hf).nonneg]

theorem jets_le_missing (pos : 0 < ε) : ∀ᶠ j in jets G V Q, (lack G V Q f - ε) * j.dim ≤ missing (j.S f) (j.S j.ξ) := by
  filter_upwards [(isValue h hf).near _ (half_pos pos), jets_le_gap hf tf (sub_lt_self _ (half_pos pos)), jets_relVal hf] with j near le dim
  have := ciSup_le fun δ : {δ : Λ // 0 ≤ δ} => contact_le_of_near near δ.2
  rw [dim] at this
  rw [missing, ← gap, lack]; linarith

theorem misses : Misses (pairs G V Q 0 f) (lack G V Q f) := by
  have := neBot_jets h
  refine ⟨pairs_finDeg .zero ⟨tf, hf.nonneg⟩, fun ε pos => frequently_map.2 (Eventually.frequently ?_)⟩
  filter_upwards [jets_missing_le h hf tf pos, jets_relVal hf] with j le dim
  simpa only [zero_add, dim] using ⟨j.dim_pos, le⟩

variable (I) in
theorem exists_isLimit [CompleteSpace I.Lat] : ∃ a : I.Lat, ∀ {L}, IsTestDivisor L → IsLimit (pairs G V Q L f) (lack G V Q f) a := by
  have M := misses h hf tf
  have := neBot_jets h
  have key {L} (hL : IsTestDivisor L) : ∃ a : I.Lat, IsLimit (pairs G V Q 0 f ⊔ pairs G V Q L f) (lack G V Q f) a := by
    refine Misses.exists_isLimit I ⟨eventually_sup.2 ⟨M.1, pairs_finDeg hL ⟨tf, hf.nonneg⟩⟩,
      fun ε pos => (M.2 ε pos).filter_mono le_sup_left⟩ fun ε pos => ?_
    obtain ⟨C, tame, tL, one⟩ := ((eventually_tame h ⟨tf, hf.nonneg⟩).and ((eventually_tame h hL).and (eventually_ge_atTop 1))).exists
    obtain ⟨d₀, H⟩ := exists_close h C
    obtain ⟨g, hg, tg, -, close⟩ := H tame hf.2 (ε / 3) (by positivity)
    rw [right_one, mul_div_cancel₀ _ three_ne_zero] at close
    have hF := off_add (off_reflect hf) hg
    have tF := tf.reflect.add tg
    obtain ⟨j, close, fin, span, dim, long⟩ := (close.and <| (jets_finDeg ⟨tF, hF.nonneg⟩).and <| (jets_sup hF).and <|
      (jets_relVal hF).and (jets_le_missing h hF tF pos)).exists
    rw [lack_add h (off_reflect hf) tf.reflect hg tg, lack_reflect h hf tf] at long
    refine ⟨_, _, fin.1, fin.2, span, dim ▸ j.dim_pos, ?_, eventually_sup.2
      ⟨eventually_map.2 ((close.eventually one (.zero tame.zero_le)).mono fun _ h => h.ge),
        eventually_map.2 ((close.eventually one tL).mono fun _ h => h.ge)⟩⟩
    rw [dim]; linarith [mul_nonneg (lack_nonneg h hg tg) j.dim_pos.le]
  obtain ⟨a, ha⟩ := key .zero
  refine ⟨a, fun hL => ?_⟩
  obtain ⟨b, hb⟩ := key hL
  exact M.unique (hb.mono le_sup_left) (ha.mono le_sup_left) ▸ hb.mono le_sup_right

theorem isLimit_add (hg : Off g) (tg : IsTest g) (ha : IsLimit (pairs G V Q 0 f) (lack G V Q f) a)
    (hb : ∀ {L}, IsTestDivisor L → IsLimit (pairs G V Q L g) (lack G V Q g) b) :
    IsLimit (pairs G V Q 0 (f + g)) (lack G V Q (f + g)) (I.mul a b) := by
  have df : IsTestDivisor f := ⟨tf, hf.nonneg⟩
  refine ⟨by rw [I.val_mul, ha.1, (hb .zero).1, lack_add h hf tf hg tg, neg_add], fun ε pos => eventually_map.2 ?_⟩
  filter_upwards [eventually_map.1 (ha.2 _ (half_pos pos)), eventually_map.1 ((hb df).2 _ (half_pos pos)), jets_inf hf, jets_relVal hf,
    jets_relVal (off_add hf hg), jets_relVal_add hf.1 hg, jets_finDeg df, jets_finDeg (df.add ⟨tg, hg.nonneg⟩)]
    with j h₁ h₂ inf d₁ d₂ d₃ fin fin'
  have := remainder_mul_le fin.1 fin.2 fin'.1 (j.curve.add_le_left hf.isDivisor hg.isDivisor)
    ((misses h hg tg).onNoFactor (hb .zero)) ((misses h hf tf).onNoFactor ha)
  simp only [zero_add, d₁, d₂, d₃, ← inf] at h₁ h₂ this ⊢
  linarith

variable (I) in
theorem exists_ray [CompleteSpace I.Lat] (pos : 0 < lack G V Q f) :
    ∃ r : I.Ray, IsLimit (pairs G V Q 0 f) (lack G V Q f) (r (lack G V Q f)) := by
  have off {t : ℝ} (ht : 0 ≤ t) := off_smul hf (div_nonneg ht pos.le)
  choose! a ha using fun t (ht : 0 ≤ t) => exists_isLimit I h (off ht) (tf.smul _)
  refine ⟨⟨a, fun ht => ?_, fun ht => (misses h (off ht) (tf.smul _)).onNoFactor (ha _ ht .zero), fun hs ht => ?_⟩, ?_⟩
  · rw [(ha _ ht .zero).1, lack_smul h hf tf (div_nonneg ht pos.le), div_mul_cancel₀ _ pos.ne']
  · refine (misses h (off (add_nonneg hs ht)) (tf.smul _)).unique ?_ (ha _ (add_nonneg hs ht) .zero)
    rw [add_div, add_smul]
    exact isLimit_add h (off hs) (tf.smul _) (off ht) (tf.smul _) (ha _ hs .zero) (ha _ ht)
  · simpa only [div_self pos.ne', one_smul] using ha _ pos.le .zero

end FontaineMazurTheory.Local.NewPlaces.Divisible
