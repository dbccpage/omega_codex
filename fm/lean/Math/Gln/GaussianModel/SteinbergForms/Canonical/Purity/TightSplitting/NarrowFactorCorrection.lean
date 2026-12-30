import Gln.GaussianModel.SteinbergForms.Canonical.Purity.TightSplitting.LatticeInclusions
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.SiegelOreCondition
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Expressions
import Gln.GaussianModel.SteinbergForms.Canonical.Twins.LengthsAtDepth
import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.LengthInequalities

noncomputable section
namespace SteinbergForms.Canonical.Map
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Filling.FilledFibreForms Lin.Sub Finset
open SteinbergRankThree (Bop)
open RankTwoForms.Heights (Nearly)
open Filling.Divisor (std deg ample_std)
set_option linter.unusedSectionVars false

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {ι : Type} [Fintype ι] {D E : Filling.Divisor n} {t ε η : ℝ}
  {a : ι → Y.Pt → Bop K} {B : Y.Pt → K.Sub Unit}

theorem Mostly.exists_trim (h : Mostly Y.gauss.mean t ε (fun _ => ball 0) fun y => univ.inf fun i => (Bop.val (a i y)).submodulePreimage (ball 0)) (m : ∀ i, a i ∈ Y.forms D)
    (z : Y.gauss.height D = 0) (p : 0 < η) (small : (D + η • std n 1).volume * ε ≤ (η • std n 1).volume * η) :
    ∃ c, Flat Y 1 η c ∧ ∀ i, Y.gauss.Vanishes (D + η • std n 1) (-t - 1) (a i * c) := by
  wlog o : ∀ i, Off Y.sites (a i) generalizing a with H
  · obtain ⟨g, o⟩ := Y.exists_off_family Y.countable fun i => ⟨_, m i⟩
    obtain ⟨c, f, k⟩ := H (a := (g • a ·)) (h.imp fun _ h => ⟨h.1, h.2.1, fun y => (((h.2.2 y).move g).of_le_left (by simp)).trans_le <| Finset.le_inf fun i m => act_le_iff.1 <| by
      simpa [Bop.val_perm, move_act] using (move g).mono (act_le_iff.2 (Finset.inf_le (f := fun i => (Bop.val (a i y)).submodulePreimage (ball 0)) m))⟩) (fun i => Y.perm_mem g (m i)) o
    exact ⟨g⁻¹ • c, ⟨f.integral.perm _, by simpa using f.long⟩, fun i => by simpa [smul_mul'] using (k i).perm g⁻¹⟩
  have acts (i) : Y.Acts (η • std n 1) (D + η • std n 1) (a i) := .of_mem (m i) (o i)
  have flat : Y.gauss.height (D + η • std n 1) = 0 := by simp [z, Y.height_standard]
  generalize D + η • std n 1 = F at *
  have e := (Filling.Frames.List.Reads.finsetInf (fun i => (Filling.Frames.List.Reads.ball (v := Y.gauss.toList) (E := F) (-t)).preact (m i) (o i)) univ).len_eq 0 1
  generalize hZ : (univ.inf fun i => (Y.gauss.onJets F (a i)).submodulePreimage (twist (-t) (lat (Y.gauss.jets F)))) = Z at e
  have most : 1 - ε ≤ Y.gauss.mean fun y => len ((univ.inf fun i => (Bop.val (a i y)).submodulePreimage (ball (-t))) ⊓ ball 0) (ball 1) := by
    obtain ⟨g, b, l, h⟩ := h
    refine le_trans (b := Y.gauss.mean fun y => 1 - g y) (by rw [Weight.map_sub, mean_const]; linarith) (Weight.mono _ fun y => ?_)
    have k : Nearly 0 (g y) (ball 0) (univ.inf fun i => (Bop.val (a i y)).submodulePreimage (ball (-t))) := (((h y).twist_left.twist (-t)).of_le_left (by simp)).trans_le <|
      Finset.le_inf fun i m => act_le_iff.1 (by rw [act_twist]; simpa using (twist (-t)).mono (act_le_iff.2 (Finset.inf_le (f := fun i => (Bop.val (a i y)).submodulePreimage (ball 0)) m)))
    generalize (univ.inf fun i => (Bop.val (a i y)).submodulePreimage (ball (-t))) = Z at k ⊢
    have a := len_sup_twist_le (ball 0) (Z ⊓ ball 0) zero_le_one
    have b := len_eq_of_le_left (inf_le_right (a := Z) (b := ball 0)) (twist 1 (ball 0))
    have c := (k.inf_right (ball 0)).gens_le
    rw [len_twist_self _ zero_le_one] at b; simp [-gens_ball] at a b c; linarith
  have near : Nearly 1 (rk (Y.frame F) * ε) (lat (Y.gauss.jets F)) (lat (Y.gauss.jets F) ⊓ Z) := .of_len_sup one_pos (by simp) <| by
    have b := len_eq_of_le_left (inf_le_left (a := lat (Y.gauss.jets F)) (b := Z)) (twist 1 (lat (Y.gauss.jets F)))
    rw [len_twist_self _ zero_le_one, span_lat, Y.gauss.rk_jets] at b
    rw [inf_right_comm, ← lat] at e
    have c := len_mono (le_refl (lat (Y.gauss.jets F) ⊓ Z)) (show twist 1 (lat (Y.gauss.jets F)) ≤ ball 1 by simpa using (twist 1).mono (lat_le_ball (Y.gauss.jets F)))
    linear_combination c - b - e + mul_le_mul_of_nonneg_left most (rk_nonneg (Y.frame F))
  let W := Y.gauss.lattice (η • std n 1) ⊓ (Y.gauss.jet _ F).submodulePreimage (twist (-1) Z)
  obtain ⟨c, int, -, -, long, zero⟩ := Y.gauss.exists_form (B := W) inf_le_left
  refine ⟨c, ⟨int, ?_⟩, fun i => zero (acts i) ?_⟩
  · have k := ((nearly_preact ((near.trans_le inf_le_right).twist_left.twist (-1)) (Y.gauss.jet (η • std n 1) F)).of_le_left (X := Y.gauss.lattice _)
      (act_le_iff.1 (by simpa [Y.height_standard] using Y.gauss.jet_le (η • std n 1) F))).inf_self.gens_le
    have a := len_sup_twist_le (Y.gauss.lattice _) W zero_le_one
    have w := Y.gauss.bounded (η • std n 1)
    have b := len_eq_of_le_left (show W ≤ _ from inf_le_left) (twist 1 (Y.gauss.lattice _))
    specialize long 1
    rw [len_twist_self _ zero_le_one, Y.gauss.span_lattice] at b
    simp only [Y.rk_frame, twist_zero] at k b long
    have pu := Y.unit_pos
    exact le_of_mul_le_mul_left (by linear_combination a + b + k + long + Y.unit * small) (mul_pos pu ((ample_std (n := n)).smul p).volume_pos)
  grw [Y.gauss.le_twist_iff ((acts i).act_le_sub _), Y.gauss.act_jet (acts i), act_le_iff.2 (show W ≤ _ from inf_le_right), act_twist,
    act_le_iff.2 (hZ.ge.trans (Finset.inf_le (mem_univ i))), lat_le_ball, flat]
  simp [sub_eq_add_neg, add_comm]

theorem narrow_mul {u c} (h : Y.Narrow ε u) (k : Y.Narrow η c) : Y.Narrow (ε + η) (u * c) := ⟨Y.mul_mem' h.1 k.1 (add_smul ..).symm, by
  have : (Y.gauss.mean fun y => (u y).rank + (c y).rank) ≤ Y.gauss.mean fun y => ((u * c) y).rank + 1 := Weight.mono _ fun y => (le_rk_mul ..).trans_eq (by rw [← map_mul]; rfl)
  rw [Weight.map_add, Weight.map_add, mean_const] at this
  have a := h.2; have b := k.2; unfold Frames.List.rank at *; linarith⟩

theorem eventually_ore (m : ∀ i, a i ∈ Y.forms D) (s : Finset ι) (p : 0 < η) : ∀ᶠ e in 𝓝[>] 0, ∀ u, Y.Narrow e u →
    ∃ c, Y.Narrow η c ∧ ∀ i ∈ s, ∃ b ∈ Y.forms (D + η • std n 1), a i * c =ᶠ[Y.large] u * b := by
  induction s using Finset.cons_induction generalizing η with
  | empty => exact .of_forall fun _ _ _ => ⟨1, ⟨Y.one_mem (smul_nonneg p.le (Filling.Divisor.std_nonneg zero_le_one)), by simp [Frames.List.rank, p.le]⟩, by simp⟩
  | cons i s _ k =>
    obtain ⟨η, rfl⟩ : ∃ e, e + e = η := ⟨_, add_halves η⟩
    replace p : 0 < η := by linarith
    have pv := ((ample_std (n := n)).smul p).volume_pos
    filter_upwards [k p, self_mem_nhdsWithin, nhdsWithin_le_nhds <| ((continuous_sub_left (D + η • std n 1 + η • std n 1).volume).comp
      ((Filling.Divisor.continuous_volume (-std n 1) (D + η • std n 1 + η • std n 1)).mul (continuous_sub_left 1))).continuousAt.eventually_lt (continuousAt_const (y := (η • std n 1).volume * η)) (by simpa using mul_pos pv p)] with e k pe small u mu
    obtain ⟨c, mc, k⟩ := k u mu
    obtain ⟨d, md, b, mb, eq, big⟩ := Y.exists_ore (Y.mul_mem (m i) mc.1) mu.1 (η • std n 1)
    rw [sub_eq_neg_add _ (e • std n 1), ← smul_neg] at big
    grw [← mu.2] at big
    · exact ⟨_, narrow_mul mc ⟨md, sub_le_comm.1 (le_of_mul_le_mul_left (big.trans (le_of_lt small)) pv)⟩, (forall_mem_cons ..).2 ⟨⟨b, Y.forms_mono (by
        rw [add_smul, ← add_assoc]; exact sub_le_self _ (smul_nonneg (le_of_lt pe) (Filling.Divisor.std_nonneg zero_le_one))) mb, by rwa [← mul_assoc]⟩, fun i m =>
          let ⟨b, mb, e⟩ := k i m; ⟨b * d, Y.mul_mem' mb md (by module), by simpa only [mul_assoc] using e.mul_right (f₃ := d)⟩⟩⟩
    · exact Filling.Divisor.volume_nonneg _

variable (D E) in
theorem eventually_kills (p : 0 < η) : ∀ᶠ ε in 𝓝 0, ∀ {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {ι : Type} [Fintype ι] {a : ι → _} {B},
    (∀ e > 0, ∃ u, ∃ b ∈ Y.forms E, Y.CutsOut B e u b) → (∀ i, a i ∈ Y.forms D) → (Y.gauss.mean fun y => exc ⊤ (univ.inf fun i => (Bop.val (a i y)).preimage (B y))) ≤ ε →
      ∀ δ > 0, ∃ c, Flat Y 1 η c ∧ ∀ i, (Y.gauss.mean fun y => exc (Bop.val (a i y * c y)).range (B y)) ≤ δ := by
  obtain ⟨ν, ⟨q, -⟩, flat⟩ := exists_flat n p
  obtain ⟨ν, rfl⟩ : ∃ e, e + e = ν := ⟨_, add_halves ν⟩
  replace q : 0 < ν := by linarith
  have z := div_nonneg (E + (D + ν • std n 1) + ν • std n 1).volume_nonneg (ν • std n 1).volume_nonneg
  generalize hr : (E + (D + ν • std n 1) + ν • std n 1).volume / (ν • std n 1).volume = r at z
  filter_upwards [((continuous_const_mul r).tendsto' 0 0 (by simp)).eventually_lt_const q] with ε small K _ _ Y ι _ a B cuts m few δ pδ
  obtain ⟨e, pe, ore, le, tiny⟩ := (eventually_mem_nhdsWithin.and ((eventually_ore m univ q).and (nhdsWithin_le_nhds ((eventually_le_nhds pδ).and
    (ContinuousAt.eventually_lt (f := fun e => r * (ε + Fintype.card ι * e)) (by fun_prop) (continuousAt_const (y := ν)) (by simpa)))))).exists
  obtain ⟨u, b, mb, cut⟩ := cuts e pe
  obtain ⟨c, mc, f⟩ := ore u cut.narrow
  choose f mf eq using fun i => f i (mem_univ i)
  obtain ⟨d, md, -, zero, rank⟩ := Y.gauss.exists_common_kernel (c := (b * f ·)) Set.countable_empty (fun i => ⟨Y.mul_mem mb (mf i), fun _ => by rw [Set.compl_empty]; exact on_univ _⟩)
    (ample_std.smul q)
  have key : (Y.gauss.mean fun y => 1 - rk (inter fun i => (Bop.val ((b * f i) y)).ker)) ≤ Y.gauss.mean fun y =>
      exc ⊤ (univ.inf fun i => (Bop.val (a i y)).preimage (B y)) + Fintype.card ι * dist ((Bop.val (u y)).preimage (B y)) (Bop.val (b y)).ker :=
    Weight.mono_ae _ <| ((eventually_all.2 eq).filter_mono Y.gauss.ae_le).mono fun y eq => by
      have k (A B : K.Sub Unit) (s : Finset ι) : exc (s.inf fun i => (Bop.val (f i y)).preimage A) (s.inf fun i => (Bop.val (f i y)).preimage B) ≤ #s * dist A B := by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons i s _ k => grw [inf_cons, inf_cons, excess_inf_inf, k, FilledFibreForms.excess_preimage₄, Lin.Map.image_le_iff.2 le_rfl, excess_le_dist₂, card_cons]; push_cast; linarith
      refine le_trans ?_ ((excess_triangle₄ ⊤ _ _).trans (add_le_add ?_ (k _ _ univ)))
      · rw [excess_of_ge₂ le_top]; exact sub_le_sub (by simp) (rk_mono fun x => by simp)
      refine (excess_mono₃ le_rfl (d := (Bop.val (c y)).preimage _) fun x => ?_).trans ((FilledFibreForms.excess_preimage₄ ..).trans_le (excess_mono₃ le_top le_rfl))
      simp [fun i => show Bop.val (a i y) (Bop.val (c y) x) = Bop.val (u y) (Bop.val (f i y) x) from congr(Bop.val $(eq i) x)]
  rw [Weight.map_sub, mean_const, Weight.map_add, Weight.const_mul] at key
  grw [hr, key, few, cut.near, tiny] at rank
  obtain ⟨g, -, unit⟩ := flat (narrow_mul mc ⟨md, sub_le_comm.1 rank.le⟩)
  refine ⟨_, unit, fun i => le_trans (Weight.mono_ae _ ((((eq i).and (zero i)).filter_mono Y.gauss.ae_le).mono fun y h => ?_)) (cut.near.trans le)⟩
  rw [show a i y * (c * d * g) y = u y * (f i y * d y * g y) by simpa only [Pi.mul_apply, ← mul_assoc] using congr($(h.1) * d y * g y), map_mul, range_mul, ← FilledFibreForms.excess_preimage₄, dist_comm]
  exact (excess_mono₃ (Lin.Map.image_le_iff.2 fun x _ => by simpa using congr(Bop.val $(h.2) (Bop.val (g y) x))) le_rfl).trans (excess_le_dist₂ ..)

theorem Mostly.le_sum (h : Mostly Y.gauss.mean t ε (fun y => univ.inf fun i => (Bop.val (a i y)).submodulePreimage (ball 0 ⊔ sub (B y))) fun _ => ball 0)
    (int : ∀ i, ∀ᶠ y in Y.gauss.mean.ae, (a i y).lattice ≤ ball 0) {θ} (l : t ≤ θ) : (θ - t) * (1 - ε) ≤ ∑ i, Y.gauss.mean fun y => PairedFactors.dep θ (a i y).lattice (sub (B y)) := by
  obtain ⟨g, b, small, h⟩ := h
  have z := sub_nonneg.2 l
  refine le_trans (b := Y.gauss.mean fun y => (θ - t) * (1 - g y)) (by rw [Weight.const_mul, Weight.map_sub, mean_const]; gcongr) ?_
  rw [← Weight.map_sum]
  refine Weight.mono_ae _ ((eventually_all.2 int).mono fun y int => ?_)
  let Z (i) := (Bop.val (a i y)).submodulePreimage (ball θ ⊔ sub (B y))
  have deep (i) : ball θ ≤ Z i := act_le_iff.1 (le_sup_of_le_left (by simpa [Bop.lattice, ← act_twist] using (twist θ).mono (int i)))
  obtain ⟨V, r, le⟩ := (((h y).twist (θ - t - t)).of_le_left (X := twist (-t - t) (univ.inf Z)) (by
    rw [show θ - t - t = -t - t + θ by ring, ← twist_twist]
    refine (twist _).mono (le_trans (b := twist θ (twist (-θ) (univ.inf Z))) (by simp) ((twist θ).mono (Finset.le_inf fun i m => act_le_iff.1 ?_)))
    rw [act_twist]; simpa using (twist (-θ)).mono (act_le_iff.2 (Finset.inf_le (f := Z) m)))).out
  replace le : univ.inf Z ≤ ball (θ - t) ⊔ sub V := by simpa using (twist t).mono le
  have w {Z : K.Mod Unit} (l : ball θ ≤ Z) : ball 0 ≲ Z := .trans_le (by within) l
  refine le_trans ?_ ((len_mono le_rfl le (w (Finset.le_inf fun i _ => deep i))).trans ((len_finsetInf_le univ _ Z fun i _ => w (deep i)).trans (sum_le_sum fun i _ => ?_)))
  · rw [RankTwoForms.Leaf.JetValueComparison.len_ball_sup _ z]; gcongr
  rw [PairedFactors.dep, inf_of_le_left (int i)]; exact (len_act_eq _ _ _ ((int i).within.trans (w le_sup_left))).ge

end SteinbergForms.Canonical.Map
