import Gln.GaussianModel.RankTwo.Heights.GaussPoints.LargeDegreeFrames
import Gln.GaussianModel.RankTwo.Points.Skew.Defs
import Gln.GaussianModel.RankTwo.Foundations.Cuts.FromRelations
import Gln.GaussianModel.MaassForms.Variety.Cut.Existence

namespace RankTwoForms.Heights.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology Points ValuedField Samp

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {γ : Weight Q.P} {b c B η ε : ℝ} (h : Q.IsGeneric γ)
include h

theorem exists_cuts {n} {J : Fin n → Ω.Sub Unit} {V C N A} (v : ∀ l, Q.Evaluates γ (sysOver S f (sys ⊤ (J l))) V) (kn : S.const N)
    (i : ∀ l, Indep A (J l)) (cut : Maass.IsCut S.const J η C N (N ⊓ A)) : ∃ (M B : _) (_ : HasLim B) (e : _), Q.Evaluates γ (sysOver S f (sys N A)) M ∧
      Q.Values γ (fnOver S f (N ⊓ A)) B ∧ γ e ≤ η ∧ Cuts (V.map red) n e (M.map red) (sampledSystem₂ (red (f (S.const.toLin C))) fun z => red (B z)) := by
  have := h.isMean
  choose U T _ cT d oA oJ using fun l => (i l).exists_countable
  choose U' T' _ cT' d' oN oJ' using fun l => (cut.source l).exists_countable
  have mono {X Y : Ω.Sub Unit} (x : S.const X) (y : S.const Y) (l : X ≤ Y) := red.mono (f.mono (S.const.toLin.mono x y l))
  obtain ⟨B, _, lattice, b, lB, oB⟩ : ∃ (B : _) (_ : HasLim B), Q.Evaluates γ (sysOver S f (sys N A)) (sampledSystem₂ (f (S.const.toLin N)) B) ∧
      Q.Values γ (fnOver S f (N ⊓ A)) B ∧ (∀ z, B z ≤ f (S.const.toLin N)) ∧ ∀ l z, On (T l ∩ T' l)ᶜ (B z) := by
    obtain ⟨B, _, b, o⟩ := h.exists_values_on (T := ⋂ l, U l) (fnOver_mem S f A) ((fnEmb S f).on (On.iInter oA))
    refine ⟨fun z => f (S.const.toLin N) ⊓ B z, inferInstance, ?_, ?_, fun _ => inf_le_left, fun l z => ?_⟩
    · rw [sampled_inf_kernel, sysOver_sys, fnOver_const _ _ kn]; exact Sample.evaluates_sys b _
    · rw [← fnEmb_apply, Hom.map_inf]; exact Tracks.inf (Q.values_of_const γ kn) b
    exact Class.inf _ (On.compl (f.on (S.const.toLin.on kn (oN l))) ((d' l).symm.inter_left' _))
      (On.compl (On.mono (o z) (Set.iInter_subset _ l)) ((d l).symm.inter_left _))
  obtain ⟨R, kR, lR, indep, small⟩ := cut.rel
  suffices ∀ s : Finset (Fin n), ∃ D e, S.const D ∧ C ≤ D ∧ (∀ l ∉ s, Indep D (J l)) ∧ γ e ≤ ∑ l ∈ s, exc (R l) (N ⊓ A ⊔ J l) ∧
      Cuts (V.map red) s.card e ((sampledSystem₂ (f (S.const.toLin N)) B).map red) (sampledSystem₂ (red (f (S.const.toLin D))) fun z => red (B z)) from
    let ⟨D, e, k, l, _, m, c⟩ := this .univ
    ⟨_, B, ‹_›, e, lattice, b, m.trans small, by simpa using c.isSub (.refl _) (isSub_sampled_of_le (mono cut.const k l))⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨N, fun _ => 0, kn, cut.le, fun l _ => cut.source l, by simp, by rw [map_sampled_of_le _ lB]; exact .refl ..⟩
  | insert l s new ih =>
  obtain ⟨D, e, k, lD, i, m, c⟩ := ih
  obtain ⟨U'', T'', -, cT'', d'', oD, oJ''⟩ := (i l new).exists_countable
  obtain ⟨W, sub, cW, oD, oB⟩ := exists_countable_sites (S := (T l ∩ T' l ∩ T'')ᶜ) (On.mono (f.on (S.const.toLin.on k oD)) (by clear * - d''; sites))
    fun z => On.mono (oB l z) (Set.compl_subset_compl.2 Set.inter_subset_left)
  obtain ⟨E, _, val, rfl⟩ := Sample.evaluates_iff.1 (show Q.Evaluates γ (sys (Fun.const K ⊤) (fnOver S f (J l))) V by simpa [← fnEmb_apply] using v l)
  obtain ⟨Z, cZ, -, oE⟩ := exists_common_sites ⊤ E
  obtain ⟨g, fix, off⟩ := exists_perm_disjoint (cT''.mono Set.inter_subset_right) cZ cW (Set.subset_compl_iff_disjoint_right.1 sub)
  replace oE (z) := On.compl (On.image (oE z) g) off
  replace val := val.copy g
  rw [← fnEmb_apply, ← (fnEmb S f).map_perm, On.fixed (On.inter (On.inter (oJ l) (oJ' l)) oJ'') fix] at val
  have k' := S.const.inf k (kR l)
  have step := step_sampled_excess_sup (M := ⊤) (red.on oD) (fun z => red.on (oB z)) (by simp) (fun z => red.on (oE z)) (le_inf (mono k' k inf_le_left) le_top)
  rw [show sampledSystem₂ ⊤ (fun z => red (perm g (E z))) = (sampledSystem₂ ⊤ E).map red by rw [← sampled_perm g ⊤ E, map_sampled]; simp] at step
  refine ⟨_, _, k', le_inf lD (lR l), fun m n => ?_, ?_, Finset.card_insert_of_notMem new ▸ c.step step⟩
  · have := i m (by grind); have := indep l m (by grind); indep
  have := c.bdd
  simp only [size_map, size_sampled, rk_top, Nat.card_unique, Nat.cast_one, one_mul]
  rw [γ.map_add, Finset.sum_insert new, add_comm]
  refine add_le_add (le_trans ?_ (excess_mono₃ (inf_le_right (a := D)) le_rfl)) m
  rw [← (fnEmb S f).excess_hom_eq, Hom.map_sup]
  refine (h.mean_excess₂ (Q.values_of_const γ k') (Tracks.sup b val)).le.trans' (γ.mono fun z => ?_)
  rw [← red.map_sup_of_indep (On.indep_compl (oB z) (oE z))]; exact red.excess_spec_le ..

theorem eventually_hasCut (keeps : Q.KeepsShares γ) (b0 : 0 < b) (lt : b < c) (e : 0 < ε) (big : 2 * c ≤ ε * B) :
    ∀ᶠ n : ℕ in hyperfilter ℕ, ∀ᶠ r in atTop, ∃ X M, Low S c X ∧ Q.IsLattice γ (sysOver S f X) M ∧
      (M.map red).HasCut γ ((Q.member (.of (B / n) r) ^ n).map red) (b / (B * (1 / 2) ^ n)) X.rank ε := by
  have := h.isMean
  obtain ⟨b', l₁, l⟩ := exists_between lt
  obtain ⟨c', l₂, l₃⟩ := exists_between l
  have B0 : 0 < B := by nlinarith
  let V (n : ℕ) := S.sys (.of (B / n) (1 / n / n)) ^ n
  have pos : ∀ᶠ n : ℕ in hyperfilter ℕ, (0 : ℝ) < n := Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_gt_atTop 0)
  have v : S.variety.family.Even V (Pi.single 0 B) := S.even_members (fun _ => rfl) Nat.hyperfilter_le_atTop <| Fin.forall_fin_two.2
    ⟨tendsto_const_nhds.congr' (pos.mono fun n p => by simp only [Member.of_zero (div_pos B0 p), Pi.single_eq_same, Variety.family_unit]; field_simp),
      (tendsto_one_div_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop).congr'
        (pos.mono fun n p => by simp only [Member.of_one (by positivity : (0 : ℝ) < 1 / n / n), Variety.family_unit]; field_simp)⟩
  obtain ⟨T, κ, pad, late, low⟩ := exists_pad (S := S) (V := S.variety) S.spanning (.id _) (fun _ => rfl) (fun _ => rfl) id (fun _ _ _ _ _ => rfl)
    (fun r : ℕ => v.over.pow r) (a := fun _ => c') fun _ => by linarith
  obtain ⟨j, t⟩ := exists_timed v.over (v.thin (by simp [B0.ne'])) (div_pos (b0.trans l₁) B0).le
  obtain ⟨C, cut⟩ := (pad.hasCut_exact t v late (by simpa [B0.ne'])).exact t
  filter_upwards [pos, low c l₃, cut.cut (ε * (b / B)) (by positivity), t.time.eventually_const_le (div_lt_div_of_pos_right l₁ B0),
    cut.share.eventually_const_le (show 1 - ε / 2 < _ by
      linarith [Real.one_sub_le_exp_neg (b' / B), (div_lt_iff₀ B0).2 (show b' < ε / 2 * B by linarith)])]
    with n p low ⟨J, C', N, A, knife, cut, eC, (eT : _ = T n)⟩ time (share : _ ≤ _ / (T n).rank)
  rw [← eT] at low share
  have ⟨kn, _, x0⟩ := Sys.over_sys.1 low.over
  have apart := cut.kernel
  replace cut := cut.move knife kn (B := N ⊓ A) fun l => by have := cut.source l; have := cut.kernel l; indep
  rw [excess_eq_zero₂.2 le_rfl, mul_zero, add_zero] at cut
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_mul_atTop (mul_pos p p)).eventually (keeps cut.const (N ⊓ A) (ε / 2 * exc N A) (by positivity))]
    with r r0 gen
  rw [id] at gen
  have g := h.twist (.act S (.of 1 (n * n * r)))
  have eq : (Q.near (n * n * r)).member (.of (B / n) (1 / n / n)) = Q.member (.of (B / n) r) := congrArg Q.member <| by
    ext : 1 <;> simp (disch := positivity) [funext_iff, ← Leg.real_mul]; congr 1; field_simp
  have top : (V n).source = ⊤ := rk_eq_card.1 (show (V n).size = _ by simp [V, Members.sys])
  obtain ⟨M, D, _, f', lattice, val, small, cuts⟩ := exists_cuts g (V := Q.member (.of (B / n) r) ^ n) (fun l => by
    have := (Classical.epsilon_spec (p := fun Z => S.const Z ∧ IsCompl (⊤ : Ω.Sub Unit) Z) ⟨⊥, Class.bot _, isCompl_top_bot⟩).2
    rw [knife.copy, show (V n).fill _ = V n by rw [Sys.fill, top]; erw [eq_bot_of_top_isCompl this]; simpa [top] using (V n).sys_source, ← eq, sysOver_pow]
    exact (Sample.evaluates_member ..).pow n) kn apart cut
  have twisted := (h.isLattice_twist (.act S (.of 1 (n * n * r))) (M := M) low.over).1 lattice.isLattice
  rw [Symmetry.act_emb] at twisted
  refine ⟨_, M, low.act (n * n * r), twisted, ?_⟩
  have rank := ((lattice.hasRank g).map red).le
  simp only [rank_sysOver, SitedFieldEmbedding.rank_sysMap, Sys.rank_sys] at rank ⊢
  have mean : γ ((Q.member (.of (B / n) r) ^ n).map red).rank = (1 / 2) ^ n := by rw [rank_map, (HasRank.of_forall (x := (1 / 2) ^ n) (by simp)).mean_eq]; simp
  rw [show (V n).rank = (1 / 2) ^ n by simp [V]] at time
  replace cuts := cuts.cutsTo (w := γ) (t := b / (B * (1 / 2) ^ n)) (η := ε * exc N A * (1 / 2) ^ n)
    (by rw [size_map, size_pow, Sample.size_member, one_pow, mul_one, ← div_div, div_le_iff₀ (by positivity)]; exact time)
    (by simp only [size_map, size_pow, Sample.size_member, one_pow]; linear_combination small + ε * exc N A * time) (by simp)
  simp only [size_map, size_pow, Sample.size_member, one_pow] at cuts
  refine ⟨rank, _, _, mean.symm ▸ cuts, (cuts.isPart.rankLE rank).generates ?_⟩
  rw [← eC, Sys.rank_sys, Sys.rank_sys, le_div_iff₀ x0, ← Hulls.excess_inf_right_of_le₂ cut.le] at share
  rw [mean_rank_sampled, Weight.IsMean.mass_eq]; exact le_trans (by linarith) (gen D val)

end RankTwoForms.Heights.Gauss
