import Gln.GaussianModel.RankTwo.SecondReduction.Frames.LargePrime.Subsequences
import Gln.GaussianModel.RankTwo.MainComponent.Frames.FarSurface
import Gln.GaussianModel.RankTwo.Points.Cuts.Chains
import Gln.GaussianModel.RankTwo.Points.Skew.Main
import Gln.GaussianModel.RankTwo.Descent.Modules.FlatSubspaces
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Points

section
variable {K : Lin} [Tensor K] {P : Type} {w : Weight P} {A B : P → K.Sub Unit} {S T U : Set Site} {d η : ℝ}

theorem exists_away (s : S.Countable) (t : T.Countable) (u : U.Countable) : ∃ g : Equiv.Perm Site, (∀ x ∈ S, g x = x) ∧ ∀ x ∈ T, x ∉ S → g x ∉ U := by
  obtain ⟨v, inj, new⟩ := Site.exists_new ℕ (s.union u)
  obtain ⟨g, f, l⟩ := RankTwoForms.exists_perm_into s t (Set.infinite_range_of_injective inj) (Set.disjoint_right.2 (by grind))
  refine ⟨g, f, fun x m n => ?_⟩
  obtain k | ⟨j, e⟩ := l ⟨x, m, rfl⟩
  · exact (n (g.injective (f _ k) ▸ k)).elim
  · exact e ▸ fun m => new j (.inr m)

theorem wearsOff (h : w.CutSharesBoundedOffCountable ⊤ A B d η) (s : S.Countable) (t : T.Countable) (a : ∀ z, On S (A z)) (b : ∀ z, On T (B z)) : w.CutSharesBoundedOff ⊤ A B S T d η := by
  obtain ⟨S', T', s', t', h⟩ := h
  intro n Y g c
  obtain ⟨π, f, away⟩ := exists_away s (Set.countable_iUnion fun l => t.image (g l)) s'
  choose U u o using fun l => exists_on (perm π (Y l))
  choose ρ e off using fun l => exists_away t t' ((s'.union (u l)).preimage (π * g l).injective)
  refine le_of_eq_of_le ?_ (h (n := n) (Y := fun l => perm π (Y l)) (g := fun l => π * g l * ρ l) ⟨le_top, fun _ _ l => (perm π).mono (c.anti l), fun l lt => ⟨?_, ?_⟩⟩)
  · congr! 3 with l _ z
    rw [← (perm π).excess_hom_eq, perm_mul, perm_mul, On.fixed (b z) (e l), Hom.map_sup, Hom.map_sup, On.fixed (a z) f]
  · refine Set.disjoint_right.2 (Set.forall_mem_image.2 fun x m k => ?_)
    by_cases i : x ∈ T
    · exact away (g l x) (Set.mem_iUnion_of_mem l ⟨x, i, rfl⟩) ((c.sites l lt).1.notMem_of_mem_right ⟨x, i, rfl⟩) (by simpa [e l x i] using k)
    · exact off l x m i (.inl k)
  refine On.mono (On.inter (o l) (On.image (c.sites l lt).2 π)) ?_
  rintro _ ⟨k, y, n, rfl⟩ ⟨x, m, eq⟩
  by_cases i : x ∈ T
  · exact n ⟨x, i, by simpa [e l x i] using eq⟩
  · exact off l x m i (.inr (eq ▸ k :))

variable [ValuedField K] {φ : K.Map Unit Unit}

structure IsBasis (φ : K.Map Unit Unit) : Prop where
  bijective : Function.Bijective φ
  up : φ.act (ball 0) ≤ ball 0
  down : ball 0 ≲ φ.act (ball 0)

theorem map_lat_graph (φ : K.Map Unit Unit) :
    (lat φ.graph.relSymm).map .snd = φ.submodulePreimage (ball 0) ⊓ ball 0 ∧ (lat φ.graph.relSymm).map .fst = φ.act (ball 0) ⊓ ball 0 := by
  have rel (y x) : (lat φ.graph.relSymm).Rel y x ↔ sub.onMap φ x = y ∧ y ∈ (ball 0 : K.Mod Unit) ∧ x ∈ (ball 0 : K.Mod Unit) :=
    and_congr (by rw [Hom.map_relSymm, Hom.map_graph]; exact rel_relSymm.trans Lin.Map.rel_graph) (by rw [← ball_prod]; exact mem_prod)
  constructor <;> ext <;> simp only [mem_map_snd, mem_map_fst, rel, Lin.Sub.mem_inf, mem_act, mem_preact] <;> grind

theorem gain_eq (bij : Function.Bijective φ) (o : On S φ.graph.relSymm) (a : ∀ z, On S (A z)) (b : ∀ z, On T (B z)) {g : Equiv.Perm Site}
    (d : Disjoint S (g '' T)) {X Y} (l : Y ≤ X) : letI C z := ValuedField.red (φ.preimage (A z ⊔ perm g (B z)))
      (w fun z => exc X (Y ⊔ (red (φ.preimage (A z)) ⊔ perm g (red (B z))))) = w.share C X - w.share C Y := by
  rw [Weight.share, Weight.share, ← Weight.map_sub]; congr! 2 with z
  have b := On.mono (On.image (b z) g) d.subset_compl_left
  have e : φ.preimage (perm g (B z)) = perm g (B z) := eq_of_le_of_rk_le (by
    simpa [← Lin.Map.preimage.eq_1, φ.injective_iff.1 bij.1] using
      (Descent.flat_of_tensor (perm g (B z))).relImage_sup_le (X := ⊥) ⟨S, Class.bot _, b⟩ ⟨S, o, b⟩) (by simp [Lin.Map.rk_preimage, φ.surjective_iff.1 bij.2, exc])
  have a : On S (φ.preimage (A z)) := by simpa [Lin.Map.preimage] using Class.relImage _ o (a z)
  rw [← φ.image_inv (_ ⊔ _) bij, Lin.Map.image_sup, φ.image_inv, φ.image_inv, e, red.map_sup_of_indep ⟨S, a, b⟩, red.map_perm]
  generalize red (φ.preimage (A z)) ⊔ _ = C
  simp [exc, ← sup_assoc, l]

end

theorem eventually_of_frequently {α β : Type*} {l : Filter α} {m : Filter β} [l.IsCountablyGenerated] [CountableInterFilter m] {p : β → α → Prop}
    (h : ∃ᶠ s in m, ∀ᶠ x in l, p s x) : ∀ᶠ x in l, ∃ᶠ s in m, p s x := by
  by_contra! n
  obtain ⟨x, t, n⟩ := exists_seq_forall_of_frequently n
  obtain ⟨s, a, b⟩ := (h.and_eventually (eventually_countable_forall.2 n)).exists
  exact (t.eventually a).exists.elim b

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] [IsRich L] {W : AllFields τ L} {F : Far W} [Tensor Ω] [Complete Ω]
  {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {f : SitedFieldEmbedding S.const.lin F.K} {φ : F.K.Map Unit Unit} {ψ : F.I → L.Map Unit Unit}
  {B : Ω.Sub Unit} {A : F.Pt → F.K.Sub Unit} {d η : ℝ}
set_option linter.unusedSectionVars false

theorem IsBasis.subseq (h : IsBasis φ) [HasLim fun i => (ψ i).graph] (e : (F.limit.lim fun i => (ψ i).graph) = φ.graph.relSymm) :
    ∀ᶠ s in F.subsequenceFilter, ∃ φ', IsBasis φ' ∧ (s.limit.lim fun n => (ψ (s.idx n)).graph) = φ'.graph.relSymm := by
  obtain ⟨d, p, l⟩ := h.down.exists_pos
  have r := Far.Restricts.lat fun i => (ψ i).graph
  rw [e] at r
  filter_upwards [(Far.Restricts.ball le_rfl).le (r.map .snd) (by simpa [map_lat_graph] using act_le_iff.1 h.up),
    (Far.Restricts.ball p.le).le (r.map .fst) ((map_lat_graph φ).2 ▸ le_inf (by simpa using l) (ball_le_ball p.le))] with s a b
  have rank : rk (s.limit.lim fun n => (ψ (s.idx n)).graph) = 1 := (s.limit.point.rk_eq _).trans (rk_ultralimit_eq (by simp))
  generalize (s.limit.lim fun n => (ψ (s.idx n)).graph) = X at *
  have total : X.relSymm.map .fst = ⊤ := by rw [show X.relSymm.map .fst = X.map .snd by ext; simp only [mem_map_fst, mem_map_snd, rel_relSymm]]; simpa using span.mono a
  obtain ⟨φ, rfl⟩ : ∃ φ : s.far.K.Map Unit Unit, φ.graph.relSymm = X :=
    ⟨.ofGraph _ total (by simpa only [total, rk_relSymm, rank, Lin.Sub.comap_top, top_inf_eq, rk_top, Nat.card_unique, Nat.cast_one, left_eq_add, rk_eq_zero] using
      PSpec.rk_comap_fst_inf X.relSymm ⊤), by simp⟩
  simp only [map_lat_graph, le_inf_iff] at a b
  have onto : Function.Surjective φ := φ.surjective_iff.2 (by simpa using span.mono b.1)
  exact ⟨φ, ⟨⟨(φ.injective_iff_surjective rfl).2 onto, onto⟩, act_le_iff.2 a.1, ball_within b.1 0⟩, rfl⟩

theorem values_trueValue (good : F.IsGood R f) {a : R.Expr Unit} (z : R.base.toClass.adjoin (allCopies S.letter) (R.generic a)) :
    (F.sample R f).Values F.gauss (fnEmb S f (R.generic a)) (F.trueValue R a) := by
  have t := good.generic_gauss.type
  obtain ⟨b, e, v, -⟩ := good.embeds.exists_expr le_sup_right t (x := id) z
  obtain ⟨c, h⟩ := a.exists_inf b
  have l (z) : F.trueValue R c z ≤ F.trueValue R a z ⊓ F.trueValue R b z := by simp only [Far.trueValue_eq, h]; exact F.limit.lim_inf_le ..
  exact Far.Embeds.values_of_le le_sup_right t rfl (Far.Embeds.values_of_le le_sup_right t ((h ..).trans (inf_eq_left.2 e.ge)) v
    fun z => .inl ((l z).trans inf_le_right)) fun z => .inr ((l z).trans inf_le_left)

theorem eventually_share (good : F.IsGood R f) (bij : Function.Bijective φ) [HasLim fun i => (ψ i).graph]
    (e : (F.limit.lim fun i => (ψ i).graph) = φ.graph.relSymm) (v : (F.sample R f).Values F.gauss (fnEmb S f B) A) (Z : F.I → L.Sub Unit) [HasLim Z] :
    ∀ᶠ s in F.subsequenceFilter, ∀ f' A' (φ' : s.far.K.Map Unit Unit), s.far.IsGood R f' → Function.Bijective φ' →
      (s.limit.lim fun n => (ψ (s.idx n)).graph) = φ'.graph.relSymm → (s.far.sample R f').Values s.far.gauss (fnEmb S f' B) A' →
        s.far.gauss.share (fun z => red (φ'.preimage (A' z))) (red (s.limit.lim fun n => Z (s.idx n))) =
          F.gauss.share (fun z => red (φ.preimage (A z))) (red (F.limit.lim Z)) := by
  have pick (k : ℕ) : ∃ a : R.Expr Unit, R.base.toClass.adjoin (allCopies S.letter) (R.generic a) ∧ dist B (R.generic a) < 1 / (k + 1) := by
    obtain ⟨Z, z, near⟩ := Class.closure_iff.1 (SubField.adjoin_iff_span.1 (R.generate.ge (X := B) trivial)) _ (Nat.one_div_pos_of_nat (n := k))
    obtain ⟨a, rfl, -⟩ := good.embeds.exists_expr le_sup_right good.generic_gauss.type (x := id) z
    exact ⟨a, z, near⟩
  choose a mem near using pick
  let X (k) (p : RayPrime) (z) := (a k).eval R.emb.toPHom (allCopies (Y.letter (far p z)))
  have key (k : ℕ) {F : Far W} {f A} {φ : F.K.Map Unit Unit} {ψ : F.I → L.Map Unit Unit} (good : F.IsGood R f) (bij : Function.Bijective φ) [HasLim fun i => (ψ i).graph]
      (e : (F.limit.lim fun i => (ψ i).graph) = φ.graph.relSymm) (v : (F.sample R f).Values F.gauss (fnEmb S f B) A) (Z) :
      ∃ c, |F.gauss.share (fun z => red (φ.preimage (A z))) (red Z) - c| ≤ 1 / (k + 1) ∧ Tendsto (fun j : ℕ => (F.gauss fun z => len (lat Z)
        (ball (1 / (j + 1)) ⊔ lat (F.limit.lim fun i => (ψ i).graph.relImage (X k (F.p i) (z i))) ⊔ ball (1 / (j + 1)))) * (j + 1)) atTop (𝓝 c) := by
    have t := values_trueValue good (mem k)
    refine ⟨_, ?_, ((F.gauss.steady_iff.1 ((F.steady_gauss R f).allSteady t φ.graph.relSymm) Z).comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)).congr fun j => ?_⟩
    · grw [← near k, ← (fnEmb S f).dist_eq, ← good.generic_gauss.mean_dist v t, Weight.share, Weight.share, F.gauss.abs_sub_le]
      refine F.gauss.mono fun z => ?_
      grw [← φ.dist_preimage_le, ← red.dist_le]
      rw [relImage_relSymm, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
      exact ⟨(excess_triangle₄ ..).trans (add_le_add le_rfl ((excess_le_dist₂ ..).trans (dist_comm ..).le)), (excess_triangle₄ ..).trans (add_le_add le_rfl (excess_le_dist₂ ..))⟩
    rw [← Weight.mul_const]; refine F.gauss.congr fun z => ?_
    rw [F.limit.lim_relImage_of_iso (by simp) (by rw [e, ← relPreimage_bot, relPreimage_relSymm]; exact φ.image_bot)
      (by rw [e, ← relImage_bot, relImage_relSymm]; exact φ.injective_iff.1 bij.1), e, ← Far.trueValue_eq,
      excMod_eq_excess .., excess_eq_len .., raiseMod_redMod .., raiseMod_redMod .., len_sup_of_le le_sup_right, sup_comm (ball _), sup_right_idem]
    simp
  filter_upwards [eventually_countable_forall.2 fun x : ℕ × ℕ => (Far.Restricts.lat Z).gauss (X := fun i z => (ψ i).graph.relImage (X x.1 (F.p i) z))
    (fun _ => inferInstance) (Nat.one_div_pos_of_nat (n := x.2)) (.ball (Nat.one_div_pos_of_nat (n := x.2)).le)] with s h f' A' φ' good' bij' e' v'
  have zero : Tendsto (fun k : ℕ => 1 / (k + 1 : ℝ)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine eq_of_abs_sub_nonpos ((ge_of_tendsto' (zero.add zero) fun k => ?_).trans (add_zero 0).le)
  obtain ⟨⟨c, l, t⟩, c', l', t'⟩ := And.intro (key k good bij e v (F.limit.lim Z))
    (key k (ψ := fun n => ψ (s.idx n)) good' bij' e' v' (s.limit.lim fun n => Z (s.idx n)))
  obtain rfl := tendsto_nhds_unique t (t'.congr fun j => congrArg (· * _) (h (k, j)))
  exact (abs_sub_le _ c _).trans (add_le_add l' (abs_sub_comm c _ ▸ l))

theorem wears_iff (good : F.IsGood R f) (bij : Function.Bijective φ) [HasLim A] (v : (F.sample R f).Values F.gauss (fnEmb S f B) A) {k} (u : Fin k → Member) :
    ((sampledSystem₂ ⊤ (φ.preimage <| A ·)).map red).SampledCutSharesBounded F.gauss (((F.sample R f).plain (Finset.univ.val.map u)).map red) d η ↔
      F.gauss.CutSharesBoundedOffCountable ⊤ (fun z => red (φ.preimage (A z))) (fun z => red (Stable.prodKer S u (F.value Y.toRules z))) (d * (1 - rk B))
        (η * ((1 - rk B) * (1 / 2) ^ k)) := by
  have e : (F.sample R f).plain (Finset.univ.val.map u) = sampledSystem₂ ⊤ fun z => Stable.prodKer S u (F.value Y.toRules z) := by
    rw [Stable.sample_values_lemma2 S u (F.sample R f).on_value, Sample.plain, Multiset.map_map]; rfl
  have : HasLim (φ.preimage <| A ·) := by unfold Lin.Map.preimage; infer_instance
  have r : (F.gauss fun z => rk (A z)) = rk B := (good.generic_gauss.mean_rk v).trans (by simp)
  have : HasLim fun z => Stable.prodKer S u (F.value Y.toRules z) := by unfold Stable.prodKer; infer_instance
  simp only [e, Samp.map_sampled, red.map_top, top_inf_eq]
  rw [Samp.cutBound_samp_iff fun _ => le_top]
  simp [Samp.rank_mul', Weight.share, exc, Lin.Map.rk_preimage, φ.surjective_iff.1 bij.2, Stable.rk_prodKer S u ((F.sample R f).on_value _) ((F.sample R f).rk_value _), r]

variable (F R) in
def AllCutsGainBounded (B : Ω.Sub Unit) (m : Multiset Member) (d η : ℝ) : Prop := ∀ ⦃f A φ⦄ [HasLim A], F.IsGood R f → IsBasis φ →
  (F.sample R f).Values F.gauss (fnEmb S f B) A → ((sampledSystem₂ ⊤ (φ.preimage <| A ·)).map red).SampledCutSharesBounded F.gauss (((F.sample R f).plain m).map red) d η

theorem allCutsGainBounded_of_exists {m} (h : ∀ f, F.IsGood R f → ∃ (A : _) (_ : HasLim A), (F.sample R f).Values F.gauss (fnEmb S f B) A ∧
    ∀ φ, IsBasis φ → ((sampledSystem₂ ⊤ (φ.preimage <| A ·)).map red).SampledCutSharesBounded F.gauss (((F.sample R f).plain m).map red) d η) : AllCutsGainBounded F R B m d η := by
  intro f A φ _ good b v
  obtain ⟨⟨A', _, v', h⟩, k, u, rfl, -⟩ := And.intro (h f good) (Far.exists_prodKer (F := F) (R := R) (f := f) m)
  obtain ⟨S, T, s, t, h⟩ := (wears_iff good b.1 v' u).1 (h φ b)
  refine (wears_iff good b.1 v u).2 ⟨S, T, s, t, fun n Z g c => (Finset.sum_le_sum fun l _ => ?_).trans (h c)⟩
  refine le_of_le_of_eq ?_ (add_eq_left.2 ((good.generic_gauss.mean_dist v' v).trans (dist_self _)))
  rw [← Weight.map_add]; refine F.gauss.mono fun z => (excess_triangle₄ ..).trans (add_le_add le_rfl ?_)
  grw [excess_sup_sup, excess_sup_sup, red.excess_spec_le (φ.preimage _), φ.excess_preimage_le₄]; simpa using excess_le_dist₂ _ _

theorem exists_red_lim {Z : F.K.Res.Sub Unit} {T : Set Site} (t : T.Countable) (o : On Tᶜ Z) :
    ∃ X, HasLim X ∧ ValuedField.red (F.limit.lim X) = Z ∧ ∀ i, On Tᶜ (X i) := by
  obtain ⟨U, l, u, o⟩ := On.exists_countable o
  obtain ⟨X, V, -, -, d, k, -, rfl⟩ := exists_lift_fresh (Y := ⊤) u t (Class.top _) o (by simp)
  obtain ⟨X, x, off, rfl⟩ := F.limit.exists_lim_off t (On.mono k (Set.union_subset l d.subset_compl_left))
  exact ⟨X, x, rfl, off⟩

theorem eventually_red_le {X Z : F.I → L.Sub Unit} [HasLim X] [HasLim Z] (l : ValuedField.red (F.limit.lim X) ≤ ValuedField.red (F.limit.lim Z)) :
    ∀ᶠ s : F.Subseq in F.subsequenceFilter, ValuedField.red (s.limit.lim fun n => X (s.idx n)) ≤ ValuedField.red (s.limit.lim fun n => Z (s.idx n)) := by
  filter_upwards [eventually_countable_forall.2 fun j => (Far.Restricts.lat X).len_sup_ball (Nat.one_div_pos_of_nat (n := j)) (.lat Z)] with s h
  have t {K : Lin} [Tensor K] [ValuedField K] (X Z : K.Sub Unit) := (tendsto_len_sup_div (lat_le_ball X) (lat Z)).comp
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  simpa only [fib_lat, excess_eq_zero₂.2 l, excess_eq_zero₂] using tendsto_nhds_unique ((t _ _).congr fun j => congrArg (· / _) (h j)) (t _ _)

theorem values_product (v : (F.sample R f).Values F.gauss (fnEmb S f B) A) {k} (u : Fin k → Member) (g) : (F.sample R f).Values F.gauss
    (fnEmb S f (B ⊔ perm g (Stable.prodKer S u S.member))) fun z => A z ⊔ perm g (Stable.prodKer S u (F.value Y.toRules z)) := by
  rw [Hom.map_sup, SitedFieldEmbedding.map_perm]; refine v.sup (.copy ?_ g)
  unfold Stable.prodKer
  induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
  | empty => simpa using (F.sample R f).values_bot F.gauss
  | cons i _ _ h => simp only [Finset.sup_cons, Hom.map_sup, SitedFieldEmbedding.map_perm]; exact .sup (.copy ((F.sample R f).values_member _ _) _) h

theorem allCutsGainBounded_of_frequently {m} (h : ∃ᶠ s in F.subsequenceFilter, (∃ f, s.far.IsGood R f) ∧ AllCutsGainBounded s.far R B m d η) : AllCutsGainBounded F R B m d η := by
  intro f A φ _ good b v
  obtain ⟨k, u, rfl, -⟩ := Far.exists_prodKer (F := F) (R := R) (f := f) m
  obtain ⟨ψ, _, e⟩ := F.limit.exists_lim_map (φ.inv b.1)
  rw [Lin.Map.graph_inv] at e
  obtain ⟨U, cU, oA, oψ, oB⟩ : ∃ U : Set Site, U.Countable ∧ (∀ z, On U (A z)) ∧ (∀ i, On U (ψ i).graph) ∧ On U B := by
    obtain ⟨⟨_, a, x⟩, ⟨_, b, y⟩, _, c, z⟩ := And.intro (HasLim.exists_on A) (And.intro (HasLim.exists_on fun i => (ψ i).graph) (exists_on B))
    exact ⟨_, a.union (b.union c), fun _ => On.inl (x _), fun _ => On.inr (On.inl (y _)), On.inr (On.inr z)⟩
  obtain ⟨T, cT, oV⟩ : ∃ T : Set Site, T.Countable ∧ ∀ (F : Far W) z, On T (Stable.prodKer S u (F.value Y.toRules z)) :=
    ⟨_, Set.countable_iUnion fun i : Fin k => Y.countable.image (Stable.place S i), fun F z => Class.finsetSup _ fun i _ =>
      On.mono (On.image (F.on_member ..) _) (Set.subset_iUnion_of_subset i le_rfl)⟩
  refine (wears_iff good b.1 v u).2 ⟨U, T, cU, cT, fun n Z g c => ?_⟩
  choose X _ eq off using fun l => exists_red_lim (Z := Z l) (Set.countable_iUnion fun _ : l < n => cT.image (g l))
    (by by_cases h : l < n; exacts [by simpa only [h, Set.iUnion_true] using (c.sites l h).2, by simp [h]])
  obtain ⟨s, ⟨⟨f', good'⟩, h⟩, ⟨φ', b', e'⟩, share, anti⟩ := (h.and_eventually ((b.subseq e).and
    ((eventually_countable_forall.2 fun x : ℕ × ℕ => eventually_share good b.1 e (values_product v u (g x.1)) (X x.2)).and
      (eventually_countable_forall.2 fun l => eventually_red_le (X := X (l + 1)) (Z := X l) (by rw [eq, eq]; exact c.anti l.le_succ))))).exists
  obtain ⟨A', _, v', oA'⟩ := good'.generic_gauss.exists_values_on (X := fnEmb S f' B) (fnOver_mem S f' B) ((fnEmb S f').on oB)
  refine le_of_eq_of_le (Finset.sum_congr rfl fun l m => ?_) (wearsOff ((wears_iff good' b'.1 v' u).1 (h good' b' v')) cU cT
    (fun z => red.on (by simpa [e', Lin.Map.preimage] using Class.relImage _ (s.limit.on_lim (.of_forall fun n => oψ (s.idx n))) (oA' z))) (fun _ => red.on (oV ..))
    (g := g) ⟨le_top, antitone_nat_of_succ_le (f := fun l => ValuedField.red (s.limit.lim fun n => X l (s.idx n))) anti,
      fun l h => ⟨(c.sites l h).1, red.on (s.limit.on_lim (.of_forall fun n => by simpa only [h, Set.iUnion_true] using off l (s.idx n)))⟩⟩)
  have d := (c.sites l (Finset.mem_range.1 m)).1
  rw [gain_eq b.1 (e ▸ F.limit.on_lim (.of_forall oψ)) oA (oV F) d (c.anti l.le_succ),
    gain_eq b'.1 (e' ▸ s.limit.on_lim (.of_forall fun _ => oψ _)) oA' (oV s.far) d (anti l),
    share (l, l) f' _ φ' good' b'.1 e' (values_product v' u (g l)), share (l, l + 1) f' _ φ' good' b'.1 e' (values_product v' u (g l)), eq, eq]

end RankTwoForms.Congruence.Fibre
