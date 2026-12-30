import Gln.GaussianModel.RankTwo.MainComponent.Frames.Defs
import Gln.GaussianModel.RankTwo.MainComponent.Frames.NearKernels
import Gln.GaussianModel.RankTwo.Multipliers.Jets.GreatestMinimiser

noncomputable section
namespace RankTwoForms.Points.Sample
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {w v : Weight Q.P} {l l' : Filter Q.P} {s t : Multiset Member} {M M' : Samp K Q.P} {A B : Q.P → K.Sub Unit} {N : K.Sub Unit}

variable (Q) in
theorem exists_values_plain [HasLim A] (e : sampledSystem₂ ⊤ A = Q.plain s) (w) : ∃ X, sys ⊤ X = S.prod s ∧ Q.Values w (fnOver S f X) A := by
  obtain ⟨X, x, -⟩ := S.exactly_prod s 0
  have k := Q.evaluates_plain w s
  rw [← x, sysOver_sys, show fnOver S f ⊤ = Fun.const K ⊤ by simp [← fnEmb_apply]] at k
  obtain ⟨B, _, b, k⟩ := evaluates_iff.1 k
  obtain ⟨g, -, k⟩ := sample_eq_iff.1 (k.trans e.symm)
  simp only [top_inf_eq] at k
  refine ⟨perm g X, x ▸ (sys_eq_iff.2 ⟨g, by simp, rfl⟩).symm, ?_⟩
  simpa [Values, ← fnEmb_apply, k] using Tracks.copy b g

theorem IsGeneric.generic_values_condition_pieces (h : Q.IsGeneric w) {X} [HasLim A] (a : Q.Values w (fnOver S f X) A) : w.IsMeanExchangeable A := .of_turn fun g ε e => by
  obtain ⟨Θ, c, -, -, d⟩ := S.swaps g ∅ Set.countable_empty (by simp) (X := X) trivial ε e
  refine ⟨f (S.const.toLin Θ), (h.mean_dist (X := fnOver S f (turn Θ X)) ?_ (Tracks.copy a g)).trans_lt ?_⟩
  · rw [← fnEmb_apply, map_turn, fnEmb_apply, fnOver_const S f c]
    have k := Q.values_const w (packAlong Unit (f (S.const.toLin Θ)))
    rw [Hom.map_packAlong] at k
    unfold turn pack left inter
    exact (Tracks.inf k ((Tracks.finsetInf (fun i : Unit => Tracks.comap a (.pull (·, i))) _).comap .fst)).map .snd
  · simpa only [← fnEmb_apply, ← (fnEmb S f).map_perm, (fnEmb S f).dist_eq] using d

namespace IsPiece

theorem iso (h : Q.IsPiece l s M) (i : M.Iso M') : Q.IsPiece l s M' := by
  obtain ⟨A, B, C, C', a, b, e, t, j, le⟩ := h
  exact ⟨A, B, C, C', a, b, e, t, j.trans i, le⟩

theorem mono (h : Q.IsPiece l s M) (i : l' ≤ l) : Q.IsPiece l' s M := by
  obtain ⟨A, B, C, C', a, b, e, t, j, le⟩ := h
  exact ⟨A, B, C, C', a, b, e, t.mono_left i, j, le⟩

variable (Q) in
theorem _root_.RankTwoForms.Points.Sample.samp_top_kernel_plain_eq (s) : sampledSystem₂ ⊤ (Q.plain s).kernel = Q.plain s :=
  eq_of_le_of_rk_le (le_top (a := (Q.plain s).source)) (by simp [show rk (Q.plain s).source = 1 from Q.size_plain]) ▸ Samp.sampled_source_kernel _

protected theorem plain : Q.IsPiece l s (Q.plain s) :=
  ⟨_, (Q.plain s).kernel, ⊤, ⊥, inferInstance, inferInstance, Q.samp_top_kernel_plain_eq s, by simpa using tendsto_const_nhds, by simp [samp_top_kernel_plain_eq]⟩

omit [ValuedField K] in
theorem piece_mul {T : Set Site} {A C C' B D D' : K.Sub Unit} (a : On T A) (c : On T C) (c' : On T C') (b : On Tᶜ B) (d : On Tᶜ D) (d' : On Tᶜ D') :
    C ⊓ D ⊓ (A ⊔ B ⊔ (C' ⊓ D ⊔ D' ⊓ C)) = C ⊓ D ⊓ (C ⊓ (A ⊔ C') ⊔ D ⊓ (B ⊔ D')) := by
  refine le_antisymm ?_ (le_inf inf_le_left ?_)
  · rw [inf_inf_sup c (Class.sup _ a c') d (Class.sup _ b d'), sup_sup_sup_comm]; gcongr <;> exact inf_le_left
  rw [inf_comm (C ⊓ D), ← inf_assoc, sup_inf_assoc_of_le _ inf_le_left, sup_comm (C ⊓ _), sup_inf_assoc_of_le _ (inf_le_left.trans inf_le_left)]
  grw [inf_le_right (a := C), inf_le_right (a := D), Indep.sup_inf (R := A) (by sites) (by sites), Indep.sup_inf (R := B) (by sites) (by sites)]; order

protected theorem mul (h : Q.IsPiece l s M) (h' : Q.IsPiece l t M') : Q.IsPiece l (s + t) (M * M') := by
  have off {s M} (h : Q.IsPiece l s M) {U : Set Site} (u : U.Countable) : ∃ (A B C C' : _) (T : Set Site), T.Countable ∧ Disjoint U T ∧ (∀ z, On T (A z)) ∧
      (∀ z, On T (B z)) ∧ On T (f C) ∧ On T (f C') ∧ sampledSystem₂ ⊤ A = Q.plain s ∧ Tendsto (fun z => dist (B z) (f C ⊓ (A z ⊔ f C'))) l (𝓝 0) ∧
      (sampledSystem₂ (f C) B).Iso M ∧ C' ≤ C := by
    obtain ⟨A, B, C, C', _, _, e, t, j, le⟩ := h
    obtain ⟨⟨T, c, n, a⟩, T', c', n', b⟩ := And.intro (exists_common_sites (f C) A) (exists_common_sites (f C') B)
    obtain ⟨g, d⟩ := Site.exists_disjoint (c.union c') u
    refine ⟨_, _, perm g C, perm g C', _, (c.union c').image g, d, fun z => On.image (On.inl (a z)) g, fun z => On.image (On.inr (b z)) g, ?_⟩
    rw [f.map_perm, f.map_perm]
    exact ⟨On.image (On.inl n) g, On.image (On.inr n') g, by simpa [e] using sampled_perm g ⊤ A,
      by simpa only [← Hom.map_sup, ← Hom.map_inf, (perm g).dist_eq] using t, by rwa [sampled_perm], (perm g).mono le⟩
  obtain ⟨A, B, C, C', T, u, -, a, b, c, c', e, k, i, l⟩ := off h Set.countable_empty
  obtain ⟨A', B', D, D', T', u', j, a', b', d, d', e', k', i', l'⟩ := off h' u
  have := HasLim.of_on u a; have := HasLim.of_on u b; have := HasLim.of_on u' a'; have := HasLim.of_on u' b'
  refine ⟨fun z => A z ⊔ A' z, fun z => f C ⊓ f D ⊓ (B z ⊔ B' z), C ⊓ D, C' ⊓ D ⊔ D' ⊓ C, inferInstance, inferInstance, ?_, ?_, ?_, by order⟩
  · simp [← e, ← e', sampled_mul_of_disjoint j (Class.top _) a (Class.top _) a']
  · refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) (by simpa using k.add k')
    simp only [Hom.map_inf, Hom.map_sup]
    grw [piece_mul (a z) c c' (On.compl (a' z) j) (On.compl d j) (On.compl d' j), dist_inf_inf, dist_sup_sup]
    simp
  · rw [Hom.map_inf, sampled_inf_kernel, ← sampled_mul_of_disjoint j c b d b']; exact i.mul i'

theorem exists_values [HasLim B] (h : Q.IsPiece w.ae s (sampledSystem₂ N B)) : ∃ X, Q.Values w X fun z => N ⊓ B z := by
  obtain ⟨A, B', C, C', _, _, e, t, j, le⟩ := h
  obtain ⟨X, -, a⟩ := Q.exists_values_plain e w
  obtain ⟨N', R, -, e⟩ := Samp.iso_iff.1 j
  obtain ⟨g, -, e⟩ := sample_eq_iff.1 e
  have b := Tracks.of_dist (Tracks.inf (Q.values_const w (f C)) (Tracks.sup a (Q.values_const w (f C')))) t
  exact ⟨_, by simpa only [e] using (Tracks.inf (Q.values_const w N') (b.image (Q.values_const w R))).copy g⟩

theorem old (h : Q.IsPiece w.ae s M) (g : Q.IsGeneric w) : M.HasMeanExchangeableKernel w := by
  obtain ⟨A, B, C, C', _, _, e, t, j, le⟩ := h
  obtain ⟨X, -, a⟩ := Q.exists_values_plain e w
  obtain ⟨N', R, -, rfl⟩ := Samp.iso_iff.1 j
  have := g.generic_values_condition_pieces a
  have : w.IsMeanExchangeable B := .of_near fun ε p => ⟨fun z => f C ⊓ (A z ⊔ f C'), inferInstance, by simpa [dist_comm _ (B _), w.eq_of_tendsto t]⟩
  infer_instance

theorem of_values {X C C'} [HasLim B] (g : Q.IsGeneric w) (g' : Q.IsGeneric v) (e : sys ⊤ X = S.prod s) (c : S.const C) (c' : S.const C') (l : C' ≤ C)
    (b : Q.Values w (fnOver S f (C ⊓ (X ⊔ C'))) B) (b' : Q.Values v (fnOver S f (C ⊓ (X ⊔ C'))) B) :
    Q.IsPiece (w.ae ⊔ v.ae) s (sampledSystem₂ (f (S.const.toLin C)) B) := by
  obtain ⟨A, _, a, e⟩ := (evaluates_iff (N := ⊤) (A := fnOver S f X)).1 (by simpa [← e, ← fnEmb_apply] using Q.evaluates_plain (w + v) s)
  have a := Tracks.inf (Q.values_of_const _ c) (Tracks.sup a (Q.values_of_const _ c'))
  rw [← fnEmb_apply, Hom.map_inf, Hom.map_sup] at b b'
  simp only [fnEmb_apply] at b b'
  refine ⟨A, B, S.const.toLin C, S.const.toLin C', inferInstance, inferInstance, e, .sup ?_ ?_, .refl _, S.const.toLin.mono c' c l⟩
  · simpa only [dist_self] using g.type.tendsto_dist b (a.of_le fun _ h => ((w.ae_add_iff v).1 h).1)
  · simpa only [dist_self] using g'.type.tendsto_dist b' (a.of_le fun _ h => ((w.ae_add_iff v).1 h).2)

end IsPiece

theorem _root_.RankTwoForms.Points.layerOf_sysOver {X : Sys Ω} {ν ν' : ℝ} (x : X.Over S.const ⊤) (p : 0 < ν) (q : 0 < ν') :
    layerOf (Fun.const K).range (sysOver S f X) ν ν' = sysOver S f (layerOf S.const X ν ν') := by
  obtain ⟨g, n, a⟩ := sys_eq_iff.1 (sysOver S f X).sys_source.symm
  have c {C : Ω.Sub Unit} (c : S.const C) : (Fun.const K).range (perm g (fnOver S f C)) := SubField.perm_mem _ g ⟨_, trivial, (fnOver_const S f c).symm⟩
  have h {ν : ℝ} (p : 0 < ν) : minimiser (Fun.const K).range ν (perm g (fnOver S f X.source)) (perm g (fnOver S f X.kernel)) =
      perm g (fnOver S f (minimiser S.const ν X.source X.kernel)) :=
    have m := isMinimiser x.source p.le X.kernel
    Jets.minimiser_eq (A := X.kernel) ⟨p.le, c x.source, c m.mem, (perm g).mono ((fnEmb S f).mono m.le),
      by rw [unnormalisedHull_perm, rawHull_fnOver S f x.source _ p.le]; simpa [← fnEmb_apply] using m.eq⟩ x.source p one_pos
      (fun _ t => by rw [unnormalisedHull_perm, rawHull_fnOver S f x.source _ t, mul_one]) (by simp [← fnEmb_apply])
  rw [layerOf, layerOf, ← n, ← a, h p, h q, sysOver_sys]
  exact (sys_eq_iff.2 ⟨g, rfl, by simp [← fnEmb_apply]⟩).symm

end RankTwoForms.Points.Sample

namespace RankTwoForms.Component.Surface
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Points

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {s t : Multiset Member} {M M' : Samp K Q.P} {σ σ' η η' : ℝ} {m : Member × Member}

theorem ae_eq : 𝓢.ae = (𝓢.w + 𝓢.g).ae := Filter.ext fun _ => (Weight.ae_add_iff ..).symm

theorem _root_.RankTwoForms.Component.pair_add (j k j' k') : pair m (j + j') (k + k') = pair m j k + pair m j' k' := by
  simp only [pair, Multiset.replicate_add]; abel

namespace Piece

theorem iso (h : 𝓢.Piece s σ M) (i : M.Iso M') : 𝓢.Piece s σ M' := ⟨h.1.iso i, h.2, i.rank_eq ▸ h.3⟩

variable (𝓢) in
protected theorem plain (s) : 𝓢.Piece s 1 (Q.plain s) := ⟨.plain, one_pos, by simp⟩

protected theorem mul (h : 𝓢.Piece s σ M) (k : 𝓢.Piece t σ' M') : 𝓢.Piece (s + t) (σ * σ') (M * M') :=
  ⟨h.1.mul k.1, mul_pos h.2 k.2, fun z => by simp only [Samp.rank_mul, h.3, k.3, Multiset.card_add]; ring⟩

theorem mean_rank (h : 𝓢.Piece s σ M) : 𝓢.w M.rank = σ * (1 / 2) ^ s.card := by rw [funext h.3, Weight.const]; simp
theorem rank_eq (h : 𝓢.Piece s σ M) (z) : M.rank z = 𝓢.w M.rank := by rw [h.3, h.mean_rank]
theorem rank_pos (h : 𝓢.Piece s σ M) : 0 < 𝓢.w M.rank := by have := h.2; rw [h.mean_rank]; positivity

theorem share_eq {N J A} [HasLim A] (h : 𝓢.Piece s σ (sampledSystem₂ N A)) (F : 𝓢.Fits Q) (l : J ≤ N) : 𝓢.g.share A J = 𝓢.w.share A J := by
  obtain ⟨X, a⟩ := (h.1.mono ae_eq.ge).exists_values
  have e (z) : exc J (N ⊓ A z) = exc J (A z) := (excess_mono₃ le_rfl inf_le_right).antisymm' (by grw [excess_inf_le₂, excess_eq_zero₂.2 l, zero_add])
  simpa only [Weight.share, e] using
    (F.gauss.share_eq (a.of_le (le_sup_right.trans ae_eq.le)) J).trans (F.generic.share_eq (a.of_le (le_sup_left.trans ae_eq.le)) J).symm

end Piece

theorem Fits.exists_values (F : 𝓢.Fits Q) {X} {N : K.Sub Unit} (x : fnField S f X) (l : X ≤ Fun.const K N) :
    ∃ (B : _) (_ : HasLim B), Q.Values 𝓢.w X B ∧ Q.Values 𝓢.g X B ∧ ∀ z, B z ≤ N ∧ rk (B z) = rk X := by
  have t : TendsToType 𝓢.ae (fun _ => (Fun.const K).invOn) Q.value fun m => fnOver S f (S.member m) :=
    fun _ _ p g K c => (F.generic.type p g K c).sup (F.gauss.type p g K c)
  obtain ⟨A, a⟩ := t.exists_values x
  obtain ⟨T, u, o, n⟩ := Site.exists_large ((eventually_on X).and (eventually_on N))
  obtain ⟨v, i, d⟩ := Site.exists_new ℕ u
  obtain ⟨B, b, k⟩ := t.exists_values_rk a (M := ⊥) (N := Fun.const K N) (U := .range v) (Class.bot _) ⟨N, trivial, rfl⟩ bot_le l u
    (Set.infinite_of_injective_forall_mem i fun n => ⟨⟨n, rfl⟩, d n⟩) o (Class.bot _) ((Fun.const K).on n)
  simp only [SitedFieldEmbedding.invOn_apply] at k
  exact ⟨B, .of_on (u.union (Set.countable_range v)) fun z => (k z).1, b.of_le le_sup_left, b.of_le le_sup_right, fun z => (k z).2.2⟩

theorem Fits.exists_piece (F : 𝓢.Fits Q) {O} (h : IsPieceOf S.const O (S.prod s)) (p : 0 < O.rank) :
    ∃ M Y, 𝓢.Piece s (O.rank / (1 / 2) ^ s.card) M ∧ Q.Evaluates 𝓢.w (sysOver S f O) Y ∧ Frames.Near 𝓢.w M Y 0 := by
  obtain ⟨C', C, N, X, c', c, l, -, e, rfl⟩ := h
  obtain rfl : N = ⊤ := eq_of_le_of_rk_le le_top (by simpa using (congrArg Sys.size e).ge)
  have q : fnOver S f (C ⊓ (X ⊔ C')) = Fun.const K (f (S.const.toLin C)) ⊓ fnOver S f (X ⊔ C') := by
    rw [← fnOver_const S f c, ← fnEmb_apply, Hom.map_inf, fnEmb_apply, fnEmb_apply]
  obtain ⟨B, i, b, b', k⟩ := F.exists_values (fnOver_mem S f _) (q.trans_le inf_le_left)
  obtain ⟨D, _, d, -⟩ := F.generic.exists_values (fnOver_mem S f (X ⊔ C'))
  refine ⟨_, sampledSystem₂ (f (S.const.toLin C)) D, ⟨.of_values F.generic F.gauss e c c' l b b', by positivity, fun z => ?_⟩, ?_,
    _, _, _, i, inferInstance, rfl, sampled_inf_kernel .., ?_⟩
  · rw [div_mul_cancel₀ _ (by positivity), Samp.rank_sampledSystem, Sys.rank_sys, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_of_le_right (k z).1, (k z).2, ← fnEmb_apply,
      (fnEmb S f).rk_eq, f.rk_eq, S.const.toLin.rk_eq c]
  · rw [sysOver_sys, fnOver_const S f c]; exact Sample.evaluates_sys d _
  · rw [q] at b; exact ((F.generic.values_iff (Tracks.inf (Q.values_const _ _) d)).1 b).le

theorem Fits.exists_lattice (F : 𝓢.Fits Q) {O} (h : IsPieceOf S.const O (S.prod s)) (p : 0 < O.rank) (l : Q.IsLattice 𝓢.w (sysOver S f (O * S.prod t)) M) :
    ∃ Y M', 𝓢.Piece s (O.rank / (1 / 2) ^ s.card) Y ∧ (Y * Q.plain t).Iso M' ∧ Frames.Near 𝓢.w M M' 0 := by
  obtain ⟨⟨Y, Y', y, e, n⟩, Z, z, i⟩ := And.intro (F.exists_piece h p) l
  rw [sysOver_mul] at z
  exact ⟨Y, (((Frames.near_of_evaluates F.generic z (e.mul (Q.evaluates_plain _ t))).trans
    (by simpa using n.symm.mul (V := Q.plain t) fun _ => Q.rank_plain)).exists_iso i).imp fun _ h => ⟨y, h⟩⟩

end RankTwoForms.Component.Surface
