import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.LatticesInPieces
import Gln.GaussianModel.RankTwo.Heights.Frames.BalancedLatticeSections
import Gln.GaussianModel.RankTwo.MainComponent.Frames.NearKernels
import Gln.GaussianModel.RankTwo.Points.Values.Products
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Charts

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Bounded
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Points Heights Filter
open RankTwoForms.Integers (Piece)

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {T : Set Site}

theorem sys_eq (N : Piece S) : N.sys = sys (S.const.incl N.C) (N.eval S.const.incl S.member) := rfl

theorem countable_sites (N : Piece S) : N.sites.Countable := Set.countable_iUnion fun _ => S.countable.image _

instance (Q : Sample S f) (N : Piece S) : HasLim fun z => N.eval f (Q.value z) := .of_on (countable_sites N) fun z => N.on_eval f (Q.on_value z)

theorem exists_plain (Q : Sample S f) (s : Multiset Member) (c : T.Countable) : ∃ N : Piece S, N.C = ⊤ ∧ N.C' = ⊥ ∧ Disjoint T N.sites ∧ N.sys = S.prod s ∧
    sampledSystem₂ ⊤ (fun z => N.eval f (Q.value z)) = Q.plain s := by
  obtain ⟨l, rfl⟩ : ∃ l : List Member, ↑l = s := ⟨_, Multiset.coe_toList s⟩
  let N : Piece S := ⟨Fin l.length, Stable.place S, (l[·]), fun _ _ n => (Stable.exists_places S).choose_spec (Fin.val_injective.ne n), ⊤, ⊥, bot_le, Class.top _, Class.bot _⟩
  have e {K : Lin} [Tensor K] (f : SitedFieldEmbedding _ K) (v) : N.eval f v = Stable.prodKer S (fun i : Fin l.length => l[i]) v := by simp [Piece.eval, N, Stable.prodKer]
  obtain ⟨g, d⟩ := Site.exists_disjoint (countable_sites N) c
  refine ⟨N.move g, by simp [N], by simp [N, Piece.move], by simpa using d, ?_, ?_⟩
  · rw [sys_eq, Piece.eval_move, Piece.move_C, SitedFieldEmbedding.map_perm, sys_perm, e]
    simpa [N, Stable.sys_prodKer S _ S.on_member, Members.prod, Members.sys] using Fin.prod_univ_fun_getElem l S.sys
  · have := sampled_perm g ⊤ fun z => N.eval f (Q.value z)
    rw [show perm g (⊤ : K.Sub Unit) = ⊤ by simp] at this
    simp only [Piece.eval_move, this]; simp only [e]
    exact (Stable.sample_values_lemma2 S _ Q.on_value).trans (Fin.prod_univ_fun_getElem l Q.member)

theorem exists_mul [ValuedField K] (Q : Sample S f) (N : Piece S) (s) (c : T.Countable) (i : N.sites ⊆ T) : ∃ (N' : Piece S) (B : Space K Q.P),
    B.Valid ∧ Disjoint T B.sites ∧ B.source = ⊤ ∧ B.toSample₂ = Q.plain s ∧ B.rank = (S.prod s).rank ∧ N'.sites = N.sites ∪ B.sites ∧ N'.C = N.C ∧
      (∀ z, N'.eval f (Q.value z) = N.eval f (Q.value z) ⊔ B.kernel z) ∧ N'.sys = N.sys * S.prod s := by
  obtain ⟨M, t, b, d, e, k⟩ := exists_plain Q s c
  have j := d.mono_left i
  have h {K : Lin} [Tensor K] (f : SitedFieldEmbedding _ K) (v) : (N.mul M j).eval f v = N.eval f v ⊔ M.eval f v := by
    simp [Piece.eval, Piece.mul, t, b, inf_of_le_right N.le, sup_right_comm _ (f N.C')]
    exact congrArg (· ⊔ _) (Finset.sup_disjSum .univ .univ _)
  refine ⟨N.mul M j, ⟨M.sites, ⊤, fun z => M.eval f (Q.value z), (S.prod s).rank⟩, ⟨countable_sites M, Class.top _, fun z => M.on_eval f (Q.on_value z), fun z => ?_,
    (S.over_prod s).pos⟩, d, rfl, k, rfl, by simp, by simp [t], fun _ => h .., ?_⟩
  · rw [S.rank_prod]; simpa using congrArg (·.rank z) k
  · rw [← e, sys_eq, sys_eq, sys_eq, h, Piece.mul_C, Hom.map_inf,
      sys_mul_of_disjoint j (S.const.incl.on N.on_C) (N.on_eval _ S.on_member) (S.const.incl.on M.on_C) (M.on_eval _ S.on_member)]

variable [ValuedField K] {Q : Sample S f} {N : Piece S} {φ : K.Map Unit Unit} {X : Space K Q.P} {l : Filter Q.P} {w : Weight Q.P}

theorem exists_layer (Q : Sample S f) (s s') {ν ν' : ℝ} (p : 0 ≤ ν) (l : ν ≤ ν') : ∃ N : Piece S, N.sys = layerOf S.const (S.prod s) ν ν' * S.prod s' := by
  obtain ⟨N, t, b, -, e, -⟩ := exists_plain Q s Set.countable_empty
  obtain ⟨g, n, a⟩ := sys_eq_iff.1 ((sys_eq N).symm.trans (e.trans (S.prod s).sys_source.symm))
  rw [← Piece.eval_move] at a
  have x := (S.over_prod s).source
  have m {ν : ℝ} (p : 0 ≤ ν) := (isMinimiser x p (S.prod s).kernel).mem
  have o {ν : ℝ} (p : 0 ≤ ν) := S.const.toLin.on (m p) (on_minimiser (S := (N.move g).sites) p (by simp [← n, t]) (a ▸ Piece.on_eval _ _ S.on_member))
  have q := p.trans l
  obtain ⟨N', _, -, -, -, -, -, -, -, -, e⟩ := exists_mul Q { N.move g with
    C := _, C' := _, le := S.const.toLin.mono (m q) (m p) (minimiser_mono x x p l le_rfl le_rfl), on_C := o p, on_C' := o q } s' (countable_sites _) le_rfl
  refine ⟨N', e.trans (congrArg (· * _) (congrArg₂ sys (S.const.incl_toLin (m p)) (congrArg₂ _ ?_ (S.const.incl_toLin (m q)))))⟩
  simp [← a, Piece.eval, Piece.move, b, -Piece.eval_move]

variable (Q N w) in
theorem values_eval : Q.Values w (fnOver S f (N.eval S.const.incl S.member)) fun z => N.eval f (Q.value z) := by
  simp only [Piece.eval, ← fnEmb_apply, Hom.map_sup, Hom.map_finsetSup, SitedFieldEmbedding.map_perm]
  simp only [Stable.sup_eq_map_sum, fnEmb_apply]
  exact Tracks.sup (Tracks.map (Tracks.sigma fun a => Tracks.copy (Q.values_member w _) _) _) (by simpa using Q.values_of_const w (S.const.incl_mem N.C'))

structure Shows (l : Filter Q.P) (N : Piece S) (φ : K.Map Unit Unit) (X : Space K Q.P) : Prop where
  valid : X.Valid
  sites : N.sites ⊆ X.sites
  on_graph : On X.sites φ.graph
  source : X.source = f N.C
  rank : N.sys.rank = X.rank
  kernel : ∀ᶠ z in l, X.kernel z = φ.preimage (N.eval f (Q.value z))

theorem exists_shows [l.NeBot] (h : ∀ᶠ z in l, exc (f N.C) (N.eval f (Q.value z)) = N.sys.rank) (p : 0 < N.sys.rank) : ∃ X : Space K Q.P, Shows l N 1 X := by
  classical
  obtain ⟨y, e⟩ := h.exists
  exact ⟨⟨N.sites, f N.C, fun z => N.eval f (Q.value (if exc (f N.C) (N.eval f (Q.value z)) = N.sys.rank then z else y)), _⟩,
    ⟨countable_sites N, f.on N.on_C, fun _ => N.on_eval f (Q.on_value _), fun z => by dsimp only; split_ifs <;> assumption, p⟩, le_rfl, Class.HasMap.one, rfl, rfl,
    h.mono fun z h => by simp [h]⟩

namespace Shows

theorem mul (h : Shows l N φ X) (s) : ∃ N' X', Shows l N' φ X' ∧ N'.C = N.C ∧ N'.sys = N.sys * S.prod s ∧ X'.toSample₂ = X.toSample₂ * Q.plain s := by
  obtain ⟨N', B, v, d, t, b, r, u, c, k, e⟩ := exists_mul Q N s h.valid.countable h.sites
  refine ⟨N', X * B, ⟨h.valid.mul v d, u ▸ Set.union_subset_union_left _ h.sites, On.inl h.on_graph, by simp [t, c, h.source], by simp [e, r, h.rank],
    h.kernel.mono fun z a => ?_⟩, c, e, b ▸ Space.toSample_mul h.valid v d⟩
  rw [k, Integers.preimage_sup_off h.on_graph (On.mono (N.on_eval f (Q.on_value z)) h.sites) (On.compl (v.kernel_on z) d), ← a]; rfl

theorem rebase (h : Shows l N 1 X) (le : w.ae ≤ l) {M} (i : M ≤ lat (f N.C)) (v : lat (f N.C) ≲ M) : ∃ φ Y, Shows l N φ Y ∧ Function.Bijective φ ∧
    φ.act (lat (f N.C)) = M ∧ X.toSample₂.Iso Y.toSample₂ ∧ ∀ θ > 0, ∀ Λ ≥ 0, w.hullAt θ Λ M (fun z => N.eval f (Q.value z)) ≤ Y.toSample₂.hullAt w θ Λ := by
  have n := h.valid; have := n.hasLim
  obtain ⟨⟨φ, E, act⟩, b, (e : E = _), iso⟩ := Chart.exists_iso M
  rw [show span M = f N.C by simpa using le_antisymm (span.mono i) v.span_le] at e iso
  subst e
  have iso : X.toSample₂.Iso (sampledSystem₂ (f N.C) fun z => φ.preimage (X.kernel z)) := by rw [Space.toSample₂, h.source, ← sampled_inf_kernel _ fun z => φ.preimage _]; exact iso _
  obtain ⟨T, c, o⟩ := Site.exists_large (eventually_on φ.graph)
  have k : ∀ᶠ z in l, φ.preimage (X.kernel z) = φ.preimage (N.eval f (Q.value z)) := h.kernel.mono fun z h => by simp [h]
  refine ⟨φ, ⟨X.sites ∪ T, f N.C, fun z => φ.preimage (X.kernel z), X.rank⟩, ⟨⟨n.countable.union c, On.inl (h.source ▸ n.source_on), fun z => Class.HasMap.preimage (On.inr o) (On.inl (n.kernel_on z)),
    fun z => by simpa [n.rank_toSample] using (congrFun iso.rank_eq z).symm, n.rank_pos⟩, h.sites.trans Set.subset_union_left, On.inr o, rfl, h.rank, k⟩, b, act, iso,
    fun θ p Λ q => ?_⟩
  have near : Component.Frames.Near w (sampledSystem₂ (f N.C) fun z => φ.preimage (N.eval f (Q.value z))) (sampledSystem₂ (f N.C) fun z => φ.preimage (X.kernel z)) 0 :=
    ⟨_, _, _, inferInstance, inferInstance, rfl, rfl, ((w.congr_ae (g := fun _ => 0) (le (k.mono fun z h => by simp [h]))).trans (by simp)).le⟩
  refine le_trans (le_of_eq ?_) ((near.hullAt_le p q).trans_eq (by rw [mul_zero, add_zero]; rfl))
  have g : GraphIso φ.graph ⊥ ⊤ ⊥ ⊤ := by
    constructor <;> ext <;> simp only [Lin.Sub.mem_map_fst, Lin.Sub.mem_map_snd, mem_comap_inl, mem_comap_inr] <;>
      simp [map_eq_zero_iff φ b.1, eq_comm (a := (0 : Unit → K.M)), b.2 _]
  rw [Samp.hullAt_sampled, ← w.hullAt_relImage g θ Λ (M := lat (f N.C)) (by simp), ← act_eq_relImage, act]
  congr 1; funext z; ext x
  obtain ⟨y, rfl⟩ := b.2 x
  simp [b.1.eq_iff]

end Shows
end RankTwoForms.Congruence.Fibre.Bounded
