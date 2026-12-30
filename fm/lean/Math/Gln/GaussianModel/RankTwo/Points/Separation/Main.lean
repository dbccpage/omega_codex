import Gln.GaussianModel.RankTwo.Points.Separation.QuadricContinuity
import Gln.GaussianModel.RankTwo.Points.Separation.GroundField
import Gln.GaussianModel.RankTwo.Points.Separation.RescalingStability
import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.FineSequences
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Main
import Gln.GaussianModel.RankTwo.Points.Defs
import Gln.GaussianModel.RankTwo.Points.Grid.Main

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations Maass Lattices Planes Filter Topology Finset ValuedField Stable
open GaussianFoundations.Galois (SitedFieldEmbedding)

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}

def Far.SeparatesDeep (F : Far W) (Y : Rules W) (f : SitedFieldEmbedding S.const.lin F.K) : Prop := ∀ ⦃V ε⦄, MeasurableSet V → 0 < ε → ∃ (k : _) (m : Fin k → Member) (J : _), ∃ θ > 0,
  (F.w fun z => |2 ^ k * excMod θ (f J) (prodKer S m (F.value Y z)) - V.indicator 1 (F.plane z)|) < ε

namespace Separate
variable {Y : Coordinate W} (faithful : Y.Faithful)
include faithful

theorem exists_share {P : Far W → Prop} (typ : ∀ᶠ F in typicalFar W, P F) (sh : ∀ F, P F → ∀ m C, ∃ φ, IsShare Y F m C φ) {Λ Λ' : Lattices.Lat} (ne : Λ ≠ Λ') :
    ∃ F, P F ∧ ∃ m C φ, IsShare Y F m C φ ∧ ∃ g : G, φ (g • Λ) < φ (g • Λ') := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (QuotientGroup.mk_surjective Λ) (QuotientGroup.mk_surjective Λ')
  obtain ⟨H, tells, max⟩ := faithful.apart
  let Φ := {φ | ∃ F m C, P F ∧ IsShare Y F m C φ}
  let S : Submonoid G := ⟨⟨{h | ∀ φ ∈ Φ, ∀ g : G, φ g ≤ φ ↑(g * h)}, fun a b φ m g => by rw [← mul_assoc]; exact (a φ m g).trans (b φ m _)⟩, by simp⟩
  have closed : IsClosed {h : G | ∀ φ ∈ Φ, ∀ g : G, φ g ≤ φ ↑(g * h)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun φ ⟨_, _, _, _, s⟩ => isClosed_iInter fun g =>
      isClosed_le continuous_const (s.1.comp (QuotientGroup.continuous_mk.comp (continuous_const_mul g)))
  by_contra! n
  obtain ⟨γ, e⟩ := max S closed (fun γ φ _ g => by simp) (fun h i l => by
    obtain ⟨X, B, t⟩ := tells h i
    obtain ⟨m, t⟩ := t.exists_lt
    obtain ⟨F, t, p⟩ := (t.and_eventually typ).exists
    obtain ⟨φ, s⟩ := sh F p m (red (F.limit.lim fun _ => X))
    exact (t φ s).not_ge (l φ ⟨F, _, _, p, s⟩ B)) (b⁻¹ * a) fun φ ⟨F, m, C, p, s⟩ g => by simpa [mul_assoc] using n F p m C φ s (g * b⁻¹)
  exact ne.symm (mk_eq_mk.2 ⟨γ, by simp [e]⟩)

theorem typical_separates [HasCopies L] (R : S.Realises Y) {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] [Q.Taylor] [Q.HasMembers Y]
    (same : ∀ p, Θ.primes.div p = W.primes.div p) (symm : Symmetries R) (fixed : HasFixed Y.toRules)
    (good : ∀ᶠ F in typicalFar W, ∃ f, F.Embeds R f ∧ (F.sample R f).IsGeneric F.w ∧ F.FiniteDegrees R f) :
    ∀ᶠ F in typicalFar W, ∀ f, F.Embeds R f → (F.sample R f).Separates F.w F.plane ∧ F.SeparatesDeep Y.toRules f := by
  obtain ⟨s, mem, fixed⟩ := fixed
  have typ := (typical_hasUnit Q same).and mem
  obtain ⟨F₀, fine, symm, ⟨⟨_, unit⟩, mem⟩, f₀, emb, generic, -⟩ := ((frequently_isFine W).and_eventually (symm.fine.and (typ.and good))).exists
  have room {F : Far W} (h : (∃ c, F.HasUnit Q c) ∧ F ∈ s) {k n} (u : Fin k → Member) (p : 0 < k) {V : Fin n → _} (m : ∀ j, MeasurableSet (V j)) :
      room S Y F u V red = room S Y F₀ u V red := h.1.elim fun _ c => room_eq R u m fixed p h.2 mem c unit
  have snoc {n} {V : Fin n → Set Lattices.Lat} {U} (v : ∀ j, MeasurableSet (V j)) (u : MeasurableSet U) : ∀ j, MeasurableSet (Fin.snoc (α := fun _ => _) V U j) :=
    Fin.lastCases (by simpa) (by simpa)
  have apart (Λ Λ' : Lattices.Lat) (ne : Λ ≠ Λ') : ∃ U ∈ 𝓝 Λ, ∃ V ∈ 𝓝 Λ', Apart Y F₀ U V := by
    obtain ⟨F, ⟨h, -⟩, _, _, _, s, _, l⟩ := exists_share faithful (typ.and ((typical_invariant Y).and good)) (fun F ⟨_, i, f, _, _, d⟩ m C => exists_isShare i (by
      simpa using! (d.share {m} (sampledSystem₂ C fun z => red (F.value Y.toRules z m))
        ⟨C, ⊤, _, inferInstance, le_top, rfl, by simp [Sample.member, Samp.map_sampled]⟩).const_mul 2⁻¹)) ne.symm
    obtain ⟨U, V, oU, oV, a, b, s, t⟩ := s.apart l
    refine ⟨U, oU.mem_nhds a, V, oV.mem_nhds b, s + {1}, fun d => squeeze_zero' (.of_forall fun _ => loss_nonneg) ((eventually_gt_atTop 0).mono fun j p => ?_) (t d)⟩
    obtain ⟨k, u, eq⟩ := exists_tuple (j • (s + {1}))
    have p : 0 < k := by have := congrArg Multiset.card eq; simp at this; subst this; positivity
    refine le_trans ?_ (loss_add_le (j • {1}))
    rw [← smul_add, ← eq, loss_eq R u oU.measurableSet, loss_eq R u oU.measurableSet, room h u p fun _ => oV.measurableSet,
      room h u p (snoc (fun _ => oV.measurableSet) oU.measurableSet)]
  refine typ.mono fun F h f e => ⟨fun U ε m p => ?_, fun U ε m p => ?_⟩ <;> obtain ⟨k, k0, n, n0, u, V, v, l⟩ := exists_score_lt R generic apart m p
  · obtain ⟨c, q, small⟩ := exists_pos_mul_lt p (Member.total (univ.val.map u))
    replace l : score S Y F (u · * .of c c) red U V < ε := by
      simpa only [score, room h _ k0 (snoc v m), room h _ k0 (snoc v m.compl), room_scale R F₀ u _ (symm fine f₀ emb) q] using l
    rw [← mean_error R _ _ m] at l
    obtain ⟨z, l⟩ := (Weight.frequently_lt_const _ l (Weight.bdd_apply _ (by fun_prop))).exists
    have := hasLim_prodKer (F := F) R (u · * .of c c)
    refine ⟨univ.val.map (u · * .of c c), le_trans (le_of_eq ?_) small.le, _,
      ⟨meet (kernel S Y F (u · * .of c c) red) (F.plane ⁻¹' V ·) z, ⊤, _, inferInstance, le_top, rfl, (fibre_univ R _).symm.trans (fibre_eq R f)⟩, by simpa [error] using l.le⟩
    simp only [Member.total, Multiset.map_map, sum_map_val, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp [Member.size, Member.skew, q, mul_div_mul_right _ _ q.ne']; ring
  · obtain ⟨J, θ, p, l⟩ := exists_depth e fixed h.2 k0 n0 (u := u) (ε := ε) m v (by simpa only [score, room h _ k0 (snoc v m), room h _ k0 (snoc v m.compl)] using l)
    exact ⟨k, u, J, θ, p, by simpa only [excMod_eq_excess _ _ p] using! l⟩

end Separate
end RankTwoForms.Points
