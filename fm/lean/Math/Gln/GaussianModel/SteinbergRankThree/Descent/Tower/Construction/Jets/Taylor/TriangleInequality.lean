import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.HammingFactors
import Gln.GaussianModel.RankTwo.Multipliers.Jets.MovingSubspacesLeak
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.SmallBalls.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.Taylor.HammingFactors

namespace RankTwoForms.Taylor
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Binomial SubsystemClass

variable {K L : Ground} {O : Origin₃ K} {s : Multiset Member} {u : ℕ → ℕ} {X : ℕ → Sys (Fun K.k)} (J : Taylor (O.prod s) u X) {A : ℕ → (Fun K.k).Sub Unit}
  {β β' C : ℝ} {B : Ball}

theorem eventually_share₃ {ε : ℝ} (h : O.Small B) (z : Centre K L) (m : s ≤ B.members) (t : Tendsto u (hyperfilter ℕ) atTop) (e : 0 < ε) :
    ∀ᶠ n in hyperfilter ℕ, (O.spot z B (u n)).share (O.ham z ⟨s, B.radius, B.pos⟩ (u n)) < ε :=
  (O.tendsto_error z B u (.of_forall fun _ => (O.fixed_hamming ..).isOver)).eventually_lt_const <| by
    have := h.error_hamming z t (B' := ⟨s, B.radius, B.pos⟩) ⟨m, le_rfl⟩ one_pos
    simp only [one_mul] at this
    rwa [this]

theorem over_freeze₃ (z : Centre K L) (o : K.S.V.family.Over fun n => sys (J.source n) (A n)) (β) : ∀ᶠ n in hyperfilter ℕ,
    letI Z := subsystemClassMk (Fun.const _ (z.value (J.ker β n))) (Fun.map z.emb (J.source n)) (Fun.map z.emb (A n))
    z.freeze (subsystemClassMk (J.ker β n) (J.source n) (A n)) = Z ∧ Z.Over L.S.V.const L.S.V.field := by
  filter_upwards [o, J.ker_mem (over_prod₃ O s)] with n o k
  obtain ⟨c, f, p⟩ := Sys.over_sys.1 o
  exact ⟨z.freeze_subsystemClassMk (k β).1 .., over_subsystemClassMk.2 ⟨const_mem L _, z.const_value c ▸ (Fun.const _).mono (z.value.mono (k β).1 (K.S.V.le c) (k β).2),
    z.const_value c ▸ const_mem L _, field_map _ f, by simpa using p⟩⟩

theorem error_ker₃ (h : O.Small B) (z : Centre K L) (m : s ≤ B.members) (p : 0 ≤ β') (l : β' + B.radius ≤ β) (o : K.S.V.family.Over fun n => sys (J.source n) (A n))
    (b : ∀ᶠ n in hyperfilter ℕ, J.unit n ≤ C * exc (J.source n) (A n)) (d : ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, exc (J.ker β' n) (A n) ≤ ε * J.unit n) :
    O.error z B u (fun n => z.freeze (subsystemClassMk (J.ker β n) (J.source n) (A n))) = 0 := by
  have sub := J.over_freeze₃ z o β
  have ov := sub.mono fun _ h => h.2
  rw [O.error_congr z B u (sub.mono fun _ h => h.1)]
  refine le_antisymm (Degree.le_of_small (fun ε => 2 * ε * C) fun ε e => le_of_tendsto (O.tendsto_error z B u ov) ?_) (O.error_nonneg z B u ov)
  filter_upwards [ov, o, b, d ε e, J.isTaylor, J.isMinimiser, J.over, J.ker_mem (over_prod₃ O s), J.unit_nonneg, eventually_share₃ h z m J.top e] with n ov o b d t i x k pos small
  obtain ⟨c, f, ρ⟩ := Sys.over_sys.1 o
  obtain ⟨g, S, T, V, Y, D, cp, t, y, eq, ker, ham, r, F⟩ := t.factors (over_prod₃ O s) x i
  obtain ⟨U, cu, a⟩ := exists_on (A n)
  obtain ⟨ψ, off, -, same⟩ := (O.spot z B (u n)).exists_copy (cu.union (F.countable'.union (Set.countable_iUnion F.countable)))
  simp only [Set.disjoint_union_right, Set.disjoint_iUnion_right] at off
  have on : On ψ.sitesᶜ (J.source n) := On.compl (On.mono F.on_source F.subset) off.2.1
  have oy (i) := On.compl (F.on_factor i) off.2.1
  have ok (β) : On ψ.sitesᶜ (J.ker β n) := by rw [Taylor.ker, ham]; exact Class.sup _ (Class.inf _ (Class.atLeast _ fun i _ => oy i) on) (On.compl r off.2.1)
  have mem {Z : (Fun K.k).Sub Unit} (f : K.S.V.field Z) (o : On ψ.sitesᶜ Z) : (L.S.V.field.toClass ⊓ On ψ.sitesᶜ) (Fun.map z.emb Z) := ⟨field_map _ f, SitedFieldEmbedding.on _ o⟩
  have first := (F.triangle z ψ off.2.2 off.2.1 (ceil_add_le p B.pos.le l (u n))
    (by rw [← Sys.rank_sys, sys_copies cp y, eq]; exact ((over_prod₃ O s).pow _).pos)).1
  beta_reduce at first
  rw [hamming_factors_eq (B := ⟨s, B.radius, B.pos⟩) z cp y eq, same _ (O.fixed_hamming ..).isOver, ← ker] at first
  have second := (ψ.spec.exc_value_le₂ (mem (k β').1 (ok β')) (mem (Class.inf _ (K.S.V.le c) f) (Class.inf _ on (On.compl a off.1))))
  rw [Emb.excess_hom_eq, Hulls.excess_inf_right_of_le₂ (k β').2, Hom.map_inf] at second
  replace first : exc (ψ.base (Fun.const _ (z.value (J.ker β n)))) (ψ (Fun.map z.emb (J.ker β' n))) ≤ ε * J.unit n := by
    refine le_trans (excess_mono₃ (by rw [Taylor.ker, ham]) ?_) (first.trans (mul_le_mul_of_nonneg_right small.le pos))
    have G := F.map z.toHom
    rw [← ψ.const G.isMinimiser.source (SitedFieldEmbedding.on _ on), ← ψ.const G.isMinimiser.mem (SitedFieldEmbedding.on _ (On.compl r off.2.1))]
    refine sup_le ?_ (ψ.spec.mono (mem (K.S.V.le i.mem) (On.compl r off.2.1)) (mem (k β').1 (ok β')) ((Fun.map _).mono le_sup_right))
    have w := mem (Class.atLeast (s := .range (u n)) (k := ⌈β' * u n⌉₊) _ fun i _ => (F.factor i).1) (Class.atLeast _ fun i _ => oy i)
    refine le_trans (inf_le_inf_right _ (atLeast_le_iff.2 fun t m e => ?_)) ((ψ.map_inf_of_indep w.1 (mem (K.S.V.le c) on).1 w.2 (SitedFieldEmbedding.on _ on)
      (On.indep_compl G.on_source (SitedFieldEmbedding.on _ (Class.atLeast _ fun i _ => F.off i))).symm).ge.trans
      (ψ.spec.mono (Class.inf _ w (mem (K.S.V.le c) on)) (mem (k β').1 (ok β')) (by simp [Taylor.ker, ham])))
    rw [← (value_inf_sup ψ F.pairwise off.2.2 G.factor t).1]
    exact ψ.spec.mono (Class.finsetInf _ fun i _ => mem (F.factor i).1 (oy i)) w (by rw [Hom.map_atLeast]; exact inf_le_atLeast m e.ge)
  rw [← same _ ov, ψ.share_subsys ov (SitedFieldEmbedding.on _ (z.value.on (k β).1 (ok β))) (SitedFieldEmbedding.on _ on) (SitedFieldEmbedding.on _ (On.compl a off.1)), Emb.excess_hom_eq, div_le_iff₀ ρ]
  refine ((excess_triangle₄ ..).trans (add_le_add first second)).trans ?_
  nlinarith

end RankTwoForms.Taylor
