import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ExchangeableFamilies
import Gln.GaussianModel.MaassForms.RichFields.Hall

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Filter Topology

variable {K : Lin} [Tensor K] {P ι : Type} [Finite ι] {S T : Set Site} {N : K.Sub Unit} {r ε : ℝ} {l : Filter (K.Sub Unit)}

structure IsGeneral (S T : Set Site) (N : K.Sub Unit) (r : ℝ) (l : Filter (K.Sub Unit)) : Prop where
  neBot : l.NeBot
  on_source : On S N
  disjoint : Disjoint S T
  mem : ∀ᶠ G in l, G ≤ N ∧ rk G = r ∧ On Tᶜ G
  hall {P ι : Type} [Finite ι] (w : Weight P) (X J : P → K.Sub ι) [w.IsMeanExchangeable J] {ε : ℝ} : (∀ z, On T (X z)) → (∀ z, On (S ∪ T) (J z)) → 0 < ε →
    ∀ᶠ G in l, (w fun z => |hallRank S N r (X z) (J z) - exc (X z ⊓ G.pow ι) (J z)|) < ε

@[fun_prop] theorem Bdd.hallRank (X J : P → K.Sub ι) : Bdd fun z => hallRank S N r (X z) (J z) := by unfold Maass.hallRank; fun_prop

variable [Complete K]

theorem exists_isGeneral [IsRich K] (s : S.Countable) (t : T.Countable) (d : Disjoint S T) (n : On S N) (lo : 0 ≤ r) (hi : r ≤ rk N) : ∃ l, IsGeneral S T N r l := by
  obtain ⟨σ, dσ, fix⟩ := Hall.exists_exchange s t
  obtain ⟨l, _, off, lim⟩ := exists_exchanges (K := K) (s.union (s.preimage σ.injective)) fix
  have key : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ l, ∃ G, (G ≤ N ∧ rk G = r ∧ On Tᶜ G) ∧ ∀ {ι : Type} [Finite ι] {X J : K.Sub ι}, On T X → On (S ∪ T) J →
      |hallRank S N r X J - exc (X ⊓ G.pow ι) J| ≤ (dist (turn p.2 (perm σ⁻¹ N)) N + p.1) * Nat.card ι + dist (turn p.2 (perm σ⁻¹ J)) J := by
    filter_upwards [eventually_mem_nhdsWithin.prod_mk (off T t (by sites))] with ⟨ε, Θ⟩ ⟨(e : 0 < ε), p, o⟩
    obtain ⟨U, u, c, o⟩ := On.exists_countable o
    obtain ⟨Q, G, C, -, rG, oG, dQ, h, mem⟩ := exists_isHall_of_turn (T := U \ S ∪ σ ⁻¹' S) (N' := perm σ⁻¹ N) rich_top s
      ((c.mono Set.sdiff_subset).union (s.preimage σ.injective)) (by sites) t auxiliaryOperator_top p (On.mono o (by sites)) trivial n
      (On.inr (on_perm.1 (by simpa))) ((dist_comm ..).trans_lt (lt_add_of_pos_right _ e)) lo hi
    have := h.disjoint
    refine ⟨G, ⟨h.le, rG, by sites⟩, fun {ι _ X J} x j => ?_⟩
    rw [abs_of_nonneg (sub_nonneg.2 (rG ▸ excess_le_hallRank n oG h.le (by sites) (by sites)))]
    have := h.near (X := X) (by sites) (mem (Y := perm σ⁻¹ J) (On.mono (S := σ ⁻¹' (S ∪ T)) (on_perm.1 (by simpa using j)) fun x => ?_)) J
    · grw [rG, rk_le_card X, dist_comm J] at this; linarith
    have a := fix x; have b := fun h => σ.injective (fix (σ x) h)
    simp only [Set.disjoint_left] at d dσ dQ; grind
  obtain ⟨G, g⟩ := key.choice
  refine ⟨(𝓝[>] 0 ×ˢ l).map G, inferInstance, n, d, g.mono fun _ h => h.1, fun {P ι} _ w X J _ ε x j e => ?_⟩
  have a := lim (.dirac ()) fun _ => perm σ⁻¹ N
  have b := lim w fun z => perm σ⁻¹ (J z)
  have c := (((a.comp tendsto_snd).add (tendsto_fst.mono_right (nhdsWithin_le_nhds (a := 0) (s := .Ioi 0)))).mul_const (Nat.card ι : ℝ)).const_mul w.mass |>.add (b.comp tendsto_snd)
  refine (g.and (c.eventually_lt_const (u := ε) (by simpa))).mono fun p ⟨h, k⟩ => (w.mono fun z => h.2 (x z) (j z)).trans_lt ?_
  simpa only [w.map_add, w.const, Function.comp, Weight.dirac_apply, perm_perm_inv] using k

namespace IsGeneral
variable (h : IsGeneral S T N r l) (w : Weight P)
include h

theorem hall_one {X J : K.Sub ι} (x : On T X) (j : On (S ∪ T) J) (e : 0 < ε) : ∀ᶠ G in l, hallRank S N r X J < exc (X ⊓ G.pow ι) J + ε :=
  (h.hall (.dirac ()) (fun _ => X) (fun _ => J) (fun _ => x) (fun _ => j) e).mono fun _ k => sub_lt_iff_lt_add'.1 (abs_lt.1 k).2

theorem generates (A : P → K.Sub Unit) [w.IsMeanExchangeable A] (a : ∀ z, On S (A z)) (e : 0 < ε) : ∀ᶠ G in l, (w fun z => |min r (exc N (A z)) - exc G (A z)|) < ε := by
  filter_upwards [h.mem, h.hall w (fun _ => ⊤) A (fun _ => Class.top _) (On.inl <| a ·) e] with G ⟨le, rG, _⟩ k
  refine (w.mono fun z => ?_).trans_lt k
  rw [top_inf_eq, pow_unit]
  refine abs_le_abs_of_nonneg (sub_nonneg.2 (le_min (rG ▸ excess_le_rk₂ ..) (excess_mono₃ le le_rfl))) (sub_le_sub_right ?_ _)
  rw [hallRank, pow_unit, inf_comm _ N, excess_inf_eq_mul_rk₂ h.on_source (a z) (hallSub_off (Class.top _))]
  generalize hallSub S N r ⊤ (A z) = F
  simp only [rk_top, Nat.card_unique, Nat.cast_one]
  nlinarith [min_le_left r (exc N (A z)), min_le_right r (exc N (A z)), rk_nonneg F, rk_le_one F]

theorem eventually_min_lt_exc_add {Z : K.Sub Unit} (a : On S Z) (e : 0 < ε) : ∀ᶠ G in l, min r (exc N Z) < exc G Z + ε :=
  (h.generates (.dirac ()) (fun _ => Z) (fun _ => a) e).mono fun _ k => sub_lt_iff_lt_add'.1 (abs_lt.1 k).2

theorem hull_le {Z : K.Sub Unit} (o : On S Z) (c : exc N Z ≤ r) (e : 0 < ε) :
    ∀ᶠ G in l, ∀ (w : Weight P) A Λ, 0 ≤ Λ → w.hull Λ N A ≤ w.hull Λ G A + Λ * w.share A Z + ε := by
  filter_upwards [h.mem, h.eventually_min_lt_exc_add o e] with G g k w A Λ p
  rw [min_eq_right c] at k
  linarith [w.hull_le_add_excess Λ N (Z ⊔ G) A, exc_sup_eq_sub_of_le g.1 Z, w.hull_sup_le Z G A p, w.hull_le_mul Λ Z A]

end IsGeneral

theorem Samp.exists_general [IsRich K] (X : Samp K P) (w : Weight P) [X.HasMeanExchangeableKernel w] (lo : 0 ≤ r) (hi : r ≤ X.size) (e : 0 < ε) :
    ∃ Y : Samp K P, Y.IsSub X ∧ Y.size = r ∧ (w fun z => |min r (X.rank z) - Y.rank z|) < ε := by
  obtain ⟨S, s, n, a⟩ := exists_common_sites X.source X.kernel
  obtain ⟨l, h⟩ := exists_isGeneral s Set.countable_empty (by simp) n lo hi
  have := h.neBot
  obtain ⟨G, g, k⟩ := (h.mem.and (h.generates w X.kernel a e)).exists
  exact ⟨sampledSystem₂ G X.kernel, by simpa using isSub_sampled_of_le (A := X.kernel) g.1, by simp [g.2.1], by simp only [rank_sampledSystem]; exact k⟩

end RankTwoForms
