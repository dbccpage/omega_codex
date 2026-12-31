import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.GL3.InducedAndTwistedAdjoint
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.Main

namespace LanglandsGroupTheory.RankThree
open GaussianFoundations GaussianFoundations.Integers Filter RayClassTheory Automorphic SteinbergRankThree.Full
open Maass.Legs hiding Splits

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Y Z : Flow} {N : Cover Θ Z} {F : Type} [Field F] [NumberField F]

variable (Θ) in
def Belongs {G : Type} [Group G] [TopologicalSpace G] (Fr : ℕ → G) : Prop := ∀ ⦃d f⦄ ⦃γ : ℕ → Multiset ℂ⦄, IsChar d f →
  (∀ᶠ p : Nat.Primes in cofinite, ∀ j : ℕ, f (Fr p ^ j) = ((γ p).map (· ^ j)).sum) → Represents Θ fun v : Place ℚ => γ (pnorm v)

variable [Sheaves L] [Places L] [Integers.Large L] {div : Place F → L.Div} {β : Place ℚ → Multiset ℂ} (labels : Represents Θ β)
include labels

theorem belongs {K : Cover Θ Y} {𝒢} (c : SteinbergRankThree.Full.Carries K 𝒢) : Belongs Θ 𝒢.frob := fun d f γ ⟨σ, k, u, e⟩ roots => by
  let ρ : Y →ₜ* Matrix.unitaryGroup (Fin d) ℂ := ⟨σ.codRestrict _ u, k.subtype_mk _⟩
  obtain ⟨_, _, q, τ, lie, -, factor⟩ := LanglandsGroupTheory.exists_factor K ρ Motives.Local.noSmall_unitary
  refine represents_rat (N := K) labels ρ ?_
  filter_upwards [roots, Integers.exists_of_likely ((likely_isFrobenius K).and (c.isConj q lie))] with p roots ⟨v, ⟨⟨z, per, pos⟩, frob⟩, conj⟩
  have : IsConj (ρ (𝒢.frob p)) (ρ z) := factor z ▸ factor _ ▸ τ.toMonoidHom.map_isConj (conj z per pos)
  exact ⟨z, frob z per pos, charpoly_of_isConj this ▸ roots_of_traces (A := σ (𝒢.frob p)) fun j => by rw [← map_pow, e, roots]⟩

variable (P : RayClassTheory.Part div N) (fields : HasNumberFields Θ) (codes : ∀ n ≠ 0, Nonempty (IdeleCode div n))
include fields codes

theorem envelope_of_motives (motives : HasMotives Θ) : ∃ X : Envelope P, Belongs Θ X.W.frob := by
  have ⟨M, frob⟩ := fields
  obtain ⟨⟨Y, K⟩, ⟨𝒢, c⟩, above, le, sees⟩ := (Eventually.and motives <| (eventually_le_covers N).and <| (eventually_le_covers M).and <|
    eventually_countable_forall.2 fun n : {n : ℕ // n ≠ 0} => Tower.eventually_sees fields P (codes n n.2).some).exists
  obtain ⟨f, r⟩ := exists_restricts K N above
  obtain ⟨W, e, posW⟩ := c.exists_motivic frob le
  obtain ⟨V, pos, above, h⟩ := c.exists_weil frob le (G := P.S.comap f.1) (P.isOpen.preimage f.2)
    ((P.S.index_comap_of_surjective r.surjective).trans P.index) P.factors fun n ne => sees ⟨n, ne⟩ f r
  obtain ⟨U, u, small⟩ := P.lie
  replace h := h (Tower.restrict f P.S) ⟨_, continuous_subtype_val.tendsto (1 : P.S) u, fun T sub =>
    (T.map_eq_bot_iff_of_injective P.S.subtype_injective).1 (small _ (Set.image_subset_iff.2 sub))⟩
  refine ⟨⟨Y, W, _, V, Tower.restrict f P.S, e ▸ above, f.1.subgroupComap_surjective _ r.surjective, posW, pos, fun g => r.pos_eq g, eventually_degOne.1 ?_⟩,
    show Belongs Θ W.frob from e ▸ belongs labels c⟩
  filter_upwards [P.factors.exists_selects (h.and (P.period.and (period_unique N P.lie)))] with p h 𝔭 m
  obtain ⟨v, -, s, h, h', unique⟩ := h 𝔭 (mem_primesAbove_of_eq m) ∅ (by simp)
  obtain ⟨u, k, per, p⟩ := h 𝔭 s
  obtain ⟨u', k', per'⟩ := h' 𝔭 s
  obtain rfl : Tower.restrict f P.S u = u' := Subtype.ext <| unique _ (r.periods per) _ per' <|
    (r.pos_eq _).trans <| p.trans ((pos_of_isConj (P.S.subtype.map_isConj k')).trans (P.pos_Fr 𝔭)).symm
  exact k.trans k'.symm

theorem exists_envelope [CountablyMany] [Motives.HasReadings L] : ∃ X : Envelope P, Belongs Θ X.W.frob := by
  obtain ⟨L', _, _, _, φ, _, keeps, motives⟩ := exists_hasMotives fields
  obtain ⟨_, same⟩ := Maass.Congruence.Covers.exists_sameCover N φ keeps
  have s := sameGroup_map Θ keeps
  obtain ⟨X, h⟩ := envelope_of_motives (labels.transfer s.symm) (P.map same) (hasNumberFields_map keeps fields) (fun n ne => (codes n ne).map (·.map φ)) motives
  exact ⟨⟨X.Y, X.W, X.H, X.V, X.q, X.above, X.surjective, X.pos_W, X.pos_V, X.pos_q, X.isConj⟩, fun _ _ _ c e => (h c e).transfer s⟩

end LanglandsGroupTheory.RankThree
