import Gln.GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.OpenSubgroup
import Gln.GaussianModel.RankTwo.BaseField.Existence.NumberFieldCodesDefs

noncomputable section
namespace Automorphic
open GaussianFoundations GaussianFoundations.Integers Filter RayClassTheory
open GaussianFoundations.Ideles (DegOne)
open Maass.Legs hiding Splits
variable {τ : Maass.Scale} {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {W : Maass.AllFields τ L} (Γ : Ground W)
  {F : Type} [Field F] [NumberField F] (i : F →+* Motives.Qbar) {Z : Flow} {N : Cover Γ.Θ Z}

variable (N) in
theorem exists_part_above (lie : Z.Lie) : ∃ (Z' : Flow) (N' : Cover Γ.Θ Z'), N.field ≤ N'.field ∧ Nonempty (RayClassTheory.Part (primeDiv W i) N') := by
  obtain ⟨_, _, _, code, -⟩ := (Γ.ideleCode i one_ne_zero).some.exists_lieCode
  obtain ⟨Z', N', lie, le, m⟩ := code.exists_cover (Γ.factors i) N lie
  exact ⟨Z', N', le, (code.exists_part (Γ.factors i) Γ.hasNumberFields N' m lie).nonempty⟩

theorem exists_part : ∃ (Z : Flow) (N : Cover Γ.Θ Z), Nonempty (RayClassTheory.Part (primeDiv W i) N) := by
  obtain ⟨_, f, lie, -⟩ := exists_lie_hom (Z := .line) univ_mem
  obtain ⟨_, N, -, h⟩ := exists_part_above Γ i (Γ.Θ.cover.exists_quotient f).choose lie
  exact ⟨_, N, h⟩

variable {Γ i} (P : RayClassTheory.Part (primeDiv W i) N)

theorem exists_part_hecke (ψ : Hecke F) : ∃ (Z' : Flow) (N' : Cover Γ.Θ Z') (P' : RayClassTheory.Part (primeDiv W i) N') (f : Z' →ₜ* Z) (χ : P'.S → ℂ),
    Restricts N' N f ∧ (∀ u, u ∈ P'.S ↔ f u ∈ P.S) ∧ (∀ 𝔭, f (P'.Fr 𝔭) = P.Fr 𝔭) ∧ IsChar 1 χ ∧
      ∀ᶠ 𝔭 : DegOne F in cofinite, χ (P'.Fr 𝔭) = ψ.χ 𝔭.1.asIdeal := by
  obtain ⟨n, ne, k⟩ := Tower.exists_level ψ
  obtain ⟨Z', N', f, r, A, q, h⟩ := Tower.exists_artin Γ.hasNumberFields P (Γ.ideleCode i ne).some
  obtain ⟨P', mem, Fr⟩ := P.exists_lift r h.choose_spec.1
  rw [← show P'.S = P.S.comap f.1 from Subgroup.ext mem] at h
  obtain ⟨a, -, -, ker, val⟩ := h
  obtain ⟨χ, c, e⟩ := k A q ker
  refine ⟨Z', N', P', f, _, r, mem, Fr, c.comp a.1 a.2, eventually_degOne.1 ?_⟩
  filter_upwards [P.factors.exists_selects (P'.period.and val), eventually_primesAbove.2 e] with p h e 𝔭 m
  obtain ⟨v, -, s, h, val⟩ := h 𝔭 (mem_primesAbove_of_eq m) ∅ (by simp)
  obtain ⟨u, k, per⟩ := h 𝔭 s
  exact (c.eq_of_isConj (a.1.map_isConj k)).trans
    ((congrArg χ (val 𝔭 s u per ((pos_of_isConj (P'.S.subtype.map_isConj k)).trans (P'.pos_Fr 𝔭))).2).trans (e 𝔭 s.mem))

theorem exists_weil : ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : MeasurableSpace G) (_ : BorelSpace G)
    (V : Weil F G) (q : G →ₜ* P.S), Function.Surjective q ∧ (∀ g, Z.pos (q g) = V.pos g) ∧
      (∀ᶠ x in likely Γ.Θ.primes, ∀ 𝔭, Selects Γ.Θ.primes (primeDiv W i) x.1 x.2 𝔭 → ∃ u : P.S, IsConj (q (V.Fr 𝔭)) u ∧ u.1 ∈ N.act.periods x.2) ∧
        ∀ᶠ 𝔭 : DegOne F in cofinite, IsConj (q (V.Fr 𝔭)) (P.Fr 𝔭) := by
  obtain ⟨M, true⟩ := Γ.hasNumberFields
  obtain ⟨⟨Y, K⟩, above, le, sees⟩ := ((eventually_le_covers N).and <| (eventually_le_covers M).and <| eventually_countable_forall.2
    fun n : {n : ℕ // n ≠ 0} => Tower.eventually_sees Γ.hasNumberFields P (Γ.ideleCode i n.2).some).exists
  obtain ⟨f, r⟩ := exists_restricts K N above
  obtain ⟨V, pos, h⟩ := Tower.exists_weil (G := P.S.comap f.1) (P.isOpen.preimage f.2) ((P.S.index_comap_of_surjective r.surjective).trans P.index)
    P.factors true le fun n ne => sees ⟨n, ne⟩ f r
  obtain ⟨U, u, small⟩ := P.lie
  replace h := h (Tower.restrict f P.S) ⟨_, continuous_subtype_val.tendsto (1 : P.S) u, fun T sub =>
    (T.map_eq_bot_iff_of_injective P.S.subtype_injective).1 (small _ (Set.image_subset_iff.2 sub))⟩
  refine ⟨P.S.comap f.1, _, _, inferInstance, _, inferInstance, V, Tower.restrict f P.S, f.1.subgroupComap_surjective _ r.surjective,
    fun g => (r.pos_eq g).trans (pos g).symm, (and_iff_left_of_imp fun h => eventually_degOne.1 ?_).2 <|
      h.mono fun x h 𝔭 s => (h 𝔭 s).elim fun u k => ⟨_, k.1, r.periods k.2.1⟩⟩
  filter_upwards [P.factors.exists_selects (h.and (P.period.and (period_unique N P.lie)))] with p h 𝔭 m
  obtain ⟨v, -, s, h, h', unique⟩ := h 𝔭 (mem_primesAbove_of_eq m) ∅ (by simp)
  obtain ⟨u, k, per⟩ := h 𝔭 s
  obtain ⟨u', k', per'⟩ := h' 𝔭 s
  obtain rfl := Subtype.ext <| unique _ per _ per' <| (pos_of_isConj (P.S.subtype.map_isConj k)).trans <|
    (r.pos_eq _).trans <| (pos _).symm.trans <| (V.pos_Fr _).trans ((pos_of_isConj (P.S.subtype.map_isConj k')).trans (P.pos_Fr 𝔭)).symm
  exact k.trans k'.symm

end Automorphic
