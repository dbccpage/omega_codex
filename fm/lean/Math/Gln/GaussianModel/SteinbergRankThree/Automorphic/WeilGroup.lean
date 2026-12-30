import Gln.GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.OpenSubgroup

namespace SteinbergRankThree.Analysis

open GaussianFoundations GaussianFoundations.Integers Filter RayClassTheory Automorphic
open GaussianFoundations.Ideles (DegOne)
open Maass.Legs hiding Splits

variable {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {Θ : Integers.Theta L} {F : Type} [Field F] [NumberField F]
  {div : Place F → L.Div} {Z : Flow} {N : Cover Θ Z}

variable (Θ div) in
def Descends {G : Type} [Group G] [TopologicalSpace G] (Fr : Place F → G) : Prop := ∀ {d} (σ : G →ₜ* Matrix.unitaryGroup (Fin d) ℂ),
  ∃ (Z : Flow) (N : Cover Θ Z) (S : Subgroup Z) (ρ : S →ₜ* Matrix.unitaryGroup (Fin d) ℂ), Z.Lie ∧ IsOpen (S : Set Z) ∧ S.index = Module.finrank ℚ F ∧
    (∀ g, ∃ u, ρ u = σ g) ∧ ∀ᶠ x in likely Θ.primes, ∀ 𝔭, Selects Θ.primes div x.1 x.2 𝔭 →
      ∃ u : S, u.1 ∈ N.act.periods x.2 ∧ Z.pos u = Real.log (pnorm 𝔭) ∧ IsConj (σ (Fr 𝔭)) (ρ u)

theorem descends {G : Subgroup Z} (o : IsOpen (G : Set Z)) (index : G.index = Module.finrank ℚ F) {Fr : Place F → G}
    (h : ∀ {d} (σ : G →ₜ* Matrix.unitaryGroup (Fin d) ℂ), ∀ᶠ x in likely Θ.primes, ∀ 𝔭, Selects Θ.primes div x.1 x.2 𝔭 →
      ∃ u : G, IsConj (σ (Fr 𝔭)) (σ u) ∧ u.1 ∈ N.act.periods x.2 ∧ Z.pos u = Real.log (pnorm 𝔭)) : Descends Θ div Fr := fun σ => by
  obtain ⟨V, near, through⟩ := Tower.exists_through o σ Motives.Local.noSmall_unitary
  obtain ⟨Y, π, lie, small⟩ := exists_lie_hom near
  replace through := through (π : Z →* Y) small
  obtain ⟨M, mem, act⟩ := N.exists_quotient π
  have r : Restricts N M π.1 := ⟨fun _ _ _ m => (mem.1 m).1, π.surjective, π.pos_map, act⟩
  let q := (π : Z →* Y).subgroupMap G
  have onto : Function.Surjective q := (π : Z →* Y).subgroupMap_surjective G
  obtain ⟨ρ, e⟩ : ∃ ρ : _ →* _, ∀ g, ρ (q g) = σ g := ⟨q.liftOfSurjective onto ⟨σ.1, fun g k =>
    (through g 1 ((congrArg Subtype.val k).trans (map_one _).symm)).2.symm.trans (map_one σ)⟩, fun _ => q.liftOfRightInverse_comp_apply ..⟩
  have quot : Topology.IsQuotientMap q :=
    ((π.isOpenMap.comp o.isOpenMap_subtype_val).subtype_mk _).isQuotientMap (((map_continuous π).comp continuous_subtype_val).subtype_mk _) onto
  refine ⟨Y, M, _, ⟨ρ, quot.continuous_iff.2 (σ.continuous.congr fun g => (e g).symm)⟩, lie, π.isOpenMap _ o,
    (G.index_map_eq π.surjective fun g k => (through 1 g ((map_one _).trans k.symm)).1).trans index, fun g => ⟨_, e g⟩, (h σ).mono fun x h 𝔭 s => ?_⟩
  obtain ⟨u, k, per, pos⟩ := h 𝔭 s
  exact ⟨q u, r.periods per, (π.pos_map u).trans pos, k.trans (e u ▸ .refl _)⟩

theorem exists_weil (P : RayClassTheory.Part div N) (fields : HasNumberFields Θ) (codes : ∀ n ≠ 0, Nonempty (IdeleCode div n)) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : MeasurableSpace G) (_ : BorelSpace G)
    (V : Weil F G) (q : G →ₜ* P.S), Descends Θ div V.Fr ∧ ∀ᶠ 𝔭 : DegOne F in cofinite, IsConj (q (V.Fr 𝔭)) (P.Fr 𝔭) := by
  have ⟨M, frob⟩ := fields
  obtain ⟨⟨Y, K⟩, above, le, sees⟩ := ((eventually_le_covers N).and <| (eventually_le_covers M).and <| eventually_countable_forall.2
    fun n : {n : ℕ // n ≠ 0} => Tower.eventually_sees fields P (codes n n.2).some).exists
  obtain ⟨f, r⟩ := exists_restricts K N above
  have o : IsOpen (P.S.comap f.1 : Set Y) := P.isOpen.preimage f.2
  have index := (P.S.index_comap_of_surjective (f := f.1) r.surjective).trans P.index
  obtain ⟨V, pos, h⟩ := Tower.exists_weil o index P.factors frob le fun n ne => sees ⟨n, ne⟩ f r
  refine ⟨P.S.comap f.1, _, _, inferInstance, _, inferInstance, V, Tower.restrict f P.S, descends o index fun σ => h σ Motives.Local.noSmall_unitary,
    eventually_degOne.1 ?_⟩
  obtain ⟨U, u, small⟩ := P.lie
  replace h := h (Tower.restrict f P.S) ⟨_, continuous_subtype_val.tendsto (1 : P.S) u, fun T sub =>
    (T.map_eq_bot_iff_of_injective P.S.subtype_injective).1 (small _ (Set.image_subset_iff.2 sub))⟩
  filter_upwards [P.factors.exists_selects (h.and (P.period.and (period_unique N P.lie)))] with p h 𝔭 m
  obtain ⟨v, -, s, h, h', unique⟩ := h 𝔭 (mem_primesAbove_of_eq m) ∅ (by simp)
  obtain ⟨u, k, per, -⟩ := h 𝔭 s
  obtain ⟨u', k', per'⟩ := h' 𝔭 s
  obtain rfl : Tower.restrict f P.S u = u' := Subtype.ext <| unique _ (r.periods per) _ per' <| (pos_of_isConj (P.S.subtype.map_isConj k)).trans <|
    (r.pos_eq _).trans <| (pos _).symm.trans <| (V.pos_Fr _).trans ((pos_of_isConj (P.S.subtype.map_isConj k')).trans (P.pos_Fr 𝔭)).symm
  exact k.trans k'.symm

end SteinbergRankThree.Analysis
