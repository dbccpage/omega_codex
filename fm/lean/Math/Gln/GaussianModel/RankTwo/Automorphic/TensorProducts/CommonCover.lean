import Gln.GaussianModel.RankTwo.Automorphic.Covers.Traces

namespace Automorphic
open GaussianFoundations GaussianFoundations.Integers Filter RayClassTheory
open Maass.Legs hiding Splits
variable {τ : Maass.Scale} {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {W : Maass.AllFields τ L} {Γ : Ground W}
  {F : Type} [Field F] [NumberField F] {i : F →+* Motives.Qbar} {Θ : Integers.Theta L} {ι : Type} [Finite ι] {d : ℕ}

theorem exists_lie_above {Z : ι → Flow} (N : ∀ j, Cover Θ (Z j)) (lie : ∀ j, (Z j).Lie) :
    ∃ (Z' : Flow) (N' : Cover Θ Z'), Z'.Lie ∧ ∀ j, (N j).field ≤ N'.field := by
  obtain ⟨⟨Y, M⟩, le⟩ := (eventually_all.2 fun j => eventually_le_covers (N j)).exists
  choose f r using fun j => exists_restricts M (N j) (le j)
  choose V v small using lie
  obtain ⟨Z', g, lie, ker⟩ := exists_lie_hom (iInter_mem.2 fun j => mem_map.1 ((map_continuous (f j)).tendsto' 1 1 (map_one _) (v j)))
  obtain ⟨N', mem, -⟩ := M.exists_quotient g
  refine ⟨Z', N', lie, fun j _ _ X x => mem.2 ⟨le j x, fun u k => ?_⟩⟩
  have : f j u = 1 := (small j ((g : Y →* Z').ker.map (f j).1) (by rintro _ ⟨w, k, rfl⟩; exact Set.mem_iInter.1 (ker w k) j)).le ⟨u, k, rfl⟩
  rw [← (r j).act_eq u x, this, (N j).act.one_apply x]

theorem exists_part_hom {Z : Flow} {N : Cover Θ Z} {div : Place F → L.Div} (P Q : RayClassTheory.Part div N) :
    ∃ q : Q.S →* P.S, Continuous q ∧ ∀ᶠ v in cofinite, IsConj (P.Fr v) (q (Q.Fr v)) :=
  have tower : ∀ᶠ x in likely Θ.primes, ∀ w : Ideles.DegOne F, Selects Θ.primes div x.1 x.2 w → Selects Θ.primes div x.1 x.2 (below F w.1) :=
    .of_forall fun _ _ => id
  ⟨Subgroup.inclusion (part_le P Q tower), continuous_inclusion (part_le P Q tower),
    (conj_down P Q tower).mono fun _ ⟨c, e⟩ => isConj_iff.2 ⟨c, Subtype.ext e⟩⟩

theorem exists_common {t : ι → Place F → ℂ} (h : ∀ j, IsTrace Γ.Θ (primeDiv W i) d (t j)) :
    ∃ (Z : Flow) (N : Cover Γ.Θ Z) (P : RayClassTheory.Part (primeDiv W i) N), ∀ j, ∃ f : P.S → ℂ, IsChar d f ∧ ∀ᶠ v in cofinite, f (P.Fr v) = t j v.1 := by
  choose Z N P f c e using h
  obtain ⟨_, M, lie, le⟩ := exists_lie_above N fun j => (P j).lie
  obtain ⟨Z', N', le', ⟨Q⟩⟩ := exists_part_above Γ i M lie
  refine ⟨Z', N', Q, fun j => ?_⟩
  obtain ⟨π, r⟩ := exists_restricts N' (N j) ((le j).trans le')
  obtain ⟨P', mem, fr⟩ := (P j).exists_lift r Q.lie
  obtain ⟨q, k, same⟩ := exists_part_hom P' Q
  have χ := (c j).comp (.mk' (fun s : P'.S => ⟨π s, (mem _).1 s.2⟩) (by simp)) (.subtype_mk (by fun_prop) _)
  exact ⟨_, χ.comp q k, ((e j).and same).mono fun v h => (χ.eq_of_isConj h.2).symm.trans ((congrArg (f j) (Subtype.ext (fr v))).trans h.1)⟩

end Automorphic
