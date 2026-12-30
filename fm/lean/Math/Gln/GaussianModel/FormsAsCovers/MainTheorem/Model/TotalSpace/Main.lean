import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.CoverSquare
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Existence

namespace FormsAsCovers.Summit.Total
open Filter Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Cover.Model NumberField
open GaussianFoundations (Lin World)

theorem almost_eq_zero {P E : Type} {d m : ℕ} [Meets d P] [AddCommGroup E] {Y : Numbers E m} {val : P → Val E} (c : Computes Y val)
    (mem : ∀ u, u ∈ units P ↔ ∃ φ, (val · φ) = u) {D φ} (null : Over.IsNull Y D) (le : ∀ G : Val E, |G φ| ≤ D G) : ∀ᶠ p in almost P, val p φ = 0 := by
  refine (almost_nonpos (u := (|val · φ|)) fun H h ε pos => ⟨_, (IsConvex.of_unit ((mem _).2 ⟨φ, rfl⟩)).isDivisor.abs, by simp, by simp, ?_⟩).mono (by simp)
  have this (i) : ∃ Q, IsPolytope Q ∧ (Q <| val ·) = H i := by
    obtain ⟨s, ne, unit, e⟩ := h i
    choose! ψ k using fun u m => (mem u).1 (unit u m)
    exact ⟨fun G => s.sup' ne (G <| ψ ·), .fun_finsetSup' _ fun _ _ => by fun_prop, funext fun p => (s.sup'_congr ne rfl fun u m => congrFun (k u m) p).trans (e p).symm⟩
  choose Q q e using this
  have t : IsToric fun G : Val E => |G φ| := by fun_prop
  have := c (D := Fin.cons _ Q) (Fin.cases t (q · |>.toric))
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, e] at this
  exact this.trans_le ((null.num_le t .zero (fun G => by simpa using le G) (prod_mem fun i _ => Place.of_mem_nef (q i))).trans (by simpa using pos.le))

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]

theorem nonempty_bases {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) : Nonempty (Bases n) :=
  let ⟨K, _, _, a, _⟩ := Infinity.Pole.exists_bases hi two; let ⟨K', b⟩ := Boundary.Leaf.exists_acting (n := Graph.base n) (k := 1) hi two; ⟨i, hi, two, K, K', a, b⟩

variable (n) in
theorem nonvacuous (rank : 2 ≤ frank n) {Z : GaussianFoundations.Flow} (N : GaussianFoundations.Integers.Cover (thetaCode L) Z) (lie : Z.Lie) (G : Ground L n) (B : Bases n) :
    ∃ (𝓖 : Grand.Setting L n) (𝓗 : _) (S : _) (T : Total 𝓖 𝓗 S), 𝓖.SeesLegs ∧ 𝓗.SeesLegs ∧ N.field ≤ S.F.field ∧ T.ground = G ∧ T.bases = B ∧
      Nonempty T.counted.Atlas := by
  obtain ⟨𝓖, -, sees, uses⟩ := exists_setting (L := L) rank Classical.ofNonempty (S := ∅) (by simp)
  obtain ⟨⟨𝓗, legs⟩, S, le, one⟩ := And.intro (Powers.Points.exists_seesLegs_one L n) (exists_surface n N lie)
  obtain ⟨C, rfl⟩ := exists_core rank uses 𝓗 S G
  obtain ⟨T, rfl, e, -⟩ := C.exists_total B (Q := fun _ => True) fun A P _ x r => ⟨{q | q.2 = 0}, trivial, by
    simp only [Set.mem_ofPred_eq, funext_iff]
    refine eventually_countable_forall.2 fun j => ?_
    obtain ⟨D, null, le⟩ := Over.mem_trivialUnits (Y := C.variety.numbers) (v := (0, .single j 1)) fun _ q => C.variety.counts.vol_add_seg (p := q) fun t _ => by
      simpa [show JointVariety.ops C.variety.third 1 = 1 from funext fun _ => by simp [JointVariety.ops]] using! C.variety.mono_third (one (-(t • .single j 1)))
    exact (almost_eq_zero r.computes r.mem_units null le).mono (by simp [Over.val, Over.extra]), fun _ => ⟨0, by simp +contextual⟩⟩
  exact ⟨𝓖, 𝓗, S, T, sees, legs, le, rfl, e, T.counted.models.nonempty_of_neBot⟩

end FormsAsCovers.Summit.Total
