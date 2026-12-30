import Gln.GaussianModel.RankTwo.GenericSurface.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts

namespace RankTwoForms.Generic
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology
open GaussianFoundations.Integers (constants)

variable {τ : Scale} {L Ω : Lin} [World L] {W : AllFields τ L} {Y : Rules W} [Tensor Ω]

theorem isPart_range {k : SubField L} (h : IsPart k) (j : SitedFieldEmbedding k.lin Ω) : IsPart j.range := by
  obtain ⟨I, _, s, _, A, f, e⟩ := h
  have a (i) : k (A i) := e ▸ SubField.gen_self A i
  let B (i) := j (k.toLin (A i))
  refine ⟨I, ‹_›, s, ‹_›, B, fun i => (f i).imp fun _ => .imp_right (j.on <| k.toLin.on (a i) ·),
    le_antisymm (j.range_le.2 fun ι _ X => ?_) (SubField.gen_le.2 fun _ => j.range_self _)⟩
  obtain ⟨Z, z, e⟩ := e.le.trans (SubField.gen_le (F := .image k.incl (.preimage j (.gen B))).2 fun i => ⟨_, SubField.gen_self B i, k.incl_toLin (a i)⟩) (k.incl_mem X)
  exact k.incl.eq_iff.1 e ▸ z

theorem Model.isPart_top (M : Model Y Ω) (fin : Y.sites.Finite) (h : IsPart M.base) : IsPart (⊤ : SubField Ω) := by
  have : SecondCountableTopology Member := TopologicalSpace.secondCountableTopology_induced ..
  have c : Continuous fun m : Member => (m.g, m.leg) := continuous_induced_dom
  have s (o) := TopologicalSpace.isSeparable_range (M.continuous_letter (m := id) c.fst (continuous_pi_iff.1 c.snd) o)
  refine M.generate ▸ h.sup (.of_separable (((s none).union (.iUnion fun e => s (some ⟨1, e⟩))).mono ?_) fun x => ⟨_, fin, M.on x⟩)
  rintro _ ⟨⟨_ | g, m⟩, rfl⟩
  exacts [.inl ⟨m, rfl⟩, .inr (Set.mem_iUnion.2 ⟨_, _, (M.letter_some g m).symm⟩)]

variable [HasCopies L]

theorem exists_finitary_swap (fin : Y.sites.Finite) (g) : ∃ Θ, Neutral Θ ∧ finitary Θ ∧ ∀ P : Problem, turn Θ (Y.val P) = perm g (Y.val P) := by
  obtain ⟨Θ, n, e⟩ := Y.exists_swap g
  obtain ⟨M, m, off, p, f⟩ := (merges_constants L).merge (X := Θ) n (fin.union (fin.image g))
  refine ⟨_, (constants L).toClass.turn m n, f, fun P => ?_⟩
  have := Y.on P; have := On.image this g
  have k := congrArg (turnEmb p ·) (e P)
  simp only [map_turn] at k
  rwa [turnEmb_of_indep p (X := Y.val P) (by sites), turnEmb_of_indep p (X := perm g _) (by sites), turnEmb_apply] at k

theorem exists_model_part (h : Y.HasLimits) (fin : Y.sites.Finite) : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (M : Model Y Ω), IsPart M.base := by
  obtain ⟨p, d⟩ := Site.exists_disjoint Y.countable Y.countable
  obtain ⟨Θ, n, f, t⟩ := exists_finitary_swap fin p
  obtain ⟨k, m, l, s, r⟩ : ∃ k : SubField L, k Θ ∧ k ≤ constants L ∧ IsPart k ∧ k.Rich :=
    have le := SubField.single_le (F := constants L).2 n
    let ⟨k, l, s, r, o⟩ := (merges_constants L).exists_isPart_rich_le (.single f) (le.trans le_baseConstantPart)
    ⟨k ⊔ .single Θ, SubField.single_le.1 le_sup_right, sup_le l le, s.sup (.single f), r.hasPackingsAndSwaps_of_le_of_le le_sup_left (sup_le le_baseConstantPart o)⟩
  have := r.isRich_lin
  obtain ⟨Ω, _, _, j, A, lim, gen, on, sw⟩ := exists_realisation (l := genericLimit 1) (c := fun _ => k.incl) (B := Y.letter)
    fun _ _ p x K => (h.tests p x (l (k.incl_mem K))).imp fun _ h => h 1
  replace s := isPart_range s j
  refine ⟨Ω, ‹_›, ‹_›, ⟨j.range, j.transfer k.incl, ?_, j.rich_range.packings, (sw fun x => ⟨_, p, Y.countable, fun _ => Y.on _, d, fun ε e => ?_⟩).1,
    let ⟨I, a, s, b, A, _, e⟩ := s; ⟨I, a, s, b, A, e⟩, A, fun x => on x _ (.of_forall fun _ => Y.on _), gen, ?_⟩, s⟩
  · rintro _ _ _ ⟨X, -, rfl⟩
    rw [j.transfer_apply]; exact l (k.incl_mem X)
  · exact ⟨k.toLin Θ, (GenericLegs.limit_pos 1).mono fun P p => by simpa [k.incl_toLin m, Rules.letter, t]⟩
  · rintro B α _ p x _ ⟨K, -, rfl⟩
    obtain ⟨t, e⟩ := h.tests p x (l (k.incl_mem K))
    simpa only [j.transfer_apply, tendsto_nhds_unique (lim p x K) (e 1)] using e B

theorem _root_.RankTwoForms.Planes.Coordinate.exists_genericSurface_part (Y : Coordinate W) (h : Y.HasDegree) (fin : Y.sites.Finite) :
    ∃ (t : ℝ) (p : 0 < t) (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (S : GenericSurface Ω), IsPart (⊤ : SubField Ω) ∧ Nonempty (S.toPresurface.Realises (Y.rescale p)) := by
  obtain ⟨Ω, a, b, M, part⟩ := exists_model_part Y.hasLimits fin
  obtain ⟨_, ⟨R⟩⟩ := M.exists_members Y.hasLimits
  obtain ⟨t, p, T, r⟩ := Y.exists_presurface R h (R.exists_hasDegree Y.hasLimits)
  obtain ⟨S, rfl⟩ := T.exists_genericSurface
  exact ⟨t, p, Ω, a, b, S, M.isPart_top fin part, r⟩

end RankTwoForms.Generic
