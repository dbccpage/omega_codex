import Gln.GaussianModel.Foundations.Galois.Main

noncomputable section
namespace RankTwoForms
open GaussianFoundations Galois Filter Topology Set Multiplicative Function
variable {S T : Type} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [CompactSpace S] [T2Space S]

theorem exists_line [Group T] [TopologicalSpace T] [T2Space T] (π : S →* T) (c : Continuous π) (onto : Surjective π) (θ : Multiplicative ℝ →* T) (k : Continuous θ) :
    ∃ s : Multiplicative ℝ →* S, Continuous s ∧ (∀ t, π (s t) = θ t) ∧ ∀ t, s t ∈ Subgroup.centralizer π.ker := by
  let P := (θ.comp (.fst _ S)).eqLocus (π.comp (.snd ..))
  have cl : IsClosed (P : Set (Multiplicative ℝ × S)) := isClosed_eq k.fst' c.snd'
  let p := (MonoidHom.fst ..).comp P.subtype
  have proper : IsProperMap p := isProperMap_fst_of_compactSpace.comp cl.isProperMap_subtypeVal
  have surj : Surjective p := fun t => let ⟨g, e⟩ := onto (θ t); ⟨⟨(t, g), e.symm⟩, rfl⟩
  obtain ⟨s, cs, sec, comm⟩ := GroupFacts.split p proper.continuous
    (MonoidHom.isOpenQuotientMap_of_isQuotientMap (proper.isClosedMap.isQuotientMap proper.continuous surj)).isOpenMap surj
    (proper.isCompact_preimage isCompact_singleton)
  refine ⟨((MonoidHom.snd ..).comp P.subtype).comp s, cs.subtype_val.snd, fun t => (Eq.symm (s t).2).trans (congrArg θ (sec t)), fun t g m => ?_⟩
  exact (congrArg (·.1.2) (comm t ⟨(1, g), θ.map_one.trans (Eq.symm m)⟩ rfl)).symm

variable {d : ℕ} (π : S →* Multiplicative (Fin d → UnitAddCircle)) (c : Continuous π) (onto : Surjective π)
include c onto

theorem exists_central_line (θ : Multiplicative ℝ →* _) (k : Continuous θ) :
    ∃ s : Multiplicative ℝ →* Subgroup.center S, Continuous s ∧ ∀ t, π (s t) = θ t := by
  obtain ⟨s, cs, lift, mem⟩ := exists_line π c onto θ k
  suffices ∀ t, s t ∈ Subgroup.center S from ⟨s.codRestrict _ this, cs.subtype_mk _, lift⟩
  let b t g := s t * (g * (s t)⁻¹ * g⁻¹)
  have central t g h : Commute h (b t g) := by
    choose y e using fun i => QuotientAddGroup.mk_surjective ((π h).toAdd i)
    obtain ⟨r, -, l, m⟩ := exists_line π c onto (AddMonoidHom.mk' (fun (t : ℝ) i => ((t * y i : ℝ) : UnitAddCircle)) fun _ _ => by ext; simp [add_mul]).toMultiplicative
      (continuous_pi fun i => continuous_quotient_mk'.comp (continuous_mul_const (y i)))
    have a : Commute (h * (r (ofAdd 1))⁻¹) (b t g) :=
      Subgroup.mul_mem _ (mem t) (Subgroup.Normal.conj_mem inferInstance _ (inv_mem (mem t)) g) _ (by simp [l, e])
    simpa using a.mul_left (Eq.symm (m (ofAdd 1) (b t g) (by simp [b])))
  suffices ∀ t g, b t g = 1 from fun t => Subgroup.mem_center_iff.2 fun g => by simpa [b, mul_assoc] using congrArg (· * g * s t) (this t g).symm
  refine fun t g => by_contra fun n => ?_
  obtain ⟨H, _, _, _, _, _, q, ⟨V, v, small⟩, cq, -, ker⟩ := Theory.exists_lie S (compl_singleton_mem_nhds (Ne.symm n))
  let U := (Subgroup.centralizer {q g}).comap (q.comp s)
  have : ∀ᶠ t in 𝓝 1, ∀ g ∈ univ, q (b t g) ∈ V := isCompact_univ.eventually_forall_of_forall_eventually fun g _ =>
    Continuous.tendsto' (f := fun x : _ × S => q (b x.1 x.2)) (by fun_prop) (1, g) 1 (by simp [b]) v
  have o : IsOpen (U : Set (Multiplicative ℝ)) := U.isOpen_of_mem_nhds <| this.mono fun t h => by
    let f : S →* S := .mk' (b t) fun g h => calc
      _ = b t g * (g * b t h * g⁻¹) := by simp only [b]; group
      _ = _ := by rw [central t h g, mul_inv_cancel_right]
    have : q (b t g) = 1 := (small (q.comp f).range (range_subset_iff.2 fun g => h g trivial)).le ⟨g, rfl⟩
    exact Subgroup.mem_centralizer_singleton_iff.2 (by simpa [b, mul_assoc] using congrArg (· * q g * q (s t)) this)
  have : PreconnectedSpace (Multiplicative ℝ) := inferInstanceAs (PreconnectedSpace ℝ)
  have : q (s t) * q g = q g * q (s t) := Subgroup.mem_centralizer_singleton_iff.1 ((IsClopen.eq_univ ⟨U.isClosed_of_isOpen o, o⟩ ⟨1, U.one_mem⟩).ge (mem_univ t))
  exact ker (b t g) (by simp [b, ← mul_assoc, this]) rfl

open scoped IsMulCommutative in
theorem exists_central {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (θ : V →+ Fin d → UnitAddCircle) (k : Continuous θ) :
    ∃ s : V → S, Continuous s ∧ (∀ x y, s (x + y) = s x * s y) ∧ (∀ x g, g * s x = s x * g) ∧ ∀ x, (π (s x)).toAdd = θ x := by
  let b := Module.finBasis ℝ V
  choose s cs e using fun i => exists_central_line π c onto (θ.comp (LinearMap.toSpanSingleton ℝ V (b i)).toAddMonoidHom).toMultiplicative
    (k.comp (continuous_id (X := ℝ).smul continuous_const))
  refine ⟨fun x => (∏ i, s i (ofAdd (b.coord i x)) : Subgroup.center S),
    (continuous_finsetProd _ fun i _ => (cs i).comp (b.coord i).continuous_of_finiteDimensional).subtype_val,
    fun x y => by simp [Finset.prod_mul_distrib], fun x => Subgroup.mem_center_iff.1 (Subtype.prop _), fun x => ?_⟩
  refine (congrArg toAdd (map_prod (π.comp (Subgroup.center S).subtype) ..)).trans ?_
  simp [e, ← map_sum]

end RankTwoForms
