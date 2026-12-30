import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.Places
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.Compositum.Main
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.GenericPlaces.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Main
import Gln.GaussianModel.RankTwo.Points.TypicalPrime

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points ValuedField Filter Topology Series Finset
open Maass.Reduction.ValuationRanks.Valuations (ord Numbers)

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] [GaussianFoundations.Integers.Large L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  {R : S.Realises Y} {Θ : Theta L} (Q : Square Θ) [Q.Swaps] (same : ∀ p, Θ.primes.div p = W.primes.div p)

open Jensen.Far in
theorem exists_hasJensenShapes (Ψ : Frame W (.N τ)) : ∃ shapes O, Set.Countable shapes ∧ (∀ D ∈ shapes, ∃ g, Shape.Y D = Ψ.move g) ∧ IsPart O ∧ ∀ O' ≥ O, HasJensenShapes shapes Ψ O' := by
  obtain ⟨g, d⟩ := Site.exists_disjoint (Grid.levels W).finite.countable Ψ.finite.countable
  change Disjoint _ ((Grid.levels W).move g).sites at d
  obtain ⟨T, t, big, off⟩ := exists_infinite_off (Ψ.finite.union ((Grid.levels W).move g).finite).countable
  have r (j : {j : ℕ+ × ℕ+ × ℕ+ // 2 ≤ (j.2.2 : ℕ)}) : Rig Ψ ((Grid.levels W).move g) T j.1.1 j.1.2.1 j.1.2.2 :=
    (nonempty_rig t (by simpa using ⟨⟨d, (Set.disjoint_union_left.1 off).1⟩, (Set.disjoint_union_left.1 off).2⟩) j.2).some
  refine ⟨.range fun j => (r j).shape, _, Set.countable_range _, Set.forall_mem_range.2 fun _ => ⟨_, rfl⟩, .iSup fun j => .iSup fun α =>
    ((isPart_steps (r j).P Unit 1 α).sup (isPart_steps (r j).C Unit 1 α)).sup <|
      .sup (.single (X := (r j).wide.split.graph) (Class.HasMap.comp (.ofMat _) (.tuple fun _ => ⟨_, (r j).wide.digits.sites.finite_toSet, on_chart _ (Jensen.Far.Wide.admissible ..)⟩)))
        (.gen (A := fun l : Motives.Qbar => (Ψ.affine (Fin j.1.1) l 0).graph) fun _ => ⟨_, Ψ.finite, Ψ.on_oper (.affine (.adm _) (.adm _))⟩), fun O l => ?_⟩
  simp only [ge_iff_le, iSup_le_iff, sup_le_iff, SubField.gen_le, SubField.single_le] at l
  exact ⟨Set.forall_mem_range.2 fun j => ⟨fun a => (l j (datum.emb a)).1.1.2 _, (l j 0).1.2.1, (l j 0).1.1.1⟩, g, T,
    fun m M n two => ⟨r ⟨(m, M, n), two⟩, ⟨⟨(m, M, n), two⟩, rfl⟩, (l ⟨(m, M, n), two⟩ 0).2⟩, d, off, t, big⟩

theorem longLeaves {F : Far W} [F.Principal] {f} (h : F.LongDense Y.toRules) (t : F.IsTypical R f) {Ψ} (polys : Frame.HasPolys Ψ) (P : F.PrimePolys Ψ) : LongLeaves Y f P :=
  have k (N : Piece S) (d : Disjoint P.sites N.sites) : Frames.IsDense P.row F.gauss F.w F.plane (f N.C) (N.kernel Y F f) fun g k => N.kernel Y F f (F.fixed g k) := by
    simp only [Frames.fixed_eq]; exact N.isDense h t.embeds t.generic t.generic_gauss polys (P.sites_eq ▸ d) P
  have steady (N : Piece S) : F.gauss.SteadyUnderRelations (N.kernel Y F f) := fun _ _ C => Far.steady_of_definable <|
    ((ValuedLimit.Definable.finsetSup (fun a => (F.definable_value Y.toRules (N.member a)).perm (N.copy a)) univ).sup (.const (f N.C'))).image C
  ⟨fun {N _ φ} s d _ e => Frames.IsDense.eventually_share (φ := φ) (k N (d.mono_right s.sites)) (On.compl s.on d) s.le s.ge (steady N) e, k⟩

include same

theorem exists_hugePrime {p : Far W → Prop} (h : ∀ᶠ F in typicalFar W, p F) : ∃ Φ : HugePrime Q W,
    Tendsto (fun i => (Φ.p i, Φ.v i)) Φ.𝒰 (most W.primes) ∧ p Φ.toFar ∧ ∀ᶠ x in scenes Φ, p x.F := by
  obtain ⟨ε, pos, many⟩ := exists_le_principal W
  obtain ⟨B, small, h⟩ := eventually_typicalFar.1 (h.and (typical_hasUnit Q same)) _ (ENNReal.half_pos pos.ne')
  have : ∃ᶠ x in (most W.primes).comap (Subtype.val (p := fun x : PrimePlace L => x.1.Principal)), x.1 ∉ B := fun n => by
    obtain ⟨t, c, a, b⟩ := (many.and (small.and ((tendsto_primeLaw (eventually_comap.1 n)).eventually_le_const (ENNReal.half_pos pos.ne')))).exists
    refine c.not_ge ((MeasureTheory.measure_mono fun x m => ?_).trans ((MeasureTheory.measure_union_le _ _).trans ((add_le_add a b).trans_eq (ENNReal.add_halves ε))))
    exact or_iff_not_imp_left.2 fun k h => h ⟨x, m⟩ rfl k
  obtain ⟨𝒰, l⟩ := exists_ultrafilter_iff.2 (frequently_iff_neBot.1 this)
  rw [le_inf_iff, le_principal_iff, ← tendsto_iff_comap] at l
  have k (n : ℕ) : ∀ᶠ x in 𝒰.1, n ≤ x.1.1 ∧ 0 < ord (power W x.1.1 1) x.1.2 := l.1.eventually (p := fun x : PrimePlace L => n ≤ x.1 ∧ 0 < ord (power W x.1 1) x.2) <|
    most_le_likely <| likely_of_ae <| (RayPrime.tendsto_val.eventually_ge_atTop n).mono fun p h => (placeLaw_power W p one_pos).ae_ord_pos.mono fun _ k => ⟨h, k⟩
  have t : Tendsto (fun x => (x.1.1 : ℕ)) 𝒰.1 atTop := tendsto_atTop.2 fun n => (k n).mono fun _ => And.left
  have := Unbounded.of_tendsto t
  obtain ⟨V, -⟩ := ValuedLimits.of_places 𝒰 (fun _ => L) (fun x => Numbers.power W x.1.1 one_pos) (·.1.2) (θ := fun _ => 1) ((k 0).mono fun _ h => ⟨h.2, one_pos⟩)
  let F : Far W := ⟨_, 𝒰, (·.1.1), (·.1.2), t, by simpa using V⟩
  obtain ⟨-, c, u⟩ := h F l.2
  let Φ : HugePrime Q W := ⟨_, 𝒰, F.p, F.v, F.limit, c, u.pos,
    l.1.mono_right (most_le_likely.trans (le_trans (by simp [likely, placesOver, same]) Q.likely_le_huge)), u.tendsto, (·.2)⟩
  exact ⟨Φ, l.1, (h Φ.toFar (Φ.tendsto_snd l.2)).1, (eventually_places (Φ := Φ) (s := Bᶜ) l.2).mono fun x k => (h x.F k).1⟩

variable {Q} in
theorem hasModels [Q.HasMembers Y] {Φ : HugePrime Q W} {f} (moves : Y.Faithful) (fin : Y.sites.Finite)
    (long : Φ.toFar.LongDense Y.toRules) (typical : Φ.toFar.IsTypical R f) (lines : ∀ᶠ x in scenes Φ, (∃ c, x.F.HasUnit Q c) ∧ HasLines R x.F) :
    HasModels Y Φ.toFar f Φ.finite.mods := by
  intro J α _ _ _ N M h
  have := Φ.series same
  have k j : ∃ φ T, Set.Finite T ∧ (N j).Spans f T φ ∧ Φ.bounded φ.graph ∧ φ.act (ball 0) = univ.sup (M j) ∧ ∀ a, Lies T (M j a) := by
    choose T t o using fun a => HugePrime.exists_finite_lies_of_submoduleClass (h j a).1
    replace o (a) := Lies.mono (o a) (Set.subset_iUnion T a)
    have le : univ.sup (M j) ≤ lat (f (N j).C) := Finset.sup_le fun a _ => (h j a).2.1
    have ge := (h j (Classical.arbitrary α)).2.2.trans (.of_le (le_sup (f := M j) (mem_univ _)))
    obtain ⟨φ, ⟨b, V, v, on⟩, e⟩ := HugePrime.exists_generators (HugePrime.modOver_bounded_of_submoduleClass (Class.finsetSup _ fun a _ => (h j a).1)) (.of_le (le.trans (lat_le_ball _)))
      (.trans (.of_le (lat_mono (by simpa using ValuedField.span.mono le))) ge) (Set.finite_iUnion t) (Class.finsetSup _ fun a _ => o a)
    exact ⟨φ, _, ((N j).finite_sites (R.sites_eq ▸ fin)).union (v.union (Set.finite_iUnion t)), ⟨Set.subset_union_left, On.inr (On.inl on), e.trans_le le, e ▸ ge⟩, b, e,
      fun a => Lies.mono (o a) (by grind)⟩
  choose φ T t spans bounded act lies using k
  obtain ⟨Ψ, d, polys⟩ := Far.exists_frame_polys (W := W) (Y.countable.union (Set.countable_iUnion fun j => (t j).countable))
  rw [Set.disjoint_union_left, Set.disjoint_iUnion_left] at d
  obtain ⟨shapes, O, few, copy, part, rigged⟩ := exists_hasJensenShapes Ψ
  obtain ⟨Λ, rfl, known, lines, mem, ⟨𝒱⟩, pair⟩ := HugePrime.exists_link typical.embeds Y.hasLimits moves fin polys d.1.symm few copy part
    (p := fun F => (∃ c, F.HasUnit Q c) ∧ HasLines R F) lines
    (eventually_countable_forall.2 fun j => eventually_all.2 fun a => HugePrime.eventually_submoduleClass_of_finite (h j a).1) spans t (fun j => (d.2 j).symm) bounded
  have γ : Λ.Good Q := ⟨longLeaves long typical polys _, lines.1, _, HugePrime.residueEmbedding_apply⟩
  obtain ⟨𝓜, e⟩ := 𝒱.exists_model γ HugePrime.residueEmbedding_apply lines.2 (rigged _ known) same
  exact ⟨𝓜, fun j => let ⟨_, p, x⟩ := pair j; e ▸ Link.nonempty_basis γ p (Λ.P.sites_frame ▸ (d.2 j).symm) x (act j) (mem j) (lies j)⟩

variable (R) in
theorem reduces (moves : Y.Faithful) (fin : Y.sites.Finite) (part : IsPart (⊤ : SubField Ω)) : Reduces Q R := by
  have := Q.hasMembers same Y; have := Q.reciprocal Y same
  refine ⟨frequently_iff_forall_eventually_exists_and.2 fun h => ?_⟩
  obtain ⟨Φ, fine, ⟨h, long, typical, -⟩, lines⟩ := exists_hugePrime Q same <| h.and <| (typical_longDense Y Q same).and <| (Points.Main.typical R Q same moves).and <|
    (typical_hasUnit Q same).and <| (Dense.typical_allMixed (Grid.levels W) Y Q same).and <| (typical_isGeneric R).and (typical_columns_piece R Q same part)
  exact ⟨Φ.toFar, ⟨inferInstance, fine.comp Φ.tendsto_snd, fun f e => ⟨_, fun N => N.hasFrames fin long e (typical f e).generic (typical f e).generic_gauss,
    hasModels same moves fin long (typical f e) (lines.mono fun _ ⟨_, _, _, u, a, b, c⟩ => ⟨u, a, b, c⟩)⟩⟩, h⟩

end RankTwoForms.Integers
