import Gln.GaussianModel.AllRanks.ShtukaLowerBound.Main
import Gln.GaussianModel.AllRanks.Units.Main

namespace FormsAsCovers.Graph
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Grand Grand.Count Grand.Lower FarHeightComposite
open scoped Classical
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

theorem gains_zero {H : Count.Sizes (Sht.consts (matrices L) n)} {V : Sys (Sht (matrices L) n)} {t : ℝ} (v : V.Over (Sht.consts _ n) ⊤) (p : 0 < t) :
    H.Gains 0 0 V t := by
  refine ⟨v, p, fun {X Λ K T} x l h k _ _ => ?_⟩
  rw [pow_zero, mul_one]
  exact (mul_le_of_le_one_left l.le (sub_le_self _ (by positivity))).trans (h.trans (Sys.hull_le_mul (Sht.rich_shtuka_constants _ n) x.1 v l.le))

variable (L n) in
theorem low_empty : Low (∅ : Finset (FarHeightComposite L n)) 0 ∅ :=
  ⟨⟨Fin.elim0, by simp, by simp, fun _ _ => ⟨0, fun a _ => .of_forall fun i => gains_zero (by simp [cubeSys, Scaling.box, Sys.Over.one]) (by positivity)⟩⟩,
    fun _ => ⟨0, fun t l => ⟨1, by simpa using Count.Sizes.Size.one, gains_zero Sys.Over.one (by positivity)⟩⟩⟩

theorem exists_legs (μ) {A : FarHeight (matrices L) n} {c} (e : ∀ k, A.excess k = c) : ∃ M, Legs ∅ ![second A, first μ A] M := by
  obtain ⟨Z, z, b, not⟩ := Lower.exists_not_neutral L
  replace z := intField_le_legField L n z
  have o (σ : PartialFieldEmb (legField L n) (Sht (matrices L) n)) : (sys ⊤ (σ Z)).Over (Sht.consts _ _) ⊤ :=
    Sys.over_sys.2 ⟨Class.top _, trivial, by simpa [exc, σ.rk_eq z] using rk_strictMono (lt_top_iff_ne_top.2 fun e : Z = ⊤ => not (e ▸ Class.top _))⟩
  have zero (σ : PartialFieldEmb (legField L n) _) {S : Finset (FarHeightComposite L n)} (h : ∀ s ∈ S, Neutral (s.emb (σ Z))) : (FarHeightComposite.heights S).Size (sys ⊤ (σ Z)) 0 :=
    (Count.Sizes.Size.of_ht (o σ) (forall_heights.2 fun s m => (h s m).1)).mono (by rw [sum_eq_zero (forall_heights.2 fun s m => (h s m).2), zero_div])
  have single (s : FarHeightComposite L n) : {s.height} = FarHeightComposite.heights {s} := by simp [FarHeightComposite.heights]
  have leg (σ : PartialFieldEmb (legField L n) _) (s : FarHeightComposite L n) (f : IsFinite (sys ⊤ (σ Z))) (h : ¬Neutral (s.emb (σ Z))) : (Sht.scaling _ _).Leg s.height (sys ⊤ (σ Z)) :=
    ⟨s.scales, single s ▸ f _, fun x => h x.ht_eq_zero⟩
  have pos : ¬Neutral (A.emb (Sht.leg₂ L _ Z)) := fun h =>
    not ⟨b, (ht_nonneg b).antisymm' (by simpa using (hasSize_zero.1 ((A.hasSize_leg₂ z e).1 (hasSize_zero.2 ⟨h.1, h.2.le⟩))).2)⟩
  have f₁ := isFinite_sys (o _) fun s => (bounded_emb_legs s z b).1
  have f₂ := isFinite_sys (o _) fun s => (bounded_emb_legs s z b).2
  refine ⟨![sys ⊤ (Sht.leg₂ L _ Z), sys ⊤ (Sht.leg₁ L _ Z)], Fin.forall_fin_two.2 ⟨leg _ (second A) f₂ pos, leg _ (first μ A) f₁ (by simpa [μ.map_leg₁ z])⟩,
    Fin.forall_fin_two.2 ⟨f₂, f₁⟩, Fin.forall_fin_two.2 ⟨zero _ (by simp), zero _ (by simp)⟩, ?_⟩
  simp only [Fin.forall_fin_two, single]
  exact ⟨⟨by simp, fun _ => zero _ (by simpa using! A.neutral_leg₁ z)⟩,
    fun _ => zero (S := {first μ A}) (Sht.leg₂ L _) (by simpa [μ.map_leg₂ z] using A.neutral_leg₁ z), by simp⟩

theorem exists_setting_one (rank : frank n = 1) (S : Finset (FarHeightComposite L n)) {T : Set (FarHeightComposite L n)} (count : T.Countable) :
    ∃ 𝓖 : Setting L n, S ⊆ 𝓖.sights ∧ ∀ s ∈ T, ∀ ψ, s.Agrees atTop (𝓖.u ψ) ψ := by
  obtain ⟨μ⟩ : Nonempty (Mirror (matrices L) n) := inferInstance
  obtain ⟨A, c, e, -⟩ := exists_small (matrices L) n
  obtain ⟨M, legs⟩ := exists_legs μ e
  obtain ⟨ζ, leg, even, h⟩ := exists_zeta L n
  have back : Test.realPartFourierTransform ζ.exponentFieldMirror.val = ζ := congrArg Exponent.val even
  have one := (low_empty L n).succ (s := second A) (legs.leg 0) (legs.finite 0) (legs.zero 0) ((h A).2.2 c e) even (by simp)
  have two := one.succ (s := first μ A) (ζ := ζ.exponentFieldMirror) (legs.leg 1) (legs.finite 1) (by simpa [FarHeightComposite.heights] using legs.apart 0 1 (by simp))
    (((h A).2.2 c e).imp fun D h => ⟨h.1, fun j => by simpa only [Scalars.comp_apply, map_nsmul, Operator.fmirror_apply, back] using h.2 j⟩)
    (by rw [even]) ((forall_mem_insert ..).2 ⟨(h A).1, by simp⟩)
  obtain ⟨𝓖, e, h⟩ := Low.exists_setting ((by omega : 0 + 1 + 1 = 2 * frank n) ▸ two) (Sht.tameData L n) ⟨_, .inl rfl, leg⟩ (subset_union_left (s₂ := S)) count
  exact ⟨𝓖, e ▸ subset_union_right, h⟩

theorem exists_setting (S : Finset (FarHeightComposite L n)) {T : Set (FarHeightComposite L n)} (count : T.Countable) :
    ∃ 𝓖 : Setting L n, S ⊆ 𝓖.sights ∧ ∀ s ∈ T, ∀ ψ, s.Agrees atTop (𝓖.u ψ) ψ :=
  (fieldRank_pos n).nat_succ_le.eq_or_lt'.elim (exists_setting_one · S count) (Grand.exists_setting · S count)

instance instNonemptySetting : Nonempty (Setting L n) := (exists_setting ∅ Set.countable_empty).nonempty

end FormsAsCovers.Graph
