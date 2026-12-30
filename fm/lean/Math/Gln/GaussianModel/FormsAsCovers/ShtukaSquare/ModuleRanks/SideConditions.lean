import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Cells
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.ThetaDivisibility
import Gln.GaussianModel.FormsAsCovers.Examples.JointSmallness
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Embedding.GeneratedSquare

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur.True Equation Diagonal Different
open Grand.Variety (late)
open scoped Pointwise
variable (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]

structure Setup extends Choice L n where
  [countable : Countable 𝔾]
  le : 𝔾 ≤ special n
  dense : (special n : Set (GL (Fin n) 𝔸)) ⊆ closure 𝔾
  uniform : M.X.geometry.Uniform (ℕ → 𝔾) ((frank n * frank n : ℕ) + 2)
  settles : NearlyContainsFixedTheta γ
  generated : Q.IsGenerated
  ratios : (Q.square mem).HasRatios
  monomials : (Q.square mem).HasMonomials
  divides : ∃ a : ℕ, ∀ᶠ g : 𝔾 in 𝓝 1, ∀ t > 0, ∃ u ∈ sec M.X.Lim (a * t - t),
    HodgeSquare.theta M γ (a * t) = UltraPower.map late (M.acts.hom g) (HodgeSquare.theta M γ t) * u
  (𝔎 H : Type)
  ℒ : ℕ → Type
  [group : Group 𝔎]
  [group' : Group H]
  [order : ∀ m, Preorder (ℒ m)]
  [bot : ∀ m, OrderBot (ℒ m)]
  [directed : ∀ m, IsDirectedOrder (ℒ m)]
  [levels : ∀ m, Countable (ℒ m)]
  ι : H →* 𝔾
  incl : H →* 𝔎
  uniform' : letI := MulSemiringAction.compHom M.X.Lim (ι.compLeft ℕ); M.X.geometry.Uniform (ℕ → H) ((frank n * frank n : ℕ) + 2)
  cells : ∀ U ∈ 𝓝 1, ∃ (m : ℕ) (𝓒 : Cells n 𝔎 (ℒ m)), 𝓒.set ⊥ ⊆ U ∧ (∃ U' ∈ 𝓝 1, U' ∩ Subtype.val ⁻¹' special n ⊆ 𝓒.set ⊥) ∧ (∀ g l, ∃ h, g⁻¹ * incl h ∈ 𝓒.cell l) ∧
    (∀ h, (𝓒.label (incl h)).1 = ι h) ∧ 𝓒.E.Nonempty ∧ Subtype.val '' 𝓒.E ⊆ closure 𝔾 ∧ Tendsto (fun l => 𝓒.label '' 𝓒.cell l) atTop (𝓝 1).smallSets ∧
      ∃ C, 𝓒.IsSmall (Q.square mem) C

attribute [instance] Setup.countable Setup.group Setup.group' Setup.order Setup.bot Setup.directed Setup.levels

variable {L n}

def Setup.IsThick (c : Setup L n) : Prop := ∀ U ∈ 𝓝 1, c.square.IsThick (U ∩ Subtype.val ⁻¹' special n)

set_option maxHeartbeats 1600000

theorem exists_divides {𝓖 : Setting L n} {𝔾 V stable A} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} (Q : HodgeSquare M) {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n) {a}
    (le : 𝔾 ≤ special n) (h : IsTrue (S := Q.square mem) a 𝓖 M.x γ (𝔾.subgroupOf (Label n)))
    (facts : @Skoda.Facts L _ _ n _ _ (Q.square mem) 𝓖 (Op (ground 𝓖).k.lin) _ Q.consts) : ∃ a : ℕ, ∀ᶠ g : 𝔾 in 𝓝 1, ∀ t > 0, ∃ u ∈ sec M.X.Lim (a * t - t),
      HodgeSquare.theta M γ (a * t) = UltraPower.map late (M.acts.hom g) (HodgeSquare.theta M γ t) * u := by
  obtain ⟨a, near⟩ := @eventually_divides L _ _ n _ _ _ _ _ _ _ Q.consts _ _ _ _ h facts
  let i (g : 𝔾) : Label n := ⟨g, special_le (le g.2), absDet_special _ (le g.2)⟩
  have sec {φ : ℕ → V} (m : ∀ i, (φ i).1 ∈ thetas n) {t} (p : 0 ≤ t) : HodgeSquare.theta M φ t ∈ sec M.X.Lim t :=
    M.X.tower.scalar_mem ((approx_nonneg (t := fun _ : Unit => t) fun _ => p).mono fun j p => (M.scalars (p ())).ge ⟨_, Set.smul_mem_smul_set (m j), rfl⟩)
  refine ⟨a, ((Continuous.tendsto (f := i) (continuous_subtype_val.subtype_mk _) 1).eventually near).mono fun g near t p => ?_⟩
  obtain ⟨φ, eq, div⟩ := near g.2
  obtain ⟨s, ms, div⟩ := div t p
  have act (j) : (φ j).1 ∈ thetas n := have m := mem j; eq j ▸ ⟨m.1.act _, by simpa using m.2.1, by rw [Test.integral_act, (i g).2.2, one_smul, m.2.2]⟩
  have : UltraPower.map late (M.acts.hom g) (HodgeSquare.theta M γ t) = HodgeSquare.theta M φ t := (UltraPower.map_mk ..).trans <| congrArg _ <| funext fun j =>
    (M.hom_x ..).trans (congrArg _ (Subtype.ext ((smul_comm g.1 (_ : ℝ) _).trans (congrArg _ (eq j).symm))))
  have cancel (s s') (e : s + s' = 0) : HodgeSquare.theta M φ s * HodgeSquare.theta M φ s' = 1 := by rw [← AddChar.map_add_eq_mul, e, AddChar.map_zero_eq_one]
  refine ⟨HodgeSquare.theta M φ (-t) * HodgeSquare.theta M γ (a * t), M.X.tower.mem_of_rat fun e pe => M.X.tower.saturated_Γ _ ?_,
    by rw [this, ← mul_assoc, cancel _ _ (by simp), one_mul]⟩
  have key := descend (T := e () + a * t) (hasImage Q mem) (sec mem (t := a * t) (by positivity)) (sec act p.le) ms (by positivity) div (by simpa using pe ())
  replace key := bot_unique ((M.X.geometry.G.map_le (M.X.geometry.act (HodgeSquare.theta M φ (-t))) ..).trans key.le)
  change M.X.geometry.G (M.X.geometry.times _ _) (M.X.geometry.times _ _) = 0 at key
  rw [← Space.times_mul, ← Space.times_mul, cancel _ _ (by simp), Space.times_one, add_sub_cancel_right, add_sub_assoc, add_comm] at key
  exact key

theorem exists_primes : ∃ (q : Bool → ℕ) (_ : ∀ p, Fact (q p).Prime) (ι : ∀ p, Fld n →+* ℚ_[q p]), q.Injective ∧ (∀ p, IsLarge (ι p)) ∧
    ∀ p, (latticeDenominator n : NumberField.RingOfIntegers (Fld n)) ∉ (exists_place (ι p)).choose.asIdeal := by
  let S := {q | ∃ (_ : Fact q.Prime) (ι : Fld n →+* ℚ_[q]), IsLarge ι}
  have : Infinite S := (Nat.frequently_atTop_iff_infinite.1 (JointSmallnessExamples.primes (n := n))).to_subtype
  choose prime ι large using fun q : S => q.2
  have inj : Function.Injective fun q => (exists_place (ι q)).choose := fun a b => not_imp_not.1 fun ne => place_ne _ _ (Subtype.coe_ne_coe.2 ne)
  obtain ⟨a, x, b, y, ne⟩ := ((Ideal.finite_factors (I := .span {(latticeDenominator n : NumberField.RingOfIntegers (Fld n))}) (by simpa using latticeDenominator_ne_zero n)).preimage
    inj.injOn).infinite_compl.nontrivial
  exact ⟨fun p => (cond p b a).1, fun _ => prime _, fun _ => ι _, Bool.injective_iff.2 (Subtype.coe_ne_coe.2 ne), fun _ => large _,
    Bool.forall_bool.2 ⟨mt Ideal.dvd_span_singleton.2 x, mt Ideal.dvd_span_singleton.2 y⟩⟩

abbrev restrict {𝓖 : Setting L n} {𝔾 V stable A} (M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A) {H : Type} [Group H] (r : H →* 𝔾) : M.X.Acts H :=
  ⟨(M.acts.hom <| r ·), by simpa using M.acts.one, by simp [M.acts.mul], fun _ => M.acts.const _, fun _ => M.acts.above _⟩

variable (L) in
theorem exists_setup {G : Set (GL (Fin n) 𝔸)} (sub : G ⊆ special n) (count : G.Countable) : ∃ c : Setup L n, G ⊆ c.𝔾 := by
  have two : 2 ≤ frank n := Bridge.two_le
  have z : (1 : ℕ) ≠ 0 := one_ne_zero
  obtain ⟨q, _, ι, inj, large, good⟩ := exists_primes (n := n)
  let φ := (Label n).subtype.comp (labels ι inj)
  have spec (g) : φ g ∈ special n := labels_mem (H := (special n).subgroupOf _) _ inj fun _ => label_special ..
  obtain ⟨G₁, c₁, sub₁, hom⟩ := Bridge.uniform_at L (place_ne (ι true) (ι false) (inj.ne nofun)) (good true) (good false)
  replace sub₁ : G₁ ⊆ special n := fun _ m => (group_le ι inj (sub₁ m)).elim fun g e => Set.mem_of_eq_of_mem e.symm (spec g)
  obtain ⟨G₂, c₂, sub₂, halves⟩ := Equation.exists_halves two
  choose Z cZ steps meets using fun p => Different.exists_countable (ι p)
  let G₃ := ⋃ p, Z p
  have c₃ : G₃.Countable := Set.countable_iUnion cZ
  obtain ⟨G₄, sub₄, c₄, dense⟩ := (TopologicalSpace.IsSeparable.of_subtype (special n : Set (GL (Fin n) 𝔸))).exists_countable_dense_subset
  obtain ⟨G₅, c₅, dense'⟩ := TopologicalSpace.exists_countable_dense (Special q (frank n))
  obtain ⟨𝔾, _, le, all⟩ : ∃ 𝔾 : Subgroup (GL (Fin n) 𝔸), Countable 𝔾 ∧ 𝔾 ≤ special n ∧
      G ∪ (G₁ ∪ (resGL n '' G₂ ∪ (special n ∩ Subtype.val '' G₃ ∪ (G₄ ∪ φ '' G₅)))) ⊆ 𝔾 := by
    have := (count.union <| c₁.union <| (c₂.image (resGL n)).union <| ((c₃.image Subtype.val).mono (Set.inter_subset_right (s := special n))).union <| c₄.union (c₅.image φ)).to_subtype
    refine ⟨.closure _, ?_, (Subgroup.closure_le _).2 (Set.union_subset sub <| Set.union_subset sub₁ <| Set.union_subset (Set.image_mono sub₂) <|
      Set.union_subset Set.inter_subset_left <| Set.union_subset sub₄ (Set.image_subset_iff.2 fun g _ => spec g)), Subgroup.subset_closure⟩
    simpa only [FreeGroup.closure_eq_range] using! (Set.countable_range (FreeGroup.lift (Subtype.val : ↥(G ∪ (G₁ ∪ (resGL n '' G₂ ∪ (special n ∩ Subtype.val '' G₃ ∪ (G₄ ∪ φ '' G₅))))) → _))).to_subtype
  have lin := le.trans special_le
  have det (g) (m : g ∈ 𝔾) := absDet_special g (le m)
  obtain ⟨𝓖, suits, -⟩ := exists_suits (L := L) two lin ∅ Set.countable_empty
  obtain ⟨T₁, t₁, hom⟩ := hom 𝓖
  obtain ⟨φ₀, m₀, T₂, t₂, interior⟩ := exists_interior 𝓖
  obtain ⟨T₃, t₃, rows⟩ := exists_rows two z fun _ => (Size.mixed z m₀).lower
  have t₄ : (⋃ Φ ∈ criterion n, Exponent.val '' Φ).Countable :=
    have h := (exists_generic_criterion n).choose_spec; h.1.biUnion fun Φ m => (h.2.1 Φ m).1.countable.image _
  obtain ⟨A, cA, gen⟩ := (ground 𝓖).exists_generates 𝓖
  obtain ⟨V, stable, l, ⟨M⟩⟩ := exists_hodgeModel two (ground 𝓖) lin det (fun g m => fixes_special g (le m)) suits
    (t₁.union <| t₂.union <| t₃.union <| t₄.union <| (Set.countable_range (mixed 1 · φ₀)).union (countable_majorants n)) cA
  simp only [Set.union_subset_iff] at l all
  obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆⟩ := l
  obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅⟩ := all
  obtain ⟨Q, generated⟩ := exists_isGenerated M le
  obtain ⟨γ, eq⟩ : ∃ γ : ℕ → V, ∀ i, (γ i).1 = mixed 1 i φ₀ := ⟨fun i => ⟨_, l₅ ⟨i, rfl⟩⟩, fun _ => rfl⟩
  have mem (i) : (γ i).1 ∈ thetas n := eq i ▸ mixed_mem z m₀
  have local' := @hom _ _ _ _ _ M _ lin det suits l₁ a₁ (𝔾.comap φ) _ (restrict M (φ.subgroupComap 𝔾)) (φ.subgroupComap 𝔾) (fun _ => rfl)
    fun g m => (group_le ι inj m).elim fun h e => ⟨⟨h, show φ h ∈ 𝔾 from (congrArg (· ∈ 𝔾) e).mpr g.2⟩, Subtype.ext e⟩
  replace hom := hom M lin det suits l₁ a₁ id (fun _ => rfl) fun g _ => ⟨g, rfl⟩
  have facts := Q.facts mem gen (interior V l₂ γ fun i => ⟨_, gamma_mem z, eq i⟩)
  have tests (Φ) (m : Φ ∈ criterion n) (ψ) (k : ψ ∈ Φ) : ψ.val ∈ V := l₄ (Set.mem_biUnion m ⟨ψ, k, rfl⟩)
  replace halves := halves 𝔾 (fun g m => a₂ ⟨g, m, rfl⟩) (Size.mixed z m₀)
  have remote := Q.seesRemote mem l₆
  have isTrue := Q.isTrue mem z m₀ eq le halves tests remote
  obtain ⟨β, m, sep⟩ := Q.hasSeparation mem z m₀ eq le halves tests gen remote facts (Sound.true_hasFrames Q mem lin det hom (Lines.hasLineRatios M gen))
  obtain ⟨β', m', apart⟩ := (Q.square mem).exists_separated (Q.hasRatios mem gen)
  replace dense := dense.trans (closure_mono a₄)
  have inside {p g} (m : label (ι p) g ∈ Z p) : label (ι p) g ∈ 𝔾.subgroupOf (Label n) := a₃ ⟨label_special .., _, Set.mem_iUnion_of_mem p m, rfl⟩
  refine ⟨{
    M, Q, mem, le, dense, generated, uniform := hom, uniform' := local', settles := Diagonal.settles mem isTrue.tail, ratios := Q.hasRatios mem gen
    monomials := hasMonomials_of_modular Q mem (rows V l₃) (Q.isModular mem z m₀ eq) facts (isTrue.isHodge facts).generic
    divides := exists_divides Q mem le isTrue facts
    𝔎 := Special q (frank n), ℒ := fun m => Depth q (frank n) m, H := 𝔾.comap φ, ι := φ.subgroupComap 𝔾, incl := Subgroup.subtype _
    cells U near := ?_ }, a₀⟩
  obtain ⟨W, near, fits⟩ := JointSmallnessExamples.fits ι inj (inter_mem near (inter_mem m m'))
  obtain ⟨m, fits⟩ := fits.exists
  obtain ⟨E, sub, compact, one, off, sp, wide⟩ := exists_cell ι inj near
  replace fits := fits E sub
  have set : (Different.cells m ι inj two compact off).set ⊥ = labels ι inj '' Different.level q (frank n) m * E :=
    congrArg₂ (· * ·) rfl (Set.inter_univ E)
  obtain ⟨U', near, wide⟩ := wide _ ((isCell_level m).isOpen.mem_nhds (Subgroup.one_mem _))
  have shrinks : Tendsto (fun l : Depth q (frank n) m => labels ι inj '' l.cell) atTop (𝓝 1).smallSets := tendsto_smallSets_iff.2 fun U h =>
    have ⟨j, k⟩ := (eventually_level ((continuous_labels ι inj).tendsto' 1 1 (map_one _) h)).exists
    (eventually_ge_atTop (⟨_, (isCell_level m).inf (isCell_level j), inf_le_left⟩ : Depth q (frank n) m)).mono fun _ l => Set.image_subset_iff.2 fun _ i => k (l i).2
  refine ⟨m, _, set.le.trans (fits.trans Set.inter_subset_left), ⟨U', near, wide.trans set.ge⟩, fun g l => ?_, fun _ => rfl, ⟨1, one⟩,
    (Set.image_subset_iff.2 sp).trans dense, shrinks, isSmall _ inj _ compact _ (β := β ∩ β') (isPure Q mem) one_ne_zero large
      (fun A x A' y => sep 1 one_pos A (x.trans Set.inter_subset_left) A' (y.trans Set.inter_subset_left)) (fun p i => inside (steps p i))
      (fun p g m => (meets p g m).imp fun _ => .imp_left inside)
      (fun A x A' y i j k => apart A (x.trans Set.inter_subset_right) A' (y.trans Set.inter_subset_right) i j k 1) (fits.trans Set.inter_subset_right)⟩
  obtain ⟨x, i, k⟩ := dense'.exists_mem_open (l.isCell.isOpen.preimage (continuous_const_mul g⁻¹)) ⟨g, by simp⟩
  exact ⟨⟨x, a₅ ⟨x, i, rfl⟩⟩, k⟩

end FormsAsCovers.Blur.ModuleRanks
