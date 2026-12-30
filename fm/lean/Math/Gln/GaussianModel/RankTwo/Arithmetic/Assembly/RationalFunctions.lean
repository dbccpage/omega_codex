import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.GermUltrapower
import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.Points
import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.ResidueFields.LimitFields
import Gln.GaussianModel.RankTwo.GenericSurface.UltrapowerEmbedding
import Gln.GaussianModel.RankTwo.Square.FunctionField.Basic
import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.Basic

noncomputable section
namespace RankTwoForms.Arithmetic.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass ArithmeticSynthesis Filter Topology
attribute [-simp] posn_apply

variable (Λ : Legs) {L M : Lin} [World L] [Sheaves L] [Places L] [Tensor M] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] {I J ι κ : Type}
  [Finite ι] [Finite κ] {𝒱 : Ultrafilter I}

structure Represents (A : ℕ → Posn → L.Sub ι) (X : (FieldUltrapower Λ.𝒰 L).Sub ι) : Prop extends Q.Rational Θ.field Λ.𝒰 (fun n => (Λ.σ n).1) A where
  sites : HasLim fun p : ℕ × Posn => A p.1 p.2
  eq : X = ulim Λ.𝒰 fun n => A n (posn (Λ.σ n))

def Reads (u : SitedFieldEmbedding M (FieldUltrapower Λ.𝒰 L)) (v : SitedFieldEmbedding M (FieldUltrapower 𝒱 L)) (n : I → ℕ) (σ : I → LogLeg) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : M.Sub ι⦄ ⦃A⦄, Λ.Represents Q A (u X) → v X = ulim 𝒱 fun i => A (n i) (posn (σ i))

variable {Λ Q} {A : ℕ → Posn → L.Sub ι} {X : (FieldUltrapower Λ.𝒰 L).Sub ι} {u : SitedFieldEmbedding M (FieldUltrapower Λ.𝒰 L)} {n : I → ℕ} {σ : I → LogLeg}

theorem Represents.hasLim (h : Λ.Represents Q A X) (n : I → ℕ) (σ : I → LogLeg) : HasLim fun i => A (n i) (posn (σ i)) :=
  have := h.sites; HasLim.comp (K := fun _ => L) (fun p : ℕ × Posn => A p.1 p.2) fun i => (n i, posn (σ i))

theorem Represents.mem (h : Λ.Represents Q A X) : Λ.rational Q Θ.field X := h.eq ▸ rational_ultralimit h.toRational

theorem generic (h : Tendsto σ 𝒱 remote) : Tendsto (fun i => ((1, .exp (σ i)) : Leg × Leg)) 𝒱 genericLegs :=
  GenericLegs.swap.comp (f := fun i => (.exp (σ i), 1)) (Tendsto.mono_right (tendsto_comap_iff.2 (by simpa [Function.comp_def] using tendsto_remote.1 h)) le_sup_left)

variable [Q.Taylor] [Q.Rationals]

variable (Λ Q) in
omit [Q.Taylor] in
theorem laws : Q.RationalLaws Θ.field Λ.𝒰 (fun n => (Λ.σ n).1) := Square.Rationals.out le_rfl (tendsto_remote.1 Λ.tendsto_legs)

theorem exists_represents (h : Λ.rational Q Θ.field X) : ∃ A, Λ.Represents Q A X ∧ ∀ n, Q.IsFn Θ.field (A n) := by
  obtain ⟨A, a, rfl⟩ := (rational_iff le_rfl).1 h
  have (n : ℕ) : ∃ B, Q.IsFn Θ.field B ∧ (Q.IsFn Θ.field (A n) → B = A n) := by
    by_cases h : Q.IsFn Θ.field (A n)
    exacts [⟨_, h, fun _ => rfl⟩, ⟨_, .const Θ.field.top, (h · |>.elim)⟩]
  choose B f e using this
  choose S c o using fun n => (f n).sites
  exact ⟨B, ⟨⟨a.tendsto, .of_forall f, fun ε p => (a.near ε p).mp (a.isFn.mono fun n h => by rw [e n h]; exact id)⟩,
    .of_on (Set.countable_iUnion c) fun p => On.mono (o ..) (Set.subset_iUnion ..), ultralimit_congr₄ (a.isFn.mono fun n h => by rw [e n h])⟩, f⟩

variable (rat : ∀ ⦃ι : Type⦄ [Finite ι] (X : M.Sub ι), Λ.rational Q Θ.field (u X)) (t : Tendsto n 𝒱 Λ.𝒰)

include rat t in
theorem exists_reads (late : ∀ᶠ i in 𝒱, (Λ.σ (n i)).1 ≤ (σ i).1) : ∃ v : SitedFieldEmbedding M (FieldUltrapower 𝒱 L), Λ.Reads Q u v n σ := by
  have laws := Λ.laws Q
  refine (exists_of_rel (fun X Y => ∃ A, Λ.Represents Q A (u X) ∧ Y = ulim 𝒱 fun i => A (n i) (posn (σ i)))
    (fun _ _ X => let ⟨A, h, _⟩ := exists_represents (rat X); ⟨_, A, h, rfl⟩) ?_ ?_ ?_ ?_ ?_).imp fun v h _ _ X A a => h ⟨A, a, rfl⟩
  · rintro _ _ _ _ _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
    have := a.sites; have := b.sites; have := a.hasLim n σ; have := b.hasLim n σ
    exact ⟨_, ⟨laws.inf a.1 b.1, inferInstance, by simp [a.eq, b.eq]⟩, by simp⟩
  · rintro _ _ _ _ f _ _ ⟨A, a, rfl⟩; have := a.sites; have := a.hasLim n σ; exact ⟨_, ⟨laws.map f a.1, inferInstance, by simp [a.eq]⟩, by simp⟩
  · rintro _ _ _ _ f _ _ ⟨A, a, rfl⟩; have := a.sites; have := a.hasLim n σ; exact ⟨_, ⟨laws.comap f a.1, inferInstance, by simp [a.eq]⟩, by simp⟩
  · rintro _ _ g _ _ ⟨A, a, rfl⟩; have := a.sites; have := a.hasLim n σ; exact ⟨_, ⟨laws.copy (fun _ => g) a.1, inferInstance, by simp [a.eq]⟩, by simp⟩
  rintro ι _ X _ ⟨A, a, rfl⟩
  have := a.hasLim n σ
  rw [← u.rk_eq, a.eq]
  refine rk_ultralimit_eq (((tendsto_rk_ultralimit Λ.𝒰 _).comp t).congr_dist (Metric.tendsto_nhds.2 fun ε p => ?_))
  filter_upwards [late, t.eventually (laws.generic a.1 (laws.map (0 : Mat ι ι) a.1) (ε / 3) (by positivity))] with i l h
  have z (X : L.Sub ι) : X.map (0 : Mat ι ι) = ⊥ := by simp
  simp only [z, excess_bot₂, abs_le] at h
  simp only [Real.dist_eq, sub_zero, abs_abs, Function.comp]
  exact abs_lt.2 (by constructor <;> linarith [h (posn (σ i)) l, h (posn (Λ.σ (n i))) le_rfl])

include rat t in
theorem exists_seqs [Large L] (C : Closure Θ) : ∃ j : SitedFieldEmbedding M (C.Seqs 𝒱), (∀ g, (C.twist 𝒱 g).comp j = j) ∧
    ∀ {J : Type} {𝒴 : I → Ultrafilter J} {σ} big, Λ.Reads Q u ((C.iteratedEvalEmbedding 𝒱 (𝒴 := 𝒴) (σ := σ) big).comp j) (n ·.1) σ := by
  have reads {J : Type} {𝒴 : I → Ultrafilter J} {σ : I × J → LogLeg} (big : ∀ y, Tendsto (σ ⟨y, ·⟩) (𝒴 y) remote) :=
    exists_reads (σ := σ) rat (t.comp (tendsto_fst_uiter (𝒱 := 𝒴))) (eventually_uiter.2 (.of_forall fun y => (tendsto_remote.1 (big y)).eventually_ge_atTop (Λ.σ (n y)).1))
  choose A a f using fun (ι : Type) [Finite ι] (X : M.Sub ι) => exists_represents (rat X)
  have s {ι : Type} [Finite ι] (X : M.Sub ι) : C.IsSeq fun y t _ => A ι X (n y) (posn t) := by
    refine ⟨fun y => .of_near ((f ι X _).sites.imp fun _ h => ⟨h.1, fun _ _ => h.2 _⟩) fun ε p => ?_,
      (a ι X).sites.exists_on.imp fun _ h => ⟨h.1, fun y t _ => h.2 (n y, posn t)⟩⟩
    obtain ⟨R, ⟨_, _, Y, B, m, y, b, e⟩, d⟩ := (f ι X (n y)).exists_rat p
    refine ⟨_, C.isFunction_expr (C.le y) (C.le b) m, (tendsto_toLogPosition.eventually (d.filter_mono Posn.atTop_le_cocompact)).mono fun t d g => ?_⟩
    rwa [C.move_base t g b, C.act_base t b, ← e]
  have big (_ : I) : Tendsto id infinity.toFilter remote := infinity_le
  obtain ⟨v, r⟩ := reads (σ := Prod.snd) big
  have eq {ι : Type} [Finite ι] (X : M.Sub ι) := ((s X).iteratedEvalEmbedding_seq (𝒱 := 𝒱) (σ := Prod.snd) big).trans (r (a ι X)).symm
  obtain ⟨j, e⟩ := SitedFieldEmbedding.exists_lift _ v fun _ _ X => ⟨_, trivial, eq X⟩
  replace e {ι : Type} [Finite ι] (X : M.Sub ι) := (Emb.eq_iff _).1 ((e X).trans (eq X).symm)
  refine ⟨j, fun g => SitedFieldEmbedding.ext fun _ _ X => by rw [SitedFieldEmbedding.comp_apply, e, (s X).twist], fun big _ _ X B b => ?_⟩
  obtain ⟨v, r⟩ := reads big
  rw [SitedFieldEmbedding.comp_apply, e, (s X).iteratedEvalEmbedding_seq]
  exact (r (a _ X)).symm.trans (r b)

variable [Large L] {Ω : Lin} [Tensor Ω] {S : Members Ω} {τ : Scale} {W : AllFields τ L} {Y : Planes.Coordinate W} (R : S.Realises Y) [H : Q.HasMembers Y]

omit [Sheaves L] [Places L] [Large L] in
theorem atLegs_fn (big : Tendsto σ 𝒱 remote) (g m) {e} : R.atLegs (generic big) (S.value g m e) = ulim 𝒱 fun i => Y.fn ⟨g, e⟩ m (posn (σ i)) :=
  (R.atLegs_value ..).trans (congrArg _ (funext fun i => (Y.fn_position ⟨g, e⟩ m (.exp (σ i))).symm))

omit [Q.Taylor] H in
theorem represents_base {X : Ω.Sub ι} (h : R.base X) : Λ.Represents Q (fun _ _ => R.emb X) (R.atLegs (generic Λ.tendsto_legs) X) :=
  ⟨(Λ.laws Q).fixed le_rfl le_rfl (.const (Θ.constants_le (R.neutral h))), inferInstance, by simp [R.atLegs_base _ h]⟩

omit [Q.Taylor] in
theorem represents_value (g m) {e} : Λ.Represents Q (fun _ => Y.fn ⟨g, e⟩ m) (R.atLegs (generic Λ.tendsto_legs) (S.value g m e)) :=
  ⟨(Λ.laws Q).fixed le_rfl le_rfl (H.isFn _ m).1, Generic.hasLim_val .., atLegs_fn R Λ.tendsto_legs g m⟩

omit [Q.Taylor] in
theorem Reads.atLegs {v : SitedFieldEmbedding M (FieldUltrapower 𝒱 L)} (r : Λ.Reads Q u v n σ) (big : Tendsto σ 𝒱 remote) {f : SitedFieldEmbedding S.const.lin M}
    (e : u.comp f = (R.atLegs (generic Λ.tendsto_legs)).toSitedFieldEmbedding) (X : S.const.lin.Sub ι) : v (f X) = R.atLegs (generic big) (S.const.incl X) := by
  replace e {ι : Type} [Finite ι] {X : Ω.Sub ι} (c : S.const X) : u (f (S.const.toLin X)) = R.atLegs (generic Λ.tendsto_legs) X := by
    simpa [c] using congr($e (S.const.toLin X))
  simpa using R.ext_const (.ofLin (v.comp f)) (R.atLegs (generic big))
    (fun X h => (r (e (R.base_le h) ▸ represents_base R h)).trans (by simp [R.atLegs_base _ h]))
    (fun g m _ => (r (e (S.const_value g m) ▸ represents_value R g m)).trans (atLegs_fn R big g m).symm) (S.const.incl_mem X)

theorem base_atLegs {X : Ω.Sub ι} (c : S.const X) : Λ.base Q Θ.field (R.atLegs (generic Λ.tendsto_legs) X) := by
  refine ((R.atLegs _).restrict R.const_eq.ge).mem_of_adjoin (fun X h => ⟨(represents_base R h).mem, ?_⟩)
    (fun ⟨g, m⟩ => ⟨(represents_value R g.g m).mem, ?_⟩) (R.const_eq.le c) <;> rw [PartialFieldEmb.restrict_apply]
  · rw [R.atLegs_base _ h]; exact far_udiag _
  rw [atLegs_fn R Λ.tendsto_legs]
  refine IsFar.mem ⟨fun _ => Y.bdl _, fun ε p => ?_⟩
  filter_upwards [(tendsto_remote.1 Λ.tendsto_legs).eventually_ge_atTop 0, (Λ.tendsto.const_mul_atTop p).eventually_ge_atTop (Y.cost g m 0 + Y.cost g m 1)] with n z l
  refine (Y.ht_fn_le g m _).trans (?_ : _ + _ * (Λ.σ n).1.exp ≤ _)
  nlinarith [Real.one_le_exp z, Y.cost_member_value_pos g m 0]

end RankTwoForms.Arithmetic.Legs
