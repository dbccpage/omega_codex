import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.SmoothedDilation.Basic
import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.SmoothedDilation.DiagonalPoles
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.LongVariable
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.Line
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.Place.ElementaryDivisors

noncomputable section
namespace RankTwoForms.Integers.Series.Smooth
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Gauss Function ValuedField Orbits Cells HugePrime
open GaussianFoundations.Motives (Qbar)
attribute [local irreducible] Acts.op

variable {τ : Scale} {κ κ' : Type} [Finite κ] [Finite κ'] {S T : Set Site}

def Whole (x : τ → Qbar) : Prop := Adm x ∧ ∀ᶠ i in τ.𝒰, x i ∈ (⊥ : Subring Qbar)

instance : PolyClosed (Whole (τ := τ)) where
  congr h e := ⟨SumClosed.congr h.1 e, (h.2.and e).mono fun _ h => h.2 ▸ h.1⟩
  neg h := ⟨SumClosed.neg h.1, h.2.mono fun _ => neg_mem⟩
  long_sum {_ s f} p h := ⟨SumClosed.long_sum p fun x m => (h x m).1, by_contra fun n => by
    obtain ⟨x, k⟩ := ((Ultrafilter.eventually_not.2 n).mono fun i n => by contrapose! n; exact sum_mem fun u m => n _ ⟨u, m, rfl⟩ :
      ∀ᶠ i in τ.𝒰, ∃ x, (∃ u ∈ s i, f i u = x) ∧ x ∉ (⊥ : Subring Qbar)).choice
    obtain ⟨_, a, b⟩ := (k.and (h x (k.mono fun _ => And.left)).2).exists; exact a.2 b⟩
  one := ⟨RingClosed.one, by simp⟩
  mul h k := ⟨RingClosed.mul h.1 k.1, (h.2.and k.2).mono fun _ h => mul_mem h.1 h.2⟩
  choose s k := ⟨PolyClosed.choose s k, by simp⟩

section
variable {τ' : Scale} {Q Q' : Width τ} {M M' : Width τ'} {R R'} {L L' : Lin} {𝒜 : Acts Q R L} {𝒥 : Acts (Q.mul Q') R L} {𝒜' : Acts M R' L'}
  {𝒥' : Acts (M.mul M') R' L'} {X : ∀ (κ : Type) [Finite κ], ℝ → L.Sub κ} {X' : ∀ (κ : Type) [Finite κ], ℝ → L'.Sub κ} {P : Class L} {f : L.Map Unit Unit} {e}

theorem Basic.hasMap (h : Basic κ e 𝒜 𝒥 X f) (s : ∀ a ∈ [e, 0], P.HasMap (Smooth.slide κ 𝒥 a)) (p : ∀ s : ℚ, P (𝒜.polys Unit s))
    (x : ∀ κ [Finite κ] s, P (X κ s)) : P.HasMap f := by
  obtain ⟨a, b, e⟩ | ⟨_, -, e⟩ := h <;> rw [Class.HasMap, e]
  exacts [((s _ a).copair (s _ b).neg).preimage (x ..), P.inf (P.comap (p _)) (P.comap (x ..))]

theorem Basic.map (φ : PHom P L') (h : Basic κ (fun _ l => l) 𝒜 𝒥 X f)
    (s : ∀ a ∈ [id, 0], P.HasMap (Smooth.slide κ 𝒥 fun _ => a) ∧ φ.onMap (Smooth.slide κ 𝒥 fun _ => a) = Smooth.slide κ 𝒥' fun _ => a)
    (p : ∀ s : ℚ, P (𝒜.polys Unit s) ∧ φ (𝒜.polys Unit s) = 𝒜'.polys Unit s) (x : ∀ κ [Finite κ] s, P (X κ s) ∧ φ (X κ s) = X' κ s) :
    Basic κ (fun _ l => l) 𝒜' 𝒥' X' (φ.onMap f) := by
  have s : ∀ a ∈ [fun (_ : τ) (l : ℕ) => l, 0], P.HasMap (Smooth.slide κ 𝒥 a) ∧ ∃ b ∈ [fun (_ : τ') (l : ℕ) => l, 0], φ.onMap (Smooth.slide κ 𝒥 a) = Smooth.slide κ 𝒥' b := by
    simp only [List.forall_mem_cons] at s ⊢
    exact ⟨⟨s.1.1, _, .head _, s.1.2⟩, ⟨s.2.1.1, _, .tail _ (.head _), s.2.1.2⟩, by simp⟩
  have g := φ.graph_onMap (h.hasMap (s · · |>.1) (p · |>.1) fun _ _ _ => (x ..).1)
  obtain ⟨a, b, e⟩ | ⟨t, z, e⟩ := h
  · obtain ⟨⟨a, _, m, u⟩, b, _, n, v⟩ := And.intro (s _ a) (s _ b)
    exact .slide m n (by rw [g, e, fraction, φ.map_preimage (a.copair b.neg) (x ..).1, φ.onMap_copair a b.neg, φ.onMap_neg b, u, v, (x ..).2, fraction])
  · exact .cut t z (by rw [g, e, projRel, φ.map_inf (P.comap (p _).1) (P.comap (x ..).1), φ.map_comap _ (p _).1, φ.map_comap _ (x ..).1, (p _).2, (x ..).2, projRel])

theorem commute_dilation [Tensor L] [PolyClosed R] [Q.Linear] {ℬ} (j : Kron 𝒜 ℬ 𝒥) {ϖ} (n : τ → ℕ) (c : Commute (each κ ϖ) (𝒜.rem κ fun i => .X ^ n i)) :
    Commute (dilation κ 𝒥 ϖ) (𝒜.rem κ fun i => .X ^ n i) := by
  refine .mul_left ?_ (.sum_left _ _ _ fun k _ => .mul_left ?_ (c.pow_left k)) <;> rw [rem_eq_diag j]
  · exact (diag_mul_shear (isDiag_ite fun i u _ => u < n i)).symm
  · simp only [commute_iff_eq, carry, diag_mul (isDiag_ite _) (isDiag_ite _), mul_comm]

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L} {Φ : HugePrime Q W} {p : RayPrime}
  [Q.Saturated] [Q.Interpolation] [HasCopies L] {M M' : Width τ} (c : S.Countable)
include c

theorem integralOn_op (F : Frame W M) (l : F.sites ⊆ S) {ι ι' : τ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] (A : Space M ι κ) (B : Space M ι' κ') {a}
    (h : Entries Whole a) : Φ.IntegralOn S p ((ordinary Φ F).op A B a) := by
  have act {a} (h : Entries Whole a) : Φ.IntegralOn S p ((ordinary Φ F).act a) := by
    have m := h.mono fun _ => And.left
    refine integralOn_baseUltrapowerEmb c (On.mono (F.on_act m) l) fun x s z => ?_
    simpa [x.ord_pos.ne'] using (Galois.rkAt_act x.ord_pos F m (t := 0) (by_contra fun n => by
      obtain ⟨y, k⟩ := ((Ultrafilter.eventually_not.2 n).mono fun i n => by contrapose! n; simpa using fun u v => n _ ⟨u, v, rfl⟩ :
        ∀ᶠ i in τ.𝒰, ∃ y, (∃ u v, a i u v = y) ∧ 1 < Galois.placeAbs x.ord_pos y).choice
      obtain ⟨_, a, b⟩ := (k.and (h (k.mono fun _ => And.left)).2).exists
      obtain ⟨n, e⟩ := Subring.mem_bot.1 b
      exact a.2.not_ge (e ▸ (Galois.placeAbs_ultra _).apply_intCast_le_one (by simp) (by simp) (by simp))) (div_pos z x.ord_pos).le).1 (by simpa using (div_pos z x.ord_pos).le)
  have := Fintype.ofFinite κ
  exact .of_coords fun k' => (IntegralOn.sum (s := .univ) fun k _ => (act (h.part A B k' k)).comp (.ofMat (.pull fun _ => k))).congr
    fun x => by ext; simp [Acts.op_apply]

variable (π : Pole Φ S p T)

theorem Pole.mem_op (F : Frame W M) (l : F.sites ⊆ S ∩ T) {ι ι' : τ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] (A : Space M ι κ) (B : Space M ι' κ') {a}
    (h : Entries Whole a) : π.Mem ((ordinary Φ F).op A B a) :=
  π.mem (On.mono ((ordinary Φ F).on_op A B (h.mono fun _ => And.left)) fun _ m => (l m).2) (integralOn_op c F (fun _ m => (l m).1) A B h)

theorem Pole.splits_dilation (F : Frame W (M.mul M')) (r : M'.Ratio M 0) (l : F.sites ⊆ S ∩ T) {β ϖ} (b : Φ.Divisor S p β) (v : Φ.Divisor S p ϖ)
    (o : (On T).HasMap β) (o' : (On (T \ F.sites)).HasMap ϖ) (x : ball 1 ≤ β.act (ball 0)) (y : ϖ.act (ball 0) = ball 1) :
    π.Splits (dilation κ (ordinary Φ F).toActs ϖ * each κ β) := by
  have off : (On F.sitesᶜ).HasMap ϖ := On.mono o' fun _ => And.right
  have act {a} (h : Entries Adm a) : (On T).HasMap ((ordinary Φ F).act a) := On.mono ((ordinary Φ F).on_act h) fun _ m => (l m).2
  have op {a} (h : Entries Whole a) := integralOn_op (Φ := Φ) (p := p) c F (fun _ m => (l m).1) (plane M M' κ) (plane M M' κ) h
  exact .of_divisor (((hasMap_shear @act).comp (.sum fun k _ => (hasMap_carry @act k).comp
      (((On T).subring κ).pow_mem (hasMap_each (On.mono o' Set.sdiff_subset)) k))).comp (hasMap_each o))
    ((v.dilation r (fun k => commute_each off (by simpa using! hasMap_carry (ordinary Φ F).on_act k)) (fun _ => op (entries_indicator _))
      (op (entries_ite _)) (op (entries_ite _))).comp b.each) (ball_le_dilation (ordinary Φ F) r off y x)

variable [M.Linear] [M'.Linear] [Nonempty κ] {Y : Frame W M} {C : Frame W M'} {F : Frame W (M.mul M')}

theorem Pole.mem_basic (j : Kron Y.toActs C.toActs F.toActs) (l : F.sites ⊆ S ∩ T) (fits : Fits M M' κ fun _ l => l) {G : ∀ (κ : Type) [Finite κ], Φ.Star.Map κ κ}
    (g : ∀ κ [Finite κ], π.Splits (G κ)) (r : ∀ κ [Finite κ] (n : τ → ℕ), Commute (G κ) ((ordinary Φ Y).rem κ fun i => .X ^ n i)) (o : (On C.sitesᶜ).HasMap (G κ)) {f}
    (h : Basic κ (fun _ l => l) (ordinary Φ Y).toActs (ordinary Φ F).toActs (fun κ _ s => (G κ).preimage (kernelAt κ (ordinary Φ Y).toActs (fun _ => 1) s)) f) :
    π.Mem f := by
  have j : Kron (ordinary Φ Y).toActs (ordinary Φ C).toActs (ordinary Φ F).toActs := j.map _
  have gr {κ κ' : Type} [Finite κ] [Finite κ'] {T} (h : IsGraded Whole T) : π.Mem (graded κ κ' (ordinary Φ F).toActs T) := by
    rw [graded]; exact π.mem_op c F l _ _ h.entries
  have op {κ κ' : Type} [Finite κ] [Finite κ'] {T} (h : ∀ {R} [PolyClosed R], IsOper R T) : π.Mem ((ordinary Φ Y).oper κ κ' T) :=
    graded_const (κ := κ) (κ' := κ') j h ▸ gr fun _ _ => h
  have jet : π.Splits (jetAt Unit (ordinary Φ Y).toActs) := ⟨op (.taylor .one), _, op (.affine .one Powers.one.neg), affine_jetAt⟩
  obtain @⟨a, b, x, y, e⟩ | ⟨s, z, e⟩ := h; swap
  · refine (jet.comp (g ..)).divide ((op (.jet .zero (M.len s))).comp (jet.comp (g ..)).toMem) fun x => ?_
    refine (rel_cut (LeftInverse.injective (g ..).inverse.choose_spec.2) z fun x m => ?_).1 (e ▸ by simp)
    rw [Acts.mem_polys, Acts.cut_eq] at m ⊢
    exact (DFunLike.congr_fun (r ..) x).symm.trans (congrArg _ m)
  suffices k : ∀ a ∈ [fun (_ : τ) (l : ℕ) => l, 0], π.Splits ((jetAt κ (ordinary Φ Y).toActs).comp ((G κ).comp (slide κ (ordinary Φ F).toActs a))) from
    (k b y).divide (k a x).toMem fun x => rel_kernel.1 (e ▸ by simp)
  intro a m
  obtain ⟨f, k⟩ : Fits M M' κ a ∧ ∀ n : τ → ℕ, Commute (G κ) (Gauss.diag κ (ordinary Φ F).toActs fun i u l => if u < n i + a i l then 1 else 0) := by
    obtain rfl | rfl := List.mem_pair.1 m
    · exact ⟨fits, commute_slant j (c := Nat.card κ) (fits.le.mono fun i h => by have := h (M' i - 1); have := M.pos i; omega) (r _)
        fun _ w => (commute_each ((ordinary Φ C).on_act w.entries) o).symm⟩
    · exact ⟨fits.zero, fun n => rem_eq_diag (κ := κ) j n ▸ r κ n⟩
  have band (x) : slide κ (ordinary Φ F).toActs a (unslide κ (ordinary Φ F).toActs a (G κ (slide κ (ordinary Φ F).toActs a x))) =
      G κ (slide κ (ordinary Φ F).toActs a x) := by
    have := DFunLike.congr_fun ((k M).sub_right (k fun _ => 0)).symm (slide κ (ordinary Φ F).toActs a x)
    simpa only [zero_add, Lin.Map.mul_apply, ← f.slide_unslide, f.unslide_slide j] using this
  obtain ⟨H, h, i⟩ := (g κ).inverse
  obtain ⟨u, w, d⟩ := f.exists_inverse Whole
  have s : π.Mem (slide κ _ a) := gr (f.pow X_mem_powerRing).graded
  have t : π.Mem (unslide κ _ a) := gr f.div
  have A : π.Splits _ := ⟨t.comp ((g κ).toMem.comp s), _, t.comp (h.comp s), by simp [band, i, f.unslide_slide j]⟩
  have B : π.Splits (times _ _) := ⟨gr f.stretch.graded, times _ _, gr w.graded,
    DFunLike.congr_fun (times_inverse j f (fun l s => (w l s).mono fun _ => And.left) d)⟩
  convert (B.comp jet).comp A using 1
  ext1 x; simp only [Lin.Map.comp_apply, ← f.jetAt_slide j, band]

end RankTwoForms.Integers.Series.Smooth
