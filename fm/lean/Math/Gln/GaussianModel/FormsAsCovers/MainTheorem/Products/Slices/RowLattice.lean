import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.FlandersNumber
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.RankFunction

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open Grand.Limit Stage Row

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W} {Δ : Deform F}
  [fits : Δ.Fits 𝒟] {g g' e s : Point} {R : ℕ} {u v : ℚ≥0} {η τ ζ : ℝ}

set_option linter.unusedSectionVars false

namespace Slices

section

variable {I J : Δ.At 𝒟 g}

theorem le_iff : I ≤ J ↔ I.1 ≤ J.1 := .rfl

@[simp] theorem val_sup : (I ⊔ J).1 = I.1 ⊔ J.1 := rfl

@[simp] theorem val_inf : (I ⊓ J).1 = I.1 ⊓ J.1 := rfl

@[simp] theorem val_map {f : W.Endo e} (op : 𝒟.Op f) (has z) (h : g + e = g') : ((Δ.map op has z h).map I).1 = f.map I.1 ⊔ 𝒟.bot := rfl

@[simp] theorem val_span (z) (h : g + e = g') : (Δ.span e z h I).1 = 𝒟.span e I.1 := rfl

theorem bot_le (I : Δ.At 𝒟 g) : 𝒟.bot ≤ I.1 := I.2.bot_le fits.fine

theorem len_eq (I : Δ.At 𝒟 g) : len I = I.1.size g - 𝒟.bot.size g := excess_eq_size_sub_size_of_le (bot_le I) g

theorem ex_val (I J : Δ.At 𝒟 g) : ex I J = exc g I.1 J.1 := by simp [ex, len_eq, exc]

theorem len_sub_le (I J : Δ.At 𝒟 g) : len I - len J ≤ exc g ⊤ 𝒟.bot := (len_le_ex I J).trans ((ex_val I J).trans_le (excess_mono₂ le_top (bot_le J) g))

theorem wide_eq (z) (h : g + Dir.two.by 1 = g') (I : Δ.At 𝒟 g) : wide I = len (Δ.span _ z h I) := by cases h; rfl

theorem span_mono (z) (h : g + e = g') : Monotone (Δ.span (𝒟 := 𝒟) e z h) := fun _ _ l => 𝒟.span_mono e l

theorem span_sup (z) (h : g + e = g') (I J : Δ.At 𝒟 g) : Δ.span e z h (I ⊔ J) = Δ.span e z h I ⊔ Δ.span e z h J := Deform.At.ext (𝒟.span_sup ..)

theorem grow_sub (i : Dir) (l : I ≤ J) : 𝒟.grow i g J.1 - 𝒟.grow i g I.1 = exc (g + i.by 1) (𝒟.span (i.by 1) J.1) (𝒟.span (i.by 1) I.1) := by
  simp only [Family.grow, excess_eq_size_sub_size_of_le (𝒟.span_mono _ l), excess_eq_size_sub_size_of_le (show 𝒟.bot ≤ 𝒟.span _ _ from le_sup_right)]; ring

theorem φ_sub (l : I ≤ J) : |φ J - φ I - (𝒟.grow .one g J.1 - 𝒟.grow .one g I.1)| ≤ (𝒟.grow .one g J.1 - 𝒟.grow .one g I.1) / 2 := by
  obtain ⟨a, b⟩ := Δ.rank_sub I.2 J.2 l
  have p := mul_le_mul_of_nonneg_right Δ.small ((excess_nonneg₃ ..).trans (grow_sub .one l).ge)
  change |Δ.φ 𝒟 g J.1 - Δ.φ 𝒟 g I.1 - _| ≤ _
  simp only [Deform.φ, abs_le]; constructor <;> linarith [mul_nonneg Δ.pos a, mul_le_mul_of_nonneg_left b Δ.pos]

theorem close_of (l : I ≤ J) (a : exc g J.1 I.1 ≤ ζ) (b : ∀ i, i = Dir.one ∨ i = .two → exc (g + i.by 1) (𝒟.span (i.by 1) J.1) (𝒟.span (i.by 1) I.1) ≤ ζ) :
    Products.Close I J (2 * ζ) :=
  have p := (excess_nonneg₃ ..).trans a
  ⟨l, by linarith [ex_val J I, ex_of_ge l], by linarith [(abs_le.1 (φ_sub l)).2, grow_sub .one l, b _ (.inl rfl)],
    show 𝒟.grow .two g J.1 ≤ 𝒟.grow .two g I.1 + _ by linarith [grow_sub .two l, b _ (.inr rfl)]⟩

theorem sits_span {I J : W.Part} (h : Sits g I J) (e) : Sits (g + e) (𝒟.span e I) (𝒟.span e J) := (h.span e).sup (.of_le le_rfl)

theorem close_null (l : I ≤ J) (a : Sits g J.1 I.1) : Products.Close I J 0 := by simpa using close_of l a fun _ _ => sits_span a _

theorem val_congr (a : Sits g I.1 J.1) (b : Sits g J.1 I.1) (w : Weight) : w.val I = w.val J :=
  ((close_null (le_sup_left (b := J)) (Sits.sup_le (.of_le le_rfl) b)).eq w).symm.trans ((close_null le_sup_right (a.sup_le (.of_le le_rfl))).eq w)

theorem isGeneral (z) (h : g + e = g') : IsGeneral (Δ.span (𝒟 := 𝒟) e z h) := ⟨span_mono z h, fun I J => by
  cases h
  obtain ⟨x, k⟩ := exists_general e (fun _ : Unit => g) (fun _ => I.1) fun _ => J.1
  exact ⟨Δ.map (fits.fine.scalar x) I.2.has z rfl, fun _ => le_iff.2 (sup_le_sup_right (map_le_span x _) _), close_null le_sup_right <|
    .sup_le (.sup_le (Sits.mono (k ()).le le_rfl (sup_le_sup_right le_sup_left _)) (.of_le (bot_le _))) (.of_le le_rfl)⟩⟩

theorem map_sup_bot (fine : 𝒟.IsFine) {f : W.Endo e} (op : 𝒟.Op f) (I) : f.map (I ⊔ 𝒟.bot) ⊔ 𝒟.bot = f.map I ⊔ 𝒟.bot := by
  rw [f.gc.l_sup, sup_assoc, sup_of_le_right (fine.map_bot op)]

end

variable (b : Bridge 𝒟 R (Dir.fast.by (R * u))) {T I J : W.Part}

structure Held (g : Point) (T I : W.Part) (η τ : ℝ) : Prop where
  sits : Sits g I T
  small : τ ≤ η
  respects : b.Respects g I η
  steady : 𝒟.Steady g I T (4 * R * u) τ
  moved (t : ℚ≥0) : t ≤ 3 * R * u → exc (g + Dir.fast.by (R * u + t)) (span (Dir.fast.by t) (b.moved I)) (𝒟.span (Dir.fast.by (R * u + t)) I) ≤ τ

theorem by_add (i : Dir) (u v : ℚ≥0) : i.by u + i.by v = i.by (u + v) := (Pi.single_add ..).symm

theorem moved_sup (I J) : b.moved (I ⊔ J) = b.moved I ⊔ b.moved J := by
  simp only [Bridge.moved, fun i => (b.γ i).gc.l_sup (a₁ := I) (a₂ := J), iSup_sup_eq]; exact sup_sup_distrib_right ..

theorem moved_def (h : 𝒟.Def g I) : 𝒟.Def (g + Dir.fast.by (R * u)) (b.moved I) := by
  rw [Bridge.moved, iSup_sup]; exact .iSup fun i => h.map rfl (b.op_γ i)

theorem first_le (I) : b.x.endo.map I ⊔ 𝒟.bot ≤ b.moved I := sup_le_sup_right (le_iSup_of_le 0 (b.first I).ge) _

theorem span_moved (fine : 𝒟.IsFine) (s I) : 𝒟.span s (b.moved I) = b.moved (𝒟.span s I) := by
  rw [Bridge.moved, 𝒟.span_sup, 𝒟.span_bot, Bridge.moved, iSup_sup]
  simp only [Family.span, map_sup_bot fine (b.op_γ _), Endo.map_span, span_iSup, ← iSup_sup, sup_right_idem]

def proj (has : 𝒟.Has g) (c : Bool) : Products.Map (Δ.At 𝒟 g) (Δ.At 𝒟 g) := Δ.map (b.op_π c) has rfl (add_zero g)

def times (x : W.Scalar e) (has : 𝒟.Has g) (z : e .slow = 0) (h : g + e = g') : Products.Map (Δ.At 𝒟 g) (Δ.At 𝒟 g') := Δ.map (fits.fine.scalar x) has z h

def moved (I : Δ.At 𝒟 g) : Δ.At 𝒟 (g + Dir.fast.by (R * u)) := ⟨_, moved_def b I.2⟩

def generatedRow (v : ℚ≥0) (h : g + Dir.fast.by (R * u) + Dir.fast.by v = g') (I : Δ.At 𝒟 g) : Δ.At 𝒟 g' := Δ.span _ rfl h (moved b I)

theorem covers_moved {k : ℕ} (z) (has : 𝒟.Has g) (h : g + Dir.fast.by (R * u) + e = g') (size : exc g' ⊤ 𝒟.bot < k * ζ) :
    Covers (Δ.span e z h ∘ moved b) (k * (R + 1)) ((R + 1) * ζ) :=
  ((isGeneral z h).covers fun I J => (len_sub_le I J).trans_lt size).comp (span_mono z h) (fun i => Δ.map (b.op_γ i) has rfl rfl) fun I J => by
    simp only [le_iff, moved, Bridge.moved, iSup_sup, iSup_le_iff]; rfl

variable {b}

namespace Held

variable (h : Held b g T I η τ) (x : W.Scalar e) (eq : e = Dir.fast.by (R * u + v)) (l : v ≤ 3 * R * u) (unit : x.IsFixed)

include h eq l unit

theorem onto : exc (g + e) (𝒟.span (Dir.fast.by v) (b.moved I)) (x.endo.map I ⊔ 𝒟.bot) ≤ 2 * τ := by
  cases eq
  rw [two_mul]
  refine (excess_triangle₃ ..).trans (add_le_add ((excess_sup_left_le ..).trans ?_) (h.steady.onto x (by linear_combination l) unit))
  rw [excess_eq_zero_of_le (I := 𝒟.bot) (J := 𝒟.span _ I) le_sup_right, add_zero]; exact h.moved v l

theorem into (k : Sits g J T) : exc g (J ⊓ x.endo.comap (x.endo.map I ⊔ 𝒟.bot)) I ≤ τ := by
  cases eq
  exact ((k.inf (.of_le (x.endo.gc.monotone_u (sup_le_sup_right (map_le_span x I) _)))).excess_le_excess₂ (.of_le le_rfl)).trans (h.steady.into x (by linear_combination l) unit)

end Held

variable {A B Y : Δ.At 𝒟 g} (hA : Held b g T A.1 η τ) (hB : Held b g T B.1 η τ)

include hA hB

theorem roofed (l : A ≤ B) : SliceHasRoof (proj b A.2.has) (proj b (moved b A).2.has) (times b.x A.2.has rfl rfl) (moved b) ⟨_, hA.respects.isDef⟩ A B η := by
  have drop {I} (J : Δ.At 𝒟 g) (K) (h : exc g I J.1 ≤ η) : ex (⟨I ⊔ 𝒟.bot, K⟩ : Δ.At 𝒟 g) J ≤ η := by
    rw [ex_val]; exact (excess_sup_left_le ..).trans (by rwa [excess_eq_zero_of_le (bot_le J), add_zero])
  refine ⟨l, fun c I => le_iff.2 ((b.split c _).trans (sup_le_sup le_sup_left le_sup_left)),
    fun c I => le_iff.2 ((sup_le_sup_right (b.other c _) _).trans (sup_assoc ..).le), fun c I J => ?_, fun c I => Deform.At.ext ?_,
    fun _ _ => Deform.At.ext (moved_sup ..), fun _ => first_le b _, fun c => ⟨drop _ _ (hA.respects.port c), drop _ _ (hB.respects.port c)⟩,
    ⟨(ex_val ..).trans_le hA.respects.move, (ex_val ..).trans_le hB.respects.move⟩, fun c => ⟨drop _ _ (hA.respects.fills c), drop _ _ (hB.respects.fills c)⟩,
    fun c I J i j => ?_, (ex_val ..).trans_le ((hA.into (v := 0) b.x (by simp) (by simp) b.fixed hB.sits).trans hA.small)⟩
  · rw [ex_val]
    change Sits g ((b.π c).map ((b.π !c).map I.1 ⊔ 𝒟.bot) ⊔ 𝒟.bot) _
    rw [map_sup_bot fits.fine (b.op_π c)]
    exact ((b.orth c g _).mono le_rfl _root_.bot_le).sup_le (.of_le (bot_le J))
  · change (b.π c).map (b.x.endo.map I.1 ⊔ 𝒟.bot) ⊔ 𝒟.bot = b.x.endo.map ((b.π c).map I.1 ⊔ 𝒟.bot) ⊔ 𝒟.bot
    simp only [map_sup_bot fits.fine (b.op_π c), map_sup_bot fits.fine (fits.fine.scalar _), b.x.map_comm]
  · let O : Δ.At 𝒟 _ := ⟨_, .bot I.2.has⟩
    have k := (proj b I.2.has c).le_ex (A := O) (bot_le J) i j le_rfl
    rw [sup_of_le_left ((proj b I.2.has c).mono (a := O) (bot_le J)), ex_val _ O] at k
    exact k.trans (add_le_add le_rfl ((excess_mono₂ (inf_le_inf_left _ ((b.π c).gc.monotone_u (sup_le (fits.fine.map_bot (b.op_π c)) le_rfl))) le_rfl _).trans
      (hA.respects.graph c)))

theorem drift (x : W.Scalar (Dir.fast.by v)) (l : v ≤ 3 * R * u) (unit : x.IsFixed) (h : g + Dir.fast.by (R * u) + Dir.fast.by v = g') :
    Drift (generatedRow b v h) (times (b.x.mul x) A.2.has (by simp) ((add_assoc ..).symm.trans h)) A B (2 * τ) := by
  obtain rfl := (add_assoc ..).symm.trans h
  have k := b.fixed.mul unit
  have i := hA.into _ (by_add ..) l k hB.sits
  refine ⟨fun I J m => span_mono _ _ (le_iff.2 ?_), fun I => le_iff.2 (sup_le_sup_right ?_ _), (ex_val ..).trans_le (hA.onto _ (by_add ..) l k),
    (ex_val ..).trans_le (hB.onto _ (by_add ..) l k), (ex_val ..).trans_le (i.trans (by linarith [(excess_nonneg₃ ..).trans i]))⟩
  · exact le_sup_left.trans ((moved_sup b I.1 J.1).symm.trans (congrArg _ (sup_of_le_right m))).le
  · exact (b.x.map_mul x _).trans_le ((map_le_span x _).trans (Stage.span_mono _ (le_sup_left.trans (first_le b _))))

omit hA in
theorem fills (h : g + Dir.fast.by (R * u) + Dir.fast.by (R * u) = g') (loss : ∀ c, ex ((proj b B.2.has c).map B) ((proj b B.2.has c).map Y) ≤ ζ) :
    ex (generatedRow b _ h B) (generatedRow b _ h Y) ≤ 2 * ζ + 2 * τ := by
  have t := (drift hB hB b.x (by rw [mul_assoc]; exact le_mul_of_one_le_left (by simp) (by norm_num)) b.fixed h).right
  set z := times (Δ := Δ) (b.x.mul b.x) B.2.has (by simp) ((add_assoc ..).symm.trans h)
  set π := proj (Δ := Δ) b B.2.has
  have k c : ex (z.map ((π c).map B)) (generatedRow b _ h Y) ≤ ζ := by
    suffices ex (z.map ((π c).map Y)) (generatedRow b _ h Y) ≤ 0 by linarith [ex_trans (z.map ((π c).map B)) (z.map ((π c).map Y)) (generatedRow b _ h Y), (z.ex_le ..).trans (loss c)]
    have s := b.separate c Y.2 0
    rw [add_zero, span_zero, h, ← b.x.map_mul] at s
    simp only [ex_val, z, π, times, proj, val_map, map_sup_bot fits.fine (fits.fine.scalar _)]
    exact (Sits.mono s.le le_rfl (Stage.span_mono _ le_sup_left)).sup (.of_le le_rfl)
  have s := (ex_mono ((z.mono (show B ≤ (π true).map B ⊔ (π false).map B from le_iff.2 ((b.split true _).trans (sup_le_sup le_sup_left le_sup_left)))).trans z.gc.l_sup.le)
    (le_refl (generatedRow b _ h Y))).trans (ex_sup_le ..)
  linarith [k true, k false, ex_trans (generatedRow b _ h B) (z.map B) (generatedRow b _ h Y)]

end Slices

end FormsAsCovers.Summit.Products.Lat
