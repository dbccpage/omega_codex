import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.SingleLine

namespace SteinbergForms.Canonical.Folding.Cores

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open Cover.Lengths (sections Reads value)
open Filling.Divisor (std deg volume)
open Tame (wt)
open SteinbergForms.Atom (rg range_mul_eq_image)
open Lin.Map (mem_image mem_preimage image_le_iff image_mono image_comp)
open Finset (univ mem_univ)
open Generate (corner)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {σ : Scales} {𝒦 : Kernels X σ} {S U V : Set Site}
  {u v w : Fin 2 → ℝ} {a b e r d C : ℝ}

set_option linter.unusedSectionVars false

scoped notation "𝒰" => hyperfilter ℕ

instance : (Filter.curry 𝒰 (inner X) : Filter (ℕ × ℝ × Cell X.G)).NeBot := by rw [← frequently_true_iff_neBot, frequently_curry_iff]; simp

variable (X) in
noncomputable def outer : Ultrafilter (ℕ × ℝ × Cell X.G) := .of (Filter.curry 𝒰 (inner X))

theorem outer_of {p : ℕ × ℝ × Cell X.G → Prop} (h : ∀ᶠ j in 𝒰, ∀ᶠ i in inner X, p (j, i)) : ∀ᶠ i in outer X, p i :=
  (eventually_curry_iff.2 h).filter_mono (Ultrafilter.of_le _)

attribute [irreducible] outer

theorem outer_fst {p : ℕ → Prop} (h : ∀ᶠ j in 𝒰, p j) : ∀ᶠ i : ℕ × ℝ × Cell X.G in outer X, p i.1 := outer_of (h.mono fun _ h => .of_forall fun _ => h)

instance : Unbounded (outer X : Filter (ℕ × ℝ × Cell X.G)) := ⟨⟨Prod.fst, fun _ m => outer_fst (Nat.hyperfilter_le_atTop m)⟩⟩

noncomputable def err (j : ℕ) : ℝ := 1 / (j + 1)

theorem err_pos (j) : 0 < err j := Nat.one_div_pos_of_nat

theorem tendsto_err : Tendsto err 𝒰 (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop

theorem err_le (p : 0 < e) : ∀ᶠ j in 𝒰, err j ≤ e := tendsto_err.eventually_le_const p

theorem exists_reps (x : ℕ → Germ Y (inner X)) : ∃ f : ℕ → _, (fun j => Cores.mk _ (f j)) = x := mk_surjective.comp_left x

variable (X) in
theorem exists_glue : ∃ φ : (ℕ → Germ Y (inner X)) →+* Germ Y (outer X), ∀ f : ℕ → _, φ (fun j => Cores.mk _ (f j)) = Cores.mk _ fun i => f i.1 i.2 := by
  let a := (Cores.mk (Y := Y) (inner X)).compLeft ℕ
  let b : (ℕ → ℝ × Cell X.G → Y.Pt → K.Map Unit Unit) →+* _ := (Cores.mk (outer X)).comp (.mk' ⟨⟨Function.uncurry, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl)
  have l : RingHom.ker a ≤ RingHom.ker b := fun f m => by
    refine eq_zero_of_rank (le_of_forall_gt_imp_ge_of_dense fun e p => le_of_tendsto (tendsto_rank (outer X) f.uncurry) (outer_of (.of_forall fun j => ?_)))
    have := tendsto_rank (inner X) (f j)
    rw [show Cores.mk (inner X) (f j) = 0 from congrFun (RingHom.mem_ker.1 m) j, rank_zero] at this
    exact this.eventually_le_const p
  exact ⟨a.liftOfSurjective mk_surjective.comp_left ⟨b, l⟩, a.liftOfRightInverse_comp_apply _ _ ⟨b, l⟩⟩

variable (X) in
noncomputable def glue : (ℕ → Germ Y (inner X)) →+* Germ Y (outer X) := (exists_glue X).choose

theorem glue_mk (f : ℕ → _) : glue X (fun j => Cores.mk _ (f j)) = Cores.mk _ fun i => f i.1 i.2 := (exists_glue X).choose_spec f

theorem Mild.glue {φ} (h : Mild φ) (x : ℕ → Germ Y (inner X)) : Tendsto (fun j => avg φ (x j)) 𝒰 (𝓝 (avg φ (glue X x))) := by
  obtain ⟨f, rfl⟩ := exists_reps x
  rw [glue_mk]
  refine (closed_nhds_basis _).tendsto_right_iff.2 fun C ⟨m, c⟩ => by_contra fun k => ?_
  have := outer_of (p := fun i => (Y.gauss.mean fun y => φ (f i.1 i.2 y)) ∉ C)
    ((Ultrafilter.eventually_not.2 k).mono fun j k => (h.tendsto (f j)).eventually_mem (c.compl_mem_nhds k))
  obtain ⟨_, a, b⟩ := (((h.tendsto fun i : ℕ × _ => f i.1 i.2).eventually_mem m).and this).exists
  exact b a

theorem rank_glue (x : ℕ → Germ Y (inner X)) : Tendsto (fun j => rank (x j)) 𝒰 (𝓝 (rank (glue X x))) := mild_rank.glue x

theorem tendsto_germTail_glue (d) (x : ℕ → Germ Y (inner X)) : Tendsto (fun j => tl d (x j)) 𝒰 (𝓝 (tl d (glue X x))) := (mild_tail d).glue x

theorem glue_mul (x z : ℕ → Germ Y (inner X)) : glue X x * glue X z = glue X fun j => x j * z j := (map_mul ..).symm

theorem glue_sub (x z : ℕ → Germ Y (inner X)) : glue X x - glue X z = glue X fun j => x j - z j := (map_sub ..).symm

attribute [irreducible] glue

theorem glue_eq {x z : ℕ → Germ Y (inner X)} (h : ∀ᶠ j in 𝒰, rank (x j - z j) ≤ err j) : glue X x = glue X z :=
  sub_eq_zero.1 (eq_zero_of_rank (map_sub (glue X) x z ▸ le_of_tendsto_of_tendsto (mild_rank.glue (x - z)) tendsto_err h))

theorem glue_congr {x z : ℕ → Germ Y (inner X)} (h : ∀ᶠ j in 𝒰, x j = z j) : glue X x = glue X z := glue_eq (h.mono fun j e => by simpa [e] using (err_pos j).le)

abbrev Frac (D : Filling.Divisor n) (x : Germ Y (outer X)) : Prop := x.IsForm fun _ => D

theorem Frac.mul {D E F} {x z : Germ Y (outer X)} (h : Frac D x) (k : Frac E z) (e : D + E = F := by module) : Frac F (x * z) := e ▸ Map.Germs.IsForm.mul (fun _ => rfl) h k

theorem has_const (c) : Frac (X := X) 0 (const c) := (Map.Poles.of_mem (.of_forall fun _ => Y.const_mem _)).isForm

variable (𝒦) in
structure Tower where
  S : Set Site
  countable : S.Countable
  p (j) : X.Pack (fun _ => err j) (σ.div fun _ => err j)
  A (j) : Action 𝒦 (p j) S

variable (𝒦) in
theorem nonempty_tower (W : Far X σ atTop) : Nonempty (Tower 𝒦) := by
  choose p S c A using fun j => exists_action 𝒦 W (t := fun _ => err j) fun _ => err_pos j
  exact ⟨_, Set.countable_iUnion c, p, fun j => have A := (A j).some; have l := Set.subset_iUnion S j
    { A with subset := A.subset.trans l, on_q := ⟨A.on_q.1.mono l, A.on_q.2⟩, on i := ⟨On.mono (A.on i).1 l, fun y => On.mono ((A.on i).2 y) l⟩ }⟩

namespace Tower

variable (T : Tower 𝒦)

abbrev Seq := ℕ → standardPoleForms Y T.S

noncomputable def θ : T.Seq →+* Germ Y (outer X) := (glue X).comp (RingHom.pi fun j => (T.A j).hom.comp (Pi.evalRingHom _ j))

noncomputable def val : T.Seq →+* Germ Y (outer X) := (glue X).comp (((plain X).comp (Subring.subtype _)).compLeft ℕ)

theorem θ_def (f : T.Seq) : T.θ f = glue X fun j => (T.A j).θ (f j) := rfl

theorem val_def (f : T.Seq) : T.val f = glue X fun j => plain X (f j) := rfl

theorem val_eq (f : T.Seq) : T.val f = Cores.val _ fun i => (f i.1).1 := glue_mk fun j _ y => Bop.val ((f j).1 y)

def Holds (a : ℝ) (x : Germ Y (outer X)) : Prop := ∃ z, glue X z = x ∧ ∀ᶠ j in 𝒰, (T.A j).Holds (fun _ => a) (z j)

def Free (U : Set Site) (x : Germ Y (outer X)) : Prop := ∀ f : T.Seq, (∀ j y, ((f j).1 y).On U) → Commute x (T.θ f) ∧ Commute x (T.val f)

end Tower

variable {T : Tower 𝒦} {f g : T.Seq} {x z : Germ Y (outer X)}

def Sized (w : Fin 2 → ℝ) (f : T.Seq) : Prop := ∀ᶠ j in 𝒰, (f j).1 ∈ Y.forms (std n w)

def Near (w : Fin 2 → ℝ) (f : T.Seq) : Prop := ∀ δ > 0, Sized (w + fun _ => δ) f

def Whole (w : Fin 2 → ℝ) (f : T.Seq) : Prop := ∀ᶠ j in 𝒰, Y.gauss.Integral (std n w) (f j).1

def Good (w : Fin 2 → ℝ) (f : T.Seq) : Prop := ∀ δ > 0, Whole (w + fun _ => δ) f

def Long (e : ℝ) (f : T.Seq) : Prop := ∀ C ≥ 1, ∀ᶠ j in 𝒰, (1 - e) * C ≤ Y.gauss.length 0 C (f j).1

def Iso (x : Germ Y (outer X)) : Prop := ∃ u ∈ Submonoid.units (integers Y (outer X)), u.1 = x

theorem Iso.mul : Iso x → Iso z → Iso (x * z) := fun ⟨_, a, e⟩ ⟨_, b, k⟩ => ⟨_, mul_mem a b, e ▸ k ▸ rfl⟩

theorem Iso.isUnit : Iso x → IsUnit x := .imp fun _ => And.right

theorem Whole.mono (h : Whole v f) (l : v ≤ w) : Whole w f := Eventually.mono h fun _ k => Generate.widen k (Generate.std_mono l) (by simp)

theorem Good.near (h : Good w f) : Near w f := fun δ p => Eventually.mono (h δ p) fun _ k => k.1

theorem Good.mul (h : Good w f) (k : Good 0 g) : Good w (f * g) := fun _ p => (Eventually.and (h _ (half_pos p)) (k _ (half_pos p))).mono fun _ m =>
  m.1.mul m.2 ((map_add ..).symm.trans (congrArg _ (by ext; simp; ring)))

theorem good_one (p : 0 ≤ w) : Good w (1 : T.Seq) := fun _ q => Whole.mono (v := 0) (.of_forall fun _ => by simpa using .one) (add_nonneg p fun _ => q.le)

theorem Sized.near (h : Sized w f) : Near w f := fun _ p => Eventually.mono h fun _ m => forms_mono m (le_add_of_nonneg_right fun _ => p.le)

theorem Sized.has (h : Sized w f) : Frac (std n w) (T.val f) := T.val_eq f ▸ (Map.Poles.of_mem (outer_fst h)).isForm

theorem good_of (h : ∀ j, Y.gauss.Integral (std n w + err j • std n 1) (f j).1) : Good w f := fun _ p => (err_le p).mono fun j l =>
  Generate.widen (h j) (by rw [smul_std, map_add]; exact add_le_add le_rfl (Generate.std_mono fun _ => l)) (by simp [smul_std])

theorem long_of (h : ∀ᶠ j in 𝒰, ∃ d ∈ Set.Ioc 0 1, ∃ ε ≤ e, Map.Flat Y d ε (f j).1) : Long e f := fun C l => h.mono fun j ⟨d, m, ε, le, k⟩ => by
  have := (k.mono m.1 (m.2.trans l)).2
  rw [Map.depth_eq k.1] at this
  exact le_trans (by nlinarith) this

theorem lenIn_dep (C) (a : Bop K) : lenIn 0 C a = dep C a.lattice ⊥ := by simp [dep, lenIn]

theorem Iso.long (h : Iso (T.val f)) (p : 0 < e) : Long e f := fun C l => by
  obtain ⟨u, m, eq⟩ := h
  have t := (mild_head (e / 2)).glue (X := X) fun j => plain X (f j).1
  have z := tendsto_nhds_unique ((mild_head _).tendsto _) (tendsto_head (eq.trans (T.val_eq f)) (half_pos p).le)
  filter_upwards [t.eventually_le_const (((congrArg _ (T.val_eq f)).trans z).trans_le (m.2 _ (half_pos p)) |>.trans_lt (half_pos p))] with j k
  replace k := (tendsto_nhds_unique tendsto_const_nhds ((mild_head (e / 2)).tendsto (𝒱 := inner X) fun _ y => Bop.val ((f j).1 y))).trans_le k
  have := Y.gauss.mean.mono (f := fun _ => C) (g := fun y => e / 2 + C * head (e / 2) (Bop.val ((f j).1 y)) + lenIn 0 C ((f j).1 y)) fun y => by
    have a := dep_triangle (zero_le_one.trans l) (ball 0) ((f j).1 y).lattice ⊥
    have b := Generators.len_le_gens (N := ((f j).1 y).lattice) (half_pos p).le (zero_le_one.trans l) le_rfl
    rw [dep_eq le_rfl, dep_eq le_rfl, sup_bot_eq, sup_comm, show len (ball 0 : K.Mod Unit) (ball C) = C by simpa using len_lat_ball (⊤ : K.Sub Unit) (zero_le_one.trans l)] at a
    simp only [twist_ball, add_zero, zero_add] at b
    exact a.trans (add_le_add b (lenIn_dep ..).ge)
  simp only [Weight.map_add, Weight.const_mul, mean_const] at this
  rw [Frames.List.length]; nlinarith

theorem iso_of (h : ∀ j, Map.Flat Y (err j) (err j) (f j).1) : Iso (T.val f) := by
  obtain ⟨u, eq⟩ := isUnit_iff.2 (show 1 ≤ rank (T.val f) from le_of_tendsto_of_tendsto' (by simpa using tendsto_err.const_sub 1) (mild_rank.glue _)
    fun j => ((h j).narrow (err_pos j)).2.trans (rank_still _).ge)
  refine ⟨u, ⟨mem_integers ((congrArg _ (eq.trans (T.val_eq f))).trans_le (germTail_nonpos_of_act_ball_le (.of_forall fun i => by simpa using! (h i.1).deep))), fun d p => ?_⟩, eq⟩
  refine le_of_forall_gt_imp_ge_of_dense fun e q => le_of_tendsto (tendsto_head (eq.trans (T.val_eq f)) p.le) ((outer_fst ((err_le p).and (err_le q))).mono fun i l => ?_)
  have a := ((h i.1).mono (err_pos _) l.1).2
  have := Y.gauss.mean.mono_ae (f := fun y => d * head d (Bop.val ((f i.1).1 y)) + lenIn 0 d ((f i.1).1 y)) (g := fun _ => d) <| (h i.1).deep.mono fun y k => by
    simpa [lenIn_dep, head, -gens_ball] using! Generate.gens_le_dep p.le k ⊥
  rw [Map.depth_eq (h _).1] at a
  simp only [Weight.map_add, Weight.const_mul, mean_const] at this
  exact le_trans (show (Y.gauss.mean fun y => head d (Bop.val ((f i.1).1 y))) ≤ _ by nlinarith) l.2

theorem exists_support {α : Type} [Countable α] (f : α → T.Seq) : ∃ U : Set Site, U.Countable ∧ Disjoint T.S U ∧ ∀ a j y, ((f a j).1 y).On U :=
  (exists_sites (a := fun i : α × ℕ => (f i.1 i.2).1) (fun i => ⟨_, (Eventually.exists (f i.1 i.2).2.2).choose_spec⟩) fun i => (f i.1 i.2).2.1).imp fun _ h =>
    ⟨h.1, h.2.1, fun a j => h.2.2 (a, j)⟩

theorem commute_seq (a : ∀ j, Off U (f j).1) (b : ∀ j y, ((g j).1 y).On U) : Commute f g := funext fun j => Subtype.ext ((a j).commute (b j))

theorem commute_val (a : ∀ j, Off U (f j).1) (b : ∀ j y, ((g j).1 y).On U) : Commute (T.val g) (T.θ f) :=
  Commute.map (x := fun j => plain X (g j).1) (y := fun j => (T.A j).θ (f j)) (funext fun j =>
  (T.A j).commute (U := U \ T.S) (f j).2 ((a j).mono Set.sdiff_subset) Set.disjoint_sdiff_right fun y => (b j y).inter ((g j).2.1 y)) (glue X)

theorem free_θ (o : ∀ j, Off U (f j).1) : T.Free U (T.θ f) := fun _ k => ⟨(commute_seq o k).map _, (commute_val o k).symm⟩

theorem free_val (o : ∀ j, Off U (f j).1) : T.Free U (T.val f) := fun _ k => ⟨commute_val (fun j y => by simpa using k j y) o, (commute_seq o k).map _⟩

theorem Tower.Holds.mul (h : T.Holds a x) (p : 0 < a) (k : Whole (weight σ fun _ => r) f) : T.Holds (a + r) (T.θ f * x) := by
  obtain ⟨z, rfl, h⟩ := h
  refine ⟨_, map_mul .., ?_⟩
  filter_upwards [h, k, err_le p] with j h k l
  exact h.mul (fun _ => l) (f j).2 ⟨by rwa [σ.div_sub (show (fun _ => a) + (fun _ => r) = fun _ => a + r from rfl)], Off.mono (f j).2.1 (T.A j).le⟩

theorem Tower.Holds.mono (h : T.Holds a x) (p : 0 < a) (l : a ≤ b) : T.Holds b x := h.imp fun _ k => ⟨k.1, (k.2.and (err_le p)).mono fun _ k => k.1.mono (fun _ => k.2) fun _ => l⟩

variable (T)

theorem Tower.holds_one (p : 0 < a) : T.Holds a 1 := ⟨1, map_one _, (err_le p).mono fun j l => (T.A j).holds_one fun _ => l⟩

theorem Tower.exists_inverse (pr : 0 ≤ r) (p : 0 < e) : ∃ C ≥ 0, ∀ {f : T.Seq} {x}, Whole (weight σ fun _ => r) f → Long e f → T.Holds (1 + r) x →
    ∃ z, T.Holds 1 z ∧ rank (power C * x - T.θ f * z) ≤ 2 * e := by
  obtain ⟨C, l, k⟩ := ((eventually_ge_atTop 1).and
    (Action.eventually_inverse 𝒦 (T.A 0).far (a := fun _ => 1) (b := fun _ => 1 + r) (fun _ => one_pos) (fun _ => by simpa) p)).exists
  refine ⟨C, by positivity, @fun f _ int long ⟨x, eq, h⟩ => ?_⟩
  have : ∀ᶠ j in 𝒰, ∃ z, (T.A j).Holds (fun _ => 1) z ∧ rank (power C * x j - (T.A j).θ (f j) * z) ≤ 2 * e := by
    filter_upwards [int, long C l, h, err_le one_pos] with j int long h l
    exact k (T.A j) (fun _ => l) (by simpa [Pi.sub_def, div_eq] using int) (f j).2.1 long h
  obtain ⟨z, h⟩ := this.choice
  refine ⟨_, ⟨z, rfl, h.mono fun _ => And.left⟩, ?_⟩
  rw [← eq, ← show glue X (fun _ => power C) = power C from glue_mk fun _ _ _ => scalarMap C, T.θ_def, glue_mul, glue_mul, glue_sub]
  exact le_of_tendsto (rank_glue _) (h.mono fun _ => And.right)

theorem isUnit_power {J : Type} {𝒱 : Ultrafilter J} (C) : IsUnit (power C : Germ Y 𝒱) :=
  (Bop.power K C).isUnit.map ((Cores.val 𝒱).comp ((Pi.constRingHom J _).comp (Pi.constRingHom Y.Pt _)))

variable (σ) in
theorem eventually_whole (w) : ∀ᶠ r in atTop, 0 ≤ r ∧ ∀ {𝒦 : Kernels X σ} {T : Tower 𝒦} {f : T.Seq}, Good w f → Whole (weight σ fun _ => r) f := (eventually_ge_atTop 0).and <|
  (eventually_all.2 fun k => (tendsto_id.const_mul_atTop (σ.pos k)).eventually_ge_atTop (w k + 1)).mono fun _ l _ _ _ h => (h 1 one_pos).mono l

variable {T} in
theorem isUnit_θ (h : Good w f) (long : ∀ e > 0, Long e f) : IsUnit (T.θ f) := isUnit_iff.2 <| le_of_forall_pos_le_add fun e p => by
  obtain ⟨r, pr, int⟩ := (eventually_whole (X := X) σ w).exists
  obtain ⟨C, -, k⟩ := T.exists_inverse pr (half_pos p)
  obtain ⟨z, -, l⟩ := k (int h) (long _ (half_pos p)) (T.holds_one (by positivity))
  have := rank_add (power C * 1 - T.θ f * z) (T.θ f * z)
  rw [sub_add_cancel] at this
  linarith [isUnit_iff.1 ((isUnit_power (Y := Y) (𝒱 := outer X) C).mul isUnit_one), (rank_mul (T.θ f) z).1]

theorem exists_walls {D} {f : Y.Pt → Bop K} (c : S.Countable) (m : f ∈ Y.forms D) (o : Off S f) (k) (p : 0 ≤ e) (l : n * e ≤ deg D k) :
    ∃ b : Fin n → _, (∀ i, b i ∈ Y.forms (D - .single (.coord k i) e) ∧ Off S (b i)) ∧ f =ᶠ[Y.large] ∑ i, b i := by
  obtain ⟨t, int⟩ := (Y.gauss.eventually_integral m).exists
  obtain ⟨b, h, eq⟩ := Y.graded.exists_sum (k := k) (e := fun _ => e) (fun _ => rfl) (fun _ => p) (by simpa) c int (.mul .pw o)
  refine ⟨((fun _ => (Bop.power K t)⁻¹.1) * b ·), fun i => ⟨Y.mul_mem' (Y.const_mem _) (h i).1.1 (zero_add _), .mul (fun _ => on_divideByScalar _ t) (h i).2⟩, eq.mono fun y e => ?_⟩
  rw [← Finset.mul_sum, Pi.mul_apply, ← e]; simp

theorem Tower.exists_corners (p : 0 ≤ u) (c : U.Countable) (l : ∀ k, n * u k ≤ v k + u k) : ∃ m : (Fin 2 → Fin n) → T.Seq, (∀ I, Sized u (m I) ∧ ∀ j, Off U (m I j).1) ∧
    ∀ f : T.Seq, Sized (v + u) f → ∃ g : _ → T.Seq, (∀ I, Sized v (g I)) ∧ T.θ f = ∑ I, T.θ (g I) * T.θ (m I) := by
  choose a b inv oa ob using fun I => Y.exists_unit (D := std n u - corner I u) (by simp) (T.countable.union c)
  have ma (I) : a I ∈ Y.forms (std n u) := Y.forms_mono (sub_le_self _ (Generate.corner_nonneg p)) (inv I).1.1
  let m (I) : standardPoleForms Y T.S := ⟨a I, mem_standardForms_of_off (ma I) (oa I).left⟩
  refine ⟨fun I _ => m I, fun I => ⟨.of_forall fun _ => ma I, fun _ => (oa I).right⟩, fun f h => ?_⟩
  have : ∀ᶠ j in 𝒰, ∃ g : _ → standardPoleForms Y T.S, (∀ I, (g I).1 ∈ Y.forms (std n v)) ∧ (T.A j).hom (f j) = (T.A j).hom (∑ I, g I * m I) := Eventually.mono h fun j mem => by
    obtain ⟨x, hx, first⟩ := exists_walls T.countable mem (f j).2.1 0 (p 0) (by simpa using l 0)
    choose z hz second using fun i => exists_walls T.countable (hx i).1 (hx i).2 1 (p 1) (by simpa [Wall.side] using l 1)
    have mg (I : Fin 2 → Fin n) : z (I 0) (I 1) * b I ∈ Y.forms (std n v) := Y.mul_mem' (hz ..).1 (inv I).2.1 (by simp [Generate.corner_apply]; abel)
    refine ⟨fun I => ⟨_, mem_standardForms_of_off (mg I) ((hz ..).2.mul (ob I).left)⟩, mg, (T.A j).θ_congr (f j).2 (Subtype.prop _) ?_⟩
    filter_upwards [first, eventually_all.2 second, eventually_all.2 (inv · |>.symm.mul)] with y a b c
    simp only [Pi.mul_apply, Finset.sum_apply] at a b c
    simp [a, b, m, mul_assoc, c, ← (finTwoArrowEquiv _).symm.sum_comp, Fintype.sum_prod_type]
  obtain ⟨g, k⟩ := this.choice
  refine ⟨fun I j => g j I, fun I => k.mono fun _ h => h.1 I, ?_⟩
  simp only [← map_mul, ← map_sum]
  exact glue_congr (k.mono fun j h => h.2.trans (congrArg (T.A j).hom (by simp)))

end SteinbergForms.Canonical.Folding.Cores
