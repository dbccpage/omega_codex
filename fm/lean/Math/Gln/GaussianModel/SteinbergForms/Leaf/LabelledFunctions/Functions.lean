import Gln.GaussianModel.SteinbergForms.Leaf.LabelledFunctions.TestExtension

noncomputable section
namespace SteinbergForms.Leaf.Setting
open GaussianFoundations Maass RankTwoForms Filter MeasureTheory MulOpposite Labelled
open SteinbergRankThree (Bop AdicField ordOp Ordinary OrdScalar scalarOp)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open scoped NNReal Pointwise MatrixGroups

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] (L : Setting K n Γ G) {s t : Stage}

abbrev Row := ∀ i, L.Idx i → Pt n → Cl

def turn (a : L.Aff) (f : L.Row) : L.Row := fun i u z => z.mono (L.expo a) * f i u ((L.toSL (L.proj a))⁻¹ • z)

@[simp] theorem turn_one (f) : L.turn 1 f = f := by ext; simp [turn]

theorem turn_mul (a b f) : L.turn (a * b) f = L.turn a (L.turn b f) := by
  ext; simp only [turn, L.exponentMatrixMul, Shtuka.mono_add, ← Shtuka.mono_smul, ← Shtuka.sl_smul, map_mul, map_inv, mul_inv_rev, mul_smul, mul_assoc]

def pair (q : Test n L.Idx) (f : L.Row) : Bop K := ordOp K L.chart fun i => .of fun u v => q.app i (f i v) u

open Classical in
def series (γ : Γ) (f : L.Row) (q : Test n L.Idx) : Bop K :=
  if ∃ s, IsRow s f then ∑' a, if L.proj a = γ then L.label.move a * L.pair q (L.turn a f) else 0 else 0

def funs : Submodule (Bop K)ᵐᵒᵖ (Test n L.Idx → Bop K) := .span _ {φ | ∃ γ f, L.series γ f = φ}

def Fun : Type := L.funs

instance : AddCommGroup L.Fun := inferInstanceAs (AddCommGroup L.funs)
instance : Module (Bop K)ᵐᵒᵖ L.Fun := inferInstanceAs (Module _ L.funs)
abbrev End := Module.End (Bop K)ᵐᵒᵖ L.Fun

def test (q : Test n L.Idx) : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K := .proj q ∘ₗ L.funs.subtype

def raw (γ : Γ) (f : L.Row) : L.Fun := ⟨L.series γ f, Submodule.subset_span ⟨γ, f, rfl⟩⟩

variable {L} {φ ψ : L.Fun} {f g : L.Row} {γ : Γ} {x y c d : Bop K} {Z Z' : Set G} {F F' : σ → Pt n → Cl} {q : Test n L.Idx}

theorem Fun.ext (h : ∀ q, L.test q φ = L.test q ψ) : φ = ψ := Subtype.ext (funext h)

theorem labelledRow_eq_zero_of_not_isRow (h : ¬∃ s, IsRow s f) : L.raw γ f = 0 := Fun.ext fun _ => ite_eq_right h

@[elab_as_elim] theorem Fun.induction {P : L.Fun → Prop} (φ : L.Fun) (raw : ∀ γ s f, IsRow s f → P (L.raw γ f)) (add : ∀ φ ψ, P φ → P ψ → P (φ + ψ))
    (smul : ∀ (x : Bop K) φ, P φ → P (op x • φ)) : P φ := by
  have z : P 0 := by simpa using smul 0 _ (raw 1 ⊥ 0 .zero)
  refine Submodule.span_induction (p := fun φ m => P ⟨φ, m⟩) ?_ z (fun _ _ _ _ => add _ _) (fun x _ _ => smul x.unop _) φ.2
  rintro _ ⟨γ, f, rfl⟩
  exact (em (∃ s, IsRow s f)).elim (fun ⟨s, h⟩ => raw γ s f h) fun h => (labelledRow_eq_zero_of_not_isRow (γ := γ) h ▸ z :)

theorem End.ext {S T : L.End} (h : ∀ γ s f, IsRow s f → S (L.raw γ f) = T (L.raw γ f)) : S = T :=
  LinearMap.ext fun φ => φ.induction h (by simp +contextual) (by simp +contextual)

theorem exists_end (T : L.Fun → Test n L.Idx → Bop K) (l : ∀ q, IsLinearMap (Bop K)ᵐᵒᵖ (T · q))
    (h : ∀ γ s f, IsRow s f → ∃ ψ, ∀ q, T (L.raw γ f) q = L.test q ψ) : ∃ S : L.End, ∀ φ q, L.test q (S φ) = T φ q := by
  have (φ : L.Fun) : ∃ ψ, ∀ q, T φ q = L.test q ψ := φ.induction h (fun _ _ ⟨a, h⟩ ⟨b, k⟩ => ⟨a + b, fun q => by simp [(l q).1, h, k]⟩)
    fun x _ ⟨a, h⟩ => ⟨op x • a, fun q => by simp [(l q).2, h]⟩
  choose S e using this
  exact ⟨⟨⟨S, fun _ _ => Fun.ext fun q => by simp [← e, (l q).1]⟩, fun _ _ => Fun.ext fun q => by simp [← e, (l q).2]⟩, fun _ _ => (e ..).symm⟩

theorem exists_monomial {ι : σ → Type} (c : LabelExponent n) : ∃ s, IsRow s fun i (_ : ι i) => Shtuka.mono (K := Cl) c :=
  (eventually_box c).exists.elim fun k h => ⟨(⊥, k), .monomial h⟩

theorem exists_turn (h : IsRow s f) (a) : ∃ t, IsRow t (L.turn a f) := by
  obtain ⟨⟨t, k⟩, s, h⟩ := And.intro (exists_monomial (ι := L.Idx) (L.expo a)) (h.pull (L.toSL (L.proj a))⁻¹.1 1)
  simp only [Shtuka.translate_one] at h; exact ⟨t ⊔ s, (k.mono le_sup_left).mul (h.mono le_sup_right)⟩

theorem pair_eq_zero (h : ∀ᶠ i in σ.𝒰, ∀ v, q.app i (f i v) = 0) : L.pair q f = 0 :=
  (SteinbergRankThree.ordOp_congr _ (h.mono fun _ h => Matrix.ext fun u v => congrFun (h v) u)).trans (SteinbergRankThree.ordOp_zero _)

open Classical in
theorem exists_terms (q : Test n L.Idx) (γ s) : ∃ T : Finset L.Aff, ∀ f, IsRow s f → ∀ a ∉ T, (if L.proj a = γ then L.label.move a * L.pair q (L.turn a f) else 0) = 0 := by
  obtain ⟨t, -, m⟩ := exists_comp_translate_mem_functions s (L.toSL γ)⁻¹.1 1
  obtain ⟨C, c, z⟩ := q.smooth t
  refine ⟨(L.finite γ c).toFinset, fun f h a o => ite_eq_right_iff.2 ?_⟩
  rintro rfl
  by_cases k : L.expo a ∈ C
  · rw [move_eq_zero (by simpa [k] using o), zero_mul]
  simp only [Shtuka.translate_one] at m
  exact mul_eq_zero_of_right _ (pair_eq_zero ((h.1.and z).mono fun i h v => h.2 _ k _ (m _ (h.1 v))))

open Classical in
theorem hasSum_test_labelledRow (h : IsRow s f) (γ q) : HasSum (fun a => if L.proj a = γ then L.label.move a * L.pair q (L.turn a f) else 0) (L.test q (L.raw γ f)) :=
  (exists_terms q γ s).elim fun _ k => (summable_of_ne_finset_zero (k f h)).hasSum_iff.2 (ite_eq_left ⟨s, h⟩).symm

theorem auxiliaryMap_congr (e : ∀ᶠ i in σ.𝒰, f i = g i) : L.raw γ f = L.raw γ g := Fun.ext fun q => by
  classical
  have a (s) : IsRow s f ↔ IsRow s g := ⟨(·.congr e), (·.congr (e.mono fun _ => .symm))⟩
  have b (a) : L.pair q (L.turn a f) = L.pair q (L.turn a g) := SteinbergRankThree.ordOp_congr _ (e.mono fun _ h => by unfold turn; rw [h])
  show L.series .. = L.series ..; simp only [series, b]; exact if_congr (exists_congr a) rfl rfl

theorem labelledRow_add (h : IsRow s f) (k : IsRow s g) : L.raw γ (f + g) = L.raw γ f + L.raw γ g := Fun.ext fun q =>
  (hasSum_test_labelledRow (h.add k) γ q).unique <| ((hasSum_test_labelledRow h γ q).add (hasSum_test_labelledRow k γ q)).congr_fun fun a => by
    obtain ⟨⟨_, h⟩, _, k⟩ := And.intro (exists_turn h a) (exists_turn k a)
    rw [ite_add_ite, zero_add, ← mul_add, pair, pair, pair, ← SteinbergRankThree.ordOp_add _ (q.ordinary h) (q.ordinary k),
      show L.turn a (f + g) = L.turn a f + L.turn a g by ext; exact mul_add ..]
    simp only [Pi.add_apply, map_add]; rfl

@[simp] theorem auxiliaryMap_zero : L.raw γ 0 = 0 := by simpa using labelledRow_add (L := L) (γ := γ) (s := ⊥) .zero .zero

theorem ofRow_sum₂ {α : Type*} (T : Finset α) {f : α → L.Row} (h : ∀ j, IsRow s (f j)) : L.raw γ (∑ j ∈ T, f j) = ∑ j ∈ T, L.raw γ (f j) := by
  induction T using Finset.cons_induction <;> simp [labelledRow_add (h _) (.sum h), *]

theorem raw_sum_smul (h : IsRow s f) {m : ∀ i, Matrix (L.Idx i) (L.Idx i) Cl} (o : Ordinary m) :
    L.raw γ (fun i v => ∑ u, m i u v • f i u) = op (ordOp K L.chart m) • L.raw γ f := Fun.ext fun q => by
  obtain ⟨𝕜, k, l⟩ := (o.eventually_coef.and (eventually_ge_atTop s.1)).exists
  refine (hasSum_test_labelledRow ((h.mono (t := (𝕜, s.2)) ⟨l, le_rfl⟩).matrix o k) γ q).unique (((hasSum_test_labelledRow h γ q).mul_right (ordOp K L.chart m)).congr_fun fun a => ?_)
  have e : L.turn a (fun i v => ∑ u, m i u v • f i u) = fun i v => ∑ u, m i u v • L.turn a f i u := by ext; simp [turn, Finset.mul_sum, mul_left_comm]
  rw [ite_mul, zero_mul, mul_assoc, pair, pair, ← SteinbergRankThree.ordOp_mul _ (q.ordinary (exists_turn h a).choose_spec) o, e]
  congr! 4; ext; simp [Matrix.mul_apply, mul_comm]

theorem ofRow_smul₂ (h : IsRow s f) {c : σ → Cl} (o : OrdScalar c) : L.raw γ (fun i u => c i • f i u) = op (scalarOp K c) • L.raw γ f := by
  have := raw_sum_smul (γ := γ) h (.smul o .one)
  rw [SteinbergRankThree.ordOp_smul _ o, L.chart_one] at this; simpa [Matrix.one_apply] using this

theorem move_smul_labelledRow_turn (h : IsRow s f) (b) : op (L.label.move b) • L.raw γ (L.turn b f) = op (L.label.cut (b⁻¹ • L.domain)) • L.raw (γ * L.proj b) f := Fun.ext fun q =>
  ((hasSum_test_labelledRow (exists_turn h b).choose_spec γ q).mul_right (L.label.move b)).unique <|
    ((Equiv.mulRight b).hasSum_iff.2 ((hasSum_test_labelledRow h _ q).mul_right (L.label.cut (b⁻¹ • L.domain)))).congr_fun fun a => by
      have e {x : Bop K} (o : x.On L.label.sites) (y g) : y * L.pair q g * x = y * x * L.pair q g := (o.commute_ordOp _ L.disjoint _).symm.right_comm y
      by_cases k : L.proj a = γ <;> simp [k, e (L.label.on_move _), e (L.label.on_cut _), L.label.move_mul, turn_mul]

theorem mul_test_labelledRow (h : IsRow s f) (o : y.On (↑L.chart.sites)ᶜ) (k : ∀ a, L.proj a = γ → x * L.label.move a = L.label.move a * y) (q) :
    x * L.test q (L.raw γ f) = L.test q (op y • L.raw γ f) :=
  ((hasSum_test_labelledRow h γ q).mul_left x).unique <| ((hasSum_test_labelledRow h γ q).mul_right y).congr_fun fun a => by
    split; swap; · simp
    rw [← mul_assoc, k a ‹_›]; exact (o.commute_ordOp _ disjoint_compl_left _).right_comm _

variable (L) in
def left (c : Bop K) : L.End := Classical.epsilon fun S => ∀ φ q, L.test q (S φ) = c * L.test q φ

variable (L) in
def only (Z : Set G) : L.End := L.left (L.part Z)

private theorem left_spec (h : ∀ γ s f, IsRow s f → ∃ ψ, ∀ q, c * L.test q (L.raw γ f) = L.test q ψ) : L.test q (L.left c φ) = c * L.test q φ :=
  Classical.epsilon_spec (exists_end (fun φ q => c * L.test q φ) (fun _ => by constructor <;> simp [mul_add, mul_assoc]) h) φ q

private theorem left_aux (o : c.On L.sitesᶜ) (h : IsRow s f) (q) : c * L.test q (L.raw γ f) = L.test q (op c • L.raw γ f) :=
  mul_test_labelledRow h (o.mono (by simp [sites])) (fun a _ => o.commute (L.label.on_move a) (disjoint_compl_left.mono_right Set.subset_union_left)) q

private theorem only_aux (m : MeasurableSet Z) (h : IsRow s f) (q) : L.part Z * L.test q (L.raw γ f) = L.test q (op (L.part ((L.toG γ)⁻¹ • Z)) • L.raw γ f) :=
  mul_test_labelledRow h (y := L.part _) ((L.label.on_cut _).mono L.disjoint.subset_compl_right) (fun a e => by simp [move_part (L.measurable_smul m _), e]) q

theorem test_left (o : c.On L.sitesᶜ) : L.test q (L.left c φ) = c * L.test q φ := left_spec fun _ _ _ h => ⟨_, left_aux o h⟩
theorem test_only (m : MeasurableSet Z) : L.test q (L.only Z φ) = L.part Z * L.test q φ := left_spec fun _ _ _ h => ⟨_, only_aux m h⟩

theorem left_labelledRow_eq_smul (o : c.On L.sitesᶜ) : L.left c (L.raw γ f) = op c • L.raw γ f :=
  (em (∃ s, IsRow s f)).elim (fun ⟨_, h⟩ => Fun.ext fun q => (test_left o).trans (left_aux o h q)) fun h => by simp [labelledRow_eq_zero_of_not_isRow h]

theorem restrict_labelledRow_eq_smul (m : MeasurableSet Z) : L.only Z (L.raw γ f) = op (L.part ((L.toG γ)⁻¹ • Z)) • L.raw γ f :=
  (em (∃ s, IsRow s f)).elim (fun ⟨_, h⟩ => Fun.ext fun q => (test_only m).trans (only_aux m h q)) fun h => by simp [labelledRow_eq_zero_of_not_isRow h]

theorem End.ext_test {S T : L.End} (h : ∀ φ q, L.test q (S φ) = L.test q (T φ)) : S = T := LinearMap.ext fun φ => Fun.ext (h φ)

@[simp] theorem only_univ : L.only .univ = 1 := End.ext_test (by simp [test_only])
@[simp] theorem only_empty : L.only ∅ = 0 := End.ext_test (by simp [test_only])
@[simp] theorem only_window : L.only L.window = 1 := End.ext_test (by simp [test_only L.measurable_window])

theorem only_inter (h : MeasurableSet Z) (k : MeasurableSet Z') : L.only (Z ∩ Z') = L.only Z * L.only Z' := End.ext_test (by simp [test_only, h, k, part_inter, mul_assoc])

theorem only_union (h : MeasurableSet Z) (k : MeasurableSet Z') (d : Disjoint Z Z') : L.only (Z ∪ Z') = L.only Z + L.only Z' :=
  End.ext_test (by simp [test_only, h, k, part_union h k d, add_mul])

theorem only_only (h : MeasurableSet Z) (k : MeasurableSet Z') : L.only Z (L.only Z' φ) = L.only (Z ∩ Z') φ := by rw [only_inter h k]; rfl

@[simp] theorem left_one : L.left 1 = 1 := End.ext_test (by simp [test_left])
@[simp] theorem left_zero : L.left 0 = 0 := End.ext_test (by simp [test_left])
theorem left_add (a : c.On L.sitesᶜ) (b : d.On L.sitesᶜ) : L.left (c + d) = L.left c + L.left d := End.ext_test (by simp [test_left, a, b, a.add b, add_mul])
theorem left_sub (a : c.On L.sitesᶜ) (b : d.On L.sitesᶜ) : L.left (c - d) = L.left c - L.left d := End.ext_test (by simp [test_left, a, b, a.sub b, sub_mul])
theorem left_mul (a : c.On L.sitesᶜ) (b : d.On L.sitesᶜ) : L.left (c * d) = L.left c * L.left d := End.ext_test (by simp [test_left, a, b, a.mul b, mul_assoc])

theorem commute_label (o : c.On L.sitesᶜ) (h : x.On L.label.sites) : Commute c x := o.commute h (disjoint_compl_left.mono_right Set.subset_union_left)

theorem commute_left_only (a : c.On L.sitesᶜ) (m : MeasurableSet Z) : Commute (L.left c) (L.only Z) :=
  End.ext_test (by simp [test_left a, test_only m, part, (commute_label a (L.label.on_cut _)).left_comm])

variable (L) in
def mul (F : σ → Pt n → Cl) : L.End := Classical.epsilon fun S => ∀ h φ q, L.test q (S φ) = L.test (q.comp (F := F) h 1 1) φ

private theorem mul_aux (r : ∃ s, IsRow s fun i (_ : Unit) => F i) (h : IsRow s f) (q : Test n L.Idx) :
    L.test (q.comp r 1 1) (L.raw γ f) = L.test q (L.raw γ fun i u z => F i (L.toSL γ • z) * f i u z) := by
  obtain ⟨t, k⟩ := r.choose_spec.pull (L.toSL γ).1 1
  simp only [Shtuka.translate_one] at k
  have k : IsRow (t ⊔ s) fun i u z => F i (L.toSL γ • z) * f i u z := ((k.comp fun _ _ => ()).mono le_sup_left).mul (h.mono le_sup_right)
  refine (hasSum_test_labelledRow h γ _).unique ((hasSum_test_labelledRow k γ q).congr_fun fun a => ?_)
  split; swap; · rfl
  simp only [pair, Test.comp_app]; congr! 7; ext; simp [turn, mul_left_comm, *]

theorem test_mul (r : ∃ s, IsRow s fun i (_ : Unit) => F i) : L.test q (L.mul F φ) = L.test (q.comp r 1 1) φ :=
  Classical.epsilon_spec (p := fun S : L.End => ∀ h φ q, L.test q (S φ) = L.test (q.comp (F := F) h 1 1) φ)
    ((exists_end (fun φ q => L.test (q.comp r 1 1) φ) (fun _ => LinearMap.isLinear _) fun _ _ _ h => ⟨_, mul_aux r h⟩).imp fun _ h _ => h) r φ q

section
variable (h : IsRow t fun i (_ : Unit) => F i)
include h

theorem mul_labelledRow (k : IsRow s f) : L.mul F (L.raw γ f) = L.raw γ fun i u z => F i (L.toSL γ • z) * f i u z :=
  Fun.ext fun q => (test_mul ⟨_, h⟩).trans (mul_aux _ k q)

theorem exists_isRow_mul (k : IsRow s f) (γ) : ∀ᶠ s in atTop, IsRow s fun i u z => F i (L.toSL γ • z) * f i u z := by
  obtain ⟨t, h⟩ := h.pull (L.toSL γ).1 1
  simp only [Shtuka.translate_one] at h
  filter_upwards [eventually_ge_atTop t, eventually_ge_atTop s] with _ a b using ((h.comp fun _ _ => ()).mono a).mul (k.mono b)

end

theorem commute_left_mul (a : c.On L.sitesᶜ) (h : IsRow s fun i (_ : Unit) => F i) : Commute (L.left c) (L.mul F) := End.ext_test (by simp [test_left a, test_mul ⟨_, h⟩])
theorem commute_only_mul (m : MeasurableSet Z) (h : IsRow s fun i (_ : Unit) => F i) : Commute (L.only Z) (L.mul F) := End.ext_test (by simp [test_only m, test_mul ⟨_, h⟩])

@[simp] theorem mul_fun_one : L.mul 1 = 1 := End.ext fun _ _ _ h => by simp [mul_labelledRow (F := 1) (t := ⊥) (.const (one_mem _)) h]

theorem mul_fun_add (h : IsRow s fun i (_ : Unit) => F i) (k : IsRow t fun i (_ : Unit) => F' i) : L.mul (F + F') = L.mul F + L.mul F' := End.ext fun γ _ f r => by
  obtain ⟨_, a, b⟩ := ((exists_isRow_mul h r γ).and (exists_isRow_mul k r γ)).exists
  rw [LinearMap.add_apply, mul_labelledRow h r, mul_labelledRow k r, ← labelledRow_add a b, mul_labelledRow (F := F + F') ((h.mono le_sup_left).add (k.mono le_sup_right)) r]
  congr 1; ext; exact add_mul ..

theorem mul_fun_mul (h : IsRow s fun i (_ : Unit) => F i) (k : IsRow t fun i (_ : Unit) => F' i) : L.mul (F * F') = L.mul F * L.mul F' := End.ext fun γ _ f r => by
  obtain ⟨_, b⟩ := (exists_isRow_mul k r γ).exists
  simp [mul_labelledRow k r, mul_labelledRow h b, mul_labelledRow (F := F * F') ((h.mono le_sup_left).mul (k.mono le_sup_right)) r, mul_assoc]

variable (L)

def pullTest (a : L.Aff) (q : Test n L.Idx) : Test n L.Idx := q.comp (exists_monomial (L.expo a)) (L.toSL (L.proj a))⁻¹ 1

@[simp] theorem pair_pullTest (a q f) : L.pair (L.pullTest a q) f = L.pair q (L.turn a f) := by
  simp only [pair, pullTest, Test.comp_app, Matrix.SpecialLinearGroup.coe_one, Shtuka.translate_one]; rfl

theorem exists_act (γ : Γ) : ∃ S : L.End, (∃ T : Finset L.Aff, (∀ a ∈ T, L.proj a = γ) ∧ ∀ φ q, L.test q (S φ) = ∑ a ∈ T, L.label.move a * L.test (L.pullTest a q) φ) ∧
    ∀ δ f, S (L.raw δ f) = L.only (L.toG γ • L.window) (L.raw (γ * δ) f) := by
  classical
  obtain ⟨T, p, e⟩ : ∃ T : Finset L.Aff, (∀ a ∈ T, L.proj a = γ) ∧ ∑ a ∈ T, L.label.cut (a • L.domain) = L.part (L.toG γ • L.window) := by
    obtain ⟨a, rfl⟩ := L.surjective γ
    obtain ⟨T, m, e⟩ := L.isDomain_base.exists_sum a⁻¹
    exact ⟨T.map ((Equiv.inv _).trans (.mulLeft a)).toEmbedding, Finset.forall_mem_map.2 fun u i => by simp [(m u i).1], by simpa using e⟩
  have k {δ s f} (h : IsRow s f) (q) : ∑ a ∈ T, L.label.move a * L.test (L.pullTest a q) (L.raw δ f) = L.test q (L.only (L.toG γ • L.window) (L.raw (γ * δ) f)) := by
    rw [test_only (L.measurable_smul L.measurable_window _), ← e, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a i => ((hasSum_test_labelledRow h δ _).mul_left _).unique (((Equiv.mulLeft a).hasSum_iff.2 ((hasSum_test_labelledRow h _ q).mul_left _)).congr_fun fun b => ?_)
    by_cases k : L.proj b = δ <;> simp [p a i, k, ← mul_assoc, move_mul_move, turn_mul]
  obtain ⟨S, h⟩ := exists_end (fun φ q => ∑ a ∈ T, L.label.move a * L.test (L.pullTest a q) φ)
    (fun _ => by constructor <;> simp [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]) fun _ _ _ h => ⟨_, k h⟩
  exact ⟨S, ⟨T, p, h⟩, fun δ f => (em (∃ s, IsRow s f)).elim (fun ⟨_, r⟩ => Fun.ext fun q => (h ..).trans (k r q)) fun h => by simp [labelledRow_eq_zero_of_not_isRow h]⟩

def act (γ : Γ) : L.End := (L.exists_act γ).choose

theorem test_act (γ) : ∃ T : Finset L.Aff, (∀ a ∈ T, L.proj a = γ) ∧ ∀ φ q, L.test q (L.act γ φ) = ∑ a ∈ T, L.label.move a * L.test (L.pullTest a q) φ :=
  (L.exists_act γ).choose_spec.1

variable {L}

theorem act_ofRow₂ (γ δ f) : L.act γ (L.raw δ f) = L.only (L.toG γ • L.window) (L.raw (γ * δ) f) := (L.exists_act γ).choose_spec.2 δ f

@[simp] theorem act_one : L.act 1 = 1 := End.ext (by simp [act_ofRow₂])

theorem act_only (γ) (h : MeasurableSet Z) : L.act γ * L.only Z = L.only (L.toG γ • Z) * L.act γ := End.ext_test fun φ q => by
  obtain ⟨T, p, e⟩ := L.test_act γ
  simp +contextual [e, test_only, h, L.measurable_smul h, Finset.mul_sum, ← mul_assoc, move_part, p]

theorem act_mul (γ δ) : L.act γ * L.act δ = L.only (L.toG γ • L.window) * L.act (γ * δ) := End.ext fun ε _ f _ => by
  have m := L.measurable_smul L.measurable_window
  rw [Module.End.mul_apply, act_ofRow₂, ← Module.End.mul_apply, act_only _ (m _)]
  simp [act_ofRow₂, smul_smul, only_only, m, Set.inter_comm, mul_assoc]

theorem commute_left_act (a : c.On L.sitesᶜ) (γ) : Commute (L.left c) (L.act γ) := End.ext_test fun φ q => by
  obtain ⟨T, -, e⟩ := L.test_act γ
  simp [e, test_left a, Finset.mul_sum, (commute_label a (L.label.on_move _)).left_comm]

theorem act_mul_fun (h : IsRow s fun i (_ : Unit) => F i) (γ) : L.act γ * L.mul F = (L.mul fun i z => F i ((L.toSL γ)⁻¹ • z)) * L.act γ := End.ext fun δ _ f r => by
  obtain ⟨t, k⟩ := h.pull (L.toSL γ)⁻¹.1 1
  simp only [Shtuka.translate_one, ← Shtuka.sl_smul] at k
  rw [Module.End.mul_apply (L.mul _), act_ofRow₂, ← Module.End.mul_apply, ← (commute_only_mul (L.measurable_smul L.measurable_window _) k).eq]
  simp [mul_labelledRow h r, mul_labelledRow k r, act_ofRow₂, mul_smul]

end SteinbergForms.Leaf.Setting
