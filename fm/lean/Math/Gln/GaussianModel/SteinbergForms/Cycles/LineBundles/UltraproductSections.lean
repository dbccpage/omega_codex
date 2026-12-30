import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.JetsOnPowers
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.ScalarSectionAxioms
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {G : DimGroup} {ι κ μ : Type} [Fintype ι] [Finite κ] [Finite μ] {ε δ : ℝ}

theorem tendsto_zero {I : Type*} {l : Filter I} {f : I → ℝ} (p : ∀ i, 0 ≤ f i) (h : ∀ ε > 0, ∀ᶠ i in l, f i ≤ ε) : Tendsto f l (𝓝 0) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 (by simpa [abs_of_nonneg, p])

theorem eventually_pos {I : Type*} {l : Filter I} [CountableInterFilter l] {p : ℝ → I → Prop} (h : ∀ ε > 0, ∀ᶠ i in l, p ε i)
    (m : ∀ {ε δ i}, ε ≤ δ → p ε i → p δ i) : ∀ᶠ i in l, ∀ ε > 0, p ε i :=
  (eventually_countable_forall.2 fun n => h _ (Nat.one_div_pos_of_nat (n := n))).mono fun _ h _ e =>
    have ⟨n, k⟩ := exists_nat_one_div_lt e; m k.le (h n)

namespace Vars
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} {v : Vars ι S} {T : Tuple Ω G P ι} {β : ι → Cell G}
  {A A' Y Y' : Ω.Sub κ}

variable (v T β) in
def Near (ε : ℝ) (Y A : Ω.Sub κ) : Prop := ∃ B, v.const B ∧ B ≤ T.space.pow κ ∧ exc Y B + v.share T β B A ≤ ε

namespace Near
variable (h : v.Near T β ε Y A)
include h

theorem mono (l : ε ≤ δ) : v.Near T β δ Y A := h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.trans l⟩

theorem change (a : On T.sitesᶜ A) (b : On T.sitesᶜ A') (l : exc Y' Y + exc A A' * T.unit ≤ δ) : v.Near T β (ε + δ) Y' A' :=
  h.imp fun B ⟨c, k, h⟩ => ⟨c, k, by linarith [excess_triangle₄ Y' Y B, v.share_le_add β a b k]⟩

theorem sup (k : v.Near T β δ Y' A) : v.Near T β (ε + δ) (Y ⊔ Y') A :=
  have ⟨B, c, l, h⟩ := h; have ⟨B', c', l', k⟩ := k
  ⟨_, Class.sup _ c c', sup_le l l', by linarith [excess_sup_sup Y Y' B B', v.share_sup_le T β B B' A]⟩

theorem inf (k : v.Near T β δ Y' A') (a : On T.sitesᶜ A) (b : On T.sitesᶜ A') : v.Near T β (ε + δ) (Y ⊓ Y') (A ⊓ A') :=
  have ⟨B, c, l, h⟩ := h; have ⟨B', c', _, k⟩ := k
  ⟨_, Class.inf _ c c', inf_le_of_left_le l, by
    linarith [excess_inf_inf Y Y' B B', v.share_inf_le β a b (B ⊓ B'), v.share_mono T β (inf_le_left (a := B) (b := B')) (le_refl A),
      v.share_mono T β (inf_le_right (a := B) (b := B')) (le_refl A')]⟩

theorem move (g) : v.Near (T.move g) β ε (perm g Y) (perm g A) :=
  have ⟨B, c, l, h⟩ := h
  ⟨_, v.const.perm_mem g c, by simpa only [Lax.map_pow, Tuple.move_space] using (perm g).mono l, by rwa [share_move, Emb.excess_hom_eq]⟩

end Near

theorem near_preimage {f : Ω.Map μ κ} {Y} (t : v.const T.space) (c : v.const.HasMap f) (o : On T.sitesᶜ f.graph) (a : On T.sitesᶜ A)
    (l : Y ≤ T.space.pow μ) : v.Near T β ε Y (f.preimage A) ↔ v.Near T β ε (f.image Y) A := by
  simp only [Near, v.share_preimage β o a]
  refine ⟨fun ⟨B, b, k, h⟩ => ⟨_, c.image b, by grw [k, image_pow_le (On.indep_compl T.on_space o).symm], by grw [f.excess_image_le₄, h]⟩,
    fun ⟨B, b, _, h⟩ => ⟨_, Class.inf _ (c.preimage b) (Class.pow _ t), inf_le_right, ?_⟩⟩
  grw [excess_inf_eq_of_le₂ l, excess_preimage₃, inf_le_left, f.gc.l_u_le, h]

end Vars

variable (G ι) in
structure Stage where
  E : ℕ → Lin
  Z : ℕ → Type
  [tensor : ∀ i, Tensor (E i)]
  [complete : ∀ i, Complete (E i)]
  [rich : ∀ i, IsRich (E i)]
  [action : ∀ i, MulAction G (Z i)]
  V (i : ℕ) : Variety (E i) G (Z i)
  vars (i : ℕ) : Vars ι (V i)
  𝒰 : Ultrafilter ℕ
  free : (𝒰 : Filter ℕ) ≤ atTop
  rank : ℕ → ℕ
  narrow : ℕ → ℝ
  good (i : ℕ) : Set (FrameWithGenericSections (E i) G (Z i))
  narrow_pos (v : ℕ) : 0 < narrow v
  areGood (i : ℕ) : FrameWithGenericSections.AreGood (vars i).toGround rank narrow (i + 1) (good i)

namespace Stage
attribute [instance] tensor complete rich action
variable (X : Stage G ι)

instance : Unbounded (X.𝒰 : Filter ℕ) := .of_le_atTop X.free

abbrev Big : Lin := FieldUltraproduct X.𝒰 X.E

abbrev Seq (κ : Type) := ∀ i, (X.E i).Sub κ

def const : SubField X.Big := .uprod X.𝒰 fun i => (X.vars i).const

def field : SubField X.Big := .uprod X.𝒰 fun i => (X.vars i).field

omit [Fintype ι] in
theorem exists_const {D : X.Seq κ} (h : ∀ᶠ i in X.𝒰, (X.vars i).const (D i)) : ∃ B : X.Seq κ, (∀ i, (X.vars i).const (B i)) ∧ B ≤ D ∧ ∀ᶠ i in X.𝒰, B i = D i := by
  classical exact ⟨fun i => if (X.vars i).const (D i) then D i else ⊥, fun i => by dsimp only; split <;> simp [*], fun i => by dsimp only; split <;> simp,
    h.mono fun _ h => ite_eq_left h⟩

def thin : Filter (ℕ → ι → Cell G) :=
  .ofCountableInter {s | ∃ t : ℕ → Set _, (∀ i, t i ∈ thins G ι) ∧ ∀ β, (∀ᶠ i in X.𝒰, β i ∈ t i) → β ∈ s} (fun S c h => by
    have := c.to_subtype
    choose t m h using fun s : S => h s.2
    have : Nonempty {t // t ∈ thins G ι} := ⟨_, univ_mem⟩
    obtain ⟨u, k⟩ := exists_diagonal (l := (X.𝒰 : Filter ℕ)) (p := fun s i (u : {t // t ∈ thins G ι}) => u.1 ⊆ t s i) fun s => .of_forall fun i =>
      ⟨⟨_, (biInter_finset_mem s).2 fun s _ => m s i⟩, fun _ => Set.biInter_subset_of_mem⟩
    exact ⟨_, fun i => (u i).2, fun β b s n => h ⟨s, n⟩ β (b.mp ((k _).mono fun _ h m => h m))⟩)
  fun _ _ ⟨t, m, h⟩ l => ⟨t, m, fun β b => l (h β b)⟩

instance : CountableInterFilter X.thin := countableInter_ofCountableInter ..

omit [Fintype ι] in
theorem frequently_thin {p : ℕ → (ι → Cell G) → Prop} (h : ∀ i, ∃ᶠ β in thins G ι, p i β) : ∃ᶠ β in X.thin, ∀ i, p i (β i) :=
  frequently_iff.2 fun ⟨t, m, k⟩ => by
    choose β a b using fun i => frequently_iff.1 (h i) (m i)
    exact ⟨β, k β (.of_forall a), b⟩

instance : X.thin.NeBot := (frequently_true_iff_neBot _).1 ((X.frequently_thin (p := fun _ _ => True) fun _ => .of_forall fun _ => trivial).mono fun _ _ => trivial)

omit [Fintype ι] in
theorem eventually_thin {p : ℕ → (ι → Cell G) → Prop} : (∀ᶠ i in X.𝒰, ∀ᶠ β in thins G ι, p i β) ↔ ∀ᶠ β in X.thin, ∀ᶠ i in X.𝒰, p i (β i) := by
  refine ⟨fun h => ⟨fun i => {β | (∀ᶠ β in thins G ι, p i β) → p i β}, fun i => eventually_imp_distrib_left.2 id, fun _ => h.mp⟩, fun h => ?_⟩
  obtain ⟨β, k, h⟩ := ((X.frequently_thin (p := fun i β => p i β → ∀ᶠ β in thins G ι, p i β) fun i => frequently_imp_distrib_right.2 id).and_eventually h).exists
  exact h.mono k

structure Root where
  tuple (i : ℕ) : Tuple (X.E i) G (X.Z i) ι
  sites : Set Site
  width : ι → Width
  unit : ℝ
  countable : sites.Countable
  subset (i : ℕ) : (tuple i).sites ⊆ sites
  mem (i : ℕ) (j : ι) : (tuple i).frame j ∈ (X.vars i).frames
  width_eq (i : ℕ) (j : ι) : ((tuple i).frame j).width = width j
  apart (i k : ℕ) : Pairwise fun a b => Disjoint ((tuple i).frame a).sites ((tuple k).frame b).sites
  unit_pos : 0 < unit
  tendsto_unit : Tendsto (fun i => (tuple i).unit) X.𝒰 (𝓝 unit)

namespace Root
variable {X} (R : X.Root) {A A' Y Y' : X.Big.Sub κ} {a b y z : X.Seq κ}

def space : X.Big.Sub Unit := ulim X.𝒰 fun i => (R.tuple i).space

@[simps] def move (g : Equiv.Perm Site) : X.Root :=
  ⟨fun i => (R.tuple i).move g, g '' R.sites, R.width, R.unit, R.countable.image g, fun i => by simpa using R.subset i,
    fun i j => (X.vars i).move_mem (R.mem i j) g, R.width_eq, fun i k _ _ n => (Set.disjoint_image_iff g.injective).2 (R.apart i k n), R.unit_pos, R.tendsto_unit⟩

@[simp] theorem move_one : R.move 1 = R := by cases R; simp [move]

@[simp] theorem move_move (g h) : (R.move g).move h = R.move (h * g) := by simp [move, Set.image_image]

theorem move_eq {g : Equiv.Perm Site} (h : ∀ s ∈ R.sites, g s = s) : R.move g = R := by
  have (i : ℕ) : (R.tuple i).move g = R.tuple i := Tuple.ext (funext fun j => Frame.move_eq_self _ fun s m => h s (R.subset i (Tuple.subset_sites _ j m)))
  cases R; simp only [move, Site.image_of_fix h, this]

theorem width_pos (j) : (R.width j).Pos := R.width_eq 0 j ▸ Frame.width_pos _

theorem on_space : On R.sites R.space := on_ultralimit (.of_forall fun i => On.mono (Tuple.on_space _) (R.subset i))

theorem const_tuple (i) : (X.vars i).const (R.tuple i).space := Tuple.const_space _ (R.mem i)

theorem const_space : X.const R.space := SubField.uprod_ultralimit (.of_forall R.const_tuple)

variable {R} in
theorem off {i} {A : (X.E i).Sub κ} (o : On R.sitesᶜ A) : On (R.tuple i).sitesᶜ A := On.mono o (by simpa using R.subset i)

section
variable (l : ℕ → Filter (ι → Cell G))

def Lies (y a : X.Seq κ) : Prop := ∀ ε > 0, ∀ᶠ i in X.𝒰, ∀ᶠ β in l i, (X.vars i).Near (R.tuple i) β ε (y i) (a i)

def sections (A : X.Big.Sub κ) : X.Big.Sub κ := sSup {Y | ∃ y a, R.Lies l y a ∧ (∀ i, On R.sitesᶜ (a i)) ∧ ulim X.𝒰 a ≤ A ∧ ulim X.𝒰 y = Y}

abbrev Γ : X.Big.Sub κ → X.Big.Sub κ := R.sections fun _ => thins G ι

abbrev Γ' (β : ℕ → ι → Cell G) : X.Big.Sub κ → X.Big.Sub κ := R.sections fun i => pure (β i)

variable {l}

variable {R} in
theorem Lies.change (h : R.Lies l y a) (o : ∀ i, On R.sitesᶜ (a i)) (q : ∀ i, On R.sitesᶜ (b i)) (n : ulim X.𝒰 a ≤ ulim X.𝒰 b)
    (k : exc (ulim X.𝒰 z) (ulim X.𝒰 y) < ε) : ∀ᶠ i in X.𝒰, ∀ᶠ β in l i, (X.vars i).Near (R.tuple i) β ε (z i) (b i) := by
  obtain ⟨δ, k, d⟩ := exists_between k
  filter_upwards [h _ (sub_pos.2 d), ((tendsto_exc_ultralimit X.𝒰 z y).add ((ultralimit_le_iff.1 n).mul R.tendsto_unit)).eventually_le_const (u := δ) (by simpa)]
    with i h e using h.mono fun β h => by simpa using h.change (off (o i)) (off (q i)) e

variable {R} in
theorem Lies.mono (h : R.Lies l y a) (o : ∀ i, On R.sitesᶜ (a i)) (q : ∀ i, On R.sitesᶜ (b i)) (n : ulim X.𝒰 a ≤ ulim X.𝒰 b)
    (k : ulim X.𝒰 z ≤ ulim X.𝒰 y) : R.Lies l z b := fun _ p => h.change o q n (by rwa [excess_eq_zero₂.2 k])

@[gcongr] theorem sections_mono (n : A ≤ A') : R.sections l A ≤ R.sections l A' := sSup_le_sSup fun _ ⟨y, a, h, o, k, e⟩ => ⟨y, a, h, o, k.trans n, e⟩

theorem le_sections (o : ∀ i, On R.sitesᶜ (a i)) : ulim X.𝒰 y ≤ R.sections l (ulim X.𝒰 a) ↔ R.Lies l y a := by
  refine ⟨fun n => ?_, fun h => le_sSup ⟨y, a, h, o, le_rfl, rfl⟩⟩
  suffices ∃ y, R.Lies l y a ∧ ulim X.𝒰 y = R.sections l (ulim X.𝒰 a) from have ⟨_, h, e⟩ := this; h.mono o o le_rfl (e ▸ n)
  rw [sections, sSup_eq_iSup']
  apply iSup_of_closed (p := fun Y => ∃ y, R.Lies l y a ∧ ulim X.𝒰 y = Y)
  · refine isClosed_of_closure_subset fun Y h => ?_
    obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y
    exact ⟨y, fun ε p => have ⟨_, ⟨_, h, e⟩, d⟩ := Metric.mem_closure_iff.1 h ε p; h.change o o le_rfl (e ▸ (excess_le_dist₂ ..).trans_lt d), rfl⟩
  · exact ⟨fun _ => ⊥, fun ε p => .of_forall fun i => .of_forall fun β => ⟨⊥, by simp [Vars.share_of_le, p.le]⟩, by simp⟩
  · rintro _ _ ⟨y, h, rfl⟩ ⟨z, k, rfl⟩
    refine ⟨_, fun ε p => ?_, ultralimit_sup y z⟩
    filter_upwards [h _ (half_pos p), k _ (half_pos p)] with i h k
    filter_upwards [h, k] with β h k using add_halves ε ▸ h.sup k
  · exact fun ⟨_, y, b, h, q, n, e⟩ => ⟨y, h.mono q o n le_rfl, e⟩

theorem exists_lies (q : On R.sitesᶜ A) : ∃ y a, R.Lies (fun _ => thins G ι) y a ∧ (∀ i, On R.sitesᶜ (a i)) ∧ ulim X.𝒰 a = A ∧ ulim X.𝒰 y = R.Γ A := by
  obtain ⟨a, _, o, rfl⟩ := exists_ultralimit_on q
  obtain ⟨y, _, e⟩ := exists_ultralimit_eq (R.Γ (ulim X.𝒰 a))
  exact ⟨y, a, (R.le_sections o).1 e.le, o, rfl, e⟩

end

variable {β : ℕ → ι → Cell G}

variable (β) in
structure Jets (y a : X.Seq κ) : Prop where
  const (i : ℕ) : (X.vars i).const (y i)
  le (i : ℕ) : y i ≤ (R.tuple i).space.pow κ
  tendsto : Tendsto (fun i => (X.vars i).share (R.tuple i) (β i) (y i) (a i)) X.𝒰 (𝓝 0)

variable {R} in
theorem Jets.le_Γ' (h : R.Jets β y a) (o : ∀ i, On R.sitesᶜ (a i)) : ulim X.𝒰 y ≤ R.Γ' β (ulim X.𝒰 a) :=
  (R.le_sections o).2 fun _ p => (h.tendsto.eventually_le_const p).mono fun i k => ⟨_, h.const i, h.le i, by simpa⟩

theorem exists_jets' (o : ∀ i, On R.sitesᶜ (a i)) (β) : ∃ y, R.Jets β y a ∧ ulim X.𝒰 y = R.Γ' β (ulim X.𝒰 a) := by
  obtain ⟨z, _, e⟩ := exists_ultralimit_eq (R.Γ' β (ulim X.𝒰 a))
  have (i : ℕ) : Nonempty {B : (X.E i).Sub κ // (X.vars i).const B ∧ B ≤ (R.tuple i).space.pow κ} := ⟨⊥, by simp⟩
  obtain ⟨y, h⟩ := exists_diagonal_pos (l := (X.𝒰 : Filter ℕ)) (A := fun i => {B : (X.E i).Sub κ // (X.vars i).const B ∧ B ≤ (R.tuple i).space.pow κ})
    (p := fun ε i B => exc (z i) B + (X.vars i).share (R.tuple i) (β i) B (a i) ≤ ε)
    (fun ε p => ((R.le_sections o).1 e.le ε p).mono fun i ⟨B, c, l, h⟩ => ⟨⟨B, c, l⟩, h⟩) fun _ l h => h.trans l
  have j : R.Jets β (y · |>.1) a := ⟨fun i => (y i).2.1, fun i => (y i).2.2, tendsto_zero (fun _ => Vars.share_nonneg ..) fun ε p =>
    (h ε p).mono fun _ h => le_of_add_le_of_nonneg_right h (exc_nonneg ..)⟩
  exact ⟨_, j, (j.le_Γ' o).antisymm (e ▸ ultralimit_le_iff.2 (tendsto_zero (fun _ => exc_nonneg ..) fun ε p =>
    (h ε p).mono fun _ h => le_of_add_le_of_nonneg_left h (Vars.share_nonneg ..)))⟩

section
variable (ho : On R.sitesᶜ A)
include ho

theorem le_Γ : Y ≤ R.Γ A ↔ ∀ᶠ β in X.thin, Y ≤ R.Γ' β A := by
  obtain ⟨a, _, o, rfl⟩ := exists_ultralimit_on ho
  obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y
  simp only [R.le_sections o, Lies, X.eventually_thin, eventually_pure]
  exact ⟨fun h => eventually_pos h fun l h => h.mono fun _ h => h.mono l, fun h ε p => h.mono fun _ h => h ε p⟩

theorem const_Γ' (β) : X.const (R.Γ' β A) ∧ R.Γ' β A ≤ R.space.pow κ := by
  obtain ⟨a, _, o, rfl⟩ := exists_ultralimit_on ho
  obtain ⟨y, j, e⟩ := R.exists_jets' o β
  rw [← e, space, ← ultralimit_pow]
  exact ⟨SubField.uprod_ultralimit (.of_forall j.const), ultralimit_mono₄ (.of_forall j.le)⟩

theorem Γ_le : R.Γ A ≤ R.space.pow κ := have ⟨β, h⟩ := ((R.le_Γ ho).1 le_rfl).exists; h.trans (R.const_Γ' ho β).2

theorem const_Γ : X.const (R.Γ A) := by
  rw [show R.Γ A = ⨅ β : {β // R.Γ A ≤ R.Γ' β A}, R.Γ' β.1 A from
    (le_iInf fun β : {β // R.Γ A ≤ R.Γ' β A} => β.2).antisymm ((R.le_Γ ho).2 (((R.le_Γ ho).1 le_rfl).mono fun β h => iInf_le_of_le ⟨β, h⟩ le_rfl))]
  exact X.const.closed.iInf_mem fun _ => (R.const_Γ' ho _).1

theorem eventually_Γ' (hf : X.field A) : ∀ᶠ β in X.thin, R.Γ' β A = R.Γ A := by
  have h : ∀ᶠ γ in X.thin, ∀ᶠ β in X.thin, R.Γ' β A ≤ R.Γ' γ A := by
    obtain ⟨a, _, f, o, rfl⟩ := exists_ultralimit_mem_on hf ho
    filter_upwards [X.eventually_thin.1 (.of_forall fun i => (X.vars i).share_thin (R.mem i) (f i) (off (o i)) (Nat.one_div_pos_of_nat (n := i)))] with γ h
    filter_upwards [X.eventually_thin.1 h] with β h
    obtain ⟨y, j, e⟩ := R.exists_jets' o β
    refine e ▸ Jets.le_Γ' ⟨j.const, j.le, squeeze_zero' (.of_forall fun _ => Vars.share_nonneg ..) (h.mono fun i h => h _ (j.const i) (j.le i)) ?_⟩ o
    simpa using j.tendsto.add (((tendsto_one_div_add_atTop_nhds_zero_nat.mono_left X.free).const_mul (Fintype.card ι : ℝ)).mul R.tendsto_unit)
  let s := {γ // ∀ᶠ β in X.thin, R.Γ' β A ≤ R.Γ' γ A}
  have k : ∀ᶠ β in X.thin, R.Γ' β A ≤ ⨅ γ : s, R.Γ' γ A := by
    refine iInf_of_closed (p := fun Y => ∀ᶠ β in X.thin, R.Γ' β A ≤ Y) (IsSeqClosed.isClosed fun Y _ h t => ?_) (by simp)
      (fun _ _ h k => (h.and k).mono fun _ => le_inf_iff.2) Subtype.prop
    exact (eventually_countable_forall.2 fun n => (h n).out).mono fun _ => ge_of_tendsto' t
  filter_upwards [k, (R.le_Γ ho).1 le_rfl] with β k
  exact (k.trans ((R.le_Γ ho).2 (h.mono fun γ h => iInf_le_of_le ⟨γ, h⟩ le_rfl))).antisymm

theorem Γ_inf (hq : On R.sitesᶜ A') : R.Γ (A ⊓ A') = R.Γ A ⊓ R.Γ A' := by
  refine (le_inf (R.sections_mono inf_le_left) (R.sections_mono inf_le_right)).antisymm ?_
  obtain ⟨y, a, h, o, rfl, e⟩ := R.exists_lies ho
  obtain ⟨z, b, k, q, rfl, f⟩ := R.exists_lies hq
  rw [← e, ← f, ← ultralimit_inf, ← ultralimit_inf, R.le_sections fun i => Class.inf _ (o i) (q i)]
  intro ε p
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with i h k
  filter_upwards [h, k] with β h k using add_halves ε ▸ h.inf k (off (o i)) (off (q i))

theorem Γ_comap (f : Mat μ κ) : R.Γ (A.comap f) = (R.Γ A).comap f ⊓ R.space.pow μ := by
  suffices ∀ Y ≤ R.space.pow μ, Y ≤ R.Γ (A.comap f) ↔ Y.map f ≤ R.Γ A from
    have l := R.Γ_le (A := A.comap f) (by in_class)
    (le_inf (map_le_iff.1 ((this _ l).1 le_rfl)) l).antisymm ((this _ inf_le_right).2 (map_le_iff.2 inf_le_left))
  intro Y k
  rw [space, ← ultralimit_pow] at k
  obtain ⟨y, _, l, rfl⟩ := exists_ultralimit_le k
  obtain ⟨a, _, o, rfl⟩ := exists_ultralimit_on ho
  rw [← ultralimit_comap, ← ultralimit_map₂, R.le_sections o, R.le_sections fun i => Class.comap _ (o i)]
  refine forall₂_congr fun ε _ => eventually_congr (.of_forall fun i => eventually_congr (.of_forall fun β => ?_))
  simpa using Vars.near_preimage (f := .ofMat f) (β := β) (ε := ε) (R.const_tuple i) (by simp) (Class.HasMap.ofMat f) (off (o i)) (l i)

theorem inf_le_Γ (hc : X.const A) : A ⊓ R.space.pow κ ≤ R.Γ A := by
  refine (R.le_Γ ho).2 (.of_forall fun β => ?_)
  obtain ⟨a, _, c, o, rfl⟩ := exists_ultralimit_mem_on hc ho
  rw [space, ← ultralimit_pow, ← ultralimit_inf]
  exact Jets.le_Γ' ⟨fun i => Class.inf _ (c i) (Class.pow _ (R.const_tuple i)), fun _ => inf_le_right,
    tendsto_const_nhds.congr fun i => (Vars.share_of_le _ _ _ (le_sup_of_le_left inf_le_left)).symm⟩ o

theorem Γ_preimage {f : X.Big.Map μ κ} (c : X.const f.graph) (q : On R.sitesᶜ f.graph) : R.Γ (f.preimage A) = f.preimage (R.Γ A) ⊓ R.space.pow μ := by
  have p : On R.sitesᶜ (f.preimage A) := Class.HasMap.preimage q ho
  have e := congrArg R.Γ (show f.graph ⊓ (f.preimage A).comap .fst = f.graph ⊓ A.comap .snd from rel_ext (by simp +contextual))
  rw [R.Γ_inf q (by in_class), R.Γ_inf q (by in_class), R.Γ_comap ho, R.Γ_comap p] at e
  rw [← inf_eq_left.2 (R.Γ_le p)]
  refine Lin.Sub.ext fun x => and_congr_left fun m => ?_
  have n : Sum.elim x (f x) ∈ R.space.pow _ :=
    mem_pow.2 (Sum.rec (mem_pow.1 m) (mem_pow.1 (Lin.Map.image_le_iff.1 (image_pow_le (On.indep_compl R.on_space q).symm) m |> Lin.Map.mem_preimage.1)) ·)
  simpa [n, R.inf_le_Γ q c ⟨Lin.Map.rel_graph.2 rfl, n⟩] using congr(Sum.elim x (f x) ∈ $e)

theorem map_Γ_le (f : Mat κ μ) : (R.Γ A).map f ≤ R.Γ (A.map f) :=
  map_le_iff.2 ((R.sections_mono (map_le_iff.1 le_rfl)).trans ((R.Γ_comap (Class.map _ ho) f).trans_le inf_le_left))

end

theorem eventually_jets (o : ∀ i, On R.sitesᶜ (a i)) (c : ∀ i, (X.vars i).const (z i)) (l : ulim X.𝒰 z ≤ R.Γ (ulim X.𝒰 a)) :
    ∀ᶠ β in X.thin, ∃ y ≤ z, R.Jets β y a ∧ ulim X.𝒰 y = ulim X.𝒰 z := by
  filter_upwards [(R.le_Γ (on_ultralimit (.of_forall o))).1 l] with β l
  obtain ⟨y, j, e⟩ := R.exists_jets' o β
  exact ⟨fun i => y i ⊓ z i, fun _ => inf_le_right, ⟨fun i => Class.inf _ (j.const i) (c i), fun i => inf_le_of_left_le (j.le i),
    squeeze_zero (fun _ => Vars.share_nonneg ..) (fun i => Vars.share_mono _ _ _ inf_le_left le_rfl) j.tendsto⟩, by simpa [e]⟩

theorem Γ_move (g) (A : X.Big.Sub κ) : (R.move g).Γ (perm g A) = perm g (R.Γ A) := by
  suffices ∀ (R : X.Root) g (A : X.Big.Sub κ), perm g (R.Γ A) ≤ (R.move g).Γ (perm g A) from
    le_antisymm (by simpa using (perm g).mono (this (R.move g) g⁻¹ (perm g A))) (this ..)
  intro R g A
  rw [← (perm g⁻¹).le_iff, perm_inv_perm]
  refine sSup_le fun Y ⟨y, a, h, o, l, e⟩ => ?_
  rw [← (perm g).le_iff, perm_perm_inv]
  exact le_sSup ⟨_, _, fun ε p => (h ε p).mono fun _ h => h.mono fun _ h => h.move g,
    fun i => by simpa only [move_sites, ← g.image_compl] using On.image (o i) g, by simpa, by simpa⟩

theorem on_Γ {U} (o : On U A) : On (R.sites ∪ U) (R.Γ A) :=
  have ⟨W, l, c, h⟩ := o
  ⟨_, Set.union_subset_union_right _ l, R.countable.union c, fun g k => by rw [← Γ_move, R.move_eq fun s m => k s (.inl m), h g fun s m => k s (.inr m)]⟩

theorem excess_sections_ultralimit_le {V e : ℝ} (ho : On R.sitesᶜ A) (q : ∀ i, On R.sitesᶜ (a i)) (p : 0 ≤ V)
    (h : ∀ᶠ i in X.𝒰, ∀ᶠ β in thins G ι, (X.vars i).Sees (R.tuple i) β (R.tuple i).space (a i) (z i) V e) :
    exc (R.Γ A) (ulim X.𝒰 z) ≤ V * (exc A (ulim X.𝒰 a) * R.unit + e) := by
  obtain ⟨β, h, l⟩ := ((X.eventually_thin.1 h).and ((R.le_Γ ho).1 le_rfl)).exists
  obtain ⟨b, _, o, rfl⟩ := exists_ultralimit_on ho
  obtain ⟨y, j, k⟩ := R.exists_jets' o β
  grw [l, ← k, ← zero_add (_ * R.unit)]
  refine le_of_tendsto_of_tendsto (tendsto_exc_ultralimit ..) (((j.tendsto.add ((tendsto_exc_ultralimit ..).mul R.tendsto_unit)).add_const e).const_mul V) ?_
  filter_upwards [h] with i h
  grw [h _ (j.const i) (j.le i), Vars.share_le_add _ _ (off (o i)) (off (q i)) (j.le i)]

end Root
end Stage
end SteinbergForms.Twigs
