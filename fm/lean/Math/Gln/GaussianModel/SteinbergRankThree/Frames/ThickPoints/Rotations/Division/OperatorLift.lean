import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Frame
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields

noncomputable section

namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Filter Function Set MulOpposite
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {R : Set Site} {c : Bop K}

namespace Label.Source
variable {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureTheory.MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  {L : Label K P Γ H} {j : Cocycle σ P Γ} (T : L.Source j)

def recode (c : Bop K) : L.End := T.decode ∘ₗ (c • T.code)

theorem recode_apply (c s) : T.recode c s = op (T.code s) • op c • T.sec := mul_smul (op (T.code s)) (op c) _

theorem recode_mem (c s) : T.recode c s ∈ L.sections j := Submodule.smul_mem _ _ T.sec_mem

theorem code_recode (e : T.proj * c * T.proj = c * T.proj) {s} (m : s ∈ L.sections j) : T.code (T.recode c s) = c * T.code s := by
  rw [recode_apply, map_smul, map_smul, ← T.proj_mul_code m]
  exact (mul_assoc ..).symm.trans ((congrArg (· * T.code s) e).trans (mul_assoc ..))

theorem exists_solution_off (r : R.Countable) (d : Disjoint T.sites R) {κ : Type} {Φ : κ → L.End} {u : κ → L.Fun}
    (o : ∀ k z, (Φ k T.sec z).On T.sites) (o' : ∀ k z, (u k z).On T.sites) (h : ∃ s ∈ L.sections j, ∀ k, Φ k s = u k) :
    ∃ c : Bop K, c.On Rᶜ ∧ T.proj * c = c ∧ ∀ k, Φ k (op c • T.sec) = u k := by
  obtain ⟨s, m, h⟩ := h
  obtain ⟨g, S, f, -, -, a, b⟩ := exists_perm_fresh T.countable r (Bop.val (T.code s)).graph
  refine ⟨g • T.code s, ?_, ?_, fun k => Jets.Fun.ext fun z => ?_⟩
  · rw [Bop.On, Bop.val_perm, ← Hom.map_graph]; exact On.mono b (union_subset d.subset_compl_right a.subset_compl_left)
  · rw [← T.on_proj.fixed f, ← smul_mul', T.proj_mul_code m]
  · rw [← (o' k z).fixed f, ← h]
    conv_rhs => rw [← T.code_smul_sec m]
    simp [(o k z).fixed f]

theorem sub_map_recode (e : T.proj * c * T.proj = c * T.proj) (A : L.Sub) :
    T.sub ((L.sections j ⊓ A).map (T.recode c)) = (Bop.val c).image (T.sub A) := by
  have k := T.sub_map T (Φ := .id) T.sec_mem (inf_le_left (b := A))
  rw [Submodule.map_id, sub_sections_inf] at k
  rw [T.sub_map T (T.recode_mem _ _) inf_le_left, T.code_recode e T.sec_mem, sub_sections_inf, map_mul]
  exact (Lin.Map.image_comp _ _ _).trans (congrArg _ k.symm)

theorem sub_comap_recode (e : T.proj * c * T.proj = c * T.proj) (A : L.Sub) :
    T.sub (A.comap (T.recode c)) = T.space ⊓ (Bop.val c).preimage (T.sub A) := by
  rw [T.sub_comap T (T.recode_mem _ _), T.code_recode e T.sec_mem]
  ext x; simp only [Lin.Sub.mem_inf, Lin.Map.mem_preimage, and_congr_right_iff]
  intro m
  obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 m
  change Bop.val (c * T.proj * T.proj) y ∈ _ ↔ Bop.val (c * T.proj) y ∈ _
  rw [mul_assoc, proj_mul_proj]

end Label.Source

variable (K) in
theorem exists_onto_sparse (N : ℕ) : ∃ (B : ℝ≥0) (C : ℝ), ∀ (F : Framing K) {t A z}, z ∈ region Hs N → C * t ≤ F.w → Sparse B A →
    ∀ (p : Pieces F.label.window A) (u : Fin p.n → F.label.Fun), ∃ s ∈ F.label.sections (canonical F.w),
      ∀ k, F.label.jetsOn (p.Z k) (unitMat (p.δ k) • z) t s = F.label.jetsOn (p.Z k) (unitMat (p.δ k) • z) t (u k) := by
  obtain ⟨N', C, -, h⟩ := exists_onto_pieces K N
  obtain ⟨B, b⟩ := exists_leafSeparated N N'
  refine ⟨B, C * (18 * (N + 1) * ℓ ^ 0 : ℕ), fun F t A z m w sp p u => ?_⟩
  obtain t₀ | t₀ := le_or_gt t 0
  · exact ⟨0, zero_mem _, by simp [Cuts.jetsOn_of_nonpos t₀]⟩
  obtain ⟨Y, y, sep⟩ := separates_grid (j := 0) (fun _ : Unit => m) 0 (fun _ _ _ => rfl) (by simp)
  obtain ⟨s, a, e⟩ := h F.label (w := F.w) (fun k => (y k).imp_right (.imp fun _ h => ⟨h.1, h.2.2⟩)) sep (by simp) t₀ (by rwa [← mul_assoc]) (b _ sp) p (u ·.1)
  exact ⟨s, a, fun k => e (k, ())⟩

variable {Z Z' : Set G} {z : Hs} {t : ℝ} {A : σ → (Hs → Cl) → Hs → Cl}

namespace Framing
variable (F : Framing K)

structure Onto (Z : Set G) (z : Hs) (t : ℝ) : Prop where
  measurable : MeasurableSet Z
  subset : Z ⊆ F.label.window
  out (u) : ∃ s ∈ F.label.sections (canonical F.w), F.label.jetsOn Z z t s = F.label.jetsOn Z z t u

structure Lifts (Z : Set G) (z : Hs) (t : ℝ) (Φ : F.label.End) (c : Bop K) : Prop where
  proj_mul : F.source.proj * c = c
  jets : F.label.jetsOn Z z t (op c • F.source.sec) = F.label.jetsOn Z z t (Φ F.source.sec)

variable (K) in
theorem exists_onto : ∃ (B : ℝ≥0) (C : ℝ), ∀ (F : Framing K) {Z t u} (z), MeasurableSet Z → Z ⊆ F.label.window → Sparse B (onLeaf u '' Z) →
    C * t ≤ F.w → F.Onto Z z t := by
  obtain ⟨N, r⟩ := exists_smul_point_region
  obtain ⟨B, C, h⟩ := exists_onto_sparse K N
  refine ⟨B, C, fun F Z t u z m l sp w => ⟨m, l, fun s => ?_⟩⟩
  obtain ⟨v, y, a, e⟩ := r (point z)
  obtain ⟨δ, -, rfl⟩ := smul_point_eq_iff.1 (e.trans (one_smul Gt _).symm)
  have sp : Sparse B (onLeaf (toGt δ) '' Z) := (sp.translate 1 ((toGt δ)⁻¹ * u)).mono le_rfl <|
    image_subset_iff.2 fun g k => ⟨g, k, by simp [onLeaf, mul_assoc]⟩
  obtain ⟨s, a, e⟩ := h F a w sp ⟨1, fun _ => δ, fun _ => Z, fun _ => m, fun _ => l, Subsingleton.pairwise, iUnion_const _⟩ fun _ => s
  exact ⟨s, a, e (0 : Fin 1)⟩

theorem on_jetsOn {s : F.label.Fun} (o : ∀ y, (s y).On F.source.sites) (y) : (F.label.jetsOn Z z t s y).On F.source.sites := by
  rw [Cuts.jetsOn_apply, Cuts.only_apply]
  exact ((F.label.on_cut Z).mono F.source.label_subset).mul (Jets.on_app (isOper_taylorPoly (.expo _) _) F.source.chart_subset o y)

variable {F} {Φ : F.label.End}

theorem Onto.exists_off (h : F.Onto Z z t) (r : R.Countable) (d : Disjoint F.source.sites R) {q : F.label.Fun} (o : ∀ y, (q y).On F.source.sites) :
    ∃ c : Bop K, c.On Rᶜ ∧ F.source.proj * c = c ∧ F.label.jetsOn Z z t (op c • F.source.sec) = F.label.jetsOn Z z t q :=
  (F.source.exists_solution_off (κ := Unit) r d (fun _ => F.on_jetsOn F.source.on_sec) (fun _ => F.on_jetsOn o)
    ((h.out _).imp fun _ h => ⟨h.1, fun _ => h.2⟩)).imp fun _ h => ⟨h.1, h.2.1, h.2.2 ()⟩

theorem Onto.exists_lift (h : F.Onto Z z t) (r : R.Countable) (d : Disjoint F.source.sites R) (o : ∀ y, (Φ F.source.sec y).On F.source.sites) :
    ∃ c : Bop K, c.On Rᶜ ∧ F.Lifts Z z t Φ c := (h.exists_off r d o).imp fun _ h => ⟨h.1, h.2.1, h.2.2⟩

theorem Lifts.mono {t'} (h : F.Lifts Z z t Φ c) (m : MeasurableSet Z) (m' : MeasurableSet Z') (a : Z' ⊆ Z) (b : t' ≤ t) : F.Lifts Z' z t' Φ c :=
  ⟨h.1, by rw [← Cuts.jetsOn_jetsOn m' m a b, h.2, Cuts.jetsOn_jetsOn m' m a b]⟩

theorem Lifts.recode (h : F.Lifts Z z t Φ c) {s} (m : s ∈ F.label.sections (canonical F.w)) :
    F.label.jetsOn Z z t (F.source.recode c s) = F.label.jetsOn Z z t (Φ s) := by
  rw [F.source.recode_apply, map_smul, h.2, ← map_smul, ← map_smul, F.source.code_smul_sec m]

end Framing

namespace DisjointFramings
variable {ι : Type} [Fintype ι] [DecidableEq ι] (T : DisjointFramings K ι) {a : ι} {s : T.label.Fun}

theorem slice_factor (m : MeasurableSet Z) (o : IsOper A) (e : T.label.only univ s = s) (y) :
    T.apart.slice a y (T.apart.factor a Z A s) = (T a).label.only Z ((T a).label.app A (T.apart.slice a y s)) := by
  rw [Cuts.only_app _ o, ← T.apart.slice_only a y m e, ← T.apart.slice_app a y o]
  exact congrArg _ (Cuts.only_app _ (o.onFactor (P := fun _ => Hs) (a := a)) _)

variable (o : c.On Rᶜ) (r : ∀ b ≠ a, (T b).source.sites ⊆ R)
include o r

theorem exists_slice_recode (m : s ∈ T.label.sections T.cocycle) (y) : ∃ b : (Bop K)ᵐᵒᵖ,
    T.apart.slice a y s = b • (T a).source.sec ∧ T.apart.slice a y (T.source.recode c s) = b • op c • (T a).source.sec := by
  obtain ⟨b, k, e⟩ : ∃ b : Bop K, b.On R ∧ T.apart.slice a y T.source.sec = op b • (T a).source.sec :=
    ⟨_, (Bop.on_prod_iUnion fun b : {b // b ≠ a} => (T b).source.on_sec _).mono (iUnion_subset fun b => r b b.2),
      T.apart.slice_tensor (Label.Source.separate _ T.disjoint) a y⟩
  let Φ : T.label.Fun →ₗ[(Bop K)ᵐᵒᵖ] _ := T.apart.slice a y
  change Φ _ = _ at e
  refine ⟨op (T.source.code s) * op b, show Φ _ = _ from ?_, show Φ _ = _ from ?_⟩
  · rw [mul_smul, ← e, ← map_smul, T.source.code_smul_sec m]
  · rw [T.source.recode_apply, map_smul, map_smul, e, mul_smul, smul_smul (op c), (o.commute k disjoint_compl_left).op.eq, mul_smul]

theorem proj_mul_mul_proj (e : (T a).source.proj * c = c) : T.source.proj * c * T.source.proj = c * T.source.proj := by
  have p : T.source.proj = _ := (Label.Source.proj_pi _ T.disjoint).trans (Bop.prod_split T.disjoint (fun b => (T b).source.on_proj) a)
  have k := Bop.on_prod_iUnion (F := .univ) fun b : {b // b ≠ a} => (T b).source.on_proj
  generalize (Bop.prod .univ fun b : {b // b ≠ a} => (T b).source.proj) = b at p k
  have l := (T a).source.on_proj.commute k (disjoint_iUnion_right.2 fun b => T.disjoint b.2.symm)
  have i : b * T.source.proj = T.source.proj := by
    conv_rhs => rw [← T.source.proj_mul_proj]
    rw [p]; nth_rw 2 [l.eq]; rw [mul_assoc b, ← mul_assoc _ (T a).source.proj b, ← mul_assoc _ (T a).source.proj b, Label.Source.proj_mul_proj, mul_assoc]
  nth_rw 1 [p]
  rw [mul_assoc _ b, ← (o.commute (k.mono (iUnion_subset fun b => r b b.2)) disjoint_compl_left).eq, ← mul_assoc, e, mul_assoc, i]

variable {T}

theorem _root_.SteinbergRankThree.Lam.Framing.Lifts.slice {Φ} (h : (T a).Lifts Z z t Φ c) (m : s ∈ T.label.sections T.cocycle) (y) :
    (T a).label.jetsOn Z z t (T.apart.slice a y (T.source.recode c s)) = (T a).label.jetsOn Z z t (Φ (T.apart.slice a y s)) := by
  obtain ⟨b, e, e'⟩ := T.exists_slice_recode o r m y
  rw [e, e', map_smul, h.2, map_smul, map_smul]

theorem _root_.SteinbergRankThree.Lam.Framing.Lifts.pointJets_of_slice {Φ} (h : (T a).Lifts Z z t Φ c) (k : MeasurableSet Z) (m : s ∈ T.label.sections T.cocycle)
    {s' : T.label.Fun} (u : T.label.only univ s' = s') (e : ∀ y, T.apart.slice a y s' = Φ (T.apart.slice a y s)) :
    T.label.pointJets a Z z t (T.source.recode c s) = T.label.pointJets a Z z t s' := Jets.Fun.ext fun y => by
  have q {s : T.label.Fun} (u : T.label.only univ s = s) : T.label.pointJets a Z z t s y = (T a).label.jetsOn Z z t (T.apart.slice a y s) (y a) := by
    rw [Cuts.jetsOn_apply, ← T.slice_factor k (isOper_taylorPoly (.expo _) _) u, Apart.slice_apply, update_eq_self]; rfl
  rw [q u, q (Label.mem_sections.1 (T.source.recode_mem _ _)).1, h.slice o r m, e]

theorem _root_.SteinbergRankThree.Lam.Framing.Lifts.pointJets (h : (T a).Lifts Z z t ((T a).label.app A) c) (k : MeasurableSet Z) (p : IsOper A)
    (m : s ∈ T.label.sections T.cocycle) : T.label.pointJets a Z z t (T.source.recode c s) =
      T.label.pointJets a Z z t (T.label.app (fun i => onFactor (P := fun _ => Hs) a (A i)) s) :=
  h.pointJets_of_slice o r k m (by rw [Cuts.only_app _ (p.onFactor (P := fun _ => Hs) (a := a)), (Label.mem_sections.1 m).1]) fun y => T.apart.slice_app a y p s

theorem _root_.SteinbergRankThree.Lam.Framing.Lifts.pointJets_only (h : (T a).Lifts Z z t ((T a).label.only Z' * (T a).label.app A) c) (k : MeasurableSet Z)
    (k' : MeasurableSet Z') (p : IsOper A) (m : s ∈ T.label.sections T.cocycle) : T.label.pointJets a Z z t (T.source.recode c s) =
      T.label.pointJets a Z z t (T.label.only (eval a ⁻¹' Z') (T.label.app (fun i => onFactor (P := fun _ => Hs) a (A i)) s)) :=
  h.pointJets_of_slice o r k m (by rw [Cuts.only_only .univ (measurable_pi_apply a k'), univ_inter]) (T.slice_factor k' p (Label.mem_sections.1 m).1)

end DisjointFramings
end SteinbergRankThree.Lam
