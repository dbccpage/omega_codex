import Gln.GaussianModel.SteinbergRankThree.Labels.Formulas.Basic
import Gln.GaussianModel.SteinbergRankThree.Labels.Formulas.GenericFilter
import Gln.GaussianModel.MaassForms.RichFields.Mixture

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Half Filter Topology Lin.Sub

variable [Datum] {σ : Scale} {α κ κ' P Q : Type} [Finite κ] [Finite κ'] [Leaf P] [Leaf Q] {K : Lin} [Tensor K] [AdicAction σ K]
  {S T : Set Site} {φ : Q → P} {A B : P → K.Sub κ} {A' : P → K.Sub κ'} {ε : ℝ}

structure FunClass (p : ∀ {κ : Type} [Finite κ], (P → K.Sub κ) → Prop) : Prop where
  top {κ : Type} [Finite κ] : p fun _ => (⊤ : K.Sub κ)
  inf {κ : Type} [Finite κ] {A B : P → K.Sub κ} : p A → p B → p fun z => A z ⊓ B z
  map {κ κ' : Type} [Finite κ] [Finite κ'] {A : P → K.Sub κ} (f : Mat κ κ') : p A → p fun z => (A z).map f
  comap {κ κ' : Type} [Finite κ] [Finite κ'] {A : P → K.Sub κ} (f : Mat κ' κ) : p A → p fun z => (A z).comap f

namespace FunClass
variable {p : ∀ {κ : Type} [Finite κ], (P → K.Sub κ) → Prop} (c : FunClass @p)
include c

theorem sup (a : p A) (b : p B) : p fun z => A z ⊔ B z := by
  simp only [Lin.Sub.sup_eq_map]; exact c.map _ (c.inf (c.comap _ a) (c.comap _ b))

theorem relImage {X : P → K.Sub (κ ⊕ κ')} (x : p X) (a : p A) : p fun z => (X z).relImage (A z) := c.map _ (c.inf (c.comap _ a) x)

theorem finsetInf {s : Finset α} {A : α → P → K.Sub κ} (h : ∀ a ∈ s, p (A a)) : p fun z => s.inf (A · z) := by
  simp only [← Finset.inf_apply]; exact Finset.inf_induction (p := p) (f := A) c.top (fun _ a _ => c.inf a) h

theorem finsetSup {s : Finset α} {A : α → P → K.Sub κ} (h : ∀ a ∈ s, p (A a)) : p fun z => s.sup (A · z) := by
  induction s using Finset.cons_induction with
  | empty => simpa using c.map (0 : Mat κ κ) c.top
  | cons a s _ k => rw [Finset.forall_mem_cons] at h; simpa using c.sup h.1 (k h.2)

end FunClass

def Problem.Gives (p : Problem σ P) (A : P → K.Sub κ) : Prop :=
  ∃ e : Expr (On (L := K) (↑p.chart.sites)ᶜ) (fun _ : p.Index => Unit ⊕ Unit) κ,
    ∀ z, (e.eval (.id _) fun j => (ordMap K p.chart (p.mat j z)).graph) = A z

namespace Problem.Gives
variable {p : Problem σ P}

theorem const {X : K.Sub κ} (h : On (↑p.chart.sites)ᶜ X) : p.Gives fun _ => X := (Expr.exists_const _ h).imp fun _ h _ => by exact h _ _

theorem graph (j) : p.Gives fun z => (ordMap K p.chart (p.mat j z)).graph := (Expr.exists_gen _ (fun _ => Unit ⊕ Unit) j).imp fun _ h _ => by exact h _ _

theorem inf : p.Gives A → p.Gives B → p.Gives fun z => A z ⊓ B z
  | ⟨e, a⟩, ⟨e', b⟩ => (e.exists_inf e').imp fun _ h z => by rw [h, a, b]

theorem map (a : p.Gives A) (f : Mat κ κ') : p.Gives fun z => (A z).map f := let ⟨e, a⟩ := a; (e.exists_map f).imp fun _ h z => by rw [h, a]
theorem comap (a : p.Gives A) (f : Mat κ' κ) : p.Gives fun z => (A z).comap f := let ⟨e, a⟩ := a; (e.exists_comap f).imp fun _ h z => by rw [h, a]
theorem funClass : FunClass (K := K) fun A => p.Gives A := ⟨const (Class.top _), inf, fun f a => a.map f, fun f a => a.comap f⟩
theorem sup (a : p.Gives A) (b : p.Gives B) : p.Gives fun z => A z ⊔ B z := funClass.sup a b
theorem relImage {X : P → K.Sub (κ ⊕ κ')} (x : p.Gives X) (a : p.Gives A) : p.Gives fun z => (X z).relImage (A z) := funClass.relImage x a
theorem image {f : P → K.Map κ κ'} (x : p.Gives fun z => (f z).graph) (a : p.Gives A) : p.Gives fun z => (f z).image (A z) := x.relImage a

theorem preimage {f : P → K.Map κ' κ} (x : p.Gives fun z => (f z).graph) (a : p.Gives A) : p.Gives fun z => (f z).preimage (A z) :=
  ((a.comap _).inf x).map _

theorem finsetInf {s : Finset α} {A : α → P → K.Sub κ} (h : ∀ a ∈ s, p.Gives (A a)) : p.Gives fun z => s.inf (A · z) := funClass.finsetInf h
theorem finsetSup {s : Finset α} {A : α → P → K.Sub κ} (h : ∀ a ∈ s, p.Gives (A a)) : p.Gives fun z => s.sup (A · z) := funClass.finsetSup h

theorem solutions (j₀ : p.Index) (s : Finset α) (j : α → p.Index) {X : α → K.Sub Unit} (h : ∀ a ∈ s, On (↑p.chart.sites)ᶜ (X a)) :
    p.Gives fun z => (ordMap K p.chart (p.mat j₀ z)).image (s.inf fun a => (ordMap K p.chart (p.mat (j a) z)).preimage (X a)) :=
  (graph j₀).image (finsetInf fun a m => (graph _).preimage (const (h a m)))

theorem exists_formula (h : p.Gives A) (e : ordMap K p.chart (fun _ => 1) = 1) :
    ∃ F : Formula κ P K, F.chart.sites = p.chart.sites ∧ ∀ z, F.value z = A z := let ⟨x, h⟩ := h; ⟨⟨p, e, x⟩, rfl, h⟩

end Problem.Gives

theorem Formula.dist_move (F : Formula κ P K) {g : Equiv.Perm Site} (f : ∀ s ∈ S, g s = s) {X : K.Sub κ} (o : On S X) (z) :
    dist ((F.move g).value z) X = dist (F.value z) X := by rw [← (perm g).dist_eq (F.value z), On.fixed o f, value_move]

namespace IsSlow

theorem exists_on (h : IsSlow A) : ∃ S : Set Site, S.Countable ∧ ∀ z, On S (A z) := by
  choose F _ d using fun n : ℕ × ℕ => h ∅ Set.countable_empty n.1 (1 / (n.2 + 1)) (by positivity)
  choose S c w using fun n => (F n).exists_within
  refine ⟨_, Set.countable_iUnion c, fun z => ?_⟩
  obtain ⟨ρ, m⟩ := exists_region z
  exact On.of_tendsto (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => d (ρ, n) z m)
    tendsto_one_div_add_atTop_nhds_zero_nat)) (.of_forall fun n => On.mono ((w _).on_value z) (Set.subset_iUnion S _))

theorem exists_within (h : IsSlow A) (s : S.Countable) (t : T.Countable) (o : ∀ z, On Tᶜ (A z)) (ρ) (p : 0 < ε) :
    ∃ F : Formula κ P K, Disjoint S F.chart.sites ∧ F.Within Tᶜ ∧ ∀ z ∈ region P ρ, dist (F.value z) (A z) ≤ ε := by
  obtain ⟨⟨U, u, a⟩, F, d, l⟩ := And.intro h.exists_on (h _ (s.union t) ρ ε p)
  obtain ⟨W, c, w⟩ := F.exists_within
  rw [Set.disjoint_union_left] at d
  obtain ⟨g, f, k⟩ := exists_perm_disjoint (S := U ∩ Tᶜ ∪ F.chart.sites) ((u.mono Set.inter_subset_left).union (Finset.countable_toSet _)) c t
    (.union_right (disjoint_compl_right.inter_right' _) d.2)
  refine ⟨F.move g, ?_, (w.move g).mono k.subset_compl_left, fun z m => ?_⟩
  · rw [Formula.sites_move, Finset.coe_image, Site.image_of_fix fun s m => f s (.inr m)]; exact d.1
  · exact (F.dist_move f (On.inl (On.inter (a z) (o z))) z).trans_le (l z m)

theorem of_on (s : S.Countable) (o : ∀ z, On S (A z))
    (h : ∀ ρ, ∀ ε > 0, ∃ F : Formula κ P K, Disjoint S F.chart.sites ∧ ∀ z ∈ region P ρ, dist (F.value z) (A z) ≤ ε) : IsSlow A := fun T t ρ ε p =>
  let ⟨F, d, l⟩ := h ρ ε p
  let ⟨g, f, k⟩ := exists_copy s (Finset.countable_toSet _) t d
  ⟨F.move g, by rwa [Formula.sites_move, Finset.coe_image], fun z m => (F.dist_move f (o z) z).trans_le (l z m)⟩

theorem of_near (h : ∀ ρ, ∀ ε > 0, ∃ B, IsSlow B ∧ ∀ z ∈ region P ρ, dist (B z) (A z) ≤ ε) : IsSlow A := fun S s ρ ε p =>
  let ⟨B, b, k⟩ := h ρ _ (half_pos p)
  let ⟨F, d, l⟩ := b S s ρ _ (half_pos p)
  ⟨F, d, fun z m => by grw [dist_triangle _ (B z), k z m, l z m, add_halves]⟩

theorem const (X : K.Sub κ) : IsSlow fun _ : P => X := fun _ _ _ _ p => ⟨.const P X, by simp, by simp [p.le]⟩

theorem relImage_const (a : IsSlow A) {X : K.Sub (κ ⊕ κ')} (h : ∀ S, On S X) : IsSlow fun z => X.relImage (A z) := fun S s ρ ε p =>
  let ⟨F, d, l⟩ := a S s ρ ε p
  ⟨F.relImage (h _), d, fun z m => by grw [Formula.value_relImage, dist_relImage, l z m]; simp⟩

theorem map (a : IsSlow A) (f : Mat κ κ') : IsSlow fun z => (A z).map f := by simpa using a.relImage_const (X := relOfMat f) fun _ => Class.relOfMat _

theorem comap (a : IsSlow A) (f : Mat κ' κ) : IsSlow fun z => (A z).comap f := by
  simpa using a.relImage_const (X := (relOfMat f).relSymm) fun _ => Class.relSymm _ (Class.relOfMat _)

theorem prod (a : IsSlow A) (b : IsSlow A') : IsSlow fun z => (A z).prod (A' z) := fun S s ρ ε p => by
  obtain ⟨U, u, o⟩ := b.exists_on
  obtain ⟨F, d, l⟩ := a _ (s.union u) ρ _ (half_pos p)
  obtain ⟨W, c, w⟩ := F.exists_within
  rw [Set.disjoint_union_left] at d
  obtain ⟨G, e, w', k⟩ := b.exists_within (s.union c) F.chart.sites.countable_toSet (fun z => On.compl (o z) d.2.symm) ρ (half_pos p)
  rw [Set.disjoint_union_left] at e
  exact ⟨F.prod G ⟨w.mono e.2.subset_compl_right, w'⟩, by simp [d.1, e.1], fun z m => by grw [Formula.value_prod, dist_prod, l z m, k z m, add_halves]⟩

theorem inf (a : IsSlow A) (b : IsSlow B) : IsSlow fun z => A z ⊓ B z := by simpa only [← inf_eq_comap] using (a.prod b).comap (κ' := κ) (.pair 1 1)
theorem funClass : FunClass (P := P) (K := K) fun A => IsSlow A := ⟨const ⊤, inf, fun f a => a.map f, fun f a => a.comap f⟩
theorem sup (a : IsSlow A) (b : IsSlow B) : IsSlow fun z => A z ⊔ B z := funClass.sup a b
theorem relImage {X : P → K.Sub (κ ⊕ κ')} (x : IsSlow X) (a : IsSlow A) : IsSlow fun z => (X z).relImage (A z) := funClass.relImage x a
theorem finsetInf {s : Finset α} {A : α → P → K.Sub κ} (h : ∀ a ∈ s, IsSlow (A a)) : IsSlow fun z => s.inf (A · z) := funClass.finsetInf h
theorem finsetSup {s : Finset α} {A : α → P → K.Sub κ} (h : ∀ a ∈ s, IsSlow (A a)) : IsSlow fun z => s.sup (A · z) := funClass.finsetSup h
theorem pi [Finite α] {A : α → P → K.Sub κ} (h : ∀ a, IsSlow (A a)) : IsSlow fun z => pi (A · z) := finsetInf fun a _ => (h a).comap _

theorem eval {C : Class K} {G : Type*} {τ : G → Type} [∀ g, Finite (τ g)] (e : Expr C τ κ) (c : PHom C K) {A : ∀ g, P → K.Sub (τ g)}
    (h : ∀ g, IsSlow (A g)) : IsSlow fun z => e.eval c (A · z) := (const _).relImage (finsetInf fun _ _ => (h _).comap _)

theorem mix [Fintype α] (q : Partition K α) {A : α → P → K.Sub κ} (h : ∀ a, IsSlow (A a)) : IsSlow fun z => q.mix (A · z) :=
  finsetSup fun a _ => (h a).inf (const _)

theorem perm (a : IsSlow A) (g) : IsSlow fun z => perm g (A z) := fun S s ρ ε p =>
  let ⟨F, d, l⟩ := a _ (s.preimage g.injective) ρ ε p
  ⟨F.move g, by rwa [Formula.sites_move, Finset.coe_image, Set.disjoint_image_right], by simpa using l⟩

theorem comp (a : IsSlow A) (h : IsProjection φ) : IsSlow fun z => A (φ z) := fun S s ρ ε p =>
  let ⟨r, k⟩ := exists_mapsTo_region h.isFn.choose_spec ρ
  let ⟨F, d, l⟩ := a S s r ε p
  ⟨F.comp h, d, fun z m => l _ (k z m)⟩

theorem exists_swap [IsRich K] (a : IsSlow A) {g : Equiv.Perm Site} (s : S.Countable) (f : ∀ s ∈ S, g s = s) (ρ) (p : 0 < ε) :
    ∃ Θ, On Sᶜ Θ ∧ IsPacking Θ ∧ ∀ z ∈ region P ρ, dist (turn Θ (A z)) (GaussianFoundations.perm g (A z)) ≤ ε := by
  obtain ⟨U, u, o⟩ := a.exists_on
  have c := s.union u
  obtain ⟨F, d, l⟩ := a _ (c.union (c.image g)) ρ (ε / 3) (by positivity)
  rw [Set.disjoint_union_left] at d
  obtain ⟨k, e, e'⟩ := Site.exists_glue₂ c F.chart.sites.countable_toSet g 1 d.1 (by simpa only [Equiv.Perm.coe_one, Set.image_id] using d.2)
  obtain ⟨Θ, -, off, t, n⟩ := (rich_top (Ω := K)).swaps k _ (s.union F.chart.sites.countable_toSet)
    (fun x m => m.elim (fun m => (e x (.inl m)).trans (f x m)) (e' x)) (X := F.expr.K) trivial (ε / 3) (by positivity)
  refine ⟨Θ, On.mono off (by simp), t, fun z m => ?_⟩
  have near : dist (turnEmb t (F.value z)) (GaussianFoundations.perm k (F.value z)) ≤ ε / 3 := by
    have w : On F.chart.sites (sigma fun a => (ordMap K F.chart (F.mat (F.expr.g a) z)).graph) := Class.sigma _ fun _ => on_ordMap ..
    rw [Formula.value, Expr.eval, Hom.map_relImage, Hom.map_relImage, On.fixed w e', turnEmb_of_indep t (On.indep_compl (On.inr w) off)]
    grw [dist_relImage]; simpa [Maass.turnEmb_apply] using n.le
  rw [← Maass.turnEmb_apply t, ← On.congr (On.inr (o z)) e]
  grw [dist_triangle4 _ (turnEmb t (F.value z)) (GaussianFoundations.perm k (F.value z)), near, Emb.dist_eq, Emb.dist_eq, dist_comm, l z m]; linarith

end IsSlow
end SteinbergRankThree
