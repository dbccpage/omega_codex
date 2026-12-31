import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.OperatorMatrices
import Gln.GaussianModel.SteinbergForms.Variety.Cell.Basic

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Equiv
open GaussianFoundations.Laurent (Op)
open scoped Pointwise

variable {K : Lin} [Tensor K] {G : DimGroup} {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] {k : SubField K}

omit [Fintype α] in
theorem exists_spares [Countable α] {U : Set Site} {W : α → Set Site} (c : ∀ a, (W a).Countable) (d : Pairwise fun a b => Disjoint (W a) (W b)) (u : U.Countable)
    (o : ∀ a, Disjoint U (W a)) : ∃ Z : α → Set Site, (∀ a, W a ⊆ Z a ∧ (Z a \ W a).Infinite ∧ (Z a).Countable ∧ Disjoint U (Z a)) ∧
      Pairwise fun a b => Disjoint (Z a) (Z b) := by
  obtain ⟨s, i, n⟩ := Site.exists_new (α × ℕ) (u.union (Set.countable_iUnion c))
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at n
  refine ⟨fun a => W a ∪ .range fun k => s (a, k), fun a => ⟨by simp, Set.infinite_of_injective_forall_mem (i.comp (Prod.mk_right_injective a)) (by simp [n]),
    (c a).union (Set.countable_range _), (o a).union_right (by grind)⟩, fun a b k => ?_⟩
  have := d k; grind

variable (K) in
@[ext] structure Gen where
  sites : Set Site
  ops : Set (Op K)
  countable : sites.Countable
  on {x : Op K} : x ∈ ops → On sites x.graph

namespace Gen

instance instOne : One (Gen K) := ⟨∅, {1}, by simp, by simp [Op.graph_one]⟩

instance instMul : Mul (Gen K) := ⟨fun X Y => ⟨X.sites ∪ Y.sites, {z | Disjoint X.sites Y.sites ∧ z ∈ X.ops * Y.ops}, X.countable.union Y.countable,
  fun ⟨_, _, x, _, y, e⟩ => e ▸ op_mul (On.inl (X.on x)) (On.inr (Y.on y))⟩⟩

instance : SMul (Perm Site) (Gen K) :=
  ⟨fun g X => ⟨g '' X.sites, (g • ·) '' X.ops, X.countable.image g, fun ⟨_, x, e⟩ => by simpa [← e] using X.on x⟩⟩

variable {X Y : Gen K} {g : Perm Site} {z : Op K}

@[simp] theorem sites_one : (1 : Gen K).sites = ∅ := rfl
@[simp] theorem ops_one : (1 : Gen K).ops = {1} := rfl
@[simp] theorem sites_mul : (X * Y).sites = X.sites ∪ Y.sites := rfl
@[simp] theorem sites_smul : (g • X).sites = g '' X.sites := rfl
theorem ops_smul : (g • X).ops = (g • ·) '' X.ops := rfl
theorem mem_mul : z ∈ (X * Y).ops ↔ Disjoint X.sites Y.sites ∧ ∃ x ∈ X.ops, ∃ y ∈ Y.ops, x * y = z := .rfl
theorem ops_mul (d : Disjoint X.sites Y.sites) : (X * Y).ops = X.ops * Y.ops := Set.ext fun _ => and_iff_right d

instance : CommMonoid (Gen K) where
  mul_assoc X Y Z := Gen.ext (Set.union_assoc ..) (by ext; simp only [mem_mul, sites_mul, Set.disjoint_union_left, Set.disjoint_union_right]; grind)
  one_mul X := by ext : 2 <;> simp [mem_mul]
  mul_one X := by ext : 2 <;> simp [mem_mul]
  mul_comm X Y := Gen.ext (Set.union_comm ..) <|
    have h (X Y : Gen K) : (X * Y).ops ⊆ (Y * X).ops := fun _ ⟨d, _, x, _, y, e⟩ =>
      ⟨d.symm, _, y, _, x, (commute (X.on x) (On.compl (Y.on y) d)).symm.trans e⟩
    (h X Y).antisymm (h Y X)

instance : MulDistribMulAction (Perm Site) (Gen K) where
  one_smul X := by ext1 <;> simp [ops_smul]
  mul_smul g h X := by ext1 <;> simp [ops_smul, Set.image_image, mul_smul, -Set.image_smul]
  smul_one g := by ext1 <;> simp [ops_smul]
  smul_mul g X Y := Gen.ext (Set.image_union ..) (by
    ext; simp only [ops_smul, mem_mul, sites_smul, Set.disjoint_image_iff g.injective, Set.mem_image]; grind [smul_mul'])

theorem smul_op (h : ∀ s ∈ X.sites, g s = s) (m : z ∈ X.ops) : g • z = z := Op.graph_inj.1 (by simpa using On.fixed (X.on m) h)

theorem smul_eq (h : ∀ s ∈ X.sites, g s = s) : g • X = X := Gen.ext (Site.image_of_fix h) (Set.EqOn.image_eq_self fun _ => smul_op h)

theorem sites_prod {β : Type*} (s : Finset β) (X : β → Gen K) : (∏ a ∈ s, X a).sites = ⋃ a ∈ s, (X a).sites := by
  induction s using Finset.cons_induction <;> simp [*]

end Gen

variable (k) in
structure Length where
  toFun {a b : Type} [Fintype a] [Fintype b] : Matrix a b (Op K) → ℝ
  zero {a b : Type} [Fintype a] [Fintype b] : toFun (0 : Matrix a b _) = 0
  mul_le {a b c : Type} [Fintype a] [Fintype b] [Fintype c] (f : Matrix a b (Op K)) {g : Matrix b c (Op K)} :
    (∀ p q, k (g p q).graph) → toFun (f * g) ≤ toFun f
  submodular {a b c b₀ b₁ b₂ : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype b₀] [Fintype b₁] [Fintype b₂] (f : Matrix a b (Op K))
    (g : Matrix c a (Op K)) {e₀ : b₀ → b} {e₁ : b₁ → b} {e₂ : b₂ → b} : Set.range e₀ ⊆ .range e₁ ∩ .range e₂ → (∀ q, q ∈ Set.range e₁ ∪ .range e₂) →
      toFun (g * f) + toFun (f.submatrix id e₀) ≤ toFun (f.submatrix id e₁) + toFun ((g * f).submatrix id e₂)
  smul {a b : Type} [Fintype a] [Fintype b] (g : Perm Site) (f : Matrix a b (Op K)) : toFun (f.map (g • ·)) = toFun f
  const {a b : Type} [Fintype a] [Fintype b] {f : Matrix a b (Op K)} {c : Op K} {U : Set Site} : k c.graph → On Uᶜ c.graph → (∀ p q, On U (f p q).graph) →
    toFun (f.map (c * ·)) = ‖c‖ * toFun f

instance : CoeFun (Length k) fun _ => ∀ {a b : Type} [Fintype a] [Fintype b], Matrix a b (Op K) → ℝ := ⟨@Length.toFun _ _ _⟩

def Length.IsBoundedAbove (ℓ : Length k) (S : Set (Op K)) (c : ℝ) : Prop := ∀ {κ : Type} [Fintype κ] {y : κ → Op K}, (∀ q, y q ∈ S) → ℓ (row y) ≤ c

variable (G) in
def widthVolume (w : ι → Width) : ℝ := ∏ j, G.vol (w j)

def diff {β W : Type*} [AddCommGroup W] (f : W → ℝ) (v : β → W) (s : Finset β) (w : W) : ℝ := ∑ e ∈ s.powerset, (-1) ^ #e * f (w - ∑ a ∈ e, v a)

@[simp] theorem diff_empty {β W : Type*} [AddCommGroup W] (f : W → ℝ) (v : β → W) (w) : diff f v ∅ w = f w := by simp [diff]

theorem diff_insert {β W : Type*} [DecidableEq β] [AddCommGroup W] (f : W → ℝ) (v : β → W) {s a} (n : a ∉ s) (w) :
    diff f v (insert a s) w = diff f v s w - diff f v s (w - v a) := by
  rw [diff, sum_powerset_insert n, sub_eq_add_neg, diff, diff, ← sum_neg_distrib]
  congr! 2 with e m
  simp [notMem_of_mem_powerset_of_notMem m n, pow_succ, sub_sub]

theorem diff_map {β γ W : Type*} [AddCommGroup W] (f : W → ℝ) (v : γ → W) (e : β ↪ γ) (s w) : diff f v (.map e s) w = diff f (v ∘ e) s w := by
  classical induction s using Finset.induction generalizing w <;> simp [diff_insert, *]

def root (n : ℕ) : ι → Width := fun _ _ => 1 / (n + 1)

omit [Fintype ι] [DecidableEq ι] in
theorem root_pos (n) (j : ι) : (root n j).Pos := fun _ => Nat.one_div_pos_of_nat

omit [Fintype ι] [DecidableEq ι] in
theorem tendsto_root : Tendsto (root : ℕ → ι → Width) atTop (𝓝 0) :=
  tendsto_pi_nhds.2 fun _ => tendsto_pi_nhds.2 fun _ => tendsto_one_div_add_atTop_nhds_zero_nat

variable (K ι) in
structure Stem where
  factor : ι
  width : Width
  gen : Gen K
  unit : Op K

def Stem.wide (t : Stem K ι) : ι → Width := Pi.single t.factor t.width

structure Family (T : Set (Stem K ι)) (t : α → Stem K ι) : Prop where
  mem (a : α) : t a ∈ T
  disjoint : Pairwise fun a b => Disjoint (t a).gen.sites (t b).gen.sites

def IsStar (T : Set (Stem K ι)) (X : Gen K) (w : ι → Width) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (t : α → Stem K ι), Family T t ∧ ∏ a, (t a).gen = X ∧ ∑ a, (t a).wide = w

variable (K G ι) in
structure Base where
  const : SubField K
  rich : const.Rich
  le_old : ⊤ ≤ old const
  len : ℕ → Length const
  twigs : Set (Stem K ι)
  slow : Filter ((ℕ → Op K) → Op K)
  [neBot : slow.NeBot]
  [countableInter : CountableInterFilter slow]
  slow_const (x : Op K) : ∀ᶠ Λ in slow, Λ (fun _ => x) = x
  slow_add (x y : ℕ → Op K) : ∀ᶠ Λ in slow, Λ (x + y) = Λ x + Λ y
  slow_mul (x y : ℕ → Op K) : ∀ᶠ Λ in slow, Λ (x * y) = Λ x * Λ y
  slow_norm {x : ℕ → Op K} {r : ℝ} : Tendsto (‖x ·‖) atTop (𝓝 r) → ∀ᶠ Λ in slow, ‖Λ x‖ = r
  slow_on {x : ℕ → Op K} {U : Set Site} : (∀ᶠ n in atTop, On U (x n).graph) → ∀ᶠ Λ in slow, On U (Λ x).graph
  slow_len {κ : Type} [Fintype κ] {x : κ → ℕ → Op K} {c : ℝ} (m : ℕ) : (∀ᶠ n in atTop, len m (row (x · n)) ≤ c) → ∀ᶠ Λ in slow, len m (row (Λ ∘ x)) ≤ c
  existsMemFactorWidthEq (j : ι) {w : Width} : 0 ≤ w → ∃ t ∈ twigs, t.factor = j ∧ t.width = w
  twig {t : Stem K ι} : t ∈ twigs → 0 ≤ t.width ∧ t.unit ∈ t.gen.ops ∧ ‖t.unit‖ = 1
  smul_mem {t : Stem K ι} (g : Perm Site) : t ∈ twigs → ⟨t.factor, t.width, g • t.gen, g • t.unit⟩ ∈ twigs
  len_le {a b c : Type} [Fintype a] [Fintype b] [Fintype c] {X : Gen K} {w : ι → Width} {x : Matrix a b (Op K)} (n : ℕ) (f : Matrix c a (Op K)) :
    IsStar twigs X w → (∀ p q, x p q ∈ insert 0 X.ops) → len n x ≤ len n (f * x) + widthVolume G (root n + w) * (marking₂ x - marking₂ (f * x))
  vols_le {X : Gen K} {w : ι → Width} (n : ℕ) : IsStar twigs X w →
    ∃ (κ : Type) (_ : Fintype κ) (y : κ → Op K), (∀ q, y q ∈ X.ops) ∧ widthVolume G (root n + w) ≤ len n (row y)
  regular {α : Type} [Fintype α] [DecidableEq α] {t : α → Stem K ι} (n : ℕ) {s u : Finset α} : Family twigs t → s ⊆ u →
    ∃ (κ : Type) (_ : Fintype κ) (y : κ → Op K), (∀ q, ∃ a ∈ s, ∃ z ∈ (∏ b ∈ u.erase a, (t b).gen).ops, (t a).unit * z = y q) ∧
      widthVolume G (root n + ∑ a ∈ u, (t a).wide) - diff (widthVolume G) (t · |>.wide) s (root n + ∑ a ∈ u, (t a).wide) ≤ len n (row y)
  near {α β : Type} [Fintype α] [Fintype β] {t : α → Stem K ι} {s : β → Stem K ι} {j : ι} {ε : ℝ} (n : ℕ) : Family twigs (Sum.elim t s) →
    (∀ a, (Sum.elim t s a).factor = j) → ∑ a, (t a).width = ∑ a, (s a).width → 0 < ε → ∃ u u' : Op K,
      On (∏ a, (s a).gen).sitesᶜ u.graph ∧ On (∏ a, (t a).gen).sitesᶜ u'.graph ∧ 1 - ε ≤ ‖u‖ ∧ 1 - ε ≤ ‖u'‖ ∧
        ∀ m ≤ n, (len m).IsBoundedAbove (u • (∏ a, (s a).gen).ops ∪ u' • (∏ a, (t a).gen).ops) (widthVolume G (root m + ∑ a, (t a).wide) + ε)
  transfer {a b : Type} [Fintype a] [Fintype b] (f : Matrix a b (Op K)) (n m : ℕ) : ∃ X, IsStar twigs X (root n) ∧ (∀ p q, On X.sitesᶜ (f p q).graph) ∧
    ∃ (κ : Type) (_ : Fintype κ) (y : κ → Op K), (∀ q, y q ∈ X.ops) ∧ len n f ≤ len m (twist f y)
  spans {a b : Type} [Fintype a] [Fintype b] (f : Matrix a b (Op K)) (n m : ℕ) : ∃ X, IsStar twigs X (root n) ∧ (∀ p q, On X.sitesᶜ (f p q).graph) ∧
    ∃ (r : ℕ) (h : Matrix b (Fin r) (Op K)), f * h = 0 ∧ (∀ p q l, (len l).IsBoundedAbove (insert (h p q) X.ops) (widthVolume G (root l + root n : ι → _))) ∧
      Fintype.card b * widthVolume G (root n : ι → _) ≤ len n f + len m h

attribute [instance] Base.neBot Base.countableInter

end SteinbergForms.Twigs
