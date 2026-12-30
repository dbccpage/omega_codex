import Gln.GaussianModel.SteinbergForms.Sheets.IntegralOperatorLimits
import Gln.GaussianModel.SteinbergForms.Sheets.Reduction
import Gln.GaussianModel.SteinbergForms.Leaf.RootsOfUnity
import Gln.GaussianModel.SteinbergRankThree.Labels.SlowlyVaryingFunctions
import Gln.GaussianModel.SteinbergRankThree.Adic.OrdinaryOperatorLaws
import Gln.GaussianModel.MaassForms.RichFields.IteratedUltraproduct

noncomputable section

namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree Polynomial
open SteinbergRankThree.Half (Cl Coef)
open SteinbergForms.Leaf (Roots)

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {k : ℕ} {ι : Type} [Finite ι]

def disc (k : ℕ) : Set Cl := {z | ‖z - 1‖ ^ (4 * ℓ ^ k) ≤ (ℓ : ℝ)⁻¹}

def level (k : ℕ) (y : Roots Cl) : Cl := y ((ℓ : ℚ_[ℓ])⁻¹ ^ k)

theorem max_norm_level (k : ℕ) (y : Roots Cl) : max (‖level k y - 1‖ ^ ℓ ^ k) ((ℓ : ℝ)⁻¹ ^ ℓ ^ k) = max ‖y‖ ((ℓ : ℝ)⁻¹ ^ ℓ ^ k) := by
  have z : ℓ ≠ 0 := (Fact.out : Nat.Prime ℓ).ne_zero
  have m {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) : max a b ^ ℓ ^ k = max (a ^ ℓ ^ k) (b ^ ℓ ^ k) := (pow_left_monotoneOn (M₀ := ℝ)).map_max p q
  have := congr($(Roots.max_norm ((ℓ : ℚ_[ℓ])⁻¹ ^ k • y)) ^ ℓ ^ k)
  rw [m (by positivity) (by positivity), m (by positivity) (by positivity), Roots.norm_smul (by simp [z]), Roots.smul_apply, mul_one,
    ← Real.rpow_mul_natCast (norm_nonneg _)] at this
  simpa [level, z] using this

theorem level_mem {y : Roots Cl} (h : ‖y‖ ^ 4 ≤ (ℓ : ℝ)⁻¹) (k : ℕ) : level k y ∈ disc k := by
  have z : ℓ ≠ 0 := (Fact.out : Nat.Prime ℓ).ne_zero
  rw [disc, Set.mem_ofPred, pow_mul']
  obtain l | l := le_max_iff.1 ((le_max_left ..).trans (max_norm_level k y).le) <;> grw [l]
  · exact h
  · rw [← pow_mul]; exact pow_le_of_le_one (by positivity) (Nat.cast_inv_le_one _) (by positivity)

structure IsSlowPoly (k : ℕ) {α : σ → Type} [∀ i, Fintype (α i)] (m : ∀ i, Matrix (α i) (α i) Cl[X]) : Prop where
  coef : ∃ 𝕜 : Coef, ∀ i u v n, (m i u v).coeff n ∈ 𝕜
  degree : ∃ C : ℕ, ∀ᶠ i in σ.𝒰, ∀ u v, (m i u v).natDegree ≤ C * σ.N i
  integral : ∀ᶠ i in σ.𝒰, ∀ z ∈ disc k, ∀ u v, ‖(m i u v).eval z‖ ≤ 1
  slow : ∀ ε > 0, ∀ᶠ η in 𝓝[>] 0, ∀ z ∈ disc k, ordRank (onJets η z fun y i => (m i).map (eval y) - (m i).map (eval z)) ≤ ε

omit [SteinbergRankThree.Datum] in
theorem restrict_closure {R α β : Type} [Ring R] (T : Subring (β → R)) (f : β → α) {G : Set (α → R)} (g : ∀ b ∈ G, (fun z => b (f z)) ∈ T) {a}
    (h : a ∈ Subring.closure G) : (fun z => a (f z)) ∈ T :=
  Subring.closure_induction (p := fun a _ => (fun z => a (f z)) ∈ T) g T.zero_mem T.one_mem (fun _ _ _ _ => T.add_mem) (fun _ _ => T.neg_mem)
    (fun _ _ _ _ => T.mul_mem) h

section
variable [AdicField σ K]

variable (K) in
def holo (k : ℕ) : Subring (Cl → Bop K) := .closure {a | (∃ c : Bop K, ‖c‖ ≤ 1 ∧ a = fun _ => c) ∨
  ∃ (α : σ → Type) (_ : ∀ i, Fintype (α i)) (R : Chart α) (m : _), IsSlowPoly k m ∧ a = fun z => ordOp K R fun i => (m i).map (eval z)}

theorem const_mem_holo {c : Bop K} (h : ‖c‖ ≤ 1) : (fun _ => c) ∈ holo K k := Subring.subset_closure (.inl ⟨c, h, rfl⟩)

theorem IsSlowPoly.mem_holo {α : σ → Type} [∀ i, Fintype (α i)] {m} (h : IsSlowPoly k m) (R : Chart α) :
    (fun z => ordOp K R fun i => (m i).map (eval z)) ∈ holo K k := Subring.subset_closure (.inr ⟨α, _, R, m, h, rfl⟩)

theorem holo_le_terms {a : Cl → Bop K} (h : a ∈ holo K k) : (fun z : disc k => a z.1) ∈ terms (disc k) K := by
  have key (s : Set Cl) (G : Set (Cl → Bop K)) (g : ∀ b ∈ G, (fun z : s => b z.1) ∈ terms s K) (h : a ∈ Subring.closure G) : (fun z : s => a z.1) ∈ terms s K :=
    restrict_closure (terms s K) Subtype.val g h
  refine key _ _ ?_ h
  rintro _ (⟨c, l, rfl⟩ | ⟨α, _, R, m, s, rfl⟩)
  · show (fun _ : disc k => c) ∈ terms _ K
    exact ⟨fun _ => (Bop.norm_le_one_iff (a := c)).1 l, c.exists_on.imp fun _ h => ⟨h.1, fun _ => h.2⟩⟩
  · show (fun z : disc k => ordOp K R fun i => (m i).map (eval z.1)) ∈ terms _ K
    refine ⟨fun z => (Bop.norm_le_one_iff (a := ordOp K R _)).1 ?_, _, R.sites.countable_toSet, fun _ => on_ordOp ..⟩
    exact norm_ordOp_le_one (C := 1) R (s.integral.mono fun _ h u v => h z z.2 u v)

variable (K) in
abbrev Form := ∀ k, holo K k

def Form.const (c : Bop K) (h : ‖c‖ ≤ 1) : Form K := fun _ => ⟨_, const_mem_holo h⟩

end

variable (K) in
structure Power (𝒦 : Ultrafilter ℕ) where
  free : (𝒦 : Filter ℕ) ≤ atTop
  J : Type
  inner : ℕ → Ultrafilter J
  V : ValuedPow (uiter 𝒦 inner) 1 K

variable {𝒦 : Ultrafilter ℕ} {P P' : Power K 𝒦}

abbrev Power.diag (P : Power K 𝒦) : SitedFieldEmbedding K P.V.K := P.V.diag one_pos

def Power.Spread (P : Power K 𝒦) (y : ℕ × P.J → Roots Cl) (r : ℝ) : Prop := ∀ k x, ∀ᶠ j in P.inner k, r ≤ ‖y (k, j) - x‖

structure Fibre (P : Power K 𝒦) where
  pt : ℕ × P.J → Roots Cl
  small (i) : ‖pt i‖ ^ 2 ≤ (ℓ : ℝ)⁻¹
  spread : ∃ r > 0, P.Spread pt r

def radius (M : ℝ) : ℝ := (ℓ : ℝ) ^ (-(ℓ : ℝ) ^ M)

namespace Fibre
variable (F : Fibre P) (F' : Fibre P')

structure OnCircle (M : ℝ) : Prop where
  near (i) : ‖F.pt i - Roots.unity‖ ≤ radius M
  spread : P.Spread F.pt (radius M)

theorem level_mem (k i) : level k (F.pt i) ∈ disc k :=
  Sheets.level_mem ((pow_le_pow_of_le_one (norm_nonneg _) (Roots.norm_lt_one _).le (by simp)).trans (F.small i)) k

variable [AdicField σ K]

def sample : Form K →+* terms (ℕ × P.J) K where
  toFun a := ⟨fun i => (a i.1).1 (level i.1 (F.pt i)), fun i => (holo_le_terms (a i.1).2).1 ⟨_, F.level_mem ..⟩, by
    choose S s o using fun k => (holo_le_terms (a k).2).2
    exact ⟨_, Set.countable_iUnion s, fun i => (o i.1 ⟨_, F.level_mem ..⟩).mono (Set.subset_iUnion S _)⟩⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem sample_apply (a : Form K) (i) : (F.sample a).1 i = (a i.1).1 (level i.1 (F.pt i)) := rfl

def value : Form K →+* Bop P.V.K := (limOp P.V).comp F.sample

def field : SubField P.V.K := P.diag.range ⊔ ⨆ a, .single (Bop.val (F.value a)).graph

structure IsTransport (τ : PartialFieldEmb F.field P'.V.K) : Prop where
  diag {ι : Type} [Finite ι] (X : K.Sub ι) : τ (P.diag X) = P'.diag X
  value (a) : τ (Bop.val (F.value a)).graph = (Bop.val (F'.value a)).graph

end Fibre

variable [AdicField σ K] {L : Lin} [World L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow}

structure Sheet (N : Cover Θ Z) (e : Maass.PPoint N.field K) (φ : Z) (𝒦 : Ultrafilter ℕ) where
  leg {P : Power K 𝒦} : Fibre P → PartialFieldEmb N.field P.V.K
  mem {P : Power K 𝒦} (F : Fibre P) {ι : Type} [Finite ι] {X : L.Sub ι} : N.field X → F.field (leg F X)
  transport {P P' : Power K 𝒦} {F : Fibre P} {F' : Fibre P'} {τ} {ι : Type} [Finite ι] {X : L.Sub ι} :
    F.IsTransport F' τ → N.field X → τ (leg F X) = leg F' X
  type {P : Power K 𝒦} (F : Fibre P) {ι : Type} [Finite ι] {X : L.Sub ι} (Y : K.Sub ι) : N.field X →
    Tendsto (fun j : ℕ => rk (Y ⊓ e (N.act (φ ^ j) X))) atTop (𝓝 (rk (P.diag Y ⊓ leg F X)))
  smul {P : Power K 𝒦} {F F' : Fibre P} {c : ℚ_[ℓ]} {ι : Type} [Finite ι] {X : L.Sub ι} :
    F'.pt = c • F.pt → N.field X → leg F' X = leg F (N.act (φ ^ c.valuation) X)
  near {ι : Type} [Finite ι] {X : L.Sub ι} : N.field X → ∀ ε > 0, ∃ c > 0, ∀ᶠ M in atTop, ∀ (P : Power K 𝒦) (F : Fibre P), F.OnCircle M →
    distMod (c * M) (leg F X) (P.diag (e X)) ≤ ε
  order {ι : Type} [Finite ι] {X : L.Sub ι} (Y : K.Sub ι) : N.field X → ∀ ε > 0, ∃ C > 0, ∀ᶠ M in atTop, ∀ (P : Power K 𝒦) (F : Fibre P),
    F.OnCircle M → exc (leg F X) (P.diag Y) ≤ excMod (C * M) (leg F X) (P.diag Y) + ε

def Sheet.NearConstant {N : Cover Θ Z} {e : Maass.PPoint N.field K} {φ} (x : Sheet N e φ 𝒦) (X : L.Sub Unit) (ε : ℝ) : Prop :=
  ∃ (c d : Bop K) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ < 1) (b : Form K), c.lattice = lat (e X) ∧ ∀ (P : Power K 𝒦) (F : Fibre P),
    exc (Bop.val (F.value (.const c hc + .const d hd.le * b))).range (x.leg F X) ≤ ε

end SteinbergForms.Sheets
