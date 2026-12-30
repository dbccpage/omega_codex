import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.GaloisDescent
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Rees

noncomputable section
namespace SteinbergRankThree.Lam
open Maass Half Filter Topology Set
open Submodule (span)
open scoped NNReal

variable [Datum] {σ : Scale} {P P₁ P₂ : Type} [Leaf P] [Leaf P₁] [Leaf P₂] {𝕜 𝕜' : Coef} {f : P → Cl} {f₁ : P₁ → Cl} {f₂ : P₂ → Cl} {R : ℕ}

theorem NefSeq.exists_powers {Y : Set P} {ρ : σ → P → ℝ≥0} (h : NefSeq 𝕜 Y ρ) : ∃ (J : Type) (_ : Fintype J) (s : J → Finset (P → Cl)),
    (∀ j, ∀ g ∈ s j, IsFn 𝕜 g) ∧ ∀ᶠ i in σ.𝒰, ∃ n : J → ℕ, EqOn (ρ i) (∏ j, maxNorm (s j) ^ n j) Y := by
  obtain ⟨𝓡, a, b⟩ := h.out
  choose s k e using fun τ : 𝓡 => a τ τ.2
  refine ⟨𝓡, inferInstance, s, k, b.mono fun i ⟨τ, m, c⟩ => ?_⟩
  obtain ⟨n, rfl⟩ := Submonoid.mem_closure_finset'.1 m
  exact ⟨n, fun z m => by simp [c m, e _ m]⟩

theorem mem_span_sec {ρ : P → ℝ≥0} (n : NefOn 𝕜 (region P R) ρ) {B} (h : f ∈ Sec 𝕜' (region P R) fun z => B * ρ z) :
    f ∈ span Cl (Sec 𝕜 (region P R) ρ : Set (P → Cl)) := by
  obtain ⟨c, m, l⟩ := exists_norm_ge (B + 1)
  have p : 0 < ‖c‖₊ := l.trans_lt' (by positivity)
  obtain ⟨_, a, d⟩ := exists_descends P 𝕜 𝕜'
  obtain ⟨g, k, e⟩ := d.of_sec (g := c⁻¹ • f) (fun y z m c => (c.eq m n).le) ⟨(isFn_const (inv_mem (m _))).mul h.1, fun z m => by
    rw [Pi.smul_apply, nnnorm_smul, nnnorm_inv, inv_mul_le_iff₀ p]; exact (h.2 z m).trans (mul_le_mul_left (le_self_add.trans l) _)⟩
  rw [← Submodule.smul_mem_iff _ (inv_ne_zero (nnnorm_pos.1 p)), ← e]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (k j))

namespace LeafHalves
variable (e : LeafHalves P P₁ P₂) {ρ₁ τ₁ : P₁ → ℝ≥0} {ρ₂ τ₂ : P₂ → ℝ≥0}

theorem isFn_outer (a : IsFn 𝕜 f₁) (b : IsFn 𝕜 f₂) : IsFn 𝕜 (e.outer f₁ f₂) := (a.comp (e.isFn_fst.mono bot_le)).mul (b.comp (e.isFn_snd.mono bot_le))

theorem isFn_right (h : IsFn 𝕜 f) {y} (m : 𝕜.Has y) : IsFn 𝕜 fun w => f (e.pair y w) :=
  h.comp ((e.isFn_pair.mono bot_le).comp ((isFn_point m).prodMk isFn_id))

theorem exists_isFn_right (h : IsFn 𝕜 f) (y) : ∃ 𝕜, IsFn 𝕜 fun w => f (e.pair y w) :=
  ((Coef.eventually_has y).and (eventually_ge_atTop 𝕜)).exists.imp fun _ k => e.isFn_right (h.mono k.2) k.1

theorem pair_mem {y w} (a : y ∈ region P₁ R) (b : w ∈ region P₂ R) : e.pair y w ∈ region P R := e.mem_region.2 (by simp [*])

theorem outer_mul (f₁ f₂ g₁ g₂) : e.outer f₁ f₂ * e.outer g₁ g₂ = e.outer (f₁ * g₁) (f₂ * g₂) := funext fun _ => mul_mul_mul_comm ..

@[elab_as_elim] theorem induction {p : (P → Cl) → Prop} {f} (h : IsFn 𝕜 f) (pure : ∀ c ∈ 𝕜, ∀ f₁ f₂, IsFn ⊥ f₁ → IsFn ⊥ f₂ → p (c • e.outer f₁ f₂))
    (add : ∀ f g, IsFn 𝕜 f → IsFn 𝕜 g → p f → p g → p (f + g)) : p f := by
  let M : Submonoid (P → Cl) := ⟨⟨{f | ∃ c ∈ 𝕜, ∃ f₁ f₂, IsFn ⊥ f₁ ∧ IsFn ⊥ f₂ ∧ c • e.outer f₁ f₂ = f}, by
    rintro _ _ ⟨c, m, f₁, f₂, a, b, rfl⟩ ⟨d, n, g₁, g₂, a', b', rfl⟩
    exact ⟨_, mul_mem m n, f₁ * g₁, f₂ * g₂, a.mul a', b.mul b', by rw [smul_mul_smul, outer_mul]⟩⟩,
    1, one_mem _, _, _, isFn_one, isFn_one, by ext; simp [outer]⟩
  have base {c} (m : c ∈ 𝕜) {f₁ f₂} (a : IsFn ⊥ f₁) (b : IsFn ⊥ f₂) {f : P → Cl} (k : ∀ z, c * (f₁ (e.fst z) * f₂ (e.snd z)) = f z) : f ∈ M.subsemiringClosure :=
    AddSubmonoid.subset_closure ⟨c, m, _, _, a, b, funext k⟩
  have k {g : P₁ × P₂ → Cl} (h : IsFn 𝕜 g) : (fun z => g (e.fst z, e.snd z)) ∈ M.subsemiringClosure := by
    induction h using IsFn.induction with
    | const c m => exact base m isFn_one isFn_one (by simp)
    | coord v => obtain v | v := v; exacts [base (one_mem _) (isFn_coord v) isFn_one (by simp), base (one_mem _) isFn_one (isFn_coord v) (by simp)]
    | wall _ m =>
      obtain ⟨a, m, rfl⟩ | ⟨a, m, rfl⟩ := m
      exacts [base (one_mem _) (isFn_wall_inv m) isFn_one (by simp), base (one_mem _) isFn_one (isFn_wall_inv m) (by simp)]
    | add _ _ _ _ a b => exact add_mem a b
    | mul _ _ _ _ a b => exact mul_mem a b
  have k := k (h.comp (e.isFn_pair.mono bot_le))
  simp only [Halves.pair_eta] at k
  have m : ∀ f ∈ M, IsFn 𝕜 f ∧ p f := by
    rintro _ ⟨c, m, _, _, a, b, rfl⟩; exact ⟨(isFn_const m).mul ((e.isFn_outer a b).mono bot_le), pure c m _ _ a b⟩
  exact (AddSubmonoid.closure_induction (motive := fun f _ => IsFn 𝕜 f ∧ p f) m (m _ ⟨0, zero_mem _, _, _, isFn_one, isFn_one, zero_smul ..⟩)
    (fun _ _ _ _ a b => ⟨a.1.add b.1, add _ _ a.1 b.1 a.2 b.2⟩) k).2

def contract (φ : (P₂ → Cl) →ₗ[Cl] Cl) : (P → Cl) →ₗ[Cl] P₁ → Cl := .pi fun y => φ ∘ₗ .funLeft Cl Cl (e.pair y)

theorem contract_apply (φ f y) : e.contract φ f y = φ fun w => f (e.pair y w) := rfl

theorem outer_right (f₁ f₂ y) : (fun w => e.outer f₁ f₂ (e.pair y w)) = f₁ y • f₂ := by ext; simp [outer]

@[simp] theorem contract_outer (φ f₁ f₂) : e.contract φ (e.outer f₁ f₂) = φ f₂ • f₁ := by ext; simp [contract_apply, outer_right, mul_comm]

theorem isFn_contract (h : IsFn 𝕜 f) {φ : (P₂ → Cl) →ₗ[Cl] Cl} (k : ∀ g, IsFn ⊥ g → φ g ∈ 𝕜) : IsFn 𝕜 (e.contract φ f) := by
  refine e.induction h (fun c m _ _ a b => ?_) fun _ _ _ _ a b => ?_
  · rw [map_smul, contract_outer]; exact (isFn_const m).mul ((isFn_const (k _ b)).mul (a.mono bot_le))
  · rw [map_add]; exact a.add b

theorem eventually_isFn_contract (h : IsFn 𝕜 f) (φ) : ∀ᶠ 𝕜 in atTop, IsFn 𝕜 (e.contract φ f) := by
  refine e.induction h (fun c _ _ g a _ => ?_) fun _ _ _ _ a b => ?_
  · rw [map_smul, contract_outer, smul_smul]; exact (Coef.eventually_has (c * φ g)).mono fun _ m => (isFn_point m).mul (a.mono bot_le)
  · rw [map_add]; filter_upwards [a, b] with _ a b using a.add b

def weight (ρ₁ : P₁ → ℝ≥0) (ρ₂ : P₂ → ℝ≥0) (z : P) : ℝ≥0 := ρ₁ (e.fst z) * ρ₂ (e.snd z)

theorem right_mem_span (n : NefOn 𝕜 (region P₂ R) ρ₂) {z} (m : z ∈ region P R) (h : f ∈ Sec 𝕜 (region P R) (e.weight ρ₁ ρ₂)) (y) :
    (fun w => f (e.pair y w)) ∈ span Cl (Sec 𝕜 (region P₂ R) ρ₂ : Set (P₂ → Cl)) := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).1 fun φ k => ?_
  obtain ⟨𝕜', c⟩ := (e.eventually_isFn_contract h.1 φ).exists
  obtain ⟨_, -, M⟩ := exists_isModel_region P₁ 𝕜' R
  refine congrFun (M.eq_zero (e.mem_region.1 m).1 c fun y a => ?_) y
  obtain ⟨_, c⟩ := e.exists_isFn_right h.1 y
  exact (Submodule.mem_dualAnnihilator _).1 k _ (mem_span_sec n (B := ρ₁ y) ⟨c, fun w b => by simpa [weight] using h.2 _ (e.pair_mem a b)⟩)

variable (𝕜 R) in
def products (ρ₁ : P₁ → ℝ≥0) (ρ₂ : P₂ → ℝ≥0) : Submodule 𝕜.int (P → Cl) := span _ (image2 e.outer (Sec 𝕜 (region P₁ R) ρ₁) (Sec 𝕜 (region P₂ R) ρ₂))

theorem outer_mem (a : f₁ ∈ Sec 𝕜 (region P₁ R) ρ₁) (b : f₂ ∈ Sec 𝕜 (region P₂ R) ρ₂) : e.outer f₁ f₂ ∈ e.products 𝕜 R ρ₁ ρ₂ :=
  Submodule.subset_span ⟨_, a, _, b, rfl⟩

theorem products_le : e.products 𝕜 R ρ₁ ρ₂ ≤ Sec 𝕜 (region P R) (e.weight ρ₁ ρ₂) := Submodule.span_le.2 <| image2_subset_iff.2 fun _ a _ b =>
  ⟨e.isFn_outer a.1 b.1, fun _ m => (nnnorm_mul ..).trans_le (mul_le_mul' (a.2 _ (e.mem_region.1 m).1) (b.2 _ (e.mem_region.1 m).2))⟩

theorem products_mul : e.products 𝕜 R ρ₁ ρ₂ * e.products 𝕜 R τ₁ τ₂ ≤ e.products 𝕜 R (ρ₁ * τ₁) (ρ₂ * τ₂) := by
  refine (Submodule.span_mul_span ..).trans_le (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨_, a, _, b, rfl⟩, _, ⟨_, c, _, d, rfl⟩, rfl⟩
  simp only [outer_mul]; exact e.outer_mem (mul_mem_Sec a c) (mul_mem_Sec b d)

theorem fst_mem (a : f₁ ∈ Sec 𝕜 (region P₁ R) ρ₁) : f₁ ∘ e.fst ∈ e.products 𝕜 R ρ₁ 1 := by
  convert e.outer_mem a (Integral 𝕜 _).one_mem; ext; simp [outer]

theorem snd_mem (a : f₂ ∈ Sec 𝕜 (region P₂ R) ρ₂) : f₂ ∘ e.snd ∈ e.products 𝕜 R 1 ρ₂ := by
  convert e.outer_mem (Integral 𝕜 _).one_mem a; ext; simp [outer]

theorem mem_span_products (n₁ : NefOn 𝕜 (region P₁ R) ρ₁) (n₂ : NefOn 𝕜 (region P₂ R) ρ₂) {z} (m : z ∈ region P R)
    (h : f ∈ Sec 𝕜 (region P R) (e.weight ρ₁ ρ₂)) : f ∈ span Cl (e.products 𝕜 R ρ₁ ρ₂ : Set (P → Cl)) := by
  have proj {V : Type} [AddCommGroup V] [Module Cl V] (W : Submodule Cl V) : ∃ π : V →ₗ[Cl] V, (∀ v, π v ∈ W) ∧ ∀ v ∈ W, π v = v :=
    let ⟨π, k⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
    ⟨W.subtype ∘ₗ π, fun v => (π v).2, fun v m => congr(($k ⟨v, m⟩).1)⟩
  obtain ⟨π₁, a₁, b₁⟩ := proj (span Cl (Sec 𝕜 (region P₁ R) ρ₁ : Set (P₁ → Cl)))
  obtain ⟨π₂, a₂, b₂⟩ := proj (span Cl (Sec 𝕜 (region P₂ R) ρ₂ : Set (P₂ → Cl)))
  let π : (P → Cl) →ₗ[Cl] P → Cl := .pi fun z => .proj (e.fst z) ∘ₗ π₁ ∘ₗ e.contract (.proj (e.snd z) ∘ₗ π₂)
  have : π f = f := funext fun z => by
    have : e.contract (.proj (e.snd z) ∘ₗ π₂) f = fun y => f (e.symm.pair (e.snd z) y) := funext fun y => congrFun (b₂ _ (e.right_mem_span n₂ m h y)) _
    change π₁ (e.contract _ f) _ = _
    rw [this, b₁ _ (e.symm.right_mem_span (ρ₁ := ρ₂) n₁ m (Sec_mono .rfl (fun _ _ => (mul_comm ..).le) h) _)]; simp
  rw [← this]
  refine e.induction h.1 (fun c _ f₁ f₂ _ _ => ?_) fun _ _ _ _ a b => by rw [map_add]; exact add_mem a b
  let B := (LinearMap.mul Cl (P → Cl)).compl₁₂ (.funLeft Cl Cl e.fst) (.funLeft Cl Cl e.snd)
  rw [map_smul, show π (e.outer f₁ f₂) = B (π₁ f₁) (π₂ f₂) by ext; simp [π, B, mul_comm]]
  exact Submodule.smul_mem _ _ (Submodule.span_mono Submodule.subset_span
    ((Submodule.map₂_span_span Cl B _ _).le (Submodule.apply_mem_map₂ B (a₁ f₁) (a₂ f₂))))

theorem exists_isModel (𝕜 R) : ∃ A : Subalgebra 𝕜.int (P → Cl), IsModel (region P R) A ∧ A.toSubmodule ≤ e.products 𝕜 R 1 1 := by
  obtain ⟨A₁, M₁⟩ : ∃ A : Subalgebra 𝕜.int _, IsModel (region P₁ R) A := let ⟨_, h⟩ := exists_isModel_region P₁ 𝕜 R; ⟨_, h.2⟩
  obtain ⟨A₂, M₂⟩ : ∃ A : Subalgebra 𝕜.int _, IsModel (region P₂ R) A := let ⟨_, h⟩ := exists_isModel_region P₂ 𝕜 R; ⟨_, h.2⟩
  let pull {Q : Type} (p : P → Q) : (Q → Cl) →ₐ[𝕜.int] P → Cl := ⟨⟨⟨⟨(· ∘ p), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
  let A := A₁.map (pull e.fst) ⊔ A₂.map (pull e.snd)
  let i₁ : A₁ →ₐ[𝕜.int] A := ((pull e.fst).comp A₁.val).codRestrict _ fun a => Algebra.mem_sup_left ⟨_, a.2, rfl⟩
  let i₂ : A₂ →ₐ[𝕜.int] A := ((pull e.snd).comp A₂.val).codRestrict _ fun a => Algebra.mem_sup_right ⟨_, a.2, rfl⟩
  have mem {f₁ f₂} (a : f₁ ∈ A₁) (b : f₂ ∈ A₂) : e.outer f₁ f₂ ∈ A := (i₁ ⟨_, a⟩ * i₂ ⟨_, b⟩).2
  have le : A ≤ (e.products 𝕜 R 1 1).toSubalgebra (e.fst_mem (Integral 𝕜 _).one_mem) fun _ _ a b => by
      simpa using e.products_mul (Submodule.mul_mem_mul a b) :=
    sup_le (Subalgebra.map_le.2 fun _ m => e.fst_mem (M₁.le m)) (Subalgebra.map_le.2 fun _ m => e.snd_mem (M₂.le m))
  refine ⟨A, ⟨(M₁.fg.map _).sup (M₂.fg.map _), fun _ m => Sec_mono .rfl (by simp [weight]) (e.products_le (le m)), fun h => ?_, fun φ l => ?_⟩, le⟩
  · refine e.induction h (fun c m f₁ f₂ a b => ?_) fun f g _ _ ⟨u, a, b, n, c⟩ ⟨v, a', b', k, c'⟩ => ⟨_, mul_mem a a', fun z m => by simp [b z m, b' z m], n + k, ?_⟩
    · obtain ⟨⟨u, a, b, n, c⟩, v, a', b', k, c'⟩ := And.intro (M₁.denom ((isFn_const m).mul (a.mono bot_le))) (M₂.denom (b.mono bot_le))
      refine ⟨_, mem a a', fun z m => by simp [outer, b _ (e.mem_region.1 m).1, b' _ (e.mem_region.1 m).2], n + k, ?_⟩
      convert mem c c' using 1; ext; simp [outer]; ring
    · convert add_mem (mul_mem c (mul_mem a' (pow_mem (natCast_mem A ℓ) k))) (mul_mem c' (mul_mem a (pow_mem (natCast_mem A ℓ) n))) using 1; ring
  · obtain ⟨⟨y, a, c⟩, w, b, d⟩ := And.intro (M₁.point (φ.comp i₁) fun _ => l _) (M₂.point (φ.comp i₂) fun _ => l _)
    have : A ≤ (φ.equalizer ((Pi.evalAlgHom _ _ (e.pair y w)).comp A.val)).map A.val := sup_le
      (Subalgebra.map_le.2 fun f m => ⟨i₁ ⟨f, m⟩, (c _).trans (congrArg f (by simp)), rfl⟩)
      (Subalgebra.map_le.2 fun f m => ⟨i₂ ⟨f, m⟩, (d _).trans (congrArg f (by simp)), rfl⟩)
    refine ⟨_, e.pair_mem a b, fun f => ?_⟩
    obtain ⟨g, k, m⟩ := this f.2
    obtain rfl : g = f := Subtype.ext m
    exact k

section
variable {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] (s₁ : J₁ → Finset (P₁ → Cl)) (s₂ : J₂ → Finset (P₂ → Cl))

open Classical in
def both : J₁ ⊕ J₂ → Finset (P → Cl) := Sum.elim (fun j => (s₁ j).image (· ∘ e.fst)) fun j => (s₂ j).image (· ∘ e.snd)

theorem prod_both (n : J₁ ⊕ J₂ → ℕ) :
    ∏ j, maxNorm (e.both s₁ s₂ j) ^ n j = e.weight (∏ j, maxNorm (s₁ j) ^ n (.inl j)) (∏ j, maxNorm (s₂ j) ^ n (.inr j)) := by
  ext1; simp [both, weight, maxNorm, Function.comp_def]

variable {s₁ s₂}

theorem ideal_le (k₁ : ∀ j, ∀ g ∈ s₁ j, IsFn 𝕜 g) (k₂ : ∀ j, ∀ g ∈ s₂ j, IsFn 𝕜 g) {A : Subalgebra 𝕜.int (P → Cl)} (l : A.toSubmodule ≤ e.products 𝕜 R 1 1) (n) :
    Rees.ideal A (e.both s₁ s₂) n ≤ e.products 𝕜 R (∏ j, maxNorm (s₁ j) ^ n (.inl j)) (∏ j, maxNorm (s₂ j) ^ n (.inr j)) := by
  classical
  let M : Submonoid (Submodule 𝕜.int (P → Cl) × (P₁ → ℝ≥0) × (P₂ → ℝ≥0)) := ⟨⟨{x | x.1 ≤ e.products 𝕜 R x.2.1 x.2.2},
    fun {x y} a b => (mul_le_mul' (a := x.1) (c := y.1) a b).trans e.products_mul⟩, Submodule.one_le.2 (e.fst_mem (Integral 𝕜 _).one_mem)⟩
  have m (j) : (span _ (e.both s₁ s₂ j : Set (P → Cl)), j.elim (maxNorm <| s₁ ·) 1, j.elim 1 (maxNorm <| s₂ ·)) ∈ M := by
    refine Submodule.span_le.2 fun _ m => ?_
    obtain j | j := j <;> obtain ⟨g, n, rfl⟩ := Finset.mem_image.1 m
    exacts [e.fst_mem (Rees.span_le_Sec (k₁ j) (Submodule.subset_span n)), e.snd_mem (Rees.span_le_Sec (k₂ j) (Submodule.subset_span n))]
  have p := prod_mem (S := M) (t := .univ) fun j _ => pow_mem (m j) (n j)
  have out {x} (m : x ∈ M) : x.1 ≤ e.products 𝕜 R x.2.1 x.2.2 := m
  have := out <| M.mul_mem (x := (A.toSubmodule, 1, 1)) l p
  simpa [Prod.fst_prod, Prod.snd_prod, Rees.ideal] using this

end

theorem exists_bound {ρ₁ : σ → P₁ → ℝ≥0} {ρ₂} (n₁ : NefSeq 𝕜 (region P₁ R) ρ₁) (n₂ : NefSeq 𝕜 (region P₂ R) ρ₂) {z} (m : z ∈ region P R) :
    ∃ C, ∀ᶠ i in σ.𝒰, ∀ (φ : (P → Cl) →ₗ[Cl] Cl) (B D), (∀ f ∈ Sec 𝕜 (region P R) (e.weight (ρ₁ i) (ρ₂ i)), ‖φ f‖₊ ≤ B) →
      (∀ f₁ ∈ Sec 𝕜 (region P₁ R) (ρ₁ i), ∀ f₂ ∈ Sec 𝕜 (region P₂ R) (ρ₂ i), ‖φ (e.outer f₁ f₂)‖₊ ≤ D) →
      ∀ f ∈ Sec 𝕜 (region P R) (e.weight (ρ₁ i) (ρ₂ i)), ‖φ f‖₊ ≤ C * D := by
  obtain ⟨⟨J₁, _, s₁, k₁, e₁⟩, ⟨J₂, _, s₂, k₂, e₂⟩, A, M, l⟩ := And.intro n₁.exists_powers (And.intro n₂.exists_powers (e.exists_isModel 𝕜 R))
  let W₁ (n : J₁ ⊕ J₂ → ℕ) := ∏ j, maxNorm (s₁ j) ^ n (.inl j)
  let W₂ (n : J₁ ⊕ J₂ → ℕ) := ∏ j, maxNorm (s₂ j) ^ n (.inr j)
  let α := Σ n, Sec 𝕜 (region P R) (e.weight (W₁ n) (W₂ n))
  obtain ⟨t, G⟩ := M.noetherian_one (s := e.both s₁ s₂) (by
      classical
      rintro (j | j) _ n <;> obtain ⟨g, m, rfl⟩ := Finset.mem_image.1 n
      exacts [(k₁ j g m).comp (e.isFn_fst.mono bot_le), (k₂ j g m).comp (e.isFn_snd.mono bot_le)])
    (α := α) (·.1) (fun a (_ : Unit) => a.2.1) fun a _ => by rw [prod_both]; exact a.2.2
  have one (a : α) : ∃ C, ∀ (φ : (P → Cl) →ₗ[Cl] Cl) D, (∀ f ∈ e.products 𝕜 R (W₁ a.1) (W₂ a.1), ‖φ f‖₊ ≤ D) → ‖φ a.2.1‖₊ ≤ C * D := by
    have nef {Q J : Type} [Leaf Q] [Fintype J] {s : J → Finset (Q → Cl)} (k : ∀ j, ∀ g ∈ s j, IsFn 𝕜 g) (n : J → ℕ) :
        NefOn 𝕜 (region Q R) (∏ j, maxNorm (s j) ^ n j) :=
      NefOn.of_closure (fun _ h => h) (prod_mem fun j _ => pow_mem (Submonoid.subset_closure (s := {ρ | NefOn 𝕜 (region Q R) ρ}) ⟨_, k j, eqOn_refl ..⟩) _)
    refine Submodule.span_induction (fun f m => ⟨1, fun φ D h => by simpa using h f m⟩) ⟨0, by simp⟩ (fun f g _ _ ⟨B, b⟩ ⟨C, c⟩ => ⟨B + C, fun φ D h => ?_⟩)
      (fun x f _ ⟨C, c⟩ => ⟨‖x‖₊ * C, fun φ D h => ?_⟩) (e.mem_span_products (nef k₁ _) (nef k₂ _) m a.2.2)
    · grw [map_add, nnnorm_add_le, b φ D h, c φ D h, add_mul]
    · grw [map_smul, nnnorm_smul, c φ D h, mul_assoc]
  choose C one using one
  use ∑ a ∈ t, C a
  filter_upwards [e₁, e₂] with i ⟨n₁, e₁⟩ ⟨n₂, e₂⟩ φ B D b d
  let n := Sum.elim n₁ n₂
  rw [Sec_congr (ρ := e.weight (ρ₁ i) (ρ₂ i)) (ρ' := e.weight (W₁ n) (W₂ n))
    fun z m => congrArg₂ (· * ·) (e₁ (e.mem_region.1 m).1) (e₂ (e.mem_region.1 m).2)] at b ⊢
  rw [Sec_congr e₁, Sec_congr e₂] at d
  replace d (f) (m : f ∈ e.products 𝕜 R (W₁ n) (W₂ n)) : ‖φ f‖₊ ≤ D := by
    refine Submodule.span_induction (forall_mem_image2.2 d) (by simp) (fun _ _ _ _ a b => ?_) (fun c f _ a => ?_) m
    · rw [map_add]; exact (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le a b)
    · change ‖φ (c.1 • f)‖₊ ≤ _; rw [map_smul, nnnorm_smul]; exact mul_le_of_le_one_of_le c.2.2 a
  have step (k : ℕ) : ∀ f ∈ Sec 𝕜 (region P R) (e.weight (W₁ n) (W₂ n)), ‖φ f‖₊ ≤ (∑ a ∈ t, C a) * D ⊔ ‖(ℓ : Cl)‖₊ ^ k * B := by
    have lt : ‖(ℓ : Cl)‖₊ ≤ 1 := IsUltrametricDist.nnnorm_natCast_le_one ..
    induction k with
    | zero => exact fun f m => le_sup_of_le_right (by simpa using b f m)
    | succ k ih =>
      intro f m
      obtain ⟨u, a, r, s, c, E, I⟩ := G ⟨n, f, m⟩
      rw [show f = (1 - ℓ * u) * f + (ℓ : Cl) • (u * f) by ext; simp; ring, E (), map_add, map_sum, map_smul]
      refine (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (le_sup_of_le_left ?_) ?_)
      · grw [nnnorm_sum_le, ← Finset.sum_le_sum_of_subset s, Finset.sum_mul]
        refine Finset.sum_le_sum fun a m => one a (φ ∘ₗ .mulLeft Cl (c a)) D fun g k => d _ ?_
        obtain ⟨p, E : n = _, I⟩ := I a m
        convert e.products_mul (Submodule.mul_mem_mul (e.ideal_le k₁ k₂ l p I) k) using 2 <;> simp [W₁, W₂, E, pow_add, Finset.prod_mul_distrib]
      · grw [nnnorm_smul, ih _ (Integral.mul_mem_Sec (M.le a) m), NNReal.mul_sup, pow_succ', mul_assoc]
        exact sup_le_sup_right (mul_le_of_le_one_left' lt) _
  intro f m
  have lt : ‖(ℓ : Cl)‖₊ < 1 := by simp [inv_lt_one_iff₀, (Fact.out : ℓ.Prime).one_lt]
  simpa using ge_of_tendsto' (tendsto_const_nhds.max ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one lt).mul_const B)) (step · f m)

end LeafHalves
end SteinbergRankThree.Lam
