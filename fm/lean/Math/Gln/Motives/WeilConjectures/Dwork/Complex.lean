import Gln.Motives.WeilConjectures.Classical.Koszul
import Gln.Motives.WeilConjectures.Cohomology.Axioms
import Gln.Motives.WeilConjectures.Classical.Subquotient
import Gln.Motives.WeilConjectures.Dwork.Series

open Finset Function Module MvPolynomial Classical CategoryTheory HomologicalComplex ModuleCat

noncomputable section
namespace Weil

abbrev Form (N σ : Type) := Finset σ → Series N σ

variable {K N σ τ : Type} [Field K] [AddCommGroup N] [Module K N] [Fintype σ] [Fintype τ]
  {V V' : Spaces K N} {U W : Box σ} {I : Finset σ} {b : Series N σ} {x : Form N σ}
  {S T : End K (Form N σ)} {i j m n : ℤ} {ϖ : N ≃ₗ[K] N} {g : MvPolynomial σ K}

variable (V U I) in
def step : Submodule K (Series N σ) := V size ⊓ .pi {a | level I a ∉ U} ⊥

theorem mem_step : b ∈ step V U I ↔ b ∈ V size ∧ ∀ a, b a ≠ 0 → level I a ∈ U := by
  simp [step, not_imp_comm]

variable (V U j) in
def forms : Submodule K (Form N σ) := .pi .univ (step V U) ⊓ .pi {I | #I ≠ j} ⊥

theorem mem_forms :
    x ∈ forms V U j ↔ ∀ I, x I ∈ V size ∧ ∀ a, x I a ≠ 0 → level I a ∈ U ∧ #I = j := by
  simp [forms, mem_step, _root_.funext_iff]
  grind

theorem single_mem_forms [DecidableEq σ] (mem : b ∈ step V W I) (card : #I = j) :
    Pi.single I b ∈ forms V W j := by
  constructor <;> intro J <;> by_cases J = I <;> simp_all

theorem forms_ext {x y : forms V W j} :
    x = y ↔ ∀ I, #I = j → ∀ a, level I a ∈ W → x.1 I a = y.1 I a :=
  Subtype.ext_iff.trans (by grind [mem_forms])

theorem subsingleton_forms (hj : j ∉ Icc 0 (Fintype.card σ : ℤ)) : Subsingleton (forms V W j) :=
  ⟨fun _ _ ↦ forms_ext.2 fun I ↦ by grind [card_le_univ I]⟩

theorem size_eq_zero {𝔞 : Line} {a} (mem : level I a ∈ 𝔞.box) :
    𝔞.pick (size a).2 (size a).1 = 0 := by
  cases 𝔞 <;> exact sum_eq_zero fun v _ ↦ by grind [level, mem v]

variable (K W) in
@[simps! -isSimp] def cut : End K (Form N σ) := (if level · · ∈ W then (1 : K) else 0) • 1

attribute [local grind =] mem_forms cut_apply SetLike.mem_coe Pi.le_def Prod.le_def

variable (W ϖ g) in
abbrev differential : End K (Form N σ) := cut K W * koszul (nabla ϖ g)

class Filtered (n : outParam ℤ) (S : End K (Form N σ)) : Prop where
  eq_zero x I a : (∀ J c, #J + n = #I → level J c ≤ level I a → x J c = 0) → S x I a = 0

instance filtered_koszul : Filtered 1 (koszul (nabla ϖ g)) := by
  constructor
  intro x I a zero
  replace zero (v) (hv : v ∈ I) (c) (n : K) (le : c ≤ a) (h : a v = 0 → c v = 0 → n = 0) :
      n • x (I.erase v) c = 0 := by grind [level, smul_zero, zero_smul]
  simp +contextual [koszul_apply, nabla_apply, zero, Pi.le_def, ← Nat.cast_smul_eq_nsmul K]

section

variable (hx : x ∈ forms V W j)
include hx

theorem cut_eq_self : cut K W x = x := by grind

namespace Filtered
variable [hS : Filtered n S]
include hS

theorem cut_mem (mem : ∀ I, cut K U (S x) I ∈ V' size) (h : j + n = i := by omega) :
    cut K U (S x) ∈ forms V' U i := by
  grind [hS.eq_zero x]

theorem cut_mul [hT : Filtered m T] (le : U ≤ W) :
    cut K U (S (cut K U (T x))) = cut K U (S (T x)) := by
  have zero (I a) (mem : level I a ∈ U) : S (cut K U (T x) - T x) I a = 0 :=
    hS.eq_zero _ I a fun J c _ _ ↦ sub_eq_zero.2 (by grind [hT.eq_zero x])
  ext I a
  by_cases mem : level I a ∈ U
  · simpa [cut_apply, mem, sub_eq_zero] using zero I a mem
  · simp [cut_apply, mem]

theorem cut_comm (le : U ≤ W) : cut K U (S (cut K U x)) = cut K U (cut K W (S x)) :=
  have one : Filtered 0 1 := ⟨by simp +contextual⟩
  (hS.cut_mul (hT := one) hx le).trans (by grind [hS.eq_zero x, End.one_apply])

end Filtered

theorem differential_differential : differential W ϖ g (differential W ϖ g x) = 0 := by
  simp [Filtered.cut_mul hx, koszul_koszul, commute_nabla]

end

variable [CharZero K] {ν : Growth ϖ}

theorem cut_apply_mem (hx : x I ∈ ν size) : cut K W x I ∈ ν size := ν.move.along hx id

theorem cut_mem (hx : x ∈ forms ν U j) : cut K W x ∈ forms ν W j := by grind [cut_apply_mem]

theorem differential_mem (hx : x ∈ forms ν U j) (h : j + 1 = i := by omega) :
    differential W ϖ g x ∈ forms ν W i :=
  Filtered.cut_mem hx fun _ ↦ cut_apply_mem (by simp [koszul_mem, nabla_mem, mem_forms.1 hx])

abbrev dwork (ν : Growth ϖ) (W : Box σ) (g : MvPolynomial σ K) : CochainComplex (ModuleCat K) ℤ :=
  subcomplex (differential W ϖ g) (forms ν W)
    fun _ _ h _ hx ↦ ⟨differential_mem hx h, differential_differential hx⟩

variable (ν) in
theorem shortExact_cut {v : σ} {a b c : ℤ} (le : a ≤ b ∧ b ≤ c) :
    let f s t (le : t ≤ s := by simp [*]) :
        dwork ν (update W v s) g ⟶ dwork ν (update W v t) g :=
      subcomplexMap (cut K _) fun _ _ hx ↦ ⟨cut_mem hx, Filtered.cut_comm hx (by simp [le])⟩
    ∃ zero, (ShortComplex.mk (f (b, c) (a, c)) (f _ (a, b)) zero).ShortExact := by
  refine ⟨?_, shortExact_of_degreewise_shortExact _ fun j ↦
    ShortComplex.Splitting.shortExact (S := .mk (ofHom _) (ofHom _) _)
      ⟨ofHom ?r, ofHom ?s, ?_, ?_, ?_⟩⟩
  case r | s => exact (cut K _).restrict fun _ ↦ cut_mem
  all_goals
    ext
    simp
    grind [update_self v (a, b) W]

section Residue
variable {e : τ ↪ σ} {A : Finset σ}

variable (K e) in
abbrev restrict : Series N σ →ₗ[K] Series N τ := .funLeft K N (extend e · 0)

@[simp] theorem size_extend (a : τ → ℤ) : size (extend e a 0) = size a := by
  ext <;> refine (Fintype.sum_of_injective e e.injective _ _ ?_ ?_).symm <;>
    simp +contextual [extend_def]

theorem restrict_mem (hb : b ∈ ν size) : restrict K e b ∈ ν size :=
  ν.move.along hb (extend e · 0)

theorem restrict_nabla (hb : ∀ a, b a ≠ 0 → ∀ v ∉ Set.range e, 0 ≤ a v) (v) :
    restrict K e (nabla ϖ g (e v) b) = nabla ϖ (g.killCompl e.injective) v (restrict K e b) := by
  ext a
  rw [g.as_sum]
  simp only [nabla, map_sum, mul_sum, killCompl_monomial, X_mul_pderiv_monomial, apply_ite]
  simp [e.injective, apply_ite, ite_apply, Set.subset_def, Pi.zero_def, Pi.sub_def, -Set.mem_range]
  congr with m
  split_ifs
  ·
    congr
    grind [extend_apply', e.injective.extend_apply]
  ·
    grind [extend_apply', smul_zero]

variable (hA : ∀ v, e v ∉ A) (hW : ∀ v ∉ Set.range e, W v = if v ∈ A then (-1, 0) else (0, 1))
include hA hW

theorem level_mem_iff (I a) : level I a ∈ W ↔ map e {v | e v ∈ I} ∪ A = I ∧
    extend e (a ∘ e) 0 = a ∧ level {v | e v ∈ I} (a ∘ e) ∈ W ∘ e := by
  simp [Box.mem_def, level, extend_def, _root_.funext_iff]
  grind

variable (ϖ g) in
theorem exists_residue : let W' := W ∘ e
    ∃ (s : Finset τ → ℤˣ) (ρ : ∀ μ : Growth ϖ,
      dwork μ W g ≅ (dwork μ W' (g.killCompl e.injective))⟦(-#A : ℤ)⟧),
      ∀ μ j x, ((ρ μ).hom.f j x).1 = fun J ↦ s J • restrict K e (x.1 (J.map e ∪ A)) := by
  intro W'
  have terms := level_mem_iff hA hW
  let ε := (#A : ℤ).negOnePow
  obtain ⟨s, hs⟩ := exists_sign_map e fun v ↦ ε * ∏ w ∈ A, sign (e v) w
  let f : Form N σ →ₗ[K] Form N τ := .pi fun I ↦ s I • restrict K e ∘ₗ .proj (I.map e ∪ A)
  have card (J) : #(map e J ∪ A) = #J + #A := by simp [disjoint_left, hA]
  have levels (J a) : level (J.map e ∪ A) (extend e a 0) ∈ W ↔ level J a ∈ W' := by
    simp [terms, e.injective, hA, W']
  have f_cut (x) : f (cut K W x) = cut K W' (f x) := by
    simp [f, _root_.funext_iff, cut_apply, levels]
  let π (I : Finset σ) : Finset τ := {v | e v ∈ I}
  let back (y : Form N τ) (I) (a : σ → ℤ) := s (π I) • y (π I) (a ∘ e)
  have sizes (I a) (mem : level I a ∈ W) : size (a ∘ e) = size a := by
    obtain ⟨-, exponent, -⟩ := (terms I a).1 mem
    simpa using congr(size $exponent)
  let ρ (μ : Growth ϖ) (j : ℤ) : forms μ W j ≃ₗ[K] forms μ W' (j + -#A) :=
    { f.restrict fun x hx ↦ mem_forms.2 fun J ↦ by
        obtain ⟨mem, term⟩ := mem_forms.1 hx (J.map e ∪ A)
        simpa [f, restrict_mem mem, smul_eq_zero_iff_eq, levels, card, eq_add_neg_iff_add_eq]
          using fun a ↦ term (extend e a 0) with
      invFun y := ⟨cut K W (back y), mem_forms.2 fun I ↦
        ⟨μ.move.along (Submodule.smul_of_tower_mem _ (s (π I)) (mem_forms.1 y.2 (π I)).1)
          (· ∘ e), by grind [smul_zero]⟩⟩
      left_inv x := forms_ext.2 (by simp +contextual [f, back, π, cut_apply, smul_smul, terms])
      right_inv y := forms_ext.2 <| by
        simp +contextual [f, back, π, cut_apply, smul_smul, levels, e.injective, hA] }
  refine ⟨s, fun μ ↦ Hom.isoOfComponents (fun j ↦ (ρ μ j).toModuleIso) ?_, fun _ _ _ ↦ rfl⟩
  rintro j _ rfl
  ext ⟨x, hx⟩ : 2
  have multiple (v) (hv : v ∈ A) (I) : x (erase I v) = 0 := by
    rw [Pi.zero_def]
    grind [level]
  have no_pole (I a) (ne : x I a ≠ 0) : ∀ v ∉ Set.range e, 0 ≤ a v := by grind [level]
  have comm_koszul :
      koszul (nabla ϖ (g.killCompl e.injective)) (f x) = ε • f (koszul (nabla ϖ g) x) := by
    ext J : 1
    simp +contextual [f, koszul_apply, sum_union, prod_union, disjoint_left, hA, multiple, smul_sum,
      smul_smul, mul_left_comm ε, erase_union_distrib _ _ (e _), hs,
      restrict_nabla (no_pole _)]
  have comm : ε • differential W' ϖ (g.killCompl e.injective) (f x) =
      f (differential W ϖ g x) := by simp [f_cut, comm_koszul, smul_smul]
  simpa [ε, add_right_comm j 1] using! Subtype.ext comm

end Residue

variable {c : σ → ℤ} (hg : g.IsWeightedHomogeneous c 0)
include hg

theorem differential_contract [DecidableEq σ] (hx : x ∈ forms ν W j)
    (closed : differential W ϖ g x = 0) (ne : ∀ I a, x I a ≠ 0 → c ⬝ᵥ a ≠ 0) :
    let Δ : End K (Series N σ) := (fun a ↦ ((c ⬝ᵥ a : ℤ) : K)⁻¹) • 1
    let H := contract (c · • Δ)
    let y := cut K W (H x)
    y ∈ forms ν W (j - 1) ∧ differential W ϖ g y = x := by
  intro Δ H y
  have weight_zero : ∀ m ∈ g.support, c ⬝ᵥ (m ·) = 0 := by
    simpa [Finsupp.weight_eq_sum, dotProduct, mul_comm] using (@hg ·)
  have comm (v) : Commute (nabla ϖ g v) Δ := by
    ext
    simp +contextual [Δ, nabla_apply, comp_def, weight_zero, smul_sub, smul_sum,
      smul_comm (_⁻¹ : K)]
  have homotopy : (koszul (nabla ϖ g) * H + H * koszul (nabla ϖ g)) x = x := by
    rw [koszul_contract fun v _ ↦ (comm v).smul_right _]
    ext I a
    trans (c ⬝ᵥ a) • Δ (x I) a
    ·
      simp +contextual [nabla_apply, smul_sub, smul_sum, sum_comm, weight_zero,
        Int.cast_smul_eq_zsmul, smul_comm (g.coeff _), ← natCast_zsmul, smul_smul, ← sum_smul,
        ← dotProduct.eq_1 c]
    ·
      by_cases zero : x I a = 0
      · simp [Δ, zero]
      · simp [Δ, ← Int.cast_smul_eq_zsmul K, -Int.cast_sum, ne I a zero]
  have hH : Filtered (-1) H := by
    constructor
    intro u I a zero
    replace zero : ∀ v ∉ I, u (insert v I) a = 0 := by grind [level]
    simp +contextual [H, contract, Δ, zero, mem_compl.1]
  refine ⟨hH.cut_mem hx fun I ↦ cut_apply_mem <| contract_mem fun v _ ↦
    zsmul_mem (dotProduct_smul_mem c (mem_forms.1 hx _).1).2 _, ?_⟩
  rw [← cut_eq_self hx, ← homotopy]
  simpa [y, Filtered.cut_mul hx] using congr(cut K W (H $closed))

theorem acyclic_of_weight (ne : ∀ I a, level I a ∈ W → c ⬝ᵥ a ≠ 0) : (dwork ν W g).Acyclic :=
  (acyclic_subcomplex _).2 fun _ x ⟨hx, closed⟩ ↦
    ⟨_, differential_contract hg hx closed (by grind)⟩

end Weil
