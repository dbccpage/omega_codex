import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FieldExtension.MatrixModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Matrices

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Near.Second

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Submodule MulOpposite Filter
open Grand.Lift (Carrier moduleProduct vec vec_mem moduleProduct_le_iff gc_moduleProduct)

variable {K R V N E E' E'' α β : Type} [OpField K] [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup N] [Module R N] [AddCommGroup E] [Module Kᵐᵒᵖ E]
  [AddCommGroup E'] [Module Kᵐᵒᵖ E'] [AddCommGroup E''] [Module Kᵐᵒᵖ E''] [Fintype α] [Fintype β] (φ : K →+* Module.End R V)

variable (E) in
def relations : Submodule R (E →₀ V) :=
  span R {x | ∃ (a b : E) (c : K) (v : V), x = .single (a + op c • b) v - .single a v - .single b (φ c v)}

variable (E) in
def WildTensorProduct : Type := (E →₀ V) ⧸ relations E φ

instance : AddCommGroup (WildTensorProduct E φ) := inferInstanceAs (AddCommGroup (_ ⧸ relations E φ))

instance : Module R (WildTensorProduct E φ) := inferInstanceAs (Module R (_ ⧸ relations E φ))

namespace WildTensorProduct

theorem rule (a b : E) (c v) : (relations E φ).mkQ (.single (a + op c • b) v) = (relations E φ).mkQ (.single a v) + (relations E φ).mkQ (.single b (φ c v)) :=
  (Submodule.Quotient.eq _).2 (subset_span ⟨a, b, c, v, (sub_sub ..).symm⟩)

def tm : E →+ V →ₗ[R] WildTensorProduct E φ := .mk' (fun a => (relations E φ).mkQ ∘ₗ Finsupp.lsingle a) fun a b => LinearMap.ext fun v => by
  have := rule φ a b 1 v; rwa [op_one, one_smul, map_one] at this

theorem op_smul_wildTmul (c : K) (a : E) (v) : tm φ (op c • a) v = tm φ a (φ c v) := by
  have : tm φ (0 + op c • a) v = tm φ 0 v + tm φ a (φ c v) := rule φ 0 a c v
  simpa using this

variable {φ}

@[elab_as_elim] theorem induction {p : WildTensorProduct E φ → Prop} (x) (tm : ∀ a v, p (tm φ a v)) (add : ∀ x y, p x → p y → p (x + y)) : p x := by
  obtain ⟨x, rfl⟩ := mkQ_surjective _ x
  induction x using Finsupp.induction_linear with
  | zero => exact (map_zero (WildTensorProduct.tm φ (0 : E))).subst (tm 0 0)
  | add _ _ a b => exact add _ _ a b
  | single a v => exact tm a v

@[ext] theorem ext {f g : WildTensorProduct E φ →ₗ[R] N} (h : ∀ a v, f (tm φ a v) = g (tm φ a v)) : f = g := LinearMap.ext fun x => induction x h (by simp +contextual)

def lift (f : E →+ V →ₗ[R] N) (h : ∀ c a v, f (op c • a) v = f a (φ c v)) : WildTensorProduct E φ →ₗ[R] N :=
  liftQ _ (Finsupp.lsum ℕ f) (span_le.2 (by rintro _ ⟨a, b, c, v, rfl⟩; simp [-Finsupp.coe_lsum, Finsupp.lsum_single, h]))

@[simp] theorem lift_wildTmul (f : E →+ V →ₗ[R] N) (h a v) : lift f h (tm φ a v) = f a v := Finsupp.lsum_single ℕ f a v

variable (φ) in
def map (f : E →ₗ[Kᵐᵒᵖ] E') : WildTensorProduct E φ →ₗ[R] WildTensorProduct E' φ := lift ((tm φ).comp f.toAddMonoidHom) (by simp [op_smul_wildTmul])

@[simp] theorem map_wildTmul (f : E →ₗ[Kᵐᵒᵖ] E') (a v) : map φ f (tm φ a v) = tm φ (f a) v := lift_wildTmul ..

variable (φ) in
def sum (e : α → E) : (α → V) →ₗ[R] WildTensorProduct E φ := ∑ i, tm φ (e i) ∘ₗ .proj i

theorem sum_apply (e : α → E) (v) : sum φ e v = ∑ i, tm φ (e i) (v i) := by simp [sum]

variable (K) in
def comb (e : α → E) : (α → K) →ₗ[Kᵐᵒᵖ] E where
  toFun ξ := ∑ i, op (ξ i) • e i
  map_add' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by simp [Finset.smul_sum, mul_smul]

theorem comb_apply (e : α → E) (ξ) : comb K e ξ = ∑ i, op (ξ i) • e i := rfl

@[simp] theorem comb_single [DecidableEq α] (e : α → E) (i c) : comb K e (Pi.single i c) = op c • e i :=
  (Fintype.sum_eq_single i (by simp +contextual)).trans (by simp)

theorem range_comb (e : α → E) : (comb K e).range = span Kᵐᵒᵖ (.range e) := by
  classical
  exact le_antisymm (fun _ ⟨_, h⟩ => h ▸ sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)) (span_le.2 fun _ ⟨i, h⟩ => ⟨Pi.single i 1, by simpa⟩)

theorem sum_vec (e : α → E) (ξ v) : sum φ e (vec φ ξ v) = tm φ (comb K e ξ) v := by simp [sum_apply, comb_apply, op_smul_wildTmul]

theorem wildTmul_mem_range_sum {e : α → E} {a} (h : a ∈ (comb K e).range) (v) : tm φ a v ∈ (sum φ e).range := let ⟨ξ, k⟩ := h; ⟨_, k ▸ sum_vec e ξ v⟩

theorem eventually_mem (x : WildTensorProduct E φ) : ∀ᶠ s : Finset E in atTop, x ∈ (sum φ (Subtype.val : s → E)).range :=
  induction x (fun a v => (eventually_ge_atTop {a}).mono fun s m => wildTmul_mem_range_sum ((range_comb _).ge (subset_span (by simpa using m))) v)
    fun _ _ p q => (p.and q).mono fun _ m => add_mem m.1 m.2

theorem mem_tensor_comap {f : (α → K) →ₗ[Kᵐᵒᵖ] β → K} {g : (α → V) →ₗ[R] β → V} (e : ∀ ξ v, g (vec φ ξ v) = vec φ (f ξ) v) {X y} (m : g y ∈ moduleProduct φ X) : y ∈ moduleProduct φ (X.comap f) := by
  obtain ⟨s, m⟩ := mem_iSup_iff_exists_finset.1 ((iSup_subtype' (α := Submodule R _)).le m)
  have fg : (span Kᵐᵒᵖ (Subtype.val '' (s : Set X))).FG := fg_span (s.finite_toSet.image _)
  obtain ⟨C, c, -⟩ := (saturated_iff_fg.2 fg).exists_isCompl
  obtain ⟨q, k⟩ : ∃ q : (β → K) →ₗ[Kᵐᵒᵖ] β → K, q.ker = span _ (Subtype.val '' (s : Set X)) := ⟨C.subtype ∘ₗ projectionOnto _ _ c, by simp [LinearMap.ker_comp]⟩
  obtain ⟨p, h⟩ := Grand.Lift.exists_on φ q
  refine (gc_moduleProduct φ).monotone_l (a := ⊤ ⊓ (q ∘ₗ f).ker) (fun ξ n => mem_comap.2 (span_le.2 (Subtype.coe_image_subset _ _) (k.le n.2))) (Grand.Lift.Seen.mem_moduleProduct_inf_ker (φ := φ) (N := ⊤) (F := .univ)
    (fun _ _ z => funext fun i => z i (by simp)) Module.Finite.fg_top (q ∘ₗ f) (p ∘ₗ g) (by simp [e, h]) ?_ (iSup₂_le (a := p.ker) (fun ξ n => ?_) m))
  · classical
    convert sum_mem (t := .univ) fun k _ => vec_mem (φ := φ) (mem_top (x := Pi.single k (1 : K))) (y k)
    ext i; rw [Finset.sum_apply, Fintype.sum_eq_single i (by simp +contextual)]; simp
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.mem_ker, h, k.ge (subset_span ⟨ξ, n, rfl⟩)]; ext; simp

theorem ker_sum (e : α → E) : (sum φ e).ker = moduleProduct φ (comb K e).ker := by
  classical
  refine le_antisymm (fun v z => ?_) (moduleProduct_le_iff.2 fun ξ m v => by simp [sum_vec, LinearMap.mem_ker.1 m])
  have key : ∀ x ∈ relations E φ, ∀ᶠ s : Finset E in atTop, (fun a : s => x a) ∈ moduleProduct φ (comb K (Subtype.val : s → E)).ker := fun x m => by
    induction m using span_induction with
    | zero => exact .of_forall fun _ => zero_mem _
    | add _ _ _ _ p q => exact (p.and q).mono fun _ m => add_mem m.1 m.2
    | smul c _ _ p => exact p.mono fun _ => smul_mem _ c
    | mem _ m =>
      obtain ⟨a, b, c, v, rfl⟩ := m
      filter_upwards [eventually_ge_atTop {a + op c • b, a, b}] with s m
      convert vec_mem (φ := φ) (N := (comb K (Subtype.val : s → E)).ker)
        (ξ := Pi.single ⟨a + op c • b, m (by simp)⟩ 1 - Pi.single ⟨a, m (by simp)⟩ 1 - Pi.single ⟨b, m (by simp)⟩ c) (by simp) v
      simp [Finsupp.single_apply, Pi.single_apply, Subtype.ext_iff, eq_comm, apply_ite φ, DFunLike.ite_apply]
  obtain ⟨s, m, sub⟩ := ((key (∑ i, .single (e i) (v i)) ((Quotient.mk_eq_zero _).1 ((map_sum (mkQ _) ..).trans ((sum_apply e v).symm.trans z)))).and
    (eventually_ge_atTop (Finset.univ.image e))).exists
  let j (i) : s := ⟨e i, sub (by simp)⟩
  convert mem_tensor_comap (φ := φ) (f := ∑ i, .single _ _ (j i) ∘ₗ .proj i) (g := ∑ i, .single _ _ (j i) ∘ₗ .proj i) (y := v) (X := (comb K (Subtype.val : s → E)).ker)
    (fun ξ v => by ext; simp [Pi.single_apply, apply_ite φ, DFunLike.ite_apply]) (by convert m; simp [Finsupp.single_apply, Pi.single_apply, Subtype.ext_iff, j, eq_comm])
  ext; simp [comb_apply e, j]

theorem exact {f : E →ₗ[Kᵐᵒᵖ] E'} {g : E' →ₗ[Kᵐᵒᵖ] E''} (h : Function.Exact f g) : Function.Exact (map φ f) (map φ g) :=
  LinearMap.exact_of_comp_eq_zero_of_ker_le_range (by ext; simp [h.apply_apply_eq_zero]) fun x z => by
    obtain ⟨s, v, rfl⟩ := (eventually_mem x).exists
    refine moduleProduct_le_iff (Y := (map φ f).range.comap (sum φ _)).2 (fun ξ m v => ?_) ((ker_sum fun a : s => g a).le (by simpa [sum_apply] using z))
    obtain ⟨a, e⟩ := (h (comb K Subtype.val ξ)).1 (by simpa [comb_apply] using m)
    exact ⟨tm φ a v, by rw [map_wildTmul, e, sum_vec]⟩

theorem length_wildTensorProduct [BigLength R] (M : Carrier K R) : moduleLength R (WildTensorProduct E M.φ) = moduleLength R M.V * moduleLength Kᵐᵒᵖ E := by
  have fin : Grand.ParametrisedFamilies.gauge R (⊤ : Submodule R M.V) ⊥ ≠ ⊤ := by simpa using M.fin
  have one {α : Type} [Fintype α] (e : α → E) : moduleLength R (sum M.φ e).range = moduleLength R M.V * moduleLength Kᵐᵒᵖ (comb K e).range := by
    have k : moduleLength R (sum M.φ e).ker = moduleLength R M.V * moduleLength Kᵐᵒᵖ (comb K e).ker := by
      have d : Monotone fun s : Finset (comb K e).ker => span Kᵐᵒᵖ (Subtype.val '' (s : Set (comb K e).ker)) := fun _ _ l => span_mono (Set.image_mono l)
      rw [ker_sum, show (comb K e).ker = ⨆ s : Finset (comb K e).ker, span Kᵐᵒᵖ (Subtype.val '' (s : Set (comb K e).ker)) from
        le_antisymm (by exact fun x m => mem_iSup_of_mem ({⟨x, m⟩} : Finset (comb K e).ker) (subset_span (by simp))) (iSup_le fun _ => span_le.2 (Subtype.coe_image_subset _ _)), (gc_moduleProduct _).l_iSup,
        moduleLength_iSup_of_directed d.directed_le, moduleLength_iSup_of_directed (A := fun s : Finset (comb K e).ker => moduleProduct M.φ (span Kᵐᵒᵖ (Subtype.val '' (s : Set (comb K e).ker))))
          ((gc_moduleProduct M.φ).monotone_l.comp d).directed_le, ENNReal.mul_iSup]
      refine iSup_congr fun s => ?_
      have := Grand.Lift.Seen.gauge_moduleProduct_bot (φ := M.φ) (F := .univ) _ fin (fun _ _ z => funext fun i => z i (by simp)) (fg_span (s.finite_toSet.image Subtype.val))
      rw [← Rk.top_bot_subtype] at this; simpa [-Gauge.top_bot_subtype] using! this
    have all : moduleLength R (α → M.V) = moduleLength R M.V * moduleLength Kᵐᵒᵖ (α → K) := by
      simpa [mul_comm, show moduleLength Kᵐᵒᵖ (α → K) = Rk (⊤ : Submodule Kᵐᵒᵖ (α → K)) ⊥ from rfl] using (Grand.ParametrisedFamilies.gauge R).pi (fun _ : α => (⊤ : Submodule R M.V)) fun _ => ⊥
    refine (ENNReal.add_right_inj (ne_top_of_le_ne_top (all.trans_ne (ENNReal.mul_ne_top M.fin (Rk_ne_top Module.Finite.fg_top _))) (moduleLength_submodule_le (sum M.φ e).ker))).1 ?_
    rw [← moduleLength_eq_ker_add_range, k, ← mul_add, ← moduleLength_eq_ker_add_range, all]
  have mono : Monotone fun s : Finset E => (comb K (Subtype.val : s → E)).range := fun _ _ l => by simpa [range_comb] using span_mono l
  have a := moduleLength_iSup_of_directed mono.directed_le
  have b := moduleLength_iSup_of_directed (Monotone.directed_le (f := fun s : Finset E => (sum M.φ (Subtype.val : s → E)).range) fun s t l => by
    rintro _ ⟨v, rfl⟩; rw [sum_apply]; exact sum_mem fun i _ => wildTmul_mem_range_sum (mono l ((range_comb _).ge (subset_span ⟨i, rfl⟩))) _)
  rw [eq_top_iff'.2 fun x => mem_iSup_of_mem {x} ((range_comb _).ge (subset_span (by simp))), moduleLength_top] at a
  rw [eq_top_iff'.2 fun x => (eventually_mem x).exists.elim fun s m => mem_iSup_of_mem s m, moduleLength_top] at b
  simp only [a, b, one, ENNReal.mul_iSup]

variable (φ) in
abbrev functor : ModuleCat.{0} Kᵐᵒᵖ ⥤ ModuleCat.{0} R where
  obj E := .of R (WildTensorProduct E φ)
  map f := ModuleCat.ofHom (map φ f.hom)

instance : (functor φ).Additive where

instance : (functor φ).PreservesHomology := (functor φ).preservesHomology_of_map_exact fun _ e =>
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 (exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 e))

end WildTensorProduct

end FormsAsCovers.Summit.Near.Second
