import Gln.Reciprocity.FontaineMazur.Boxes.Trace.Defs
import Gln.Reciprocity.FontaineMazur.Boxes.Trace.FunctionLattices

noncomputable section

open NumberField Polynomial Module Function

namespace FontaineMazurTheory.Boxes.Trace

variable {Γ : Type} [Group Γ] {W : FrobeniusSetting Γ} {B : Base} (T : Trace W B) {p n : ℕ} {φ k : Γ} {ι : Type}

def value (g : Γ) : 𝓞 B.E := invFun (algebraMap _ B.Adic) (T.τ g)

def dualValue (g : Γ) : 𝓞 B.E := invFun (algebraMap _ B.Adic) (T.χ g ^ T.w * T.τ g⁻¹)

theorem value_pow_spec (h : W.IsFrob p φ) (i : ℕ) : algebraMap _ _ (T.value (φ ^ i)) = T.τ (φ ^ i) ∧
    ‖B.emb (T.value (φ ^ i))‖ ≤ T.bound * √p ^ (i * T.w) := by
  obtain ⟨a, e, le⟩ := T.exists_value h i
  rw [value, ← e, leftInverse_invFun (Completion.algebraMap_injective B)]
  exact ⟨rfl, le⟩

theorem dualValue_pow_spec (h : W.IsFrob p φ) (i : ℕ) :
    algebraMap _ _ (T.dualValue (φ ^ i)) = p ^ (i * T.w) * T.τ (φ ^ i)⁻¹ ∧
      ‖B.emb (T.dualValue (φ ^ i))‖ ≤ T.bound * √p ^ (i * T.w) := by
  obtain ⟨a, e, le⟩ := T.exists_dualValue h i
  rw [dualValue, map_pow, T.χ_frob h, ← pow_mul, ← e, leftInverse_invFun (Completion.algebraMap_injective B)]
  exact ⟨rfl, le⟩

theorem algebraMap_value (h : W.IsFrob p φ) : algebraMap _ _ (T.value φ) = T.τ φ := by
  simpa using (T.value_pow_spec h 1).1

theorem norm_value_le (h : W.IsFrob p φ) : ‖B.emb (T.value φ)‖ ≤ T.bound * √p ^ T.w := by
  simpa using (T.value_pow_spec h 1).2

theorem algebraMap_dualValue (h : W.IsFrob p φ) : algebraMap _ _ (T.dualValue φ) = p ^ T.w * T.τ φ⁻¹ := by
  simpa using (T.dualValue_pow_spec h 1).1

theorem norm_dualValue_le (h : W.IsFrob p φ) : ‖B.emb (T.dualValue φ)‖ ≤ T.bound * √p ^ T.w := by
  simpa using (T.dualValue_pow_spec h 1).2

theorem exists_bound_le_pow : ∃ C : ℕ, ∀ p : ℕ, p.Prime → T.bound * √p ^ T.w ≤ (p : ℝ) ^ C := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt T.bound one_lt_two
  refine ⟨n + T.w, fun p hp => ?_⟩
  have two : (2 : ℝ) ≤ p := mod_cast hp.two_le
  rw [pow_add]
  gcongr
  · exact hn.le.trans (by gcongr)
  · exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩

def lattice : FunctionLattice Γ B where
  space := .span B.Adic (Set.range fun g x => T.τ (g * x))
  stable g := Submodule.span_le (p := .comap (.funLeft _ _ (g * ·)) (.span B.Adic _)) |>.2 <| by
    rintro _ ⟨h, rfl⟩
    exact Submodule.subset_span ⟨h * g, by ext; simp [mul_assoc]⟩
  determined := T.determined

theorem translate_mem (g : Γ) : (fun x => T.τ (g * x)) ∈ T.lattice.space := Submodule.subset_span ⟨g, rfl⟩

theorem τ_mem : T.τ ∈ T.lattice.space := by simpa using T.translate_mem 1

def level (n : ℕ) : Subgroup Γ := T.lattice.level n ⊓ congruence (lineRep T.χ) n

instance : (T.level n).Normal := inferInstanceAs (T.lattice.level n ⊓ _).Normal

instance : (T.level n).FiniteIndex := inferInstanceAs (T.lattice.level n ⊓ _).FiniteIndex

theorem level_anti : Antitone T.level := T.lattice.level_anti.inf (congruence_anti _)

theorem dvd_χ_sub_one (h : k ∈ T.level n) : B.gen ^ n ∣ T.χ k - 1 := mem_congruence_lineRep.1 h.2

theorem dvd_χ_pow_sub_one (h : k ∈ T.level n) (m : ℕ) : B.gen ^ n ∣ T.χ k ^ m - 1 := by
  simpa using T.dvd_χ_sub_one (pow_mem h m)

theorem dvd_τ_sub (h : k ∈ T.level n) (x y : Γ) : B.gen ^ n ∣ T.τ (x * k * y) - T.τ (x * y) := by
  simpa [mul_assoc] using T.lattice.dvd_of_mem_congruence h.1.1 (T.translate_mem x) y

theorem exists_mem_level : ∃ c : ℕ, ∀ n k, B.gen ^ n ∣ T.χ k - 1 →
    (∀ x y, B.gen ^ (n + c) ∣ T.τ (x * k * y) - T.τ (x * y)) → k ∈ T.level n := by
  obtain ⟨c, hc⟩ := T.lattice.exists_mem_level
  refine ⟨c, fun n k hχ h => ⟨hc n k fun f hf y => ?_, mem_congruence_lineRep.2 hχ⟩⟩
  induction hf using Submodule.span_induction with
  | mem f hf => obtain ⟨x, rfl⟩ := hf; simpa [mul_assoc] using h x y
  | zero => simp
  | add f f' _ _ a b => simpa [add_sub_add_comm] using dvd_add a b
  | smul a f _ b => simpa [mul_sub] using b.mul_left a

def rep : AdicRep Γ B where
  M := T.lattice.space
  ρ := T.lattice.ρ
  coarse := T.level 1
  coarse_fixes _ h := fixes_of_mem_congruence h.1.1

theorem rep_coarse : T.rep.coarse = T.level 1 := rfl

theorem level_le_kernel (h : 1 ≤ n) : T.level n ≤ T.rep.kernel n := by
  rw [AdicRep.kernel_eq_inf_congruence]
  exact le_inf (T.level_anti h) fun _ h => h.1.1

def vec : T.rep.M := ⟨T.τ, T.τ_mem⟩

def eval (x : Γ) : T.rep.M →ₗ[B.Adic] B.Adic := T.lattice.eval x

@[simp] theorem eval_vec (x : Γ) : T.eval x T.vec = T.τ x := rfl

@[simp] theorem eval_ρ (x g : Γ) (f : T.rep.M) : T.eval x (T.rep.ρ g f) = T.eval (g⁻¹ * x) f := rfl

theorem ext_eval {f f' : T.rep.M} (h : ∀ x, T.eval x f = T.eval x f') : f = f' := Subtype.ext (funext h)

theorem surjective_eval (x : Γ) : Surjective (T.eval x) :=
  T.lattice.surjective_eval T.τ_mem T.primitive.choose_spec x

theorem exists_form_vec : ∃ l : T.rep.M →ₗ[B.Adic] B.Adic, l T.vec = 1 := by
  obtain ⟨x, unit⟩ := T.primitive
  obtain ⟨c, hc⟩ := unit.exists_left_inv
  exact ⟨c • T.eval x, hc⟩

theorem rank_pos : 0 < T.rep.rank :=
  have := (T.surjective_eval 1).nontrivial
  Module.finrank_pos

theorem span_vec : Submodule.span B.Adic (Set.range (T.rep.ρ · T.vec)) = ⊤ := by
  refine top_unique (Submodule.span_span_coe_preimage.ge.trans (Submodule.span_mono ?_))
  rintro f ⟨g, e⟩
  exact ⟨g⁻¹, Subtype.ext (Eq.trans (funext fun x => congrArg (fun g => T.τ (g * x)) (inv_inv g)) e)⟩

theorem exists_basis_vec : ∃ (g : Fin T.rep.rank → Γ) (b : Basis (Fin T.rep.rank) B.Adic T.rep.M),
    ∀ i, b i = T.rep.ρ (g i) T.vec := by
  have := Module.finitePresentation_of_finite B.Adic T.rep.M
  obtain ⟨κ, a, b, h⟩ := Module.exists_basis_of_span_of_flat _ T.span_vec
  let e : κ ≃ Fin T.rep.rank := b.indexEquiv (finBasis _ _)
  exact ⟨a ∘ e.symm, b.reindex e, fun i => by simp [h]⟩

theorem aeval_poly (h : W.IsFrob p φ) : aeval (T.rep.ρ φ⁻¹) ((T.poly p).map (algebraMap _ B.Adic)) = 0 := by
  refine LinearMap.ext_on_range T.span_vec fun g => T.ext_eval fun y => ?_
  rw [aeval_eq_sum_range, (T.monic h).natDegree_map, T.natDegree_poly h]
  simp only [← map_pow, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul, eval_ρ]
  simpa [mul_assoc] using T.kills h g⁻¹ y

def reader (g : ι → Γ) : T.rep.Reader where
  form := T.eval
  form_mul _ _ _ _ := by simp
  surjective := T.surjective_eval
  weight := markWeight (T.level 1) g
  weight_mul _ := markWeight_mul g

@[simp] theorem reader_form_eq_eval (g : ι → Γ) : (T.reader g).form = T.eval := rfl

theorem reader_weight_eq_markWeight (g : ι → Γ) : (T.reader g).weight = markWeight (T.level 1) g := rfl

theorem isIntegralVector (g : ι → Γ) : (T.reader g).IsIntegralVector W T.vec :=
  T.exists_bound_le_pow.imp fun _ le _ φ h _ =>
    ⟨T.value φ, by simp [T.algebraMap_value h], (T.norm_value_le h).trans (le _ (W.prime_of_isFrob h))⟩

theorem isIntegral (g : ι → Γ) : (T.reader g).IsIntegral W :=
  top_unique (T.span_vec.ge.trans (Submodule.span_mono fun _ ⟨x, e⟩ => ⟨x, _, T.isIntegralVector g, e⟩))

theorem isBasis_auxLattice_of_isBasis {g : Fin T.rep.rank → Γ} (h : T.lattice.IsBasis g) : (T.reader g).IsBasis g :=
  ⟨h.independent, fun _ _ hk => h.near hk.1 _, fun _ => by
    rw [reader_weight_eq_markWeight, markWeight]; congr⟩

theorem isBalanced {g : Fin T.rep.rank → Γ} (h : T.lattice.IsBasis g) : (T.reader g).IsBalanced :=
  ⟨g, T.isBasis_auxLattice_of_isBasis h⟩

def marked : Fin T.rep.rank → Γ := T.lattice.exists_isBasis.choose

theorem isBasis_marked : T.lattice.IsBasis T.marked := T.lattice.exists_isBasis.choose_spec

def dual : AdicRep Γ B where
  M := T.lattice.hull.space
  ρ := twisted T.lattice.hull.ρ (T.χ ^ T.w)
  coarse := T.level 1
  coarse_fixes _ h := fixes_of_mem_congruence (mem_congruence_twisted h.1.2 (T.dvd_χ_pow_sub_one h _))

theorem dual_coarse : T.dual.coarse = T.level 1 := rfl

theorem dual_rank : T.dual.rank = T.rep.rank := T.lattice.finrank_hull

theorem level_le_dual_kernel (h : 1 ≤ n) : T.level n ≤ T.dual.kernel n := by
  rw [AdicRep.kernel_eq_inf_congruence]
  exact le_inf (T.level_anti h) fun _ h => mem_congruence_twisted h.1.2 (T.dvd_χ_pow_sub_one h _)

def dualEval (x : Γ) : T.dual.M →ₗ[B.Adic] B.Adic := T.lattice.hull.eval x

def incl : T.rep.M →ₗ[B.Adic] T.dual.M := Submodule.inclusion T.lattice.le_hull

@[simp] theorem dualEval_incl (x : Γ) (f : T.rep.M) : T.dualEval x (T.incl f) = T.eval x f := rfl

@[simp] theorem dualEval_ρ (x g : Γ) (f : T.dual.M) :
    T.dualEval x (T.dual.ρ g f) = T.χ g ^ T.w * T.dualEval (g⁻¹ * x) f := rfl

theorem ext_dualEval {f f' : T.dual.M} (h : ∀ x, T.dualEval x f = T.dualEval x f') : f = f' :=
  Subtype.ext (funext h)

theorem ρ_incl (g : Γ) (f : T.rep.M) : T.dual.ρ g (T.incl f) = T.χ g ^ T.w • T.incl (T.rep.ρ g f) := rfl

theorem incl_injective : Injective T.incl := Submodule.inclusion_injective T.lattice.le_hull

theorem exists_incl_eq : ∃ c : ℕ, ∀ f' : T.dual.M, ∃ f, T.incl f = B.gen ^ c • f' :=
  T.lattice.exists_smul_mem.imp fun _ h f' => ⟨⟨_, h f'.1 f'.2⟩, rfl⟩

theorem surjective_dualEval (x : Γ) : Surjective (T.dualEval x) := .of_comp (g := T.incl) (T.surjective_eval x)

theorem exists_form_incl_vec : ∃ l : T.dual.M →ₗ[B.Adic] B.Adic, l (T.incl T.vec) = 1 := by
  obtain ⟨x, unit⟩ := T.primitive
  obtain ⟨c, hc⟩ := unit.exists_left_inv
  exact ⟨c • T.dualEval x, hc⟩

theorem exists_basis_dual [Finite ι] {g : ι → Γ} (h : T.lattice.IsBasis g) :
    ∃ b : Basis ι B.Adic T.dual.M, ∀ i, b.coord i = T.dualEval (g i) :=
  h.exists_basis.imp fun _ hb i => LinearMap.ext fun f => hb f i

theorem span_dualEval : Submodule.span B.Adic (Set.range T.dualEval) = ⊤ := by
  obtain ⟨b, hb⟩ := T.exists_basis_dual T.isBasis_marked
  refine top_unique (b.dualBasis.span_eq.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨i, rfl⟩
  exact ⟨_, (hb i).symm.trans (by simp)⟩

end FontaineMazurTheory.Boxes.Trace
