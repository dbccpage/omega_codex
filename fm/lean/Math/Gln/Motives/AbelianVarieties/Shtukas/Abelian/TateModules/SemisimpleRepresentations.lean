import Gln.Motives.AbelianVarieties.Shtukas.Galois.Order
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.Product
import Gln.Motives.AbelianVarieties.Representations.Factors.Semisimple
import Gln.Motives.AbelianVarieties.Weights.SatoTate.BaseChange
import Gln.Motives.AbelianVarieties.Weights.Examples.Semisimplification

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Abelian.TateModuleRepresentations
open Module Function Weights.Rep Representation Polynomial
open AutomorphicGLn.Factors (incl exists_retract equivOfIsCompl semisimple_of_separates)

variable {k G V W : Type} [Field k] [CharZero k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

def IsRat (x : k) : Prop := ∃ t : ℚ, x = t

theorem exists_rational (D : AddSubmonoid V) (hD : ∀ q : ℚ, ∀ x ∈ D, (q : k) • x ∈ D) {z : V}
    (hz : z ∈ Submodule.span k (D : Set V)) : ∃ w ∈ D, ∃ s : Finset V, (∀ x ∈ s, x ∈ D) ∧
      ∀ φ : V →ₗ[k] k, (∀ x ∈ s, IsRat (φ x)) → IsRat (φ z) → φ w = φ z := by
  obtain ⟨c, s, hs, -, rfl⟩ := Submodule.mem_span_iff_exists_finset_subset.1 hz
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero' k)
  have mul (x : k) (t : ℚ) : π (x * t) = π x * t := by
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  refine ⟨∑ x ∈ s, (π (c x) : k) • x, sum_mem fun x hx => hD _ _ (hs hx), s, hs, fun φ h ⟨t, ht⟩ => ?_⟩
  have : (π (φ (∑ x ∈ s, c x • x)) : k) = t := by rw [ht, ← one_mul (t : k), mul, hπ]; simp
  rw [ht, ← this]
  simp only [map_sum, map_smul, smul_eq_mul, Rat.cast_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨t, ht⟩ := h x hx
  rw [ht, mul, Rat.cast_mul]

variable [FiniteDimensional k V] [FiniteDimensional k W] {ρ : Representation k G V} {τ : Representation k G W}

theorem asAlgebraHom_mem (ρ : Representation k G V) (μ) : ρ.asAlgebraHom μ ∈ Submodule.span k (Set.range ρ) := by
  induction μ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | single g c => rw [asAlgebraHom_single]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

theorem linear_eq {T : Type} [AddCommGroup T] [Module k T] (a : End k V →ₗ[k] T) (b : End k W →ₗ[k] T)
    (h : ∀ g, a (ρ g) = b (τ g)) (μ) : a (ρ.asAlgebraHom μ) = b (τ.asAlgebraHom μ) := by
  induction μ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g c => simp only [asAlgebraHom_single, map_smul, h]

theorem semisimple_iff_trace : ρ.IsSemisimpleRepresentation ↔
    ∀ μ, (∀ g, LinearMap.trace k V (ρ g * ρ.asAlgebraHom μ) = 0) → ρ.asAlgebraHom μ = 0 :=
  ⟨fun h μ => Galois.eq_zero_of_trace h (asAlgebraHom_mem ρ μ),
    fun h => Weights.Examples.semisimple_iff.2 (Weights.SatoTate.complement_of_nondeg h)⟩

theorem semisimple_sub (h : ρ.IsSemisimpleRepresentation) (A : Subrepresentation ρ) :
    A.toRepresentation.IsSemisimpleRepresentation :=
  semisimple_of_separates fun _ n => ⟨_, _, _, _, incl A, h, fun e => n (Subtype.ext e)⟩

theorem exists_intertwining [Nontrivial W] (h : ρ.IsSemisimpleRepresentation) (h' : τ.IsSemisimpleRepresentation)
    (e : ρ.character = τ.character) : ∃ f : ρ.IntertwiningMap τ, f ≠ 0 := by
  classical
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).1 h
  let b := finBasis k V
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  let α := LinearMap.toSpanSingleton (MonoidAlgebra k G) (_ → ρ.asModule) fun i => ρ.asModuleEquiv.symm (b i)
  let β := LinearMap.toSpanSingleton (MonoidAlgebra k G) τ.asModule (τ.asModuleEquiv.symm w)
  have le : α.ker ≤ β.ker := fun μ hμ => by
    have z : ρ.asAlgebraHom μ = 0 := b.ext fun i => congrFun hμ i
    have : τ.asAlgebraHom μ = 0 := semisimple_iff_trace.1 h' μ fun g => by
      have := linear_eq (ρ := ρ) (τ := τ) (LinearMap.trace k V) (LinearMap.trace k W) (congrFun e)
        (MonoidAlgebra.of k G g * μ)
      simpa [z] using this.symm
    exact LinearMap.congr_fun this w
  obtain ⟨f, hf⟩ := IsSemisimpleModule.extension_property (α.ker.liftQ α le_rfl)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)) (α.ker.liftQ β le)
  by_contra! n
  have : f = 0 := LinearMap.pi_ext' fun i => by
    rw [LinearMap.zero_comp]
    exact (IntertwiningMap.equivLinearMapAsModule ρ τ).symm.map_eq_zero_iff.1 (n _)
  have z := LinearMap.congr_fun hf (Submodule.Quotient.mk 1)
  simp only [this, LinearMap.zero_comp, Submodule.liftQ_apply, β, LinearMap.toSpanSingleton_apply, one_smul] at z
  exact hw z.symm

theorem character_compl {A B : Subrepresentation ρ} (c : IsCompl A B) (g : G) :
    A.toRepresentation.character g + B.toRepresentation.character g = ρ.character g :=
  (LinearMap.trace_prodMap' _ _).symm.trans (congrFun (char_iso (equivOfIsCompl c)) g)

theorem nonempty_equiv (h : ρ.IsSemisimpleRepresentation) (h' : τ.IsSemisimpleRepresentation)
    (e : ρ.character = τ.character) : Nonempty (ρ.Equiv τ) := by
  have dim : finrank k V = finrank k W := by simpa using congrFun e 1
  obtain ⟨_, ⟨f, rfl⟩, min⟩ := wellFounded_lt.has_min (Set.range fun f : ρ.IntertwiningMap τ => f.toLinearMap.ker) ⟨_, 0, rfl⟩
  suffices inj : Injective f.toLinearMap from
    ⟨f.ofBijective ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).1 inj⟩⟩
  rw [← LinearMap.ker_eq_bot]
  by_contra ne
  have : Nontrivial f.ker.toSubmodule := Submodule.nontrivial_iff_ne_bot.2 ne
  obtain ⟨C, c⟩ := h'.exists_isCompl f.range
  have a : (quot f.ker).Equiv f.range.toRepresentation := .mk f.toLinearMap.quotKerEquivRange fun g =>
    Submodule.linearMap_qext _ (LinearMap.ext fun v => Subtype.ext (f.isIntertwining _ _ g v))
  have char (g) : C.toRepresentation.character g = f.ker.toRepresentation.character g := by
    linear_combination character_compl c g - congrFun e g + character_eq_add f.ker g + congrFun (char_iso a) g
  have : Nontrivial C.toSubmodule := by
    have : finrank k C.toSubmodule = finrank k f.ker.toSubmodule := by simpa using char 1
    exact nontrivial_of_finrank_pos (R := k) (this ▸ finrank_pos)
  obtain ⟨g, n⟩ := exists_intertwining (semisimple_sub h f.ker) (semisimple_sub h' C) (funext char).symm
  obtain ⟨r, hr⟩ := exists_retract h (f := incl f.ker) Subtype.val_injective
  have ker (v) (z : f v + (g (r v)).1 = 0) : f v = 0 :=
    (c.inf_eq_bot.le ⟨⟨v, rfl⟩, eq_neg_of_add_eq_zero_left z ▸ C.toSubmodule.neg_mem (g (r v)).2⟩ : f v ∈ (⊥ : Subrepresentation τ))
  refine min _ ⟨f + (incl C).comp (g.comp r), rfl⟩ ⟨ker, fun le => n (DFunLike.ext _ _ fun v => Subtype.ext ?_)⟩
  have : f v + (g (r (incl f.ker v))).1 = 0 := le v.2
  rwa [hr, show f v = 0 from v.2, zero_add] at this

theorem exists_of_commute (h : ρ.IsSemisimpleRepresentation) {x : End k V}
    (hx : ∀ u, (∀ g, Commute (ρ g) u) → Commute x u) : ∃ μ, ρ.asAlgebraHom μ = x := by
  classical
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).1 h
  let f : End (End (MonoidAlgebra k G) ρ.asModule) ρ.asModule :=
    { toFun := x
      map_add' := map_add x
      map_smul' := fun u v =>
        let u' := (IntertwiningMap.equivLinearMapAsModule ρ ρ).symm u
        LinearMap.congr_fun (hx u'.toLinearMap fun g => (u'.isIntertwining' g).symm) v }
  let b := finBasis k V
  obtain ⟨μ, hμ⟩ := jacobson_density f (Finset.univ.image fun i => ρ.asModuleEquiv.symm (b i))
  exact ⟨μ, b.ext fun i => (hμ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).symm⟩

theorem exists_central (h : τ.IsSemisimpleRepresentation) {f : ρ.IntertwiningMap τ} (inj : Injective f) :
    ∃ z, (∀ g, Commute (τ g) (τ.asAlgebraHom z)) ∧
      ∀ μ, LinearMap.trace k W (τ.asAlgebraHom z * τ.asAlgebraHom μ) = LinearMap.trace k V (ρ.asAlgebraHom μ) := by
  obtain ⟨r, hr⟩ := exists_retract h inj
  let l : End k W →ₗ[k] k :=
    { toFun := fun x => LinearMap.trace k V (r.toLinearMap ∘ₗ x ∘ₗ f.toLinearMap)
      map_add' := by simp [LinearMap.add_comp, LinearMap.comp_add]
      map_smul' := by simp [LinearMap.smul_comp, LinearMap.comp_smul] }
  have hl := linear_eq (ρ := τ) (τ := ρ) l (LinearMap.trace k V) fun g =>
    congrArg (LinearMap.trace k V) <| LinearMap.ext fun v => (congrArg r (f.isIntertwining _ _ g v).symm).trans (hr _)
  let E := τ.asAlgebraHom.toLinearMap.range
  let B : E →ₗ[k] Dual k E := ((LinearMap.mul k (End k W)).compr₂ (LinearMap.trace k W)).domRestrict₁₂ E E
  have : Injective B := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨_, μ, rfl⟩ z
    refine Subtype.ext (semisimple_iff_trace.1 h μ fun g => ?_)
    rw [LinearMap.trace_mul_comm]
    exact LinearMap.congr_fun z ⟨τ g, _, asAlgebraHom_of τ g⟩
  obtain ⟨⟨_, z, rfl⟩, hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 this (l.domRestrict E)
  have key (μ) : LinearMap.trace k W (τ.asAlgebraHom z * τ.asAlgebraHom μ) = LinearMap.trace k V (ρ.asAlgebraHom μ) :=
    (LinearMap.congr_fun hz ⟨_, μ, rfl⟩).trans (hl μ)
  refine ⟨z, fun g => ?_, key⟩
  have := semisimple_iff_trace.1 h (MonoidAlgebra.of k G g * z - z * MonoidAlgebra.of k G g)
  simp only [map_sub, map_mul, asAlgebraHom_of, mul_sub, sub_eq_zero] at this
  refine this fun s => ?_
  have a := key (MonoidAlgebra.of k G s * MonoidAlgebra.of k G g)
  have b := key (MonoidAlgebra.of k G g * MonoidAlgebra.of k G s)
  simp only [map_mul, asAlgebraHom_of] at a b
  rw [← mul_assoc, LinearMap.trace_mul_comm, a, LinearMap.trace_mul_comm, ← b, LinearMap.trace_mul_comm _ (τ s), mul_assoc]

theorem roots_rational {f : End k W} {f' : End k V}
    (h : ∀ j : ℕ, LinearMap.trace k W (f ^ (j + 1)) = LinearMap.trace k V (f' ^ j)) :
    f.charpoly.Splits ∧ ∀ a ∈ f.charpoly.roots, ∃ m n : ℕ, n ≠ 0 ∧ a = m / n := by
  classical
  let k' := AlgebraicClosure k
  have pow {T : Type} [AddCommGroup T] [Module k T] [FiniteDimensional k T] (f : End k T) (j : ℕ) :
      ((eigs (f.baseChange k')).map (· ^ j)).sum = algebraMap k k' (LinearMap.trace k T (f ^ j)) := by
    rw [← eigs_pow, ← trace_eq_sum, ← LinearMap.baseChange_pow, LinearMap.trace_baseChange]
  set s := eigs (f.baseChange k') with hs
  set t := eigs (f'.baseChange k')
  have poly (P : k'[X]) : (s.map fun a => P.eval a * a).sum = (t.map P.eval).sum := by
    induction P using Polynomial.induction_on' with
    | add P Q a b => simp only [eval_add, add_mul, Multiset.sum_map_add, a, b]
    | monomial j c =>
      simp only [eval_monomial, mul_assoc, ← pow_succ, Multiset.sum_map_mul_left]
      rw [pow, pow, h]
  have rat (a) (ha : a ∈ s) : ∃ m n : ℕ, n ≠ 0 ∧ a = m / n := by
    refine ⟨t.count a, s.count a, Multiset.count_ne_zero.2 ha, ?_⟩
    let P := Lagrange.basis (s + t).toFinset id a
    have one : P.eval a = 1 := Lagrange.eval_basis_self (v := id) (Set.injOn_id _) (by simp [ha])
    have zero (b) (ne : b ≠ a) (hb : b ∈ s ∨ b ∈ t) : P.eval b = 0 :=
      Lagrange.eval_basis_of_ne (v := id) ne.symm (by simpa using hb)
    have := poly P
    rw [Multiset.sum_map_eq_nsmul_single a fun b ne hb => by rw [zero b ne (.inl hb), zero_mul],
      Multiset.sum_map_eq_nsmul_single a fun b ne hb => zero b ne (.inr hb), one] at this
    rw [eq_div_iff (Nat.cast_ne_zero.2 (Multiset.count_ne_zero.2 ha))]
    simpa [mul_comm] using this
  rw [hs, eigs, LinearMap.charpoly_baseChange] at rat
  have sp : f.charpoly.Splits := .of_splits_map (algebraMap k k') (IsAlgClosed.splits _) fun a ha => by
    obtain ⟨m, n, -, rfl⟩ := rat a ha
    exact ⟨m / n, by simp⟩
  refine ⟨sp, fun a ha => ?_⟩
  obtain ⟨m, n, hn, e⟩ := rat (algebraMap k k' a) (by rw [sp.roots_map]; exact Multiset.mem_map_of_mem _ ha)
  exact ⟨m, n, hn, (algebraMap k k').injective (by simpa using e)⟩

theorem iSup_maxGen {f : End k W} (h : f.charpoly.Splits) : ⨆ a, f.maxGenEigenspace a = ⊤ := by
  classical
  have (n : k → ℕ) (s : Finset k) : (aeval f (∏ a ∈ s, (X - C a) ^ n a)).ker ≤ ⨆ a, f.maxGenEigenspace a := by
    induction s using Finset.induction with
    | empty => simp [End.one_eq_id]
    | insert a s ha ih =>
      have : IsCoprime ((X - C a) ^ n a) (∏ b ∈ s, (X - C b) ^ n b) := .prod_right fun b hb =>
        (pairwise_coprime_X_sub_C injective_id (ne_of_mem_of_not_mem hb ha).symm).pow
      rw [Finset.prod_insert ha, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime f this]
      refine sup_le (le_iSup_of_le a fun x hx => (End.mem_maxGenEigenspace ..).2 ⟨n a, ?_⟩) ih
      simpa [Algebra.algebraMap_eq_smul_one] using hx
  refine top_unique (le_trans ?_ (this (f.charpoly.roots.count ·) f.charpoly.roots.toFinset))
  rw [← Finset.prod_multiset_map_count, ← h.eq_prod_roots_of_monic f.charpoly_monic, f.aeval_self_charpoly]
  simp

section Pi
variable {I : Type} [Fintype I] {U : I → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
  [∀ i, FiniteDimensional k (U i)] (π : ∀ i, Representation k G (U i))

theorem semisimple_pi (h : ∀ i, (π i).IsSemisimpleRepresentation) : (piRep π).IsSemisimpleRepresentation :=
  semisimple_of_separates fun _ n => (Function.ne_iff.1 n).elim fun i hi =>
    ⟨_, _, _, π i, ⟨LinearMap.proj i, fun _ => rfl⟩, h i, hi⟩

theorem trace_pi [DecidableEq I] (f : End k (∀ i, U i)) :
    LinearMap.trace k _ f = ∑ i, LinearMap.trace k (U i) (LinearMap.proj i ∘ₗ f ∘ₗ LinearMap.single k U i) := by
  rw [Finset.sum_congr rfl fun i _ =>
    LinearMap.trace_comp_comm' (f ∘ₗ LinearMap.single k U i) (LinearMap.proj i : (∀ i, U i) →ₗ[k] U i), ← map_sum]
  congr 1
  refine LinearMap.ext fun x => ?_
  simp [← map_sum, Finset.univ_sum_single]

theorem character_pi (g : G) : (piRep π).character g = ∑ i, (π i).character g := by
  classical
  rw [character, trace_pi]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (LinearMap.ext fun x => by simp)

def directSumEquiv : (Representation.directSum π).Equiv (piRep π) :=
  .mk (DirectSum.linearEquivFunOnFintype k I U) fun _ => rfl

end Pi

end ShtukaTheory.Abelian.TateModuleRepresentations
