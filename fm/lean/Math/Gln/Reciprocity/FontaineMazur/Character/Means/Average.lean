import Gln.Reciprocity.FontaineMazur.Character.Means.Constituents
import Gln.ForMathlib.LinearAlgebra.Nilpotent.Basic
import Gln.ForMathlib.RepresentationTheory.Reductivity.Theorems

noncomputable section

open Module Finset Function

namespace FontaineMazurTheory.Character

variable {k G ι : Type} [Field k] [Group G] {τ f f' : G → k} {m m' : k} {H N : Subgroup G}

def HasAverage (f : G → k) (m : k) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → k) (g : ι → G), ∑ i, c i = 1 ∧ ∀ x y, ∑ i, c i * f (x * g i * y) = m

namespace HasAverage

theorem const (m : k) : HasAverage (fun _ : G => m) m := ⟨Unit, inferInstance, 1, 1, by simp⟩

theorem add (h : HasAverage f m) (h' : HasAverage f' m') : HasAverage (f + f') (m + m') := by
  obtain ⟨ι, _, c, g, one, h⟩ := h
  obtain ⟨κ, _, c', g', one', h'⟩ := h'
  refine ⟨ι × κ, inferInstance, fun i => c i.1 * c' i.2, fun i => g i.1 * g' i.2, ?_, fun x y => ?_⟩
  · simp [Fintype.sum_prod_type, ← mul_sum, one, one']
  simp only [Pi.add_apply, mul_add, sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type_right, ← one_mul m, ← one', sum_mul]
    refine sum_congr rfl fun j _ => ?_
    simp only [← h x (g' j * y), mul_sum, mul_assoc, mul_left_comm (c' j)]
  · rw [Fintype.sum_prod_type, ← one_mul m', ← one, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [← h' (x * g i) y, mul_sum, mul_assoc]

theorem smul (h : HasAverage f m) (a : k) : HasAverage (a • f) (a * m) :=
  let ⟨ι, i, c, g, one, h⟩ := h
  ⟨ι, i, c, g, one, fun x y => by simp [mul_left_comm _ a, ← mul_sum, h]⟩

theorem translate (h : HasAverage f m) (a b : G) : HasAverage (fun x => f (a * x * b)) m :=
  let ⟨ι, i, c, g, one, h⟩ := h
  ⟨ι, i, c, g, one, fun x y => by simpa only [mul_assoc] using h (a * x) (y * b)⟩

theorem sum {f : ι → G → k} {m : ι → k} (h : ∀ i, HasAverage (f i) (m i)) (s : Finset ι) :
    HasAverage (∑ i ∈ s, f i) (∑ i ∈ s, m i) := by
  induction s using Finset.cons_induction with
  | empty => exact const 0
  | cons i s _ ih => rw [sum_cons, sum_cons]; exact (h i).add ih

theorem mul_eq [Fintype ι] (h : HasAverage f m) (c : ι → k) (g : ι → G) (eq : ∀ x, ∑ i, c i * f (x * g i) = m') :
    (∑ i, c i) * m = m' := by
  obtain ⟨κ, _, d, x, one, h⟩ := h
  calc (∑ i, c i) * m = ∑ i, c i * ∑ j, d j * f (1 * x j * g i) := by simp only [h, sum_mul]
    _ = ∑ j, d j * ∑ i, c i * f (x j * g i) := by simp only [mul_sum, one_mul, mul_left_comm (c _)]; exact sum_comm
    _ = m' := by simp only [eq, ← sum_mul, one, one_mul]

theorem unique (h : HasAverage f m) (h' : HasAverage f m') : m = m' := by
  obtain ⟨ι, _, c, g, one, h'⟩ := h'
  simpa [one] using h.mul_eq (m' := m') c g fun x => by simpa using h' x 1

theorem of_mem_translates (h : HasAverage f m) (mem : f' ∈ translates f) : ∃ m', HasAverage f' m' := by
  induction mem using Submodule.span_induction with
  | mem _ mem => obtain ⟨g, rfl⟩ := mem; exact ⟨m, by simpa using h.translate g 1⟩
  | zero => exact ⟨0, const 0⟩
  | add _ _ _ _ h h' => exact ⟨_, h.choose_spec.add h'.choose_spec⟩
  | smul a _ _ h => exact ⟨_, h.choose_spec.smul a⟩

theorem smul_mem_translates {χ : G →* k} (h : HasAverage (fun g => f g * χ g⁻¹) m) : m • ⇑χ ∈ translates f := by
  obtain ⟨ι, _, c, g, -, h⟩ := h
  convert Submodule.sum_mem _ fun i (_ : i ∈ univ) => Submodule.smul_mem _ (c i * χ (g i)⁻¹) (translate_mem f (g i))
  ext y
  simp only [← h 1 y, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, sum_mul, one_mul, mul_inv_rev, map_mul]
  refine sum_congr rfl fun i _ => ?_
  have : χ y⁻¹ * χ y = 1 := by rw [← map_mul]; simp
  linear_combination c i * f (g i * y) * χ (g i)⁻¹ * this

end HasAverage

variable [CharZero k]

theorem hasAverage_comp {Q : Type} [Group Q] [Fintype Q] {π : G →* Q} (onto : Surjective π) (ψ : Q → k) :
    HasAverage (ψ ∘ π) (∑ q, (Fintype.card Q : k)⁻¹ * ψ q) := by
  choose g hg using onto
  refine ⟨Q, inferInstance, fun _ => (Fintype.card Q : k)⁻¹, g, by simp, fun x y => ?_⟩
  exact Fintype.sum_equiv ((Equiv.mulLeft (π x)).trans (Equiv.mulRight (π y))) _ _ (by simp [hg])

theorem IsIrreducibleTrace.hasAverage_zero (h : IsIrreducibleTrace ⊤ τ) (ne : τ ≠ 1) : HasAverage τ 0 := by
  obtain ⟨n, φ, onto, eq⟩ := h.exists_algHom
  let ε := MonoidAlgebra.lift k (Matrix (Fin 1) (Fin 1) k) G 1
  have one (g) : ε (MonoidAlgebra.of k G g) = 1 := MonoidAlgebra.lift_of ..
  have onto' : Surjective ε := fun A => ⟨A 0 0 • 1, by ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]⟩
  obtain ⟨g, hg⟩ := Function.ne_iff.1 ne
  obtain ⟨a, h₁, h₀⟩ := exists_separating (n := 0) onto' onto (a := MonoidAlgebra.of k G g)
    (by rw [← eq, one]; simpa using hg.symm)
  obtain ⟨ι, _, c, g, rfl⟩ := exists_eq_sum_smul_of a
  simp only [map_sum, map_smul, one] at h₁ h₀
  refine ⟨ι, inferInstance, c, g, by simpa using congrArg Matrix.trace h₁, fun x y => ?_⟩
  have := congrArg (fun A => (φ (MonoidAlgebra.of k G x) * A * φ (MonoidAlgebra.of k G y)).trace) h₀
  simpa only [eq, map_mul, mul_sum, sum_mul, Matrix.trace_sum, mul_smul_comm, smul_mul_assoc, Matrix.trace_smul,
    smul_eq_mul, mul_zero, zero_mul, Matrix.trace_zero] using this

theorem IsTrace.sum_eq_zero_of_normal [Fintype ι] [N.Normal] [N.FiniteIndex] (h : IsTrace H τ) (le : N ≤ H)
    (c : ι → k) (g : ι → G) (mem : ∀ i, g i ∈ N) (zero : ∀ z ∈ N, ∑ i, c i * τ (z * g i) = 0) (γ : G) :
    ∑ i, c i * τ (γ * g i) = 0 := by
  by_cases hγ : γ ∉ H
  · exact sum_eq_zero fun i _ => by rw [h.zero _ (by rwa [mul_mem_cancel_right (le (mem i))]), mul_zero]
  obtain ⟨n, ρ, eq⟩ := h.exists_rep
  let u (i) : H := ⟨γ * g i, mul_mem (not_not.1 hγ) (le (mem i))⟩
  let X := ∑ i, c i • ρ (u i)
  have step (z) : ρ z * X = ∑ i, c i • ρ (z * u i) := by simp [X, mul_sum]
  have key (j : ℕ) (z : H) (hz : z * γ ^ (j + 1) ∈ N) : (ρ z * X ^ (j + 1)).trace = 0 := by
    induction j generalizing z with
    | zero => simpa [step, -map_mul, ← eq, u, mul_assoc] using zero _ hz
    | succ j ih =>
      rw [pow_succ', ← mul_assoc, step, sum_mul, Matrix.trace_sum]
      refine sum_eq_zero fun i _ => ?_
      rw [smul_mul_assoc, Matrix.trace_smul, ih, smul_zero]
      rw [← QuotientGroup.eq_one_iff] at hz ⊢
      rw [← hz, pow_succ' γ (j + 1)]
      simp [u, (QuotientGroup.eq_one_iff _).2 (mem i), mul_assoc]
  have nil : IsNilpotent (X ^ N.index) := Matrix.isNilpotent_of_trace_pow_eq_zero fun j => by
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := N)) j.add_one_ne_zero)
    simpa [← hl, pow_mul] using key l 1 (by simpa [← hl, pow_mul] using pow_mem (N.pow_index_mem γ) (j + 1))
  simpa [X, ← eq, u] using (Matrix.isNilpotent_trace_of_isNilpotent nil.of_pow).eq_zero

theorem IsTrace.sum_eq_zero_of_res [Fintype ι] [N.Normal] [N.FiniteIndex] (h : IsTrace H τ) (le : N ≤ H)
    (c : ι → k) (g : ι → G) (zero : ∀ z, ∑ i, c i * res N τ (z * g i) = 0) : ∑ i, c i * τ (g i) = 0 := by
  classical
  let := Fintype.ofFinite (G ⧸ N)
  rw [← Fintype.sum_fiberwise (fun i => (g i : G ⧸ N))]
  refine sum_eq_zero fun q _ => ?_
  induction q using QuotientGroup.induction_on with | H γ => ?_
  have iff (i) : (g i : G ⧸ N) = γ ↔ γ⁻¹ * g i ∈ N := by rw [eq_comm, QuotientGroup.eq]
  have := h.sum_eq_zero_of_normal (ι := {i // (g i : G ⧸ N) = γ}) le (c ·) (γ⁻¹ * g ·) (fun i => (iff i).1 i.2) ?_ γ
  · simpa using this
  intro z hz
  rw [← zero (z * γ⁻¹)]
  refine Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun i hi => ?_) fun i => ?_
  · rw [res_of_notMem, mul_zero]
    rw [mul_assoc, mul_mem_cancel_left hz, ← iff]
    exact fun e => hi ⟨⟨i, e⟩, rfl⟩
  · rw [mul_assoc z, res_of_mem (mul_mem hz ((iff i).1 i.2))]

variable [IsAlgClosed k]

theorem IsTrace.exists_average_nat (h : IsTrace ⊤ τ) : ∃ m : ℕ, HasAverage τ m := by
  obtain ⟨n, θ, irr, rfl⟩ := h.exists_eq_sum
  have (i : Fin n) : ∃ m : ℕ, HasAverage (θ i) m := by
    by_cases e : θ i = 1
    · exact ⟨1, by rw [e, Nat.cast_one]; exact .const 1⟩
    · exact ⟨0, by simpa using (irr i).1.hasAverage_zero e⟩
  choose m hm using this
  exact ⟨∑ i, m i, by simpa using HasAverage.sum hm univ⟩

theorem IsTrace.exists_average_of_normal [hN : N.Normal] [N.FiniteIndex] (h : IsTrace N τ) : ∃ m, HasAverage τ m := by
  obtain ⟨n, x, hx⟩ := exists_isTransversal (le_top (a := N))
  obtain ⟨m, hm⟩ := (h.sum_conj hx).exists_average_nat
  obtain ⟨i, hi, -⟩ := hx.existsUnique 1 trivial
  refine hm.of_mem_translates (IsSummand.mem_translates (H := N) ⟨h, ?_⟩)
  have tr (γ : G) : IsTrace N fun g => τ (γ⁻¹ * g * γ) := by
    convert h.comp (MulAut.conj γ⁻¹).toMonoidHom using 1
    · ext g; simp [hN.mem_comm_iff (b := γ)]
    · ext g; simp
  convert sum_induction (s := univ.erase i) _ (IsTrace N) (fun _ _ => IsTrace.add) isTrace_zero fun i _ => tr (x i)
  ext g
  simp [h.conj (x i) (by simpa using hi)]

theorem IsTrace.exists_average [H.FiniteIndex] (h : IsTrace H τ) : ∃ m, HasAverage τ m := by
  obtain ⟨m, ι, _, c, g, one, hm⟩ := (h.restrict H.normalCore_le).exists_average_of_normal
  refine ⟨∑ i, c i * τ (g i), ι, inferInstance, c, g, one, fun x y => ?_⟩
  have := h.sum_eq_zero_of_res H.normalCore_le (Sum.elim c (-c)) (Sum.elim (x * g · * y) g) fun z => by
    simpa [← mul_assoc, add_neg_eq_zero] using (hm (z * x) y).trans (hm z 1).symm
  simpa [add_neg_eq_zero] using this

open Science.ChevalleyTensorSemisimple

omit [CharZero k] [IsAlgClosed k] in
theorem exists_sum_character_eq {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ρ : Representation k G V} (hρ : ρ.IsSemisimpleRepresentation) : ∃ (ι : Type) (_ : Fintype ι) (c : ι → k) (g : ι → G),
      ∑ i, c i = 1 ∧ ∀ x, ∑ i, c i * ρ.character (x * g i) = finrank k ρ.invariants := by
  classical
  let ε := MonoidAlgebra.lift k k G 1
  have one (g) : ε (MonoidAlgebra.of k G g) = 1 := MonoidAlgebra.lift_of ..
  have fix (a) {v} (hv : v ∈ ρ.invariants) : ρ.asAlgebraHom a v = ε a • v := by
    induction a using MonoidAlgebra.induction_on with
    | of g => rw [one, ρ.asAlgebraHom_of, hv g, one_smul]
    | add _ _ h h' => simp [h, h', add_smul]
    | smul _ _ h => simp [h, mul_smul]
  have single (v) : ∃ a, ε a = 1 ∧ ρ.asAlgebraHom a v ∈ ρ.invariants := by
    let W := (LinearMap.ker ε.toLinearMap).map (ρ.asAlgebraHom.toLinearMap.flip v)
    have mem (w) : w ∈ W ↔ ∃ a, ε a = 0 ∧ ρ.asAlgebraHom a v = w := Iff.rfl
    obtain ⟨W', stable, compl⟩ := semisimple_iff.1 hρ W fun g w hw => by
      obtain ⟨a, zero, rfl⟩ := (mem w).1 hw
      exact (mem _).2 ⟨MonoidAlgebra.of k G g * a, by simp [zero], by simp⟩
    obtain ⟨w, hw, w', hw', e⟩ := Submodule.mem_sup.1 (compl.sup_eq_top.ge (Submodule.mem_top (x := v)))
    obtain ⟨a, zero, rfl⟩ := (mem w).1 hw
    obtain rfl : ρ.asAlgebraHom (1 - a) v = w' := by simp [eq_sub_of_add_eq' e]
    refine ⟨1 - a, by simp [zero], fun g => sub_eq_zero.1 ?_⟩
    exact Submodule.disjoint_def.1 compl.disjoint _
      ((mem _).2 ⟨(MonoidAlgebra.of k G g - 1) * (1 - a), by simp [one, -MonoidAlgebra.of_apply], by
        rw [map_mul, map_sub _ _ 1, ρ.asAlgebraHom_of, map_one]; rfl⟩) (sub_mem (stable g _ hw') hw')
  have all (s : Finset V) : ∃ a, ε a = 1 ∧ ∀ v ∈ s, ρ.asAlgebraHom a v ∈ ρ.invariants := by
    induction s using Finset.induction with
    | empty => exact ⟨1, by simp⟩
    | insert v s _ ih =>
      obtain ⟨a, ha, inv⟩ := ih
      obtain ⟨b, hb, inv'⟩ := single (ρ.asAlgebraHom a v)
      refine ⟨b * a, by simp [ha, hb], (forall_mem_insert ..).2 ⟨by rwa [map_mul], fun w hw => ?_⟩⟩
      rw [map_mul, Module.End.mul_apply, fix b (inv w hw)]
      exact Submodule.smul_mem _ _ (inv w hw)
  obtain ⟨s, span⟩ := Module.Finite.fg_top (R := k) (M := V)
  obtain ⟨a, ha, inv⟩ := all s
  have proj : LinearMap.IsProj ρ.invariants (ρ.asAlgebraHom a) :=
    ⟨fun v => Submodule.span_le (p := ρ.invariants.comap (ρ.asAlgebraHom a)).2 inv (span.ge trivial),
      fun v hv => by rw [fix a hv, ha, one_smul]⟩
  have left (x) : ρ x * ρ.asAlgebraHom a = ρ.asAlgebraHom a := LinearMap.ext fun v => proj.1 v x
  obtain ⟨ι, _, c, g, rfl⟩ := exists_eq_sum_smul_of a
  refine ⟨ι, inferInstance, c, g, by simpa only [map_sum, map_smul, one, smul_eq_mul, mul_one] using ha, fun x => ?_⟩
  rw [← proj.trace, ← left x]
  simp [Representation.character, mul_sum]

theorem IsIrreducibleTrace.exists_sum_mul_dual (h : IsIrreducibleTrace H τ) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → k) (g : ι → H),
      ∑ i, c i = 1 ∧ ∀ x ∈ H, ∑ i, c i * (τ (x * g i) * τ (x * g i)⁻¹) = 1 := by
  obtain ⟨n, pos, ρ, span, eq⟩ := h.exists_rep
  have : NeZero n := ⟨pos.ne'⟩
  let π := ofMatrix ρ
  have char (g : H) : π.character g = τ g := (Matrix.trace_toLin'_eq (ρ g)).trans (eq g).symm
  have : π.IsIrreducible := by
    have : Nontrivial (Subrepresentation π) :=
      ⟨⊥, ⊤, fun e => bot_ne_top (α := Submodule k (Fin n → k)) (congrArg Subrepresentation.toSubmodule e)⟩
    refine ⟨fun W => or_iff_not_imp_left.2 fun ne => top_unique fun w _ => ?_⟩
    obtain ⟨v, mem, hv⟩ := W.toSubmodule.ne_bot_iff.1 fun e => ne (Subrepresentation.ext e)
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.1 hv
    have (A : Matrix (Fin n) (Fin n) k) : A.mulVec v ∈ W.toSubmodule :=
      Submodule.span_le (p := W.toSubmodule.comap (Matrix.toLin'.toLinearMap.flip v)).2
        (Set.range_subset_iff.2 fun g => W.apply_mem_toSubmodule g mem) (span.ge (Submodule.mem_top (x := A)))
    change w ∈ W.toSubmodule
    convert this (.of fun a => Pi.single i (w a / v i))
    ext a
    simp [Matrix.mulVec, hi]
  obtain ⟨ι, _, c, g, one, sum⟩ := exists_sum_character_eq (semisimple_of_hasCoeffsIn (π := π) inferInstance
    (hasCoeffsIn_linHom (ρ := π) fun ξ v => Algebra.subset_adjoin ⟨ξ, v, .inl rfl⟩))
  refine ⟨ι, inferInstance, c, g, one, fun x hx => ?_⟩
  simpa [(π.invariantsEquivIntertwiningMap π).finrank_eq, char, mul_comm (τ (x * _))] using sum ⟨x, hx⟩

theorem IsIrreducibleTrace.hasAverage_ind [H.FiniteIndex] (h : IsIrreducibleTrace H τ) :
    HasAverage (ind H fun g => τ g * τ g⁻¹) 1 := by
  have tr : IsTrace H fun g => τ g * τ g⁻¹ := h.isTrace.mul h.isTrace.dual
  obtain ⟨m, hm⟩ := tr.exists_average
  obtain ⟨n, x, hx⟩ := exists_isTransversal (le_top (a := H))
  obtain ⟨ι, _, c, g, one, sum⟩ := h.exists_sum_mul_dual
  have := hm.mul_eq (m' := 1) (fun i : Fin n × ι => c i.2) (fun i => x i.1 * g i.2) fun y => by
    obtain ⟨i, hi, unique⟩ := hx.existsUnique y⁻¹ trivial
    simp only [← mul_inv_rev, inv_mem_iff] at hi unique
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single i fun j ne => sum_eq_zero fun a _ => ?_]
    · simpa only [mul_assoc] using sum _ hi
    · rw [h.zero, zero_mul, mul_zero]
      rw [← mul_assoc, mul_mem_cancel_right (g a).2]
      exact mt (unique j) ne
  convert HasAverage.sum (fun i => hm.translate (x i)⁻¹ (x i)) univ using 1
  · ext y; rw [hx.ind_eq tr.conj, Finset.sum_apply]
  · simpa [Fintype.sum_prod_type, one] using this.symm

end FontaineMazurTheory.Character
