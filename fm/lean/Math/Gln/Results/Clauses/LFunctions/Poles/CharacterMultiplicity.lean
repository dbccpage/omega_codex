import Gln.Results.Clauses.LFunctions.Poles.Steps

set_option autoImplicit false

open Matrix Module
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.LFunctionPoles.Count

section
variable {E A V : Type} [Field E] [Ring A] [Algebra E A] [AddCommGroup V] [Module E V] [FiniteDimensional E V]

def Good (ψ : A →ₐ[E] E) (T : A → E) (m : E) : Prop :=
  ∃ a, ψ a = 1 ∧ ∀ b c, ψ b = 1 → ψ c = 1 → T (b * a * c) = m

theorem Good.add {ψ : A →ₐ[E] E} {T T' : A → E} {m m' : E} (h : Good ψ T m) (h' : Good ψ T' m') :
    Good ψ (fun a => T a + T' a) (m + m') := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨a', ha', h'⟩ := h'
  refine ⟨a * a', by rw [map_mul, ha, ha', mul_one], fun b c hb hc => ?_⟩
  have e1 := h b (a' * c) hb (by rw [map_mul, ha', hc, mul_one])
  have e2 := h' (b * a) c (by rw [map_mul, ha, hb, mul_one]) hc
  simp only [mul_assoc] at e1 e2 ⊢
  rw [e1, e2]

theorem Good.unique {ψ : A →ₐ[E] E} {T : A → E} {m m' : E} (h : Good ψ T m) (h' : Good ψ T m') : m = m' := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨a', ha', h'⟩ := h'
  have e1 := h 1 a' (map_one ψ) ha'
  have e2 := h' a 1 ha (map_one ψ)
  rw [one_mul] at e1
  rw [mul_one] at e2
  rw [← e1, e2]

def rt (f : Module.End E V) (W : Submodule E V) : E :=
  if h : ∀ x ∈ W, f x ∈ W then LinearMap.trace E W (f.restrict h) else 0

theorem rt_top_eq_trace (f : Module.End E V) : rt f ⊤ = LinearMap.trace E V f := by
  have h : ∀ x ∈ (⊤ : Submodule E V), f x ∈ (⊤ : Submodule E V) := fun _ _ => Submodule.mem_top
  rw [rt, dif_pos h]
  exact LinearMap.trace_restrict_eq_of_forall_mem ⊤ f (fun _ => Submodule.mem_top) h

omit [FiniteDimensional E V] in
theorem rt_bot_eq_zero (f : Module.End E V) : rt f ⊥ = 0 := by
  unfold rt
  split_ifs with h
  · rw [show f.restrict h = 0 from LinearMap.ext fun _ => Subsingleton.elim _ _, map_zero]
  · rfl

theorem rt_eq_of_mapsTo_le (f : Module.End E V) {W U : Submodule E V} (hle : W ≤ U) (h : ∀ x ∈ U, f x ∈ W) : rt f U = rt f W := by
  have hU : ∀ x ∈ U, f x ∈ U := fun x hx => hle (h x hx)
  have hW : ∀ x ∈ W, f x ∈ W := fun x hx => h x (hle hx)
  rw [rt, rt, dif_pos hU, dif_pos hW]
  have e1 : f.restrict hU = Submodule.inclusion hle ∘ₗ f.restrict h := LinearMap.ext fun _ => rfl
  have e2 : f.restrict hW = f.restrict h ∘ₗ Submodule.inclusion hle := LinearMap.ext fun _ => rfl
  rw [e1, e2, LinearMap.trace_comp_comm']

theorem rt_sub_one_eq_sub_finrank (f : Module.End E V) {W : Submodule E V} (h : ∀ x ∈ W, f x ∈ W) :
    rt (f - 1) W = rt f W - finrank E W := by
  have h' : ∀ x ∈ W, (f - 1) x ∈ W := fun x hx => W.sub_mem (h x hx) hx
  rw [rt, rt, dif_pos h, dif_pos h']
  have e : (f - 1).restrict h' = f.restrict h - LinearMap.id := LinearMap.ext fun _ => rfl
  rw [e, map_sub, LinearMap.trace_id]

variable (φ : A →ₐ[E] Module.End E V) (ψ : A →ₐ[E] E) {W U : Submodule E V}

omit [FiniteDimensional E V] in
theorem kill_finset (hW : ∀ a, ∀ x ∈ W, φ a x ∈ W) (hU : ∀ a, ∀ x ∈ U, φ a x ∈ U) (hle : W ≤ U)
    (hmin : ∀ X : Submodule E V, (∀ a, ∀ x ∈ X, φ a x ∈ X) → W ≤ X → X ≤ U → X ≤ W ∨ U ≤ X)
    (hn : ¬ ∀ a, ∀ x ∈ U, φ a x - ψ a • x ∈ W) (s : Finset V) :
    (∀ x ∈ s, x ∈ U) → ∃ a, ψ a = 1 ∧ ∀ x ∈ s, φ a x ∈ W := by
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨1, map_one ψ, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert v s _ ih =>
    intro hs
    have hv : v ∈ U := hs v (Finset.mem_insert_self v s)
    obtain ⟨a, ha, has⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
    let X : Submodule E V :=
      { carrier := {x | ∃ b, ψ b = 0 ∧ (∀ u ∈ s, φ b u ∈ W) ∧ x - φ b v ∈ W}
        zero_mem' := ⟨0, map_zero ψ, fun u _ => by simp, by simp⟩
        add_mem' := by
          rintro x y ⟨b, hb, hb1, hb2⟩ ⟨c, hc, hc1, hc2⟩
          refine ⟨b + c, by rw [map_add, hb, hc, add_zero], fun u hu => ?_, ?_⟩
          · rw [map_add, LinearMap.add_apply]
            exact W.add_mem (hb1 u hu) (hc1 u hu)
          · rw [map_add, LinearMap.add_apply, add_sub_add_comm]
            exact W.add_mem hb2 hc2
        smul_mem' := by
          rintro t x ⟨b, hb, hb1, hb2⟩
          refine ⟨t • b, by rw [map_smul, hb, smul_zero], fun u hu => ?_, ?_⟩
          · rw [map_smul, LinearMap.smul_apply]
            exact W.smul_mem t (hb1 u hu)
          · rw [map_smul, LinearMap.smul_apply, ← smul_sub]
            exact W.smul_mem t hb2 }
    let Y : Submodule E V :=
      { carrier := {x | x ∈ U ∧ ∀ c, φ c x - ψ c • x ∈ W}
        zero_mem' := ⟨U.zero_mem, fun c => by simp⟩
        add_mem' := by
          rintro x y ⟨hx, hx1⟩ ⟨hy, hy1⟩
          refine ⟨U.add_mem hx hy, fun c => ?_⟩
          rw [map_add, smul_add, add_sub_add_comm]
          exact W.add_mem (hx1 c) (hy1 c)
        smul_mem' := by
          rintro t x ⟨hx, hx1⟩
          refine ⟨U.smul_mem t hx, fun c => ?_⟩
          rw [map_smul, smul_comm, ← smul_sub]
          exact W.smul_mem t (hx1 c) }
    have hY : Y ≤ W := by
      refine (hmin Y ?_ ?_ ?_).resolve_right fun h => hn fun c x hx => (h hx).2 c
      · rintro b x ⟨hx, hx1⟩
        refine ⟨hU b x hx, fun c => ?_⟩
        have e : φ c (φ b x) - ψ c • φ b x = (φ (c * b) x - ψ (c * b) • x) - ψ c • (φ b x - ψ b • x) := by
          rw [map_mul, map_mul, Module.End.mul_apply, mul_smul, smul_sub]
          abel
        rw [e]
        exact W.sub_mem (hx1 _) (W.smul_mem _ (hx1 _))
      · exact fun x hx => ⟨hle hx, fun c => W.sub_mem (hW c x hx) (W.smul_mem _ hx)⟩
      · exact fun x hx => hx.1
    have hX : X ≤ W ∨ U ≤ X := by
      refine hmin X ?_ ?_ ?_
      · rintro c x ⟨b, hb, hb1, hb2⟩
        refine ⟨c * b, by rw [map_mul, hb, mul_zero], fun u hu => ?_, ?_⟩
        · rw [map_mul, Module.End.mul_apply]
          exact hW c _ (hb1 u hu)
        · rw [map_mul, Module.End.mul_apply, ← map_sub]
          exact hW c _ hb2
      · exact fun x hx => ⟨0, map_zero ψ, fun u _ => by simp, by simpa using hx⟩
      · rintro x ⟨b, -, -, hb2⟩
        have := U.add_mem (hle hb2) (hU b v hv)
        rwa [sub_add_cancel] at this
    rcases hX with hX | hX
    · refine ⟨a, ha, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · refine hY ⟨hU a x hv, fun c => hX ⟨c * a - ψ c • a, ?_, fun u hu => ?_, ?_⟩⟩
        · rw [map_sub, map_mul, map_smul, smul_eq_mul, sub_self]
        · rw [map_sub, map_mul, map_smul, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply]
          exact W.sub_mem (hW c _ (has u hu)) (W.smul_mem _ (has u hu))
        · rw [map_sub φ, map_mul, map_smul, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, sub_self]
          exact W.zero_mem
      · exact has x hx
    · obtain ⟨b, hb, hb1, hb2⟩ := hX (hU a v hv)
      refine ⟨a - b, by rw [map_sub, ha, hb, sub_zero], fun x hx => ?_⟩
      rw [map_sub, LinearMap.sub_apply]
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb2
      · exact W.sub_mem (has x hx) (hb1 x hx)

theorem step (hW : ∀ a, ∀ x ∈ W, φ a x ∈ W) (hU : ∀ a, ∀ x ∈ U, φ a x ∈ U) (hlt : W < U)
    (hmin : ∀ X : Submodule E V, (∀ a, ∀ x ∈ X, φ a x ∈ X) → W ≤ X → X ≤ U → X ≤ W ∨ U ≤ X)
    (P : Prop) (hP : P ↔ ∀ a, ∀ x ∈ U, φ a x - ψ a • x ∈ W) :
    Good ψ (fun a => rt (φ a) U - rt (φ a) W) (if P then 1 else 0) := by
  by_cases h : P
  · rw [if_pos h]
    have h := hP.1 h
    obtain ⟨v, hv, hv'⟩ := SetLike.exists_of_lt hlt
    have hXU : W ⊔ Submodule.span E {v} ≤ U := sup_le hlt.le ((Submodule.span_singleton_le_iff_mem v U).2 hv)
    have hX : U = W ⊔ Submodule.span E {v} := by
      refine le_antisymm ((hmin _ (fun a x hx => ?_) le_sup_left hXU).resolve_left fun h' => hv' (h' ?_)) hXU
      · have := (W ⊔ Submodule.span E {v}).add_mem (Submodule.mem_sup_left (h a x (hXU hx))) (Submodule.smul_mem _ (ψ a) hx)
        rwa [sub_add_cancel] at this
      · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
    have hd : finrank E U = finrank E W + 1 := by
      rw [hX]
      exact Submodule.finrank_sup_span_singleton hv'
    refine ⟨1, map_one ψ, fun b c hb hc => ?_⟩
    have h1 : ψ (b * 1 * c) = 1 := by rw [mul_one, map_mul, hb, hc, mul_one]
    generalize b * 1 * c = a at h1
    have e := rt_eq_of_mapsTo_le (φ a - 1) hlt.le fun x hx => by
      have := h a x hx
      rwa [h1, one_smul] at this
    rw [rt_sub_one_eq_sub_finrank _ (hU a), rt_sub_one_eq_sub_finrank _ (hW a), hd] at e
    push_cast at e
    show rt (φ a) U - rt (φ a) W = 1
    linear_combination e
  · rw [if_neg h]
    obtain ⟨s, hs⟩ : U.FG := IsNoetherian.noetherian U
    obtain ⟨a, ha, has⟩ := kill_finset φ ψ hW hU hlt.le hmin (fun h' => h (hP.2 h')) s
      fun x hx => hs ▸ Submodule.subset_span hx
    have hk : U ≤ W.comap (φ a) := by
      rw [← hs]
      exact Submodule.span_le.2 fun x hx => has x hx
    refine ⟨a, ha, fun b c _ _ => sub_eq_zero.2 (rt_eq_of_mapsTo_le _ hlt.le fun x hx => ?_)⟩
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    exact hW b _ (hk (hU c x hx))

end

section
variable {G E : Type} [Group G] [Field E] {r : ℕ} (ρ : G →* GL (Fin r) E) (χ : G →* E)

def act : MonoidAlgebra E G →ₐ[E] Module.End E (Fin r → E) :=
  (Matrix.toLinAlgEquiv' (R := E) (n := Fin r)).toAlgHom.comp
    (MonoidAlgebra.lift E (Matrix (Fin r) (Fin r) E) G ((Units.coeHom _).comp ρ))

def groupAlgebraCharacter : MonoidAlgebra E G →ₐ[E] E := MonoidAlgebra.lift E E G χ

theorem act_of (g : G) : act ρ (MonoidAlgebra.of E G g) = Matrix.toLin' (ρ g).val := by
  rw [act, AlgHom.comp_apply, MonoidAlgebra.lift_of]
  rfl

theorem chr_of (g : G) : groupAlgebraCharacter χ (MonoidAlgebra.of E G g) = χ g := MonoidAlgebra.lift_of χ g

theorem stable_iff (X : Submodule E (Fin r → E)) :
    (∀ g, ∀ v ∈ X, (ρ g).val *ᵥ v ∈ X) ↔ ∀ a, ∀ x ∈ X, act ρ a x ∈ X := by
  refine ⟨fun h a x hx => ?_, fun h g v hv => ?_⟩
  · induction a using MonoidAlgebra.induction_on with
    | of g => rw [act_of]; exact h g x hx
    | add a b ha hb => rw [map_add, LinearMap.add_apply]; exact X.add_mem ha hb
    | smul t a ha => rw [map_smul, LinearMap.smul_apply]; exact X.smul_mem t ha
  · have := h (MonoidAlgebra.of E G g) v hv
    rwa [act_of] at this

theorem acts_iff (W U : Submodule E (Fin r → E)) :
    (∀ g, ∀ v ∈ U, (ρ g).val *ᵥ v - χ g • v ∈ W) ↔ ∀ a, ∀ x ∈ U, act ρ a x - groupAlgebraCharacter χ a • x ∈ W := by
  refine ⟨fun h a x hx => ?_, fun h g v hv => ?_⟩
  · induction a using MonoidAlgebra.induction_on with
    | of g => rw [act_of, chr_of]; exact h g x hx
    | add a b ha hb =>
      rw [map_add, map_add, LinearMap.add_apply, add_smul, add_sub_add_comm]
      exact W.add_mem ha hb
    | smul t a ha =>
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_assoc, ← smul_sub]
      exact W.smul_mem t ha
  · have := h (MonoidAlgebra.of E G g) v hv
    rwa [act_of, chr_of] at this

theorem good_irreducible (h : IsIrreducible ρ) :
    Good (groupAlgebraCharacter χ) (fun a => LinearMap.trace E _ (act ρ a))
      (if (∀ g, (ρ g).val = χ g • (1 : Matrix (Fin r) (Fin r) E)) then 1 else 0) := by
  haveI : Nonempty (Fin r) := ⟨⟨0, h.1⟩⟩
  have := step (act ρ) (groupAlgebraCharacter χ) (W := ⊥) (U := ⊤) (fun a x hx => by rw [(Submodule.mem_bot E).1 hx, map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ => Submodule.mem_top) bot_lt_top
    (fun X hX _ _ => (h.2 X ((stable_iff ρ X).2 hX)).imp le_of_eq ge_of_eq)
    (∀ g, (ρ g).val = χ g • (1 : Matrix (Fin r) (Fin r) E)) (by
      rw [← acts_iff]
      refine forall_congr' fun g => ⟨fun e v _ => ?_, fun e => ?_⟩
      · rw [e, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
        exact Submodule.zero_mem _
      · refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
        rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec]
        exact sub_eq_zero.1 ((Submodule.mem_bot E).1 (e v Submodule.mem_top)))
  simp only [rt_top_eq_trace, rt_bot_eq_zero, sub_zero] at this
  exact this

theorem good_series (W : ℕ → Submodule E (Fin r → E)) (h0 : W 0 = ⊥) (n : ℕ)
    (h : ∀ i < n, Minimal (fun U => W i < U ∧ ∀ g, ∀ v ∈ U, (ρ g).val *ᵥ v ∈ U) (W (i + 1))) :
    Good (groupAlgebraCharacter χ) (fun a => rt (act ρ a) (W n))
      (∑ i ∈ Finset.range n, if (∀ g, ∀ v ∈ W (i + 1), (ρ g).val *ᵥ v - χ g • v ∈ W i) then 1 else 0) := by
  induction n with
  | zero => exact ⟨1, map_one _, fun _ _ _ _ => by rw [Finset.sum_range_zero, h0]; exact rt_bot_eq_zero _⟩
  | succ n ih =>
    have hn := h n n.lt_succ_self
    have hW : ∀ a, ∀ x ∈ W n, act ρ a x ∈ W n := by
      cases n with
      | zero =>
        intro a x hx
        rw [h0] at hx
        rw [(Submodule.mem_bot E).1 hx, map_zero]
        exact Submodule.zero_mem _
      | succ n => exact (stable_iff ρ _).1 (h n (by omega)).1.2
    have := (ih fun i hi => h i (by omega)).add (step (act ρ) (groupAlgebraCharacter χ) hW ((stable_iff ρ _).1 hn.1.2) hn.1.1
      (fun X hX h1 h2 => h1.eq_or_lt.imp ge_of_eq fun h3 => hn.2 ⟨h3, (stable_iff ρ X).2 hX⟩ h2) _ (acts_iff ρ χ _ _))
    rw [Finset.sum_range_succ]
    simp only [add_sub_cancel] at this
    exact this

theorem good_sum {ι : Type} (d : ι → ℕ) (τ : ∀ i, G →* GL (Fin (d i)) E) (M : Multiset ι) :
    (∀ i ∈ M, IsIrreducible (τ i)) → Good (groupAlgebraCharacter χ) (fun a => (M.map fun i => LinearMap.trace E _ (act (τ i) a)).sum)
      ((M.filter fun i => ∀ g, (τ i g).val = χ g • (1 : Matrix (Fin (d i)) (Fin (d i)) E)).card : ℕ) := by
  induction M using Multiset.induction_on with
  | empty => exact fun _ => ⟨1, map_one _, fun _ _ _ _ => by simp⟩
  | cons i M ih =>
    intro h
    have := (good_irreducible (τ i) χ (h i (Multiset.mem_cons_self i M))).add
      (ih fun j hj => h j (Multiset.mem_cons_of_mem hj))
    simp only [Multiset.map_cons, Multiset.sum_cons]
    by_cases hi : ∀ g, (τ i g).val = χ g • (1 : Matrix (Fin (d i)) (Fin (d i)) E)
    · rw [if_pos hi] at this
      rw [Multiset.filter_cons, if_pos hi, Multiset.card_add, Multiset.card_singleton, Nat.cast_add, Nat.cast_one]
      exact this
    · rw [if_neg hi, zero_add] at this
      rw [Multiset.filter_cons, if_neg hi, zero_add]
      exact this

end

end MainClauses.ArithmeticGeometry.LFunctionPoles.Count

namespace MainClauses.ArithmeticGeometry.LFunctionPoles
open Count

theorem s_count : St_count := by
  intro G E _ _ _ _ r ρ ι M d τ χ hirr htr n W h0 hn hmin
  have h1 := good_series ρ χ W h0 n hmin
  have h2 := good_sum χ d τ M hirr
  have e : (fun a => rt (act ρ a) (W n)) = fun a => (M.map fun i => LinearMap.trace E _ (act (τ i) a)).sum := by
    funext a
    rw [hn, rt_top_eq_trace]
    induction a using MonoidAlgebra.induction_on with
    | of g => simp only [act_of, Matrix.trace_toLin'_eq]; exact htr g
    | add a b ha hb => simp only [map_add, Multiset.sum_map_add, ha, hb]
    | smul t a ha => simp only [map_smul, smul_eq_mul, Multiset.sum_map_mul_left, ha]
  rw [e, Finset.sum_boole] at h1
  have h3 := Nat.cast_injective (R := E) (h2.unique h1)
  refine h3.trans ?_
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]

end MainClauses.ArithmeticGeometry.LFunctionPoles
