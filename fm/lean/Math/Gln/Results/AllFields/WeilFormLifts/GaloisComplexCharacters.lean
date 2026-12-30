import Gln.Results.AllFields.Lifts.ArchimedeanWeilGroups
import Gln.Results.AllFields.LawsOfLifts.CompositionFactors
import Gln.Results.Clauses.AutomorphicForms.Functoriality.CompactForm
import Gln.Results.Clauses.LFunctions.RankinSelberg.ArchimedeanParameters
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.Statement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace SectionsAndComplements.Close.Gr.Side
open MainClauses.ArithmeticGeometry ArchimedeanWeilGroup.WeilGroupStructure FunctorialLifts.Weil
open ArchimedeanLanglandsParameter (W complexQuasiCharacter)

def ch (p : ℤ × ℤ) : ℂˣ →* ℂ := ⟨⟨fun z => z ^ p.1 * conj (z : ℂ) ^ p.2, by simp⟩, fun z w => by
  simp only [Units.val_mul, map_mul, mul_zpow]
  ring⟩

theorem complexCharacter_apply (p z) : ch p z = z ^ p.1 * conj (z : ℂ) ^ p.2 := rfl

theorem complexCharacter_add₃ (p q z) : ch (p + q) z = ch p z * ch q z := by
  rw [complexCharacter_apply, complexCharacter_apply, complexCharacter_apply, Prod.fst_add, Prod.snd_add, zpow_add₀ z.ne_zero, zpow_add₀ ((map_ne_zero _).2 z.ne_zero), mul_mul_mul_comm]

theorem complexCharacter_neg (p z) : ch (-p) z = ch p z⁻¹ := by
  rw [complexCharacter_apply, complexCharacter_apply, Prod.fst_neg, Prod.snd_neg, Units.val_inv_eq_inv_val, map_inv₀, _root_.inv_zpow', _root_.inv_zpow']

theorem ch_eq (p) (z : ℂˣ) : ch p z = complexQuasiCharacter (p.1 - p.2) ((p.1 + p.2) / 2) z := by
  have n : (‖(z : ℂ)‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.ne_zero)
  have z0 := z.ne_zero
  rw [complexCharacter_apply, complexQuasiCharacter, mul_div_cancel₀ _ two_ne_zero, ← Int.cast_add, cpow_intCast, eq_div_of_mul_eq z0 (conj_mul' z), sq, div_zpow, div_zpow, mul_zpow, zpow_sub₀ z0, zpow_sub₀ n, zpow_add₀ n]
  field_simp

def alg : Subalgebra ℂ (ℂˣ → ℂ) := Algebra.adjoin ℂ (Set.range fun p => ch p)

theorem complexCharacter_mem_algebra (p) : ⇑(ch p) ∈ alg := Algebra.subset_adjoin ⟨p, rfl⟩

theorem comp_mem {X : Type} {S : Set (X → ℂ)} {f} (h : f ∈ Algebra.adjoin ℂ S) (φ : ℂˣ → X) (s : ∀ g ∈ S, (fun u => g (φ u)) ∈ alg) : (fun u => f (φ u)) ∈ alg := by
  induction h using Algebra.adjoin_induction with
  | mem g m => exact s g m
  | algebraMap c => exact alg.algebraMap_mem c
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact mul_mem a b

theorem inv_mem {f} (h : f ∈ alg) : (fun u => f u⁻¹) ∈ alg := comp_mem h _ fun _ ⟨p, e⟩ => e ▸ (funext (complexCharacter_neg p) : ⇑(ch (-p)) = _) ▸ complexCharacter_mem_algebra (-p)

theorem sum_mem' {ι : Type} [Fintype ι] {f : ι → ℂˣ → ℂ} (h : ∀ i, f i ∈ alg) : (fun u => ∑ i, f i u) ∈ alg :=
  (Finset.sum_fn Finset.univ f) ▸ sum_mem fun i _ => h i

theorem integral {ι : Type} [Fintype ι] (α : ι → ℂˣ →* ℂ) (h : (fun u => ∑ b, α b u) ∈ alg) (b) : ∃ p, α b = ch p := by
  by_contra! ne
  refine (linearIndependent_monoidHom ℂˣ ℂ).notMem_span_image (s := {α b}ᶜ) (fun x => x rfl) ?_
  have cl : ∀ f ∈ Submonoid.closure (Set.range fun p => ⇑(ch p)), ∃ p, ⇑(ch p) = f := fun f hf => by
    induction hf using Submonoid.closure_induction with
    | mem _ m => exact m
    | one => exact ⟨0, funext fun z => by simp [ch]⟩
    | mul _ _ _ _ x y =>
      obtain ⟨p, rfl⟩ := x
      obtain ⟨q, rfl⟩ := y
      exact ⟨p + q, funext (complexCharacter_add₃ p q)⟩
  have t := Submodule.span_mono (t := (fun f : ℂˣ →* ℂ => ⇑f) '' {α b}ᶜ) (fun f hf => (cl f hf).elim fun p e => ⟨ch p, (ne p).symm, e⟩) ((Algebra.adjoin_eq_span ℂ (Set.range fun p => ⇑(ch p))).le h)
  rw [← Finset.sum_fn, ← Finset.sum_filter_add_sum_filter_not _ (α · = α b), Submodule.add_mem_iff_left _ (sum_mem fun c hc => Submodule.subset_span (by exact ⟨α c, (Finset.mem_filter.1 hc).2, rfl⟩)),
    Finset.sum_eq_card_nsmul fun c hc => congrArg DFunLike.coe (Finset.mem_filter.1 hc).2, ← Nat.cast_smul_eq_nsmul ℂ] at t
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ b, by rfl⟩)))).1 t

theorem characters {G : Type} [CommGroup G] {m : ℕ} (ρ : G →* GL (Fin m) ℂ) : ∃ α : Fin m → G →* ℂ, ∀ g, (ρ g).val.trace = ∑ b, α b g := by
  obtain ⟨c, d, a, e, h⟩ := LawsOfLifts.Lin.factors ρ
  choose z hz using fun j g => FunctorialOperations.schur (h j).1 (a j g).val fun g' => by rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, mul_comm]
  let α (x : Σ j, Fin (d j)) : G →* ℂ := ⟨⟨fun g => (a x.1 g).val x.2 x.2, by simp⟩, fun g g' => by
    show (a x.1 (g * g')).val x.2 x.2 = (a x.1 g).val x.2 x.2 * (a x.1 g').val x.2 x.2
    rw [map_mul, Units.val_mul, hz _ g]
    simp⟩
  have t (g) : (ρ g).val.trace = ∑ x, α x g := by
    rw [trace_eq_neg_charpoly_nextCoeff, e, Polynomial.Monic.nextCoeff_prod _ _ fun _ _ => charpoly_monic _, ← Finset.sum_neg_distrib, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => (trace_eq_neg_charpoly_nextCoeff _).symm
  have n : Fintype.card (Σ j, Fin (d j)) = m := Nat.cast_injective (R := ℂ) (by simpa only [map_one, Units.val_one, trace_one, Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_one] using (t 1).symm)
  exact ⟨fun b => α ((Fintype.equivFinOfCardEq n).symm b), fun g => (t g).trans (Equiv.sum_comp _ fun x => α x g).symm⟩

variable {F : Type} [Field F] {τ : F →+* ℂ} {n : ℕ} {a : Representation ℂ (W τ) (Fin n → ℂ)} (d : ArchimedeanWeilGroup.Diag a) {X : GL (Fin n) ℂ} {M : ℂˣ → Matrix (Fin n) (Fin n) ℂ}
  (h : ∀ u z, a (toW τ u) (X.val *ᵥ z) = X.val *ᵥ M u *ᵥ z)
include d h

theorem entries (i : ∀ l u, CompletedLFunctionResults.wt a l u ≠ ⊥ → ∃ p : ℤ, u + l / 2 = p) (p q) : (fun u => M u p q) ∈ alg := by
  obtain ⟨ι, _, b, l, s, d⟩ := d
  have one (k) : (fun u : ℂˣ => complexQuasiCharacter (l k) (s k) u) ∈ alg := by
    obtain ⟨p, e⟩ := i (l k) (s k) ((Submodule.ne_bot_iff _).2 ⟨b k, by
      simp only [CompletedLFunctionResults.wt, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
      exact fun x z => d x z k, b.ne_zero k⟩)
    convert complexCharacter_mem_algebra (p, p - l k) using 2 with u
    rw [ch_eq, sub_sub_cancel, Int.cast_sub, ← e]
    congr 1
    ring
  have vec (v j) : (fun u => a (toW τ u) v j) ∈ alg := by
    convert sum_mem' fun k => alg.smul_mem (one k) (b.repr v k * b k j) using 2 with u
    rw [← congrArg (a (toW τ u)) (b.sum_repr v), map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, d _ u k rfl]
    exact (mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _)
  convert sum_mem' fun j => alg.smul_mem (vec (X.val *ᵥ Pi.single q 1) j) (X⁻¹.val p j) using 2 with u
  show _ = (X⁻¹.val *ᵥ a (toW τ u) _) p
  rw [h, mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_single_one]
  rfl

theorem of_trace (t : (fun u => (M u).trace) ∈ alg) (l' s') (ne : CompletedLFunctionResults.wt a l' s' ≠ ⊥) : ∃ p : ℤ, s' + l' / 2 = p := by
  obtain ⟨ι, _, b, l, s, d⟩ := d
  have e (u) : (M u).trace = ∑ k, Arch.ch (l k, s k) u := by
    rw [(Units.eq_inv_mul_iff_mul_eq X).2 ((intertwine_iff ..).1 (h u)).symm, ← mul_assoc, trace_units_conj', mat_tr, LinearMap.trace_eq_matrix_trace ℂ b]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [diag_apply, LinearMap.toMatrix_apply, d _ u k rfl, map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    rfl
  obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff _).1 ne
  simp only [CompletedLFunctionResults.wt, Submodule.mem_iInf, Module.End.mem_eigenspace_iff] at hv
  obtain ⟨k, hk⟩ : ∃ k, b.repr v k ≠ 0 := by_contra fun z => v0 (b.forall_coord_eq_zero_iff.1 fun k => by_contra fun y => z ⟨k, y⟩)
  obtain ⟨p, hp⟩ := integral (fun k => Arch.ch (l k, s k)) (funext e ▸ t) k
  have same (u : ℂˣ) : complexQuasiCharacter l' s' u * b.repr v k = complexQuasiCharacter (l k) (s k) u * b.repr v k := by
    have c : (b.coord k).comp (a (toW τ u)) = complexQuasiCharacter (l k) (s k) u • b.coord k := b.ext fun j => by
      rw [LinearMap.comp_apply, d _ u j rfl, map_smul, LinearMap.smul_apply, b.coord_apply, b.repr_self, Finsupp.single_apply]
      split_ifs with x
      · rw [x]
      · rw [smul_zero, smul_zero]
    have := LinearMap.congr_fun c v
    rwa [LinearMap.comp_apply, hv _ u rfl, map_smul] at this
  obtain ⟨rfl, rfl⟩ := AutomorphicRepresentationsGL.complexCharacter_injective (k := l') (u := s') fun u => (mul_right_cancel₀ hk (same u)).trans ((DFunLike.congr_fun hp u).trans (ch_eq p u))
  exact ⟨p.1, by push_cast; ring⟩

end SectionsAndComplements.Close.Gr.Side
