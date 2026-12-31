import Gln.GaussianModel.Ramanujan.Module.Symmetric.MonadPieces
import Gln.GaussianModel.Ramanujan.Module.Symmetric.DescentBasis
import Gln.GaussianModel.Ramanujan.Module.Symmetric.Coinduction

noncomputable section
namespace RamanujanBound.Symmetric
open CategoryTheory MvPolynomial Axes Lines

variable {r : ℕ} {R : Type} [Ring R] (B : LinesMod r R) {a a' : Fin r → ℤ} {n : ℤ} {t : Poly r}

abbrev sumMap (r : ℕ) : Hom (space r) (lines r) := (lines r).toSpace

theorem sub_add_mem_diag : (sumMap r).deg n - a + a ∈ diag r := ⟨n, (sub_add_cancel ..).symm⟩

theorem second_psi_sub (s) : second (psi r s) - C (psi r s) ∈ matched ∅ 1 := by
  induction s using MvPolynomial.induction_on with
  | C n => simp only [eq_intCast, map_intCast, sub_self, zero_mem]
  | add p q a b => simpa only [map_add, add_sub_add_comm] using add_mem a b
  | mul_X p k a =>
    convert add_mem (Ideal.mul_mem_right (second (elementary r k)) _ a) (Ideal.mul_mem_left _ (C (psi r p)) (sameSum_mem k)) using 1
    simp only [map_mul, psi_X, sameSum]; ring

theorem incl_part_second (Φ : piece B (matched ∅ 1) a 0) (h : t ∈ linesDeg r ((sumMap r).deg n - a)) :
    incl B _ (partOf B ((sumMap r).deg n) (Φ.1 (second t))) = Φ.1 (second t) := by
  conv_rhs => rw [← Φ.2.2, comp_second h, ite_eq_left sub_add_mem_diag, add_zero, sub_add_cancel, ← incl_partOf]

def toWhole (e : a' = a) : piece B (matched ∅ 1) a' 0 →ₗ[R] (sumMap r).coindPart (B.restrict _ _ (sumMap r).mem) a where
  toFun Φ := ⟨fun n => .mk' (fun t => partOf B _ (Φ.1 (second t.1))) fun _ _ => by simp only [Submodule.coe_add, map_add],
    fun n m s h t t' q => incl_injective B _ <| by
      subst e
      rw [B.restrict_act _ _ _ h, AddMonoidHom.mk'_apply, AddMonoidHom.mk'_apply, incl_act B ((sumMap r).mem _ _ h) (by rw [map_sub, sub_add_cancel]),
        incl_part_second B Φ t.2, incl_part_second B Φ t'.2, q, map_mul, ← map_smul, ← C_mul', ← sub_eq_zero, ← map_sub, ← sub_mul]
      exact Φ.2.1 _ (Ideal.mul_mem_right _ _ (second_psi_sub s))⟩
  map_add' _ _ := Subtype.ext (_root_.funext fun _ => AddMonoidHom.ext fun _ => map_add (partOf B _) _ _)
  map_smul' _ _ := Subtype.ext (_root_.funext fun _ => AddMonoidHom.ext fun _ => map_smul (partOf B _) _ _)

theorem toWhole_bijective [NeZero r] (e : a' = a) : Function.Bijective (toWhole B e) := by
  subst e
  have ex {c} (h : c + a' ∈ diag r) : ∃ n, c = (sumMap r).deg n - a' := h.imp fun _ h => eq_sub_of_add_eq h.symm
  refine ⟨(injective_iff_map_eq_zero _).2 fun Φ z => Subtype.ext (pairs_ext fun c t m => ?_), fun u => ?_⟩
  · by_cases h : c + a' ∈ diag r
    · obtain ⟨n, rfl⟩ := ex h
      exact (incl_part_second B Φ m).symm.trans ((congrArg (fun u => incl B _ (u.1 n ⟨t, m⟩)) z).trans (map_zero _))
    · rw [← Φ.2.2, comp_second m, ite_eq_right h]; rfl
  have inj : Function.Injective fun n => (sumMap r).deg n - a' := fun n m h => by simpa [lines] using congrFun h 0
  let f (n) : Poly r →+ tot B := .mk' (fun t => incl B _ (u.1 n (DirectSum.decompose (linesDeg r) t _))) fun _ _ => by
    rw [DirectSum.decompose_add, DirectSum.add_apply, map_add, map_add]
  obtain ⟨Φ, on, off⟩ : ∃ Φ : Pairs r →ₗ[Poly r] tot B, (∀ n t m, Φ (second t) = incl B _ (u.1 n ⟨t, m⟩)) ∧
      ∀ c, c + a' ∉ diag r → ∀ t ∈ linesDeg r c, Φ (second t) = 0 := by
    refine ⟨ofParts (Function.extend (fun n => (sumMap r).deg n - a') f 0), fun n t m => ?_, fun c h t m => ?_⟩ <;> rw [ofParts_second _ m]
    · rw [inj.extend_apply]; exact congrArg (fun t => incl B _ (u.1 n t)) (Subtype.ext (DirectSum.decompose_of_mem_same _ m))
    · rw [Function.extend_apply' _ _ _ fun ⟨n, e⟩ => h (e ▸ sub_add_mem_diag)]; rfl
  refine ⟨⟨Φ, kills_span.2 ?_, pairs_ext fun c t m => ?_⟩, Subtype.ext (funext fun n => AddMonoidHom.ext fun t => ?_)⟩
  · rintro _ (⟨k, rfl⟩ | ⟨i, h, -⟩)
    swap; · simp at h
    refine pairs_ext fun c t m => ?_
    obtain ⟨s, hs, e⟩ : ∃ s ∈ spaceDeg r 1, psi r s = elementary r k := by
      by_cases h : k < r + 1
      · exact ⟨X ⟨k, h⟩, isWeightedHomogeneous_X ℤ _ _, psi_X _⟩
      · exact ⟨0, zero_mem _, by rw [map_zero, elementary_eq, Finset.powersetCard_eq_empty.2 (by simpa using h), Finset.sum_empty]⟩
    have m' := SetLike.mul_mem_graded (elementary_mem r k) m
    rw [times_apply, sameSum, sub_mul, ← map_mul, C_mul', map_sub, map_smul, LinearMap.zero_apply, sub_eq_zero]
    by_cases h : c + a' ∈ diag r
    · obtain ⟨n, rfl⟩ := ex h
      have d : 1 + (sumMap r).deg n = (sumMap r).deg (1 + n) := by rw [map_add]; rfl
      rw [← add_sub_assoc, d] at m'; rw [← add_sub_cancel_right 1 n] at hs
      rw [on _ _ m, on _ _ m', u.2 n _ s hs ⟨t, m⟩ _ (congrArg (· * t) e.symm), B.restrict_act _ _ _ hs, e]
      exact incl_act B (elementary_mem r k) d _
    · rw [off _ h _ m, off _ (by rwa [add_assoc, add_mem_cancel_left one_mem_diag]) _ m', smul_zero]
  · rw [comp_second m]
    split_ifs with h
    · obtain ⟨n, rfl⟩ := ex h
      rw [add_zero, sub_add_cancel, on _ _ m]; exact (tot B).proj_of_mem (incl_mem ..)
    · exact (off _ h _ m).symm
  · exact (congrArg (partOf B _) (on n t t.2)).trans (partOf_incl ..)

variable (r R) in
def wholeMap : sub R (matched ∅ 1) 0 0 ⟶ GrMod.restrictF _ _ _ (sumMap r).mem ⋙ (sumMap r).coind R where
  app B := GrMod.homMk (fun a => ModuleCat.ofHom (toWhole B (add_zero a))) fun a b x h =>
    ModuleCat.hom_ext <| LinearMap.ext fun Φ => Subtype.ext <| funext fun n => AddMonoidHom.ext fun t => by
      refine .trans ?_ ((sumMap r).coind_act h _ n t ⟨t * x, sub_add_sub_cancel _ b a ▸ SetLike.mul_mem_graded t.2 h⟩ rfl).symm
      refine congrArg (partOf B _) ((LinearMap.congr_fun (sub_act B h Φ) _).trans (congrArg Φ.1 ?_))
      exact (mul_comm _ _).trans (map_mul second t.1 x).symm
  naturality B B' f := GrMod.hom_ext fun a => ModuleCat.hom_ext <| LinearMap.ext fun Φ => Subtype.ext <| funext fun n => AddMonoidHom.ext fun t =>
    partOf_totMap f (Φ.1 (second t.1))

instance [NeZero r] : IsIso (wholeMap r R) := (NatTrans.isIso_iff_isIso_app _).2 fun B =>
  (GrMod.isIso_iff _).2 fun a => (ConcreteCategory.isIso_iff_bijective _).2 (toWhole_bijective B (add_zero a))

end RamanujanBound.Symmetric
