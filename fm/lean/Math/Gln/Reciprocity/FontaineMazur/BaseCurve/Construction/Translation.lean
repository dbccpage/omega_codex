import Gln.Reciprocity.FontaineMazur.BaseCurve.Basic
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.Basic

open Real

namespace FontaineMazurTheory.BaseCurve

open Weil

variable {Λ : DepthSpace} {E : Bundle Λ} {S : (ℝ → ℝ) → E.Sub} {D D' M : ℝ → ℝ} {a δ b c : ℝ} {p : ℕ} {ϖ : Λ}
  {P : PrimeDepths Λ}

protected theorem Dominates.translate (h : Dominates a δ D D') (s : ℝ) :
    Dominates a (δ * exp s) (translate s D) (translate s D') := fun u pos => by
  have eq : min (exp u) (exp (u + a)) = min (exp (u - s)) (exp (u - s + a)) * exp s := by
    rw [min_mul_of_nonneg _ _ (exp_pos s).le, ← exp_add, ← exp_add]; ring_nf
  rw [eq, mul_div_mul_right _ _ (exp_pos s).ne', translate_apply, translate_apply, add_sub_right_comm]
  exact h (u - s) pos

protected theorem Apart.translate (h : Apart p D D') (s : ℝ) : Apart p (translate s D) (translate s D') :=
  fun u j => by simpa only [translate_apply, add_sub_right_comm] using h (u - s) j

theorem RochBelow.comp_translate (h : RochBelow S (translate a M)) : RochBelow (fun D => S (translate a D)) M :=
  ⟨fun hD le => by rw [h.val_eq (hD.translate a) fun u => le (u - a), deg_translate],
    fun hD hD' le le' => h.map_sup (hD.translate a) (hD'.translate a) (fun u => le (u - a)) fun u => le' (u - a)⟩

theorem FermatBelow.comp_translate (h : FermatBelow ϖ p S (translate a M)) :
    FermatBelow (exp a • ϖ) p (fun D => S (translate a D)) M := fun _ _ _ _ δ hL hD hD' le le' hj hδ dom => by
  rw [smul_smul]
  exact h (hL.translate a) (hD.translate a) (hD'.translate a) (fun u => le (u - a)) (fun u => le' (u - a)) hj
    (by positivity) (dom.translate a)

theorem UnramifiedBelow.comp_translate (h : UnramifiedBelow ϖ p S (translate a M)) :
    UnramifiedBelow (exp a • ϖ) p (fun D => S (translate a D)) M := fun _ _ _ δ hL hD hD' le hδ apart => by
  rw [smul_smul]
  exact h (hL.translate a) (hD.translate a) (hD'.translate a) (fun u => le (u - a)) (by positivity)
    (apart.translate a)

theorem IsFirstCurve.comp_translate (h : IsFirstCurve P c b S) (a : ℝ) :
    IsFirstCurve P c (exp a * b) fun D => S (translate a D) where
  cap_pos := h.cap_pos
  scale_pos := mul_pos (exp_pos a) h.scale_pos
  isNeutral := h.isNeutral
  dim_eq := h.dim_eq
  roch := .comp_translate h.roch
  fermat hp hM fold le := by
    rw [mul_smul]
    exact (h.fermat hp (hM.translate a) (fun u => by simpa using fold _) fun u => le _).comp_translate
  unramified hp hM fold le := by
    rw [mul_smul]
    exact (h.unramified hp (hM.translate a) (fun u => by simpa using fold _) fun u => le _).comp_translate
  degGE hν smooth h0 le lt := by
    convert h.degGE (hν.translate a) (smooth.translate a) (fun u => h0 (u - a)) (fun u => le _) (by simpa) using 1
    rw [deg_translate, wt_translate]; ring

theorem IsFirstCurve.exists_unit (h : IsFirstCurve P c b S) {b' : ℝ} (pos : 0 < b') :
    ∃ S' : (ℝ → ℝ) → E.Sub, IsFirstCurve P c b' S' := by
  have := h.comp_translate (log (b' / b))
  rw [exp_log (div_pos pos h.scale_pos), div_mul_cancel₀ _ h.scale_pos.ne'] at this
  exact ⟨_, this⟩

end FontaineMazurTheory.BaseCurve
