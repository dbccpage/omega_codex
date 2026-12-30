import Gln.GaussianModel.RationalPoints.SharpPoints.Slopes
import Gln.GaussianModel.RationalPoints.Elliptic.ScalarFields.LineOfPoint

noncomputable section
namespace GaussianFoundations.Points.Point
open Lin.Sub Filter Fields
variable {k : Type} [Field k] [Ground k] {L : Lin} [World L] [Module k L.M] [Scalars k L] {ι : Type} [Finite ι] {P : Point k L}
  {E : M k → Submodule k (ι → k)}

private theorem on_distinct_sites_unit (P : Point k L) : OnDistinctSites fun _ : Unit => P := Subsingleton.pairwise

theorem Sharp.exists_slopesGe_pull (h : P.Sharp) (b : Subbundle E) : ∃ a, SlopesGe 0 ⊥ (P E) a := by
  obtain ⟨w, s⟩ := (Sharp.slopesGe (fun _ => h) (on_distinct_sites_unit P) fun p => E (p ())).exists
  exact ⟨_, (on_distinct_sites_unit P).joint.pi_apply () b ▸ s⟩

theorem Sharp.slopesLe_chain (h : P.Sharp) (d : ℕ) : SlopesLe 0 ⊥ (P (chain d)) (-(d * ‖P.cls‖ ^ 2)) := by
  have f (n : Fin (d + 1)) : IsForm (X := Unit → M k) (.single () d) fun p => mon (d - n) n (p ()) := by
    convert ((IsForm.pen (X := Unit → M k) () 0).pow (d - n)).mul ((IsForm.pen () 1).pow n) using 1
    · rw [← add_smul, Nat.sub_add_cancel n.is_le]; simp
    · rfl
  have e := Vect.of_forms (σ := Unit) f fun p z => by
    have a : s (p ()) ^ d = 0 := by simpa only [mon, Fin.val_zero, pow_zero, mul_one, Nat.sub_zero, Pi.pow_apply, Pi.zero_apply] using congr_fun z 0
    have b : t (p ()) ^ d = 0 := by simpa only [mon, Fin.val_last, Nat.sub_self, pow_zero, one_mul, Pi.pow_apply, Pi.zero_apply] using congr_fun z (.last d)
    rcases q : p () with _ | _ <;> simp [s, t, q, pen] at a b
  have := (Sharp.single_sub (fun _ => h) (on_distinct_sites_unit P) ((subbundle_chain d).comp fun p : Unit → M k => p ()) e).1
  rw [(on_distinct_sites_unit P).joint.pi_apply () (subbundle_chain d)] at this
  simpa [degree_apply, h.canonical_eq, -Complex.ofReal_pow] using this

theorem Sharp.pencil_inf_ker (h : P.Sharp) (n : P.cls ≠ 0) : P pencil ⊓ ker (.pull fun _ : Unit => 0) = ⊥ := by
  set N := P pencil ⊓ ker (.pull fun _ : Unit => 0)
  have b : Bdl N := Bdl.inf (mem h.isBundleLine _) (by in_class)
  have (d : ℕ) : d * (‖P.cls‖ ^ 2 * rk N) ≤ ht N := by
    let f : Mat (Fin 2) (Fin (d + 1)) := .of fun x n => if n.1 = d then x 1 else 0
    have z {x} (m : x ∈ N) : x 0 = 0 := by simpa [funext_iff] using m.2
    have := slopesLe_zero.1 (h.slopesLe_chain d) (N.map f) (Bdl.map b) bot_le (map_le_iff.2 fun x m => by
      rw [Lin.Sub.mem_comap, Mat.of_app]
      refine (mem_pull_chain P.toL.toV fun n => if n = d then x 1 else 0).2 ⟨by simp, fun n l => ?_⟩
      dsimp only; rw [ite_eq_right l.ne]; split
      exacts [z m ▸ (lineStep_iff P.toL.toV x).2 m.1, (lineStep_iff P.toL.toV 0).2 (Submodule.zero_mem _)])
    rw [ht_bot, rk_bot, rk_map_eq fun x m e => funext (Fin.forall_fin_two.2 ⟨z m, by simpa [f] using congr_fun e (.last d)⟩)] at this
    linarith [ht_map_le f b]
  by_contra z
  have p : 0 < rk N := (rk_nonneg N).lt_of_ne' (by simpa)
  obtain ⟨d, l⟩ := exists_lt_nsmul (mul_pos (pow_pos (norm_pos_iff.2 n) 2) p) (ht N)
  exact (this d).not_gt (by simpa using l)

end GaussianFoundations.Points.Point
