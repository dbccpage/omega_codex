import Gln.GaussianModel.RationalPoints.Construction.Family.Curve.Quadratic
import Gln.GaussianModel.RationalPoints.Construction.Family.Curve.RankScaling
import Gln.GaussianModel.RationalPoints.Construction.Fourier.Degree

namespace GaussianFoundations.Points.Construction.Fam
open Filter Lin.Sub
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {ι J : Type} [Finite ι] [Finite J] {L : Lin} [Module k L.M] [Linear k L] [Ranked L]
  [Complete L] (t : J → ℤ) {Y : (Fam (J → M k) L).Sub ι}

theorem fin_of_nsmul {n : ℕ} [NeZero n] (h : Fam.Fin (n • t) Y) : Fam.Fin t Y := by
  obtain ⟨T, mem⟩ := (Set.finite_coe_iff (s := (torsion k n : Set (M k))) |>.1 (inferInstanceAs (Finite (torsion k n)))).exists_finset_coe
  have card : T.card = n ^ 2 := by rw [← card_torsion (k := k), ← Set.ncard_coe_finset, mem]; rfl
  have pos : 0 < n ^ 2 := pow_pos (NeZero.pos n) 2
  obtain ⟨N, z, b, span⟩ := (isSystem_sec (.single (0 : M k) (n ^ 2 : ℕ))).exists_basis
  rw [Finsupp.degree_single] at b
  obtain rfl : N = n ^ 2 := Nat.card_fin N ▸ Nat.cast_injective (b.card_eq (mod_cast pos))
  suffices Fam.Fin t (Y.right (Fin (n ^ 2))) by
    convert Class.comap (f := .pull Prod.snd) _ this; ext; simp
  refine (le_deg_iff (d := Fam.deg (n • t) Y - n ^ 2 * (Nat.card ι - rk Y)) |>.2 ((eventually_gt_atTop 0).mono fun a p => ?_)).1
  obtain ⟨A, e, b', span'⟩ := (isSystem_sec (.single (0 : M k) a)).exists_basis
  rw [Finsupp.degree_single] at b'
  obtain rfl : A = a := by simpa using b'.card_eq (mod_cast p)
  obtain ⟨W, s, le⟩ := (LineBundle.pull (fun s : M k => n • s) (by fun_prop) (.ofDiv (.single 0 A))).isSystem.exists_mul_le b.system
  obtain ⟨B, w, big, rfl⟩ := s.exists_basis
  rw [LineBundle.deg_pull_nsmul, LineBundle.deg_ofDiv, Finsupp.degree_single] at big
  obtain ⟨f, hf⟩ := exists_matrix_evalAt ι (Fam (J → M k) L).M (fun (j : Fin A × Fin (n ^ 2)) u => e j.1 (n • u) * z j.2 u) w
  have hf x := hf x <| coeff_mem fun j =>
    le (Submodule.mul_mem_mul (LineBundle.comp_mem (by rw [LineBundle.sec_ofDiv, span']; exact mem_span_self e j.1) _) (mem_span_self z j.2))
  have l : ((Γ (n • t) w Y).scalarComap f).reindex (.prodAssoc ..) ≤ Γ t e (Y.right _) := Curve.le_sections.2 <| by
    filter_upwards [(Morphism.general (by fun_prop) (zsmul_surjective (a := n) (NeZero.ne _))).eventually (general_ne (-∑ u ∈ T, u))] with s ne x m
    obtain ⟨u, rfl⟩ := zsmul_surjective (a := n) (NeZero.ne _) s
    have d := (determined_sec_iff (D := .single 0 (n ^ 2 : ℕ)) (S := T.map (addLeftEmbedding u)) (by simp [card])).2 <| by
      rw [divSum_single, smul_zero, Finset.sum_map]
      exact fun o => ne (eq_neg_of_add_eq_zero_left (by simpa [card, sq, mul_smul] using (o.trans (Finset.sum_add_distrib (f := fun _ => u) (g := id))).symm))
    rw [mem_scalarComap, Lax.map_right]
    refine kcomap_right_le (f := .of fun (τ : T) j => z j (u + τ)) (fun y o => ?_) _ (mem_scalarComap.2 (mem_right.2 fun τ => ?_))
    · have := eq_zero_of_evalAt (x := fun p : _ × Unit => y p.1) b.indep <| d.evalAt (span ▸ mem_span_self z) fun _ m => by
        obtain ⟨τ, m, rfl⟩ := Finset.mem_map.1 m
        rw [evalAt, act_scalarMatrix_of_formula]; exact funext fun _ => congrFun o ⟨τ, ‹_›⟩
      exact funext fun j => congrFun this (j, ())
    · have o : n • τ.1 = 0 := mem_torsion.1 (mem.le τ.2)
      have eq : shift (n • t) (u + τ.1) Y = shift t ((n : ℤ) • u) Y := by
        unfold shift; congr 4; ext p j; simp [move, mul_comm, mul_smul, o]
      have := mem_scalarComap.1 ((le_Γ_iff _ Y big.inSystem).1 le_rfl (u + τ.1) (mem_scalarComap.1 (mem_reindex.1 m)))
      rw [hf, eq] at this
      simpa [act_evalAt, Fintype.sum_prod_type_right, act_apply (.of _), Finset.smul_sum, smul_smul, mul_comm, o] using this
  have r := rk_mono l
  rw [rk_reindex, rk_kcomap, rk_Γ t _ b' p] at r
  have x := excess_mono₃ (le_top (a := scalarMap₂ f ⊤)) (le_refl (Γ (n • t) w Y))
  have y := Curve.le_rk_sections big h
  have c := congrArg (Int.cast (R := ℝ)) (big.card_eq (by positivity))
  rw [excess_of_ge₂ le_top] at x; rw [genericRank_shift, ← Γ, ← height] at y
  simp [Fam.deg] at r x y c ⊢; rw [c] at x; linarith

theorem fin_of_span {s : Set (J → ℤ)} (h : ∀ v ∈ s, Fam.Fin v Y) {n : ℤ} (z : n ≠ 0) (m : n • t ∈ Submodule.span ℤ s) : Fam.Fin t Y := by
  have : NeZero n.natAbs := ⟨by simpa⟩
  have := (finiteAlong Y).zsmul_mem ((Submodule.span_le (p := (finiteAlong Y).toIntSubmodule)).2 h m) n.sign
  rw [smul_smul, Int.sign_mul_self, natCast_zsmul] at this; exact fin_of_nsmul t this

end GaussianFoundations.Points.Construction.Fam
