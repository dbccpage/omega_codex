import Gln.GaussianModel.FormsAsCovers.NearClass.Diagonal.Base

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter FormsAsCovers.Near FormsAsCovers.Near.Diagonal

variable {K F : Type} [OpField K] [OpField F] [Consts K F] {A B : Cells K F ℝ} {ε t : ℝ} {y : F}

def Keeps {ι : Type} (l : Filter ι) (V : K) (p : ι → K) (e : ι → F) (r ε : ℝ) (y : F) : Prop :=
  ∃ a b, V * a = a ∧ V * b = b ∧ ‖V‖ - ‖a‖ ≤ r ∧ ∀ᶠ j in l, ‖y * (e j * emb K F a) - e j * emb K F b‖ ≤ ε * ‖p j‖

theorem keeps_of_lowers (h : Lowers A ε 0 y) (d : Disjoint A.S B.S) (o : Lies B.Sᶜ y) (l : t ≤ 1) (r : ‖A.V t‖ = t) (r' : ‖B.V t‖ = t) (target : ∀ j, emb K F (B.p j) * B.e j = B.e j) :
    Keeps (A.thin ×ˢ B.thin) (A.V t * B.V t) (fun j => A.p j.1 * B.p j.2) (fun j => A.e j.1 * B.e j.2) (2 * ε * t) ε y := by
  obtain ⟨N, -, low, h, -⟩ := h
  obtain ⟨a, b, n, va, vb, large⟩ := h t l
  obtain ⟨⟨z, small, h⟩, T, sub, count, on⟩ := And.intro (low n) o.exists_countable
  obtain ⟨g, fix, off⟩ := (lies_prod.2 ⟨o, lies_prod.2 ⟨(A.lies_V t).mono d.subset_compl_right,
    show Lies B.Sᶜ A.e from ⟨_, d.subset_compl_right, A.countable, fun _ h => funext fun j => (A.lies_e j).fixed h⟩⟩⟩).exists_copy B.countable (Nominal.lies (a * (1 - z), b * (1 - z)))
  simp only [Prod.smul_mk, Prod.mk.injEq, lies_prod] at fix off
  have ap {x : K} (o : Lies B.Sᶜ x) : B.V t ⫫ x := ⟨_, B.lies_V t, o⟩
  have deg {x : K} (o : Lies B.Sᶜ (g • (x * (1 - z)))) (e : A.V t * x = x) : A.V t * B.V t * (g • (x * (1 - z)) * B.V t) = g • (x * (1 - z)) * B.V t := by
    rw [(ap o).commute.mul_mul_mul_comm, B.idem_V, ← fix.2.1, ← smul_mul', ← mul_assoc, e]
  refine ⟨_, _, deg off.1 va, deg off.2 vb, ?_, (h.prod_inl _).mono fun j h => ?_⟩
  · rw [(ap off.1).symm.rank_mul, ((A.lies_V t).apart (B.lies_V t) d).rank_mul, r, r', rank_smul, mul_one_sub]
    nlinarith [norm_sub_norm_le a (a * z), rank_mul_le_right a z, norm_nonneg (A.V t)]
  have comm {x : K} (o : Lies B.Sᶜ x) := Apart.commute ⟨_, B.lies_e j.2, (emb K F).lies_iff.2 o⟩
  rw [map_mul, map_mul _ _ (B.V t), (comm off.1).mul_mul_mul_comm, (comm off.2).mul_mul_mul_comm, ← mul_assoc y, ← sub_mul, ((A.lies_p _).apart (B.lies_p _) d).rank_mul, ← mul_assoc ε]
  have each {x : K} (o : Lies B.Sᶜ x) := (lying F _).mul_mem ((A.lies_e j.1).mono d.subset_compl_right) ((emb K F).lies_iff.2 o)
  rw [(Apart.symm ⟨_, (lying F _).mul_mem (B.lies_e _) ((emb K F).lies_iff.2 (B.lies_V t)), (lying F _).sub_mem (mul_mem o (each off.1)) (each off.2)⟩).rank_mul]
  refine mul_le_mul (le_trans (le_of_eq ?_) (h.trans (by gcongr; simp))) (by grw [← target, mul_assoc, rank_mul_le_left, OpHom.rank_map]) (norm_nonneg _)
    (mul_nonneg ((norm_nonneg z).trans small) (norm_nonneg _))
  refine .trans (congrArg _ ?_) (rank_smul g _)
  change _ = g • ((y * (A.e j.1 * emb K F a) - A.e j.1 * emb K F b) * _)
  simp only [sub_mul, smul_sub g (_ * _), smul_mul', map_mul, map_smul, fix.1, show g • A.e j.1 = _ from congrFun fix.2.2 j.1, mul_assoc]

theorem Keeps.swap {r} (d : Disjoint A.S B.S) (h : Keeps (B.thin ×ˢ A.thin) (B.V t * A.V t) (fun j => B.p j.1 * A.p j.2) (fun j => B.e j.1 * A.e j.2) r ε y) :
    Keeps (A.thin ×ˢ B.thin) (A.V t * B.V t) (fun j => A.p j.1 * B.p j.2) (fun j => A.e j.1 * B.e j.2) r ε y := by
  rw [prod_comm] at h
  simpa only [Keeps, eventually_map, Prod.swap, ((A.lies_V _).apart (B.lies_V _) d).commute.eq, ((A.lies_p _).apart (B.lies_p _) d).commute.eq,
    ((A.lies_e _).apart (B.lies_e _) d).commute.eq] using h

end FormsAsCovers.Summit.Prime.Yoneda
