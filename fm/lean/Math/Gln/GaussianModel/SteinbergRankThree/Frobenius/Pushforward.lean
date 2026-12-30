import Gln.GaussianModel.MaassForms.Variety.Systems

namespace SteinbergRankThree.Frobenius
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass
noncomputable section

variable {F F' F'' : Lin} [Tensor F] [Tensor F'] [Tensor F''] (σ : SitedFieldEmbedding F F')

theorem sys_image (N A : F.Sub Unit) : sys (σ (sys N A).source) (σ (sys N A).kernel) = sys (σ N) (σ A) := by
  obtain ⟨g, a, b⟩ := Sys.exists_perm N A
  rw [a, b, σ.map_perm, σ.map_perm]; exact (sys_eq_iff.2 ⟨g, rfl, rfl⟩).symm

def push : Sys F →* Sys F' where
  toFun X := sys (σ X.source) (σ X.kernel)
  map_one' := by rw [Sys.one_def, sys_image]; simp [Sys.one_def]
  map_mul' X Y := by
    obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := X.exists_pair Y
    rw [sys_mul n a n' a', sys_image, sys_image, sys_image, sys_mul (σ.on n) (σ.on a) (σ.on n') (σ.on a')]; simp

@[simp] theorem push_sys (N A : F.Sub Unit) : push σ (sys N A) = sys (σ N) (σ A) := sys_image σ N A

theorem push_push (τ : SitedFieldEmbedding F' F'') (X : Sys F) : push τ (push σ X) = push (τ.comp σ) X := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep; simp

@[simp] theorem push_id (X : Sys F) : push (.id F) X = X := by obtain ⟨N, A, rfl⟩ := X.exists_rep; simp

end
end SteinbergRankThree.Frobenius
