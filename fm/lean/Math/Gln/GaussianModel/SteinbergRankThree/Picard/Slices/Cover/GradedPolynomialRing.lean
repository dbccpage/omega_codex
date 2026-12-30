import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Defs

namespace SteinbergRankThree.Picard.Slices
open Finset MvPolynomial

variable {κ ι S : Type} [Fintype κ] [DecidableEq κ] [CommRing S]

@[simp] theorem pencilDegree_zero : pencilDegree (ι := ι) 0 = 0 := rfl

@[simp] theorem pencilDegree_add (μ ν : ι × Fin 2 →₀ ℕ) : pencilDegree (μ + ν) = pencilDegree μ + pencilDegree ν :=
  funext fun _ => add_add_add_comm ..

@[simp] theorem pencilDegree_single [DecidableEq ι] (i : ι) (c n) : pencilDegree (.single (i, c) n) = Pi.single i n := by
  ext k; fin_cases c <;> simp [pencilDegree, Finsupp.single_apply, Pi.single_apply, eq_comm]

namespace Nets.Cover

omit [Fintype κ]

variable {N : Nets κ S} (X : N.Cover) {a : κ → ℕ} {k l : X.ι → ℕ} {s : S}

theorem comp_injective : Function.Injective fun a : κ → ℕ => a ∘ X.π :=
  Function.Surjective.injective_comp_right fun j => (X.exists_zero j).imp fun _ => And.left

theorem y_mem (c) : X.y c ∈ N.sec (Pi.single (X.line c) 1) := by
  obtain e | ⟨j, i, rfl⟩ := X.y_cases c
  · exact e ▸ zero_mem _
  · rw [y_place, line_place]; exact N.x_mem j i

theorem monomial_mem {μ} (e : a ∘ X.π + pencilDegree μ = k) (h : s ∈ N.sec a) : monomial μ s ∈ X.sec k :=
  AddSubgroup.subset_closure ⟨a, μ, e, s, h, rfl⟩

theorem C_mem (h : s ∈ N.sec a) : C s ∈ X.sec (a ∘ X.π) := X.monomial_mem (by simp) h

theorem one_mem : 1 ∈ X.sec 0 := X.C_mem (a := 0) N.one_mem

theorem pencil_mem (i c) : X.pencil i c ∈ X.sec (Pi.single i 1) := X.monomial_mem (by simp) N.one_mem

theorem mul_mem {f g} (h : f ∈ X.sec k) (m : g ∈ X.sec l) : f * g ∈ X.sec (k + l) := by
  refine (AddSubgroup.closure_le ((X.sec _).comap (.mulRight g))).2 ?_ h
  rintro _ ⟨a, μ, rfl, s, h, rfl⟩
  refine (AddSubgroup.closure_le ((X.sec _).comap (.mulLeft (monomial μ s)))).2 ?_ m
  rintro _ ⟨b, ν, rfl, t, m, rfl⟩
  show monomial μ s * monomial ν t ∈ X.sec _
  rw [monomial_mul_monomial]
  exact X.monomial_mem (by rw [pencilDegree_add, add_add_add_comm (a ∘ _)]; rfl) (N.mul_mem h m)

theorem form_mem {f} (h : IsForm k f) : f.map (Int.castRingHom S) ∈ X.sec k := by
  rw [f.as_sum, map_sum]
  refine sum_mem fun μ m => ?_
  rw [map_monomial]
  exact X.monomial_mem (a := 0) (by simp [h μ m]) (by simpa using zsmul_mem N.one_mem (f.coeff μ))

theorem w_mem (c) : X.w c ∈ X.sec (X.d c) := sub_mem (X.C_mem (X.y_mem c)) (X.form_mem (X.z_form c))

end Nets.Cover

end SteinbergRankThree.Picard.Slices
