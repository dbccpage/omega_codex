import Gln.GaussianModel.MaassForms.Descent.Counting.Yomdin

noncomputable section
namespace Maass.Descent.Counting
open GaussianFoundations GaussianFoundations.Galois Lin.Sub

variable {L L' : Lin} [Tensor L] [Tensor L'] {A B : L.Sub Unit}

variable (L) in
structure Sys where
  Is : L.Sub Unit → Prop
  out : ∃ A ≠ ⊤, ∀ B, Is B ↔ ∃ g, B = perm g A

namespace Sys
variable {M N : Sys L}

def of (A : L.Sub Unit) (h : A ≠ ⊤) : Sys L := ⟨fun B => ∃ g, B = perm g A, A, h, fun _ => .rfl⟩

theorem is_of (h : A ≠ ⊤) : (of A h).Is A := ⟨1, by simp⟩

def kernel (N : Sys L) : L.Sub Unit := N.out.choose

theorem is_iff : N.Is A ↔ ∃ g, A = perm g N.kernel := N.out.choose_spec.2 A

theorem is_kernel (N : Sys L) : N.Is N.kernel := is_iff.2 ⟨1, by simp⟩

theorem emb_ne_top (σ : Emb L L') (h : A ≠ ⊤) : σ A ≠ ⊤ := by rwa [← target_pos, σ.rk_eq, target_pos]

namespace Is

theorem ne_top (a : N.Is A) : A ≠ ⊤ := by obtain ⟨g, rfl⟩ := is_iff.1 a; exact emb_ne_top _ N.out.choose_spec.1

theorem map_ne_top (a : N.Is A) (σ : SitedFieldEmbedding L L') : σ A ≠ ⊤ := emb_ne_top σ.toEmb a.ne_top

theorem exists_perm (a : N.Is A) (b : N.Is B) : ∃ g, B = perm g A := by
  obtain ⟨g, rfl⟩ := is_iff.1 a
  obtain ⟨h, rfl⟩ := is_iff.1 b
  exact ⟨h * g⁻¹, by simp [perm_mul]⟩

protected theorem perm (a : N.Is A) (g : Equiv.Perm Site) : N.Is (perm g A) := by
  obtain ⟨h, rfl⟩ := is_iff.1 a; exact is_iff.2 ⟨g * h, (perm_mul ..).symm⟩

theorem eq (a : M.Is A) (b : N.Is A) : M = N := by
  have k {M N : Sys L} (a : M.Is A) (b : N.Is A) (B) (h : M.Is B) : N.Is B := by obtain ⟨g, rfl⟩ := a.exists_perm h; exact b.perm g
  have : M.Is = N.Is := funext fun B => propext ⟨k a b B, k b a B⟩
  cases M; congr

end Is

theorem exists_indep (N : Sys L) {ι : Type} [Finite ι] (X : L.Sub ι) : ∃ A, N.Is A ∧ Indep X A :=
  let ⟨g, i⟩ := GaussianFoundations.exists_indep X N.kernel; ⟨_, N.is_kernel.perm g, i⟩

theorem exists_mul (M N : Sys L) : ∃ P : Sys L, ∀ A B, M.Is A → N.Is B → Indep A B → P.Is (A ⊔ B) := by
  have a := M.is_kernel
  obtain ⟨B, b, i⟩ := N.exists_indep M.kernel
  refine ⟨of _ (sup_ne_top i a.ne_top b.ne_top), fun A' B' a' b' ⟨U, u, v⟩ => ?_⟩
  obtain ⟨g, rfl⟩ := a.exists_perm a'
  obtain ⟨h, rfl⟩ := b.exists_perm b'
  obtain ⟨S, T, s, t, d, oA, oB⟩ := i.exists_countable
  obtain ⟨k, e, f⟩ := Site.exists_glue₂ (S := S ∩ g ⁻¹' U) (T := T ∩ h ⁻¹' Uᶜ) (s.mono Set.inter_subset_left) (t.mono Set.inter_subset_left)
    g h (d.mono Set.inter_subset_left Set.inter_subset_left)
    (disjoint_compl_right.mono (Set.image_subset_iff.2 Set.inter_subset_right) (Set.image_subset_iff.2 Set.inter_subset_right))
  exact ⟨k, by simp [On.congr (On.inter oA (on_perm.1 u)) e, On.congr (On.inter oB (on_perm.1 v)) f]⟩

irreducible_def mul (M N : Sys L) : Sys L := (exists_mul M N).choose

instance instMul : Mul (Sys L) := ⟨mul⟩

theorem Is.mul (a : M.Is A) (b : N.Is B) (i : Indep A B) : (M * N).Is (A ⊔ B) := by
  change (M.mul N).Is _; rw [mul_def]; exact (exists_mul M N).choose_spec A B a b i

instance instOne : One (Sys L) := ⟨of ⊥ (target_pos.1 (by simp [rk_bot]))⟩

theorem is_one : (1 : Sys L).Is ⊥ := is_of _

instance : CommMonoid (Sys L) where
  mul_assoc M N P := by
    obtain ⟨B, b, i⟩ := N.exists_indep M.kernel
    obtain ⟨S, s, o, o'⟩ := Site.exists_large ((eventually_on M.kernel).and (eventually_on B))
    obtain ⟨g, h⟩ := exists_on_compl s P.kernel
    have c := P.is_kernel.perm g
    refine ((M.is_kernel.mul b i).mul c (On.indep_compl ((On S).sup o o') h)).eq ?_
    rw [sup_assoc]; exact M.is_kernel.mul (b.mul c (On.indep_compl o' h)) (i.sup_right (On.indep_compl o h))
  one_mul N := (is_one.mul N.is_kernel (by simp)).eq (by simpa using N.is_kernel)
  mul_one N := (N.is_kernel.mul is_one (by simp)).eq (by simpa using N.is_kernel)
  mul_comm M N := by
    obtain ⟨B, b, i⟩ := N.exists_indep M.kernel
    exact (M.is_kernel.mul b i).eq (sup_comm B _ ▸ b.mul M.is_kernel i.symm)

theorem is_prod {α : Type*} (s : Finset α) {N : α → Sys L} {B : α → L.Sub Unit} (h : ∀ a, (N a).Is (B a))
    (i : Pairwise fun a b => Indep (B a) (B b)) : (∏ a ∈ s, N a).Is (s.sup B) := by
  induction s using Finset.cons_induction with
  | empty => exact is_one
  | cons a s n ih =>
    rw [Finset.prod_cons, Finset.sup_cons]
    exact (h a).mul ih (Indep.symm ((Apart (B a)).finsetSup fun b m => i (ne_of_mem_of_not_mem m n)))

theorem Is.of_map (a : N.Is A) (σ : SitedFieldEmbedding L L') : (of _ (N.is_kernel.map_ne_top σ)).Is (σ A) :=
  (is_iff.1 a).imp fun g e => by rw [e, σ.map_perm]

theorem indep_map (σ : SitedFieldEmbedding L L') (i : Indep A B) : Indep (σ A) (σ B) := by simpa [Indep] using i

def map (σ : SitedFieldEmbedding L L') : Sys L →* Sys L' where
  toFun N := of _ (N.is_kernel.map_ne_top σ)
  map_one' := (is_one.of_map σ).eq (by simpa using is_one)
  map_mul' M N := by
    obtain ⟨B, b, i⟩ := N.exists_indep M.kernel
    exact ((M.is_kernel.mul b i).of_map σ).eq (by simpa using (M.is_kernel.of_map σ).mul (b.of_map σ) (indep_map σ i))

protected theorem Is.map (a : N.Is A) (σ : SitedFieldEmbedding L L') : (Sys.map σ N).Is (σ A) := a.of_map σ

variable {Ω : Lin} [World Ω]

def deg (ρ : SitedFieldEmbedding L Ω) (N : Sys L) : ℝ := degree (ρ N.kernel)

def embeddedProfile (ρ : SitedFieldEmbedding L Ω) (N : Sys L) : ℝ → ℝ := profile (ρ N.kernel)

def ent (ρ : SitedFieldEmbedding L Ω) (N : Sys L) : ℝ := entropy (ρ N.kernel)

theorem Is.embeddedProfile_eq (a : N.Is A) (ρ : SitedFieldEmbedding L Ω) : N.embeddedProfile ρ = profile (ρ A) := by
  obtain ⟨g, rfl⟩ := is_iff.1 a; rw [ρ.map_perm, profile_perm]; rfl

theorem Is.ent (a : N.Is A) (ρ : SitedFieldEmbedding L Ω) : N.ent ρ = entropy (ρ A) := congr(area $(a.embeddedProfile_eq ρ) - 1)

end Sys
end Counting

namespace IsRealisation
open GaussianFoundations GaussianFoundations.Galois Counting
variable {Ω Ω' k₀ R : Lin} [World Ω] [World Ω'] [Tensor k₀] [Complete k₀] [Tensor R] {c : SitedFieldEmbedding k₀ R} {ρ : SitedFieldEmbedding R Ω} {ρ' : SitedFieldEmbedding R Ω'}
  (h : IsRealisation c ρ)
include h

theorem deg_eq {N : Sys R} {A} (a : N.Is A) : N.deg ρ = degree (ρ A) := by
  obtain ⟨g, rfl⟩ := Sys.is_iff.1 a; rw [ρ.map_perm, degree, ht_perm g (h.bdl _), (perm g).rk_eq]; rfl

theorem deg_nonneg (N : Sys R) : 0 ≤ N.deg ρ := div_nonneg (ht_nonneg (h.bdl _)) (sub_nonneg.2 (rk_le_one _))

theorem deg_one : (1 : Sys R).deg ρ = 0 := by simp [h.deg_eq Sys.is_one, degree]

theorem deg_mul (M N : Sys R) : (M * N).deg ρ = M.deg ρ + N.deg ρ := by
  obtain ⟨B, b, i⟩ := N.exists_indep M.kernel
  have j := Sys.indep_map ρ i
  have e := target_pos.2 (b.map_ne_top ρ)
  have f := target_pos.2 (M.is_kernel.map_ne_top ρ)
  rw [h.deg_eq (M.is_kernel.mul b i), h.deg_eq b, ρ.toHom.map_sup, degree, target_sup j, j.ht_sup (h.bdl _) (h.bdl _), Sys.deg, degree, degree]
  field_simp

theorem deg_pow (N : Sys R) (n : ℕ) : (N ^ n).deg ρ = n * N.deg ρ := by
  induction n <;> simp [h.deg_one, h.deg_mul, pow_succ, add_mul, *]

theorem deg_prod {α : Type*} (s : Finset α) (N : α → Sys R) : (∏ a ∈ s, N a).deg ρ = ∑ a ∈ s, (N a).deg ρ := by
  induction s using Finset.cons_induction <;> simp [h.deg_one, h.deg_mul, *]

theorem ent_eq (h' : IsRealisation c ρ') (N : Sys R) : N.ent ρ = N.ent ρ' :=
  congr($(area_congr fun u p => by simp [profile, h.hull_eq h' _ p]) - 1)

end IsRealisation
end Maass.Descent
