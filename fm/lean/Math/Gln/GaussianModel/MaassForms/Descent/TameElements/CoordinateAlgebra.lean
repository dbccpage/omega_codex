import Gln.GaussianModel.MaassForms.Descent.Hypotheses
import Gln.GaussianModel.MaassForms.Descent.TameElements.FiniteValuesSample

namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Filter Topology

variable {G : HaarGroup} {S : Scene G} {k₀ R : Lin} [Tensor k₀] [Complete k₀] [IsRich k₀] [Tensor R]

theorem Equicontinuous.steady {A : ℕ → S.Ω.Sub Unit} (h : Equicontinuous S.v A) (a : ∀ n, S.v.Subbundle₃ (A n)) : Steady A := fun ε p => by
  obtain ⟨α, h, q⟩ := (((equicontinuous_iff a).1 h (ε / 3) (by positivity)).and thin_mass_pos).exists
  obtain ⟨y, o, d⟩ := Divisor.exists_disjoint_cells α (Points.unbounded (G := G) S.x)
  choose g o using o
  obtain rfl := funext o
  refine ⟨_, q, fun i => S.ord (α.about (g i)), fun i => ⟨S.isIdeal _, by simp⟩,
    fun m n z => S.ord_disjoint (by simpa only [Divisor.about_about] using d z), fun n => ?_⟩
  have small : 0 < ε / 3 * α.mass := by positivity
  obtain ⟨w, l⟩ := ((S.v.tendsto_h1 (a n)).eventually_le_const small).exists
  obtain ⟨T, m, e, o, -⟩ := Oscillation.exists_frame S.v (w + α.mass) (A n) (A n)
  refine .of_forall fun i => ?_
  have r := S.rational.smul (g i)
  have c := S.v.const_val r (a n).1
  have k := S.W.neutral_iff.2 c
  have b := S.W.bdl_iff.2 (a n)
  have o' := (S.v.val (g i • S.x)).on (a n).1 o
  refine ⟨_, k, (S.v.val _).rk_eq (a n).1, fun _ => (S.v.val _).on (a n).1, ?_⟩
  have h₁ := (S.W.length_sub_excess_mem m (r.div α) b o k.1 o' 1).2
  have h₂ := (Oscillation.jets_val_le m ⟨(a n).1, o⟩ (S.v.const_Γ ..) α (g i • S.x)).trans (h n T m o)
  rw [S.v.Γ_const m c o', e] at h₁
  rw [Frame.jets, Frame.mark, sup_comm] at h₂
  simp only [Lin.Sub.map_one, Divisor.mass_about, add_sub_cancel_right] at h₁
  rw [van_swap (S.isIdeal _) b k.1, (S.v.val _).rk_eq (a n).1, sub_self, zero_mul]
  simp only [van, Scene.ord, Places.lenMod_order (S.W.div_nonneg _), len_sup_eq, Divisor.about_about]
  linarith

theorem Elements.realises {𝒯 : Tame G k₀ R} {e : G ≃ₜ* G} {ρ : SitedFieldEmbedding R S.Ω} {j : SitedFieldEmbedding k₀ S.Ω} {φ : Frobenius k₀} (c : j.range ≤ S.v.const)
    (q : 𝒯.frob.q = φ.q) (const : ∀ (ι : Type) [Finite ι] (n) (X : k₀.Sub ι), ρ (𝒯.frob.pow n (𝒯.const X)) = j (φ.pow n X))
    (h : ∀ {ι : Type} [Finite ι] (A : R.Sub ι), IsCoordinate S.v j φ S.x (fun n => ρ (𝒯.frob.pow n A)) fun g => 𝒯.value A (e g))
    (far : farAt G S.x = 𝒯.far.comap e) (tr : ∀ {ι : Type} [Finite ι] (g) (A : R.Sub ι), S.v.tr g (ρ A) = ρ (𝒯.tr (e g) A))
    {ℬ} (s : Separates S.v S.x ℬ) (l : ℬ ⊆ .range fun A => ρ A) : 𝒯.Realises S e ρ := by
  have r {ι : Type} [Finite ι] (n) (A : R.Sub ι) :
      Reads S.v ((ρ.comp (𝒯.frob.pow n)).comp 𝒯.const) S.x (ρ (𝒯.frob.pow n A)) fun g => 𝒯.value A (e g) :=
    ⟨S.W.field _, by simpa only [SitedFieldEmbedding.comp_apply, const] using ((h A).reads n).2⟩
  replace c (n) : ((ρ.comp (𝒯.frob.pow n)).comp 𝒯.const).range ≤ S.v.const :=
    (SitedFieldEmbedding.range_le _).2 fun _ _ X => by simpa only [SitedFieldEmbedding.comp_apply, const] using c (j.range_self _)
  refine ⟨⟨fun n => ?_, fun A => by simpa only [S.W.ht_eq, q] using (h A).ht_le, fun A => (h A).equicontinuous.steady fun _ => (h A).bdl _⟩,
    far, r, tr, fun F _ p σ x t => s F p σ x fun B m => t B (l m)⟩
  have k {ι : Type} [Finite ι] (X : k₀.Sub ι) := S.W.neutral_iff.2 (c n (SitedFieldEmbedding.range_self _ X))
  refine ⟨fun A => S.W.bdl_iff.2 ((h A).bdl n), k, fun A => (r n A).mem_constants_of_reads (c n), fun A Λ p => ?_⟩
  obtain ⟨K, m⟩ := (r n A).exists_minimiser (c n) p
  have := IsLeast.csInf_eq (s := .range fun X : {X // Neutral X} => cost (ρ (𝒯.frob.pow n A)) Λ X.1)
    ⟨⟨⟨_, k K⟩, rfl⟩, Set.forall_mem_range.2 fun X => m X (S.W.neutral_iff.1 X.2)⟩
  exact ⟨K, (this.trans (by simp [cost])).symm⟩

end Maass.Descent
