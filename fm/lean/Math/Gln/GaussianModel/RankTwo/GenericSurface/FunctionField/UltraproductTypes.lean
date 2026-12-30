import Gln.GaussianModel.MaassForms.RichFields.LimitsOfTypes
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields

noncomputable section
namespace RankTwoForms.Generic
open GaussianFoundations GaussianFoundations.Galois Maass Filter

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {I ι : Type} [Finite ι] {G T T' : Type*} {s : G → Type} [∀ g, Finite (s g)] {E : I → Lin} [∀ i, Tensor (E i)]
  {𝒰 : Ultrafilter I} {k : SubField Ω} {j : ∀ i, PartialFieldEmb k (E i)} {A : ∀ g, Ω.Sub (s g)} {B : ∀ i g, (E i).Sub (s g)}

theorem tendsToType_comp {l : Filter T} {l' : Filter T'} {j : PartialFieldEmb k Ω'} {B : T → ∀ g, Ω'.Sub (s g)} {f : T' → T} (h : TendsToType l (fun _ => j) B A)
    (t : Tendsto f l' l) : TendsToType l' (fun _ => j) (fun i => B (f i)) A := fun _ _ p g K c => (h p g K c).comp t

theorem tendsToType_of_fin {l : Filter T} {j : PartialFieldEmb k Ω'} {A : G → Ω.Sub ι} {B : T → G → Ω'.Sub ι} (h : ∀ (n) (p : Fin n → _) (g K), k K →
    Tendsto (fun t => rk (blockOf (B t) p g ⊓ j K)) l (nhds (rk (blockOf A p g ⊓ K)))) : TendsToType l (fun _ => j) B A := fun α _ p g K c => by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let f : (Σ _ : α, ι) ≃ Σ _ : Fin n, ι := ⟨fun x => ⟨e x.1, x.2⟩, fun x => ⟨e.symm x.1, x.2⟩, fun _ => by simp, fun _ => by simp⟩
  have key {Ω : Lin} [Tensor Ω] (A : G → Ω.Sub ι) (K) : rk (blockOf A (p ∘ e.symm) (g ∘ e.symm) ⊓ K.reindex f) = rk (blockOf A p g ⊓ K) := by
    rw [← rk_reindex (e := f) (X := _ ⊓ K)]; congr 1; ext; simp [f, e.symm.surjective.forall]
  simpa only [j.map_reindex _ c, key] using h n (p ∘ e.symm) (g ∘ e.symm) (K.reindex f) (k.toClass.reindex c)

variable [∀ g, HasLim (B · g)]

theorem sameType_ultralimit (h : TendsToType 𝒰 j B A) : SameType (.ulim 𝒰 j) A fun g => ulim 𝒰 (B · g) := fun α _ p g K c => by
  have := PartialFieldEmb.hasLim j c
  simpa using rk_ultralimit_eq (h p g K c)

theorem hasLim_eval (e : Expr k.toClass (fun p : Equiv.Perm Site × G => s p.2) ι) : HasLim fun i => e.eval (j i).toPHom (allCopies (B i)) :=
  have := PartialFieldEmb.hasLim j e.const
  HasLim.natural₂ (j · e.K) _ Lin.Sub.relImage (by simp)

theorem map_eval (σ : SitedFieldEmbedding Ω (FieldUltraproduct 𝒰 E)) (c : ∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), k X → σ X = ulim 𝒰 (j · X)) (h : ∀ g, σ (A g) = ulim 𝒰 (B · g))
    (e : Expr k.toClass (fun p : Equiv.Perm Site × G => s p.2) ι) :
    σ (e.eval (.id _) (allCopies A)) = ulim 𝒰 fun i => e.eval (j i).toPHom (allCopies (B i)) := by
  have := PartialFieldEmb.hasLim j e.const
  refine .trans ?_ (ultralimit_natural₂ 𝒰 (j · e.K) _ Lin.Sub.relImage (by simp)).2.symm
  simp [Expr.eval, c _ _ e.const, allCopies, h]

end RankTwoForms.Generic
