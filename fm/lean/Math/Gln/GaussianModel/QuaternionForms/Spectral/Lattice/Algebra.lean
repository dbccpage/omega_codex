import Gln.GaussianModel.QuaternionForms.Spectral.Lattice.Dissection
import Gln.GaussianModel.QuaternionForms.Rings.Tensor.Results
import Gln.GaussianModel.QuaternionForms.ValuedField.Row.Results

noncomputable section
namespace QuaternionForms.Act
open GaussianFoundations.Laurent Set Function

variable {E R R' : Type} [VField E] [NRing R] [NRing R'] {γ δ : Type*} [MulAction 𝔖 γ] [Nominal γ] {z : γ} [MulAction 𝔖 δ] {w : δ}
  {ρ ρ' ρ'' : Act R (𝒪 E)} {a : R}

structure Envelope (ρ : Act R (𝒪 E)) : Type 1 where
  A : Type
  [ring : NRing A]
  χ : Act A (𝒪 E)
  φ : R →ᵣ A
  ι : 𝒪 E →ᵣ A
  one : χ 1 = ρ 1
  injective : Injective χ
  serves : (ι.comp (𝒪.ofConst E)).Serves
  top : φ.range ⊔ ι.range = ⊤
  agrees : (χ.comp φ.toAct).Agrees ρ
  base (c) : c ⫫ χ → χ (ι c) = c * χ 1

theorem exists_envelope (h : ρ ⫫ w) : ∃ H : ρ.Envelope, H.χ ⫫ w :=
  have : HasConst (𝒪 E) := ⟨_, _, _, VField.serves E⟩
  let ⟨A, _, χ, φ, ι, p, o, i, s, t, a, b⟩ := ρ.exists_algebra h
  ⟨⟨A, χ, φ, ι, o, i, (VField.serves E).trans s, t, a, b⟩, p⟩

def envelope (ρ : Act R (𝒪 E)) : ρ.Envelope := (exists_envelope apart_unit).choose

theorem Agrees.exists_pad {χ : Act R' (𝒪 E)} {φ : R →ᵣ R'} (e : (χ.comp φ.toAct).Agrees ρ) (p : a ⫫ ρ) :
    ∃ g : 𝔖, g • φ a ⫫ χ ∧ χ.pad (g • φ a) = g • ρ.pad a := by
  obtain ⟨g, k, q⟩ := p.exists_away χ
  refine ⟨g, by simpa using φ.apart q, ?_⟩
  rw [← pad_smul k, ← map_smul, pad, pad, e.apply_hom q (k ▸ p.smul g), ← e.one]; simp

namespace Envelope
variable (H : ρ.Envelope)

instance : NRing H.A := H.ring
instance : HasConst H.A := ⟨_, _, _, H.serves⟩

theorem apply (a) (p : a ⫫ (H.χ, ρ)) : ρ a = H.χ (H.φ a) := (H.agrees.apply_hom (apart_prod.1 p).1 (apart_prod.1 p).2).symm

theorem hom_eq {φ : R' →ᵣ R} {y : R' →ᵣ 𝒪 E} (e : ∀ c, c ⫫ z → ρ (φ c) = y c * ρ 1) : H.φ.comp φ = H.ι.comp y :=
  hom_eq_of_agrees H.injective <| agrees_of_apart (z, H.χ, ρ) fun c p => by
    change H.χ (H.φ (φ c)) = H.χ (H.ι (y c))
    rw [← H.apply _ (by apart!), H.base _ (by apart!), e c (by apart!), H.one]

theorem induction (z : γ) (S : NonUnitalSubring (𝒪 E)) (inv : ∀ g : 𝔖, g • z = z → ∀ b ∈ S, g • b ∈ S) (hφ : ∀ a, a ⫫ z → ρ a ∈ S)
    (hι : ∀ c, c ⫫ z → c * ρ 1 ∈ S) {b : H.A} (p : b ⫫ (z, H.χ)) : H.χ b ∈ S := by
  obtain ⟨f, l⟩ := exists_frame (z, H.χ, ρ)
  let T : Subring H.A := (S.comap H.χ).toSubring (show H.χ 1 ∈ S from H.one ▸ hφ 1 one_apart)
  have t : NSubring.closure (range H.φ ∪ range H.ι) = ⊤ := top_unique <| H.top ▸
    sup_le (fun _ m => NSubring.subset_closure (.inl m)) fun _ m => NSubring.subset_closure (.inr m)
  have m : b ∈ Subring.closure (range H.φ ∪ range H.ι) := by
    rw [← NSubring.toSubring_closure, t]; · trivial
    rintro g _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    exacts [.inl ⟨g • a, by simp⟩, .inr ⟨g • a, by simp⟩]
  replace m : H.χ (fresh f 0 b) ∈ S := (Subring.closure_le (t := T.comap (freshHom (A := H.A) f 0))).2 (by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) <;> have q := l.of_frame (fresh_apart f 0 a) <;> change H.χ (fresh f 0 _) ∈ S <;> rw [← map_fresh]
    · exact H.apply _ (apart_prod.1 q).2 ▸ hφ _ (apart_prod.1 q).1
    · rw [H.base _ (apart_prod.1 (apart_prod.1 q).2).1, H.one]; exact hι _ (apart_prod.1 q).1) m
  have q := l.of_frame (fresh_apart f 0 b)
  obtain ⟨g, e⟩ := exists_fresh_eq f 0 b
  rw [e] at m q
  obtain ⟨k, u, e⟩ := Apart.exists_glue (x := g • b) (y := (z, H.χ)) (g := g⁻¹) (h := 1) (by simp_all) (by rwa [inv_smul_smul, one_smul])
  simp only [Prod.smul_mk, Prod.mk.injEq, one_smul] at e
  simpa [← smul_eq_iff.1 e.2, u] using inv k e.1 _ m

theorem commutes {τ : Act R' (𝒪 E)} (c : ρ.Commutes τ) : H.χ.Commutes τ := commutes_of_apart (H.χ, ρ, τ) fun b a p q r => by
  refine Eq.symm (H.induction (a, ρ, τ) (.centralizer {τ a}) (fun g e x m => ?_) (fun x k => ?_) (fun x k => ?_) (by apart!) _ rfl) <;> rintro _ rfl
  · simp only [Prod.smul_mk, Prod.mk.injEq] at e
    simpa only [smul_mul', ← smul_apply_smul, e] using congrArg (g • ·) (m _ rfl)
  · exact (c (by apart!) (by apart!) (by apart!) (by apart!) (by apart!)).symm
  · exact (Commute.mul_left (Apart.comm (by apart!)) (c one_apart one_apart one_apart (by apart!) (by apart!))).symm

theorem exists_isSummandQuotient (d : ρ.IsSummandQuotient ρ' ρ'') : ∃ χ' χ'', H.χ.IsSummandQuotient χ' χ'' ∧ χ' 1 = ρ' 1 := by
  obtain ⟨χ', χ'', h, k, -⟩ := exists_isSummandQuotient_idem (ρ := H.χ) (e := ρ' 1) (by simp) (H.one ▸ d.sub.left) (H.one ▸ d.sub_mul_unit)
    (fun b p => RIdeal.mem_stab_img.1 <| H.induction (ρ, ρ') (RIdeal.stab (img (ρ' 1))).toNonUnitalSubring
      (fun g e x m => let ⟨c, k⟩ := RIdeal.mem_stab_img.1 m; RIdeal.mem_stab_img.2 ⟨g • c, by
        simpa [← smul_eq_iff.1 (Prod.mk.inj e).2] using congrArg (g • ·) k⟩)
      (fun a p => RIdeal.mem_stab_img.2 ⟨ρ' a, by rw [← d.sub_apply (by apart!) (by apart!), unit_mul_apply]⟩)
      (fun c p => (Commute.mul_left (Apart.comm (by apart!)) (d.sub.left.trans d.sub_mul_unit.symm)).mem_stab) p) apart_unit apart_unit
  exact ⟨χ', χ'', h, k⟩

theorem exists_conj {τ : Act R (𝒪 E)} {u u' : E} (i : u' * u = 1) (e : ∀ a, a ⫫ z → τ a = u * ρ a * u') :
    ∃ (χ : Act H.A (𝒪 E)) (f : Frame), ∀ b, b ⫫ f → χ b = u * H.χ b * u' := by
  have mul (x y : 𝒪 E) : u * (x * y : 𝒪 E) * u' = u * x * u' * (u * y * u') := by simp [mul_assoc, ← mul_assoc u', i]
  have add (x y : 𝒪 E) : u * (x + y : 𝒪 E) * u' = u * x * u' + u * y * u' := by simp [mul_add, add_mul]
  let S : NonUnitalSubring (𝒪 E) := ⟨⟨⟨⟨{x | 0 ≤ v (u * x * u')}, fun h k => (le_v_add h k).trans_eq (by rw [add])⟩, by simp⟩,
    fun h k => (v_mul_nonneg h k).trans_eq (by rw [mul])⟩, by simp⟩
  have (b) (p : b ⫫ ((z, u, u'), H.χ)) : ∃ x : 𝒪 E, x = u * H.χ b * u' := by
    refine ⟨.mk _ (H.induction _ S (fun g k x m => ?_) (fun a p => ?_) (fun c p => ?_) p), rfl⟩ <;> change 0 ≤ v (u * _ * u')
    · simp only [Prod.smul_mk, Prod.mk.injEq] at k
      rw [← k.2.1, ← k.2.2, 𝒪.coe_smul, ← smul_mul', ← smul_mul', v_smul]; exact m
    · simp [← e a (apart_prod.1 p).1]
    · rw [𝒪.coe_mul, (show u ⫫ (c : E) by apart!).comm.left_comm, mul_assoc, ← e 1 one_apart]; exact (c * τ 1).v_nonneg
  choose! F k using this
  obtain ⟨χ, -, -, h, -⟩ := exists_of_partial F (w := ((z, u, u'), H.χ)) apart_unit
    (fun g e b p => 𝒪.ext (by
      rw [𝒪.coe_smul, k b p, k _ (e ▸ p.smul g)]; simp only [Prod.smul_mk, Prod.mk.injEq] at e; simp [e.1, smul_eq_iff.1 e.2]))
    (fun a b p q => 𝒪.ext (by rw [k _ (add_apart p q), map_add, add, 𝒪.coe_add, k a p, k b q]))
    fun a b p q => 𝒪.ext (by rw [k _ (mul_apart p q), map_mul, mul, 𝒪.coe_mul, k a p, k b q])
  obtain ⟨f, l⟩ := exists_frame (((z, u, u'), H.χ), χ)
  exact ⟨χ, f, fun b p => have ⟨p, q⟩ := apart_prod.1 (l.of_frame p); h b p q ▸ k b p⟩

end Envelope
end QuaternionForms.Act
