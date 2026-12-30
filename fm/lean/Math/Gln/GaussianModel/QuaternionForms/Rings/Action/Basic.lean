import Gln.GaussianModel.QuaternionForms.Rings.Action.Defs

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function

variable {A A' B D Z κ R R' : Type} [Ring A] [Ring A'] [Ring B] [Ring D] [Ring Z] [MulSemiringAction 𝔖 A] [MulSemiringAction 𝔖 A']
  [MulSemiringAction 𝔖 B] [MulSemiringAction 𝔖 D] [MulSemiringAction 𝔖 Z] [NRing R] [NRing R']
  {α γ δ : Type*} [MulAction 𝔖 α] [MulAction 𝔖 γ] [MulAction 𝔖 δ] {x : α} {z : γ} {w : δ}

theorem _root_.GaussianFoundations.Laurent.Apart.exists_away [Nominal γ] (h : x ⫫ w) (z : γ) : ∃ g : 𝔖, g • w = w ∧ g • x ⫫ z := by
  obtain ⟨⟨S, s, -, l⟩, ⟨T, t, -, m⟩, U, u, n⟩ := h.exists_countable, h.symm.exists_countable, exists_lies z
  obtain ⟨g, d⟩ := GaussianFoundations.Site.exists_disjoint t (s.union u)
  rw [disjoint_union_left] at d
  obtain ⟨k, e, f⟩ := h.exists_glue (g := g) (h := 1) (by simpa using (m.image g).apart l d.1.symm)
  exact ⟨k, by simpa using f, e ▸ (m.image g).apart n d.2.symm⟩

theorem _root_.GaussianFoundations.Laurent.Apart.wlog [Nominal γ] {P : α → Prop} (h : x ⫫ w) (z : γ) (inv : ∀ g : 𝔖, g • w = w → P (g • x) → P x)
    (k : ∀ y, y ⫫ w → y ⫫ z → P y) : P x := let ⟨g, e, a⟩ := h.exists_away z; inv g e (k _ (e ▸ h.smul g) a)

namespace Act
variable {ρ ρ' τ : Act A B} {I J : RIdeal B} {e : B}

theorem exists_frame_of_lies {S} (l : Lies S z) : ∃ f : Frame, Lies (range f) z :=
  (l.apart (y := ()) (T := ∅) (.of_fixed fun _ => rfl) (by simp)).exists_frame.imp fun _ h => h.2

theorem agrees_of_apart [Nominal γ] (z : γ) (h : ∀ a, a ⫫ z → ρ a = τ a) : ρ.Agrees τ := fun a k l => by
  obtain ⟨g, e, m⟩ := (apart_prod.2 ⟨k, l⟩).exists_away z
  simp only [Prod.smul_mk, Prod.mk.injEq, smul_eq_iff] at e; simpa [e] using h _ m

@[refl, simp] theorem Agrees.refl (ρ : Act A B) : ρ.Agrees ρ := fun _ _ _ => rfl
@[symm] theorem Agrees.symm (h : ρ.Agrees τ) : τ.Agrees ρ := fun _ k l => (h l k).symm

@[trans] theorem Agrees.trans (h : ρ.Agrees ρ') (k : ρ'.Agrees τ) : ρ.Agrees τ :=
  agrees_of_apart (ρ, ρ', τ) fun _ _ => (h (by apart!) (by apart!)).trans (k (by apart!) (by apart!))

theorem Agrees.one (h : ρ.Agrees τ) : ρ 1 = τ 1 := h one_apart one_apart

theorem Agrees.smul (h : ρ.Agrees τ) (g : 𝔖) : (g • ρ).Agrees (g • τ) := fun a => by
  obtain ⟨a, rfl⟩ := MulAction.surjective g a; simpa using @h a

theorem Agrees.comp_left (h : ρ.Agrees τ) (χ : Act B D) : (χ.comp ρ).Agrees (χ.comp τ) :=
  agrees_of_apart (ρ, τ) fun _ _ => congrArg χ (h (by apart!) (by apart!))

theorem Agrees.comp_right (h : ρ.Agrees τ) {χ : Act D A} (k : χ ⫫ ρ) (l : χ ⫫ τ) : (ρ.comp χ).Agrees (τ.comp χ) :=
  agrees_of_apart (ρ, τ) fun a _ => @h (χ a) (by apart!) (by apart!)

theorem Agrees.apply_hom {χ : Act D B} {φ : A →ᵣ D} (h : (χ.comp φ.toAct).Agrees ρ) {a} (k : a ⫫ χ) (l : a ⫫ ρ) : χ (φ a) = ρ a :=
  h (k.symm.of (by simp +contextual)).symm l

theorem hom_eq_of_agrees [Nominal A] {χ : Act D B} (i : Injective χ) {φ ψ : A →ᵣ D} (h : (χ.comp φ.toAct).Agrees (χ.comp ψ.toAct)) : φ = ψ := by
  ext a
  obtain ⟨g, k⟩ := exists_apart_copy a χ
  simpa using i (h.apply_hom k (by apart))

theorem commutes_of_apart [Nominal γ] {τ : Act A' B} (z : γ) (h : ∀ a b, a ⫫ b → a ⫫ z → b ⫫ z → Commute (ρ a) (τ b)) : ρ.Commutes τ := by
  intro a b k _ _ _ _
  obtain ⟨g, e, m⟩ := (show (a, b) ⫫ (ρ, τ) by apart).exists_away z
  simp only [Prod.smul_mk, Prod.mk.injEq, smul_eq_iff, prod_apart] at e m
  simpa [e] using (h _ _ (k.smul g) m.1 m.2).map (MulSemiringAction.toRingHom 𝔖 B g⁻¹)

@[symm] theorem Commutes.symm {τ : Act A' B} (h : ρ.Commutes τ) : τ.Commutes ρ := fun _ _ k a b c d => (h k.symm d c b a).symm
@[simp] theorem commutes_self (ρ : Act R B) : ρ.Commutes ρ := fun _ _ k _ _ _ _ => k.comm.map ρ
theorem _root_.GaussianFoundations.Laurent.Apart.commutes {ρ : Act A R} {τ : Act A' R} (h : ρ ⫫ τ) : ρ.Commutes τ := fun _ _ _ _ _ _ _ => Apart.comm (by apart)

theorem smul_mem_stab {g : 𝔖} : g • e ∈ RIdeal.stab (g • I) ↔ e ∈ RIdeal.stab I := by
  rw [RIdeal.mem_stab, (MulAction.surjective g).forall]; simp only [← smul_mul', RIdeal.smul_mem_copy, RIdeal.mem_stab]

theorem preserves_of_apart [Nominal γ] (z : γ) (h : ∀ a, a ⫫ z → ρ a ∈ RIdeal.stab I) : ρ.Preserves I := fun a k l => by
  obtain ⟨g, e, m⟩ := (apart_prod.2 ⟨k, l⟩).exists_away z
  simp only [Prod.smul_mk, Prod.mk.injEq, smul_eq_iff] at e
  rw [← smul_mem_stab (g := g), e.2, ← e.1]; exact h _ m

theorem preserves_img_apply (ρ : Act R B) (b : R) : ρ.Preserves (img (ρ b)) := preserves_of_apart b fun _ h => (h.comm.map ρ).mem_stab

theorem preserves_iSup_img {σ : Type} [Countable σ] (ρ : Act R B) (b : σ → R) : ρ.Preserves (⨆ i, img (ρ (b i))) :=
  preserves_of_apart b fun _ h => RIdeal.mem_stab_iSup fun i => ((h.symm.apply i).symm.comm.map ρ).mem_stab

theorem preserves_img_of_apart {ρ : Act A R} {b : R} (h : b ⫫ ρ) : ρ.Preserves (img b) :=
  preserves_of_apart b fun _ _ => (Apart.comm (by apart)).mem_stab

theorem Preserves.sup (h : ρ.Preserves I) (k : ρ.Preserves J) (i : Lies univ I) (j : Lies univ J) : ρ.Preserves (I ⊔ J) := by
  obtain ⟨f, l⟩ := exists_frame_of_lies (lies_pair (Nominal.lies ρ) (lies_pair i j))
  exact preserves_of_apart f fun a m => have := l.of_frame m; RIdeal.mem_stab_sup (h (by apart!) (by apart!)) (k (by apart!) (by apart!))

theorem Preserves.inf (h : ρ.Preserves I) (k : ρ.Preserves J) (i : Lies univ I) (j : Lies univ J) : ρ.Preserves (I ⊓ J) := by
  obtain ⟨f, l⟩ := exists_frame_of_lies (lies_pair (Nominal.lies ρ) (lies_pair i j))
  exact preserves_of_apart f fun a m => have := l.of_frame m; RIdeal.mem_stab_inf (h (by apart!) (by apart!)) (k (by apart!) (by apart!))

theorem Agrees.preserves (h : ρ.Agrees τ) (k : ρ.Preserves I) : τ.Preserves I := fun a p q => by
  obtain ⟨f, -, l⟩ := q.symm.exists_frame
  refine preserves_of_apart (f, ρ, τ) (fun a m => ?_) p q
  simp only [apart_prod] at m; exact h m.2.1 m.2.2 ▸ k m.2.1 (l.of_frame m.1)

theorem Preserves.mul_idem (h : ρ.Preserves (img e)) (i : e * e = e) {a} (k : a ⫫ ρ) (l : a ⫫ e) : e * ρ a * e = ρ a * e :=
  (mul_assoc ..).trans ((mem_img_idem i).1 (h k (by apart) e (self_mem_img e)))

theorem IsCorner.one [Nominal B] (h : τ.IsCorner ρ e) : τ 1 = e * ρ 1 * e := h one_apart one_apart one_apart

end Act

namespace IsBasisMod
variable [Fintype κ] {C : B →+* Z} {I : RIdeal Z} {e : κ → B} {ι : κ → Z}

theorem smul (h : IsBasisMod C I e ι) (c : ∀ (g : 𝔖) b, g • C b = C (g • b)) (g : 𝔖) : IsBasisMod C (g • I) (g • e) (g • ι) where
  idem i := by simpa using congrArg (g • ·) (h.idem i)
  mul i := by simpa [c] using congrArg (g • ·) (h.mul i)
  span f := let ⟨r, m⟩ := h.span (g⁻¹ • f); ⟨g • r, by simpa [RIdeal.mem_copy, smul_sub, Finset.smul_sum, c] using m⟩
  free r m i := by simpa using congrArg (g • ·) (h.free (g⁻¹ • r) (by simpa [RIdeal.mem_copy, Finset.smul_sum, c] using m) i)

theorem smul_rem (h : IsBasisMod C I e ι) (c : ∀ (g : 𝔖) b, g • C b = C (g • b)) {g : 𝔖} (k : g • (I, e, ι) = (I, e, ι)) (f i) :
    g • h.rem f i = h.rem (g • f) i := by
  simp only [Prod.smul_mk, Prod.mk.injEq] at k
  exact (h.rem_map h (MulSemiringAction.toRingHom 𝔖 B g) (MulSemiringAction.toRingHom 𝔖 Z g) (c g) (RIdeal.copy_le.1 k.1.le)
    (congrFun k.2.1) (congrFun k.2.2) f i).symm

theorem smul_matrix (h : IsBasisMod C I e ι) (c : ∀ (g : 𝔖) b, g • C b = C (g • b)) {g : 𝔖} (k : g • (I, e, ι) = (I, e, ι)) (f) :
    g • h.matrix f = h.matrix (g • f) := by
  ext i j; rw [Matrix.smul_apply, matrix_apply, h.smul_rem c k, smul_mul', show g • ι j = ι j from congrArg (·.2.2 j) k, matrix_apply]

theorem rem_apart (h : IsBasisMod C I e ι) (c : ∀ (g : 𝔖) b, g • C b = C (g • b)) {f : Z} (k : (f, I, e, ι) ⫫ z) : h.rem f ⫫ z :=
  k.of fun _ k => funext fun i => (h.smul_rem c (congrArg (·.2) k) f i).trans (congrArg (h.rem ·.1 i) k)

theorem matrix_apart (h : IsBasisMod C I e ι) (c : ∀ (g : 𝔖) b, g • C b = C (g • b)) {f : Z} (k : (f, I, e, ι) ⫫ z) : h.matrix f ⫫ z :=
  k.of fun _ k => (h.smul_matrix c (congrArg (·.2) k) f).trans (congrArg (h.matrix ·.1) k)

end IsBasisMod
end QuaternionForms
