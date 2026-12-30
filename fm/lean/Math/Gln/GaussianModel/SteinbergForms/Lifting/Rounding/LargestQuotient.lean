import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.StabilityCondition

namespace SteinbergForms.Lifting.Sector
open CategoryTheory Limits RamanujanBound Slicing

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {r : ℕ} {J : Type} (S : Sector D r)

structure Problem (Y : J → D) (s t : ℝ) where
  H (γ Z) : (Y γ ⟶ Z) → Prop
  auxiliary_term (α γ) {Z} : (Y γ ⟶ Z) → (Y α ⟶ S.τ.obj Z) → Prop
  le : s + 1 / 100 ≤ t ∧ t ≤ s + 9 / 4
  child_comp {α γ Z Z' φ ψ} (u : Z ⟶ Z') : auxiliary_term α γ φ ψ → auxiliary_term α γ (φ ≫ u) (ψ ≫ S.τ.map u)
  stable {α γ Z φ ψ} : S.σ.above s Z → H γ Z φ → auxiliary_term α γ φ ψ → H α _ ψ
  once {α β γ Z A φ ψ χ} (ρ : A ⟶ Y α) : S.σ.above s Z → H γ Z φ → auxiliary_term β γ φ ψ → auxiliary_term α β ψ χ → (∀ ψ, auxiliary_term α γ φ ψ → ρ ≫ ψ = 0) → ρ ≫ χ = 0
  closed (γ) : Closed S.σ (s - 1 / 100) t (H γ)
  closed_child {α A} (γ) (ρ : A ⟶ Y α) : S.σ.below t A → Closed S.σ (s - 1 / 100) (t + 1 / 5) fun Z φ => H γ Z φ ∧ ∀ ψ, auxiliary_term α γ φ ψ → ρ ≫ ψ = 0

namespace Problem

variable {S} {Y : J → D} {s t : ℝ} (P : S.Problem Y s t)

def Safe {E : J → D} (φ : ∀ γ, Y γ ⟶ E γ) : Prop :=
  ∀ γ, S.σ.above s (E γ) ∧ P.H γ _ (φ γ) ∧ ∀ α ψ, P.auxiliary_term α γ (φ γ) ψ → ∃ u, φ α ≫ u = ψ

structure Hull where
  (K Q : J → D)
  j (γ) : K γ ⟶ Y γ
  p (γ) : Y γ ⟶ Q γ
  tri (γ) : IsTri (j γ) (p γ)
  below (γ) : S.σ.below t (K γ)
  safe : P.Safe p
  universal {E : J → D} {φ : ∀ γ, Y γ ⟶ E γ} : P.Safe φ → ∀ γ, j γ ≫ φ γ = 0
  split {γ Z Z' φ} {e : Z ⟶ Z'} {g : Z' ⟶ Q γ} : IsTri e g → S.σ.above (s + 1 / 100) Z → P.H γ Z' φ → φ ≫ g = p γ → j γ ≫ φ = 0
  generated {γ Z} (ψ : K γ ⟶ Z) : S.σ.above (s + 1 / 100) Z → (∀ Z' φ e, S.σ.above s Z' → j γ ≫ φ = ψ ≫ e → P.H γ Z' φ) → ψ = 0

def Obeys (F : ∀ α A, (A ⟶ Y α) → Prop) (γ Z) (φ : Y γ ⟶ Z) : Prop :=
  P.H γ Z φ ∧ ∀ α A ρ, S.σ.below t A → F α A ρ → ∀ ψ, P.auxiliary_term α γ φ ψ → ρ ≫ ψ = 0

structure Harmless (F : ∀ α A, (A ⟶ Y α) → Prop) : Prop where
  ext {γ Z Z' Q φ} {e : Z ⟶ Z'} {g : Z' ⟶ Q} : IsTri e g → S.σ.above (s + 1 / 100) Z → S.σ.above s Q → P.H γ Z' φ →
    P.Obeys F γ Q (φ ≫ g) → P.Obeys F γ Z' φ
  safe {E : J → D} {φ : ∀ γ, Y γ ⟶ E γ} : P.Safe φ → ∀ γ, P.Obeys F γ _ (φ γ)

theorem closed_obeys (F γ) : Closed S.σ (s - 1 / 100) (t + 1 / 5) (P.Obeys F γ) :=
  ((P.closed γ).mono.and (.all fun α => .all fun A => .all fun ρ => .all fun b => .all fun _ : F α A ρ => P.closed_child γ ρ b)).congr
    fun _ _ _ => and_congr_right fun h => by simp [h]

theorem exists_greatest : ∃ F, P.Harmless F ∧ ∀ F', P.Harmless F' → F' ≤ F :=
  ⟨fun α A ρ => ∃ F, P.Harmless F ∧ F α A ρ,
    ⟨fun tri z q h o => ⟨h, fun α A ρ b ⟨F, f, m⟩ => (f.ext tri z q h ⟨o.1, fun α A ρ b m => o.2 α A ρ b ⟨F, f, m⟩⟩).2 α A ρ b m⟩,
      fun h γ => ⟨(h γ).2.1, fun α A ρ b ⟨_, f, m⟩ => (f.safe h γ).2 α A ρ b m⟩⟩, fun F f _ _ _ m => ⟨F, f, m⟩⟩

theorem nonempty_hull : Nonempty P.Hull := by
  obtain ⟨l, l'⟩ := P.le
  obtain ⟨F, f, top⟩ := P.exists_greatest
  choose K Q j p tri b high obeys rel using fun γ => S.reflective (θ := s) (P.closed_obeys F γ).mono
  have gen {γ Z} (ψ : K γ ⟶ Z) (z : S.σ.above (s + 1 / 100) Z) (h : ∀ Z' φ e, S.σ.above s Z' → j γ ≫ φ = ψ ≫ e → P.H γ Z' φ) : ψ = 0 := by
    obtain ⟨Z', e, g, φ, c, u, v⟩ := exists_pushout (tri γ) ψ
    have z' : S.σ.above s Z' := c.isExt.above₂ z.mono (high γ)
    refine c.cancel_left ((b γ).perp ((high γ).shift (θ := s + 3) (-1))) ?_
    rw [← u, zero_comp, rel γ _ φ z' (f.ext c z (high γ) (h _ φ e z' u) (v ▸ obeys γ))]
  have low γ : S.σ.below t (K γ) := S.σ.below_iff.2 fun Z z ψ => gen ψ z.mono fun Z' φ e z' u =>
    ((P.closed γ).mono : Closed _ s t _) _ _ z' fun A ρ a m => by
      obtain ⟨v, rfl⟩ := (tri γ).lift ρ (m _ _ (high γ) (obeys γ).1)
      simp [u, reassoc_of% a.perp z le_rfl (v ≫ ψ)]
  have next : P.Harmless fun α A ρ => F α A ρ ∨ ρ ≫ p α = 0 := by
    constructor
    · intro γ Z Z' Q' φ e g c z q h o
      have z' : S.σ.above s Z' := c.isExt.above₂ z.mono q
      have old := f.ext c z q h ⟨o.1, fun α A ρ a m => o.2 α A ρ a (.inl m)⟩
      refine ⟨h, fun α A ρ a m => m.elim (old.2 α A ρ a) fun m ψ k => ?_⟩
      obtain ⟨L, M, i, n, d, bl, hm, om, rm⟩ := S.reflective (θ := s - 1 / 100) (P.closed_obeys F α).mono
      obtain ⟨u, eu⟩ := (tri α).desc _ (o.2 α _ (j α) (low α) (.inr (tri α).zero) _ (P.child_comp g k))
      obtain ⟨v, ev⟩ := (tri α).desc _ (rel α _ (n ≫ S.σ.hiπ s M) (S.σ.above_hi ..)
        (P.closed_obeys F α _ _ (S.σ.above_hi s M).mono fun _ _ _ x => by simp [reassoc_of% x _ n hm om]))
      obtain ⟨w, ew⟩ := d.desc _ (rm _ (p α) (high α).mono (obeys α))
      obtain ⟨y, rfl⟩ := d.desc ψ (rm _ ψ (S.above z') ⟨P.stable z' h k, fun β A ρ a m χ k' => P.once ρ z' h k k' (old.2 β A ρ a m)⟩)
      have : y ≫ S.τ.map g = w ≫ u := d.cancel_right ((bl.shift (θ := s - 1 / 100) 1).perp (S.turns.above q)) (by simp [reassoc_of% ew, eu])
      obtain ⟨x, ex⟩ := (c.map S.τ).lift (S.σ.loι s M ≫ y) (by simp [this, reassoc_of% (S.σ.below_lo s M).perp (high α) le_rfl (S.σ.loι s M ≫ w)])
      obtain ⟨y, rfl⟩ := (S.σ.isTri s M).desc y (by rw [← ex, (S.σ.below_lo s M).perp (S.above z) le_rfl x, zero_comp])
      simp [← reassoc_of% ev, reassoc_of% m]
    · refine fun {E φ} h γ => ⟨(h γ).2.1, fun α A ρ a m => m.elim ((f.safe h γ).2 α A ρ a) fun m ψ k => ?_⟩
      obtain ⟨u, rfl⟩ := (h γ).2.2 α ψ k
      obtain ⟨v, e⟩ := (tri α).desc _ (rel α _ _ (h α).1 (f.safe h α))
      simp [← e, reassoc_of% m]
  exact ⟨K, Q, j, p, tri, low,
    fun γ => ⟨high γ, (obeys γ).1, fun α ψ k => (tri α).desc ψ ((obeys γ).2 α _ _ (low α) (top _ next _ _ _ (.inr (tri α).zero)) ψ k)⟩,
    fun h γ => rel γ _ _ (h γ).1 (f.safe h γ), 
    fun c z h e => rel _ _ _ (c.isExt.above₂ z.mono (high _)) (f.ext c z (high _) h (e ▸ obeys _)), gen⟩

end Problem
end SteinbergForms.Lifting.Sector
