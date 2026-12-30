import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.CornerTwists

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Interior
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Products.Lat (Stage grid)
open FormsAsCovers.Summit.Products.Rough (pre HasLengths)
open FormsAsCovers.Summit.Fibres.Finer.FibreRefinement (Halves DensityRay faceCount faceCostConst)
open FormsAsCovers.Summit.Strong (Course)
open scoped Matrix
local notation "Cvx" => Grand.Limit.IsConvex
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d]

section
variable {ι : Type} {X : Summit.Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {W : Products.Lat.Stage F} {S : Products.Generic.Site W} {n : ι} (V : View S n) {o : Deg H}

def View.Labels {U} (J : Face o (M := V.M) U V.Z) {g z z' : Deg H} {𝒱 θ c} (ω : DensityRay X 𝒱 g z z' θ c) (b : Deg H) (γ₀ y δ : ℝ) : Prop :=
  ∀ ⦃Ω : Type⦄ [OpField Ω] {φ : V.K →ₒ Ω} {Γ : Yoneda.Plane V.E φ V.T.reserved} {A' : V.B.Tame tripleUltrafilter} {j : Op A'.L →+* Yoneda.Up Γ.E} {E : (W.Y n).Sheaf H} [HasLengths E.M]
    {L : Model.Over.Flat fun _ => E.M} {k : Deg H → ℕ} {R : ∀ a : Deg H, Cvx a.1 → V.Z.Row L (a + o) (k a)} {π : ∀ a, Matrix (Fin (J.n a)) (Fin (k a)) (Op V.A.L)} (f : E.M ⟶ V.M)
    {x : Fin (d + 1) → ℝ} {slope η γ : ℝ}, ω.Values j R b (fun a => (π a *ᵥ · = 0)) η x → η ≤ γ → γ₀ ≤ γ → Fibres.Finer.FibreRefinement.IsDyadic L Γ o z z' ω.𝒰 ω.u ω.p slope →
    (∀ a, Function.Surjective (f.app a)) → (∀ a p, ∃ Z, Yoneda.NearSectionPair.IsMatrix (f ≫ J.π) (R a p).1.1 (J.R a p).1.1 Z ∧
      (π a).map V.A.ι = ((J.R a p).U.map (emb _ (Yoneda.Up V.K)) * Z * (R a p).V.map (emb _ (Yoneda.Up V.K))).map V.Z.Φ) →
    |∑ r, Summit.Generic.twistWeights d (d + 2) r * x r - y| ≤ 3 * faceCostConst X * (c * γ) + δ

set_option maxHeartbeats 800000 in
theorem View.labels {U U' rest} (J₀ : Face o (M := V.M) U V.Z) (J : Face o (M := V.M) U' V.Z) {g z z' h w u f e b : Deg H} {𝒱 θ c} {ω : DensityRay X 𝒱 g z z' θ c}
    {M : Ends.Wide (W.Y n) H} {K sites} {σ γ₀ γ₁ y δ : ℝ} (cv : Cvx b.1)
    (gives : ω.Gives (V := M) K σ h w o u f e γ₀ y δ) (copies : Summit.Strong.Copies (V := M) (V' := J₀.L.wide) K (fun _ => ⊥) sites σ)
    (halves : ∀ {E : (W.Y n).Sheaf H} [HasLengths E.M] (π : E.M ⟶ V.M), (∀ a, Function.Surjective (π.app a)) → ∀ r : Fin (d + 1), ∃ v : Deg H, 0 ≤ v.1 ∧
      u + (d + 2 + r.1) • f + v = (d + 2 + r.1) • g + b ∧ Halves V.T (pre π U) (pre π U') (pre π rest) (u + (d + 2 + r.1) • f) h o v w e γ₁ (faceCount X)) :
    V.Labels J ω b (max γ₀ γ₁) y δ := by
  intro Ω _ φ Γ A' j E _ L k R π f x slope η γ values le large bed onto mat
  have ker {U} (J : Face o (M := V.M) U V.Z) (a) : ((f ≫ J.π).app a).hom.ker = (pre f U).1 a := congrArg (Submodule.comap (f.app a).hom) (J.ker a)
  have more {b t s} {f : Deg H → ℝ} (l : t ≤ s) (k : Fibres.Finer.FibreRefinement.Often V.T b o t f) : Fibres.Finer.FibreRefinement.Often V.T b o s f := Frequently.mono k fun _ k => k.trans (by gcongr)
  have l := le_of_max_le_right large
  refine gives J.R (L₀ := J₀.L) (g₀ := f ≫ J₀.π) (rest := pre f rest) values le (le_of_max_le_left large) bed ⟨J.taut, J₀.taut⟩ (fun a => ⟨(J.onto a).comp (onto a), (J₀.onto a).comp (onto a)⟩)
    (fun a => ⟨ker J a, ker J₀ a⟩) mat cv (fun r => (halves f onto r).imp fun v => .imp_right (.imp_right fun k => ?_)) copies
  obtain ⟨e, g, σ, s, y, δ, Z, Z', p, q, r, t, often⟩ := k.kill
  exact ⟨k.le, k.fg, fun n m => (k.parted n m).imp (more l) (more l), fun n m => more l (k.steady n m), fun i j m 𝔸 _ e => more l (k.interior i j m 𝔸 e),
    fun n m 𝔸 _ e => more l (k.rest n m 𝔸 e), e, g, σ, s, y, δ, Z, Z', p, q, r, t,
    fun n m => (often n m).imp (more l) fun k j o => (k j o).imp (more (div_le_div_of_nonneg_right l q.1.le)) (more l)⟩

end

set_option maxHeartbeats 800000 in
def HasLabels (X : Summit.Model P d) (N C L M : ℕ) (K : ℝ) : Prop := ∀ ⦃ι τ : Type⦄ {H} {F : Products.Lat.Frame ι X H} {W W' : Products.Lat.Stage F}
    {S : Products.Generic.Site W} {S' : Products.Generic.Site W'} {Z} {all : τ → Products.Lat.Point} (R : Course S' Z all) {q p₁ p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂}
    {B : Box S q N p₁ p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂} {i e f : Bool} {w : rows F} {j a b x y u v : ℕ} {ν κ : twists F},
    letI h := flat (grid q x y 0, ν); letI c := flat (grid q a b 0 + (j • p₁ + B.t • p₂), B.ν₁ + B.ν₂ + κ + L • ν) + C • (h + w)
    letI ρ := 1 * cond e B.τ 1; letI σ := cond e B.ρ (B.σ i)
    tiny w = 0 → R.o = point c ∧ R.e₀.1 = (tiny c).1 → R.p = grid q x y 0 ∧ R.q = point (h + w) ∧ R.e.1 = ν.1 → (e → i) → S.g.Pos → B.Has i w u v → 0 < b ∧ (!e).toNat ≤ y → IsWide ν →
    0 < θ₂ ∧ θ₂ ≤ θ₁ ∧ θ₁ ≤ 1 / 2 → (∀ n, Cvx (θ₂ • term n ν - term n (B.ν₁ + B.ν₂)).1) → cond f (0 < a ∧ i.toNat ≤ x) (i = false ∧ a = 0 ∧ j = 0) → M * (x + u) ≤ a →
    B.Allows i j (a + M * (x + u)) → M * (y + v) ≤ b → b + M * (y + v) + 1 < q →
    ∀ᶠ n in F.𝒰, ∀ (V : View S n) (_ : Face V.o (V.odd.ker (ρ n)) V.Z) (_ : Face V.o (V.odd.ker (ρ n * σ n)) V.Z) (_ : Face V.o (V.odd.rest (ρ n) (σ n)) V.Z)
      {o c₀ : Deg H} (J₀ : Face o (V.odd.ker (ρ n)) V.Z) (J : Face o (V.odd.ker (ρ n * σ n)) V.Z) {k : ℕ} {z z' 𝒱 θ t}
      {ω : DensityRay X 𝒱 (value n (h + w)) z z' θ t} {T : Ends.Wide (W.Y n) H} {U sites} {s γ y δ : ℝ}, Model.Over.IsPlain V.M → 
      V.o + c₀ = k • V.T.deg 1 + o → Cvx (value n c - c₀).1 →
      ω.Gives (V := T) U s (R.step n) (value n w) o (R.start n - c₀) (R.stride n) (cond e (B.k • z₁) (cond i (B.k • z₁ + B.l • z₂) (B.l • z₂)) n) γ y δ →
      Summit.Strong.Copies (V := T) (V' := J₀.L.wide) U (fun _ => ⊥) sites s → V.Labels J ω (value n c - c₀) (max γ (K * (cond i δ₁ δ₂ * V.w))) y δ

set_option maxHeartbeats 800000 in
theorem exists_labels (X : Summit.Model P d) (N C₀ : ℕ) : ∃ p : ℕ × ℕ × ℕ × ℝ, (C₀ ≤ p.1 ∧ 0 ≤ p.2.2.2) ∧ HasLabels X N p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  obtain ⟨C, K, L, close⟩ := exists_close d N (faceCount X)
  choose M close using fun r : Fin (d + 1) => close (C + C₀ + (d + 2 + r.1)) (by omega)
  obtain ⟨M', top⟩ := (eventually_all.2 fun r => eventually_ge_atTop (M r)).exists
  refine ⟨(C + C₀, L, M', 2 * C * (K + 1)), ⟨le_add_self, by positivity⟩, ?_⟩
  dsimp only
  intro ι τ H F W W' S S' Z all R q p₁ p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂ B i e f w j a b x y u v ν κ zero start step side pos has high wide θ small column left allows low up
  have le (r) (x : ℕ) := Nat.mul_le_mul_right x (top r)
  refine (eventually_all.2 fun r => close r (B := B) (κ := κ) side pos has high wide θ small column ((le r _).trans left)
    (have := Nat.add_le_add_left (le r (x + u)) a; Or.imp (.imp_left this.trans_lt) (.imp_right (.imp_left this.trans)) allows) ((le r _).trans low) (by have := le r (y + v); omega)).mono ?_
  intro n close V I₀ I rest o c₀ J₀ J k z z' 𝒱 θ t ω T U sites s γ y' δ plain below cv gives copies
  refine V.labels (rest := V.odd.rest ((1 * cond e B.τ 1) n) (cond e B.ρ (B.σ i) n)) J₀ J cv gives copies fun {E} _ π onto r => ?_
  have halves := close r V I₀ I rest π plain onto; beta_reduce at halves
  obtain ⟨e₁, e₂, e₃⟩ := R.twists_eq (c := flat (grid q a b 0 + (j • p₁ + B.t • p₂), B.ν₁ + B.ν₂ + κ + L • ν)) (h := flat (grid q x y 0, ν)) (w := w) (r₀ := C + C₀) ⟨rfl, rfl, zero⟩
    start step n (d + 2 + r.1)
  rw [show tiny (flat (grid q x y 0, ν) + w) = ν by rw [map_add, zero, add_zero]; rfl, e₂, e₁,
    show ∀ s t : ℝ, 2 * (C * ((K + 1) * s * t)) = 2 * C * (K + 1) * (s * t) from fun _ _ => by ring] at halves
  exact ⟨(C + C₀ + (d + 2 + r.1)) • twoFactorBound w, nsmul_nonneg (M := P → ℝ) w.2.1 _, by rw [← add_sub_assoc, ← e₃]; abel,
    halves.move (mul_nonneg (by positivity) (mul_nonneg (by
    cases i; exacts [B.pos.2.1.1.le, B.pos.2.1.1.le.trans B.pos.2.1.2]) V.pos.le)) k (by rw [eq_sub_of_add_eq below]; abel)⟩

end FormsAsCovers.Summit.Prime.Interior
