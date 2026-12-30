import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.ToricVolumes
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SymmetricSubsequence

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
open Grand.Volume (Counter Monos)
open Toric (points)
variable {K F I E σ α β : Type} [Countable β] [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] [Countable E] [Countable I] [Countable α] [Fintype σ] {D d : ℕ}
  {Y : Numbers E D} {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰} {𝓜 : Monos E 𝓒} {c : Covering 𝓜 Y}

omit [Countable E] [Countable I] in
theorem Covering.Sizes.narrow_quot (τ : c.Sizes) (φ) {δ} (p : 0 < δ) : ∀ᶠ i in 𝒰, τ.Narrow δ {c.x (-φ) * emb F c.G (c.u φ i)} :=
  (τ.cauchy (finite_singleton (-φ, c.u φ)) (by simpa using c.mono φ) p).mono fun i h => ⟨1, {(-φ, c.u φ i)}, finite_singleton _, by simp, by simpa using h⟩

omit [Countable E] [Countable I] in
theorem Covering.Sizes.narrow_emb (τ : c.Sizes) {δ a} (h : τ.Tiny δ {a}) : τ.Narrow δ {emb F c.G a} :=
  let ⟨g, e⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.odd a
  ⟨1, {(0, a)}, finite_singleton _, by simp, .of_forall fun _ => τ.mono g h (by simpa [c.u_zero] using! e)⟩

def Tower.IsMade {G : Type} [OpField G] [Consts K G] (X : Tower K G late σ d) (H : Polar σ d Y) (x : AddChar E G) (Narrow : ℝ → Set G → Prop)
    (Γ : Set (G →ₒ G)) : Prop :=
  ∃ (Θ : AddChar (σ → ℚ) G) (J : Type) (U : Ultrafilter J) (B : Bases K G Y U) (f : ℕ → ℕ × J), (∀ t, IsScalar (Θ t)) ∧ B.x = x ∧
    (∀ δ > 0, ∀ᶠ j in U, Narrow δ (B.base j)) ∧ (∀ Q, IsPolytope Q → ∀ ε > 0, ∃ δ > 0, ∀ N, Narrow δ N → B.Keeps Q ε N) ∧ X.v = H.v ∧
    X.scalars = H.scalars B Θ ∧ (∀ t i, X.pad t i = H.pad B Θ t (f i)) ∧ (∀ m : ℕ, ∀ᶠ i in late, Narrow (1 / (m + 1)) (B.base (f i).2)) ∧
    ∀ γ ∈ Γ, ∀ δ > 0, ∀ᶠ j in U, Narrow δ (γ '' B.base j)

theorem Covering.Sizes.exists_tower (τ : c.Sizes) (H : Polar σ d Y) {Θ : AddChar (σ → ℚ) c.G} (scalar : ∀ t, IsScalar (Θ t)) {S : (σ → ℚ) → Set c.G}
    (eq : ∀ a, (Θ a * c.x ·) '' {φ | 0 ≤ a ∧ ∃ n, φ ∈ points (H.body n a)} = S a) {γ : α → c.G →ₒ c.G} {r : α → ℚ} (h : ∀ g, IsAuto K (γ g)) (p : ∀ g, 0 < r g)
    (keeps : ∀ g, τ.Preserves (γ g)) (perm : ∀ g a, Pos a → γ g '' S (r g • a) = S a) {N : β → I → Set c.G} (thin : ∀ b, ∀ δ > 0, ∀ᶠ i in 𝒰, τ.Narrow δ (N b i)) :
    ∃ X : Tower K c.G late σ d, X.v = H.v ∧ X.scalars = S ∧ (∀ g, X.Above (X.map (h g) (p g))) ∧ (∀ t, ∀ᶠ i in late, X.pad t i ⊆ range (Θ t * c.x ·) * range (emb F c.G)) ∧
      X.IsToric H c.x ∧ (∀ Γ ⊆ range γ, X.IsMade H c.x τ.Narrow Γ) ∧ ∀ b, X.Terms 𝒰 0 (N b) := by
  obtain ⟨J, U, B, e, base, small⟩ := exists_bases τ
  have lim {J} {l : Filter J} {N : J → Set c.G} (h : ∀ δ > 0, ∀ᶠ j in l, τ.Narrow δ (N j)) : Tendsto N l B.narrow :=
    B.tendsto_narrow.2 fun Q q ε p => let ⟨δ, z, k⟩ := small Q q ε p; (h δ z).mono fun _ => k _
  have own (δ) (z : δ > 0) : ∀ᶠ j in U, τ.Narrow δ (B.base j) :=
    (base (.id _) ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ => c.mono _, fun δ z => ⟨δ, z, by simp⟩⟩ δ z).mono fun j h => image_id (B.base j) ▸ h
  have narrow := lim own
  obtain rfl : H.scalars B Θ = S := funext fun a => by rw [← eq, ← e]; rfl
  let P (b : β × I × (σ → ℚ) × ℚ) (q : ℕ × J) := excess K (B.κ q.2) (Variety.tens (N b.1 b.2.1) (H.pad B Θ b.2.2.1 q)) (od '' H.pad B Θ b.2.2.1 q) ≤ b.2.2.2
  let T (b : _ ⊕ _) (q) := Sum.elim (P · q) ((H.tower narrow scalar).Test B.x q) b
  obtain ⟨X, f, pad, κ, v, scalars, above, rel⟩ := (H.tower narrow scalar).exists_sequence (fun _ => (to_countable _).image _)
    (fun g => H.above narrow scalar (h g) (p g) (perm g) (lim (base _ (keeps g)))) (R := fun (b : ℕ ⊕ _) _ q =>
      b.elim (fun m : ℕ => τ.Narrow (1 / (m + 1)) (B.base q.2)) fun b => (∀ᶠ q in Polar.after U, T b q) → T b q)
    fun b => .of_forall fun _ => by cases b; exacts [Polar.tendsto_after.eventually (own _ Nat.one_div_pos_of_nat), eventually_imp_distrib_left.2 id]
  refine ⟨X, v, scalars, above, fun t => (eventually_const.1 (rel (.inl 0))).mono fun i ⟨g, _, _, s, _⟩ => ?_,
    e ▸ (H.isToric narrow scalar).isToric_of_eventually_test (fun b k => (eventually_const.1 (rel (.inr (.inr b)))).mono fun i m => by
      obtain ⟨_ | _, S, t, Λ, w⟩ := b <;> rw [Tower.Test, pad, κ] <;> exact m k) scalars,
    fun Γ sub => ⟨Θ, J, U, B, f, scalar, e, own, small, v, scalars, pad, fun m => eventually_const.1 (rel (.inl m)),
      fun _ m => let ⟨g, e⟩ := sub m; base _ (e ▸ keeps g)⟩, fun φ t ε z q => ?_⟩
  · rw [pad]; dsimp only [Polar.tower, Polar.pad]; split; swap; · simp
    rintro _ ⟨_, ⟨_, ⟨φ, -, rfl⟩, y, m, rfl⟩, rfl⟩
    obtain ⟨k, -, l⟩ := s ⟨y, m, rfl⟩
    obtain rfl := inv_smul_eq_iff.2 l
    exact ⟨_, ⟨φ + k.1, rfl⟩, _, ⟨g⁻¹ • k.2, rfl⟩, by simp only [smul_mul', c.scalar, map_smul, e, c.x.map_add_eq_mul, mul_assoc]⟩
  obtain ⟨η, q, l⟩ := exists_pos_rat_lt q
  have := lim (thin φ)
  refine (this.eventually (H.eventually_keeps narrow z (Rat.cast_pos.2 q))).mono fun i k => (eventually_const.1 (rel (.inr (.inl (φ, i, t, η))))).mono fun j m => ?_
  rw [zero_add, pad, κ]
  refine le_trans (m (Polar.eventually_after (k.mono fun n k => k.2.mono fun j k => ?_))) l.le
  simpa only [T, Sum.elim_inl, P, Polar.pad, ite_eq_left z, (scalar t).tens_right, (scalar t).odd_image_mul, (scalar t).excess_eq] using k

end FormsAsCovers.Blur.True
