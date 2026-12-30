import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.GridExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.GridRegularity

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Rays.Edge
open CategoryTheory RamanujanBound Generic QuaternionForms Finset
open Transport.Frame (gauge_eq)
open scoped ENNReal

variable {P K : Type} [Grand.Limit.Divisors P] [GaussianFoundations.Laurent.OpField K] {d n A : ℕ} {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex}
  {V : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {U X Y X' Y' : Generic.Part V} {a b c e g h q v w x : Deg H} {s t : 𝕐.all.Alg H} {u ξ ζ : Subring.center (𝕐.all.Alg H)}
  {𝓡 : Set (Deg H)} {𝔸 : Axes (𝕐.all.deg H) d}
open Filter
open Robustness.Values (Bed Hall IsUniform stage)

structure Level {𝕋 : Summit.Near.EvenSiteBaseChange 𝕐} (Γ : Bed H 𝕋) {V : GrMod (𝕐.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} (X Y : Generic.Part V) (k n j T : ℕ) (h e x W v w g : Deg H) (δ ℓ : ℝ) : Prop where
  of : ∃ ι, Γ.R.IsRowMatrixModel V ι ∧ ∀ a, Nef a → Weak.Invariant ((Y.row a).map (ι a)) ∧ elen (V.obj a) ≠ ⊤ ∧ (Nef (a + W) → V.act a (a + W) (𝕐.all.of W 1) = 0)
  lean : IsLean V ∧ ∀ a, Nef a → X.row a ≤ Y.row a
  step : h = k • v ∧ Transport.IsAmple (𝕐.all.rich H) v
  small : Transport.AreSmall 𝕐 {W.1} ((n : ℝ)⁻¹ • h) ∧ 0 ≤ x.1 ∧ IsTiny e n x ∧ IsTiny h (2 * (d + 1) * (T + 1)) w ∧ IsTiny h (2 * (d + 1) * (T + 1)) g
  rows : ∃ 𝔸 : Axes (𝕐.all.deg H) d, 𝔸.h = h ∧ ∀ y ∈ Set.Icc k ((j + (d + 1) * Edge.last d j) * k),
    Rk ⊤ (X.row (y • v)) ≤ .ofReal ℓ ∧ koszul 𝔸 (Y.mod X) (y • v) ≤ .ofReal δ ∧ koszul 𝔸 (Generic.Part.mod ⊤ Y) (y • v) ≤ .ofReal δ
  ignores : Ignores (2 * (d + 1) * (T + 1)) ((d + 1) * (j + 1)) V h (e - w) w (𝕐.all.cen (e - w) 1) (insert (j • h + g) (fine j v k)) (.ofReal δ)
  dies : SmallSectionAnnihilates X Y (j • h) g h ((d + 1) • Edge.last d j • h) x (𝕐.all.cen x 1) (.ofReal δ)

variable (d) in
set_option maxHeartbeats 1600000 in
theorem blind_exists_rank_boundary_independent [NeZero d] (k n : ℕ) (n0 : 0 < n) : ∃ j > 0, ∃ C > (0 : ℝ), ∀ {P : Type} [Grand.Limit.Divisors P] {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H} {𝒰 : Ultrafilter ℕ}
    {𝕋 : ℕ → Summit.Near.EvenSiteBaseChange 𝕐} {Γ : ∀ m, Bed H (𝕋 m)} {V : ∀ m, GrMod (𝕐.all.deg H) (ModuleCat.{0} (𝕋 m).base.Cᵐᵒᵖ)} {X Y : ∀ m, Generic.Part (V m)} {h W : ℕ → Deg H}
    {am : ∀ m, Transport.IsAmple (𝕐.all.rich H) (h m)} {e x : Deg H} {K T τ τ'} {ε δ ℓ : ℝ} {κ : ℕ → _} {M : Robustness.Values.Ground (fun _ => H) 𝕋},
    Robustness.Ranks.IsRank 𝒰 (L := fun m => stage (𝕋 m) (am m) (bare 𝕐 H)) K τ → Agrees (𝕋 := 𝕋) 𝒰 n k h (fun _ => e) W 1 ε τ τ' → IsSmall (𝕋 := 𝕋) 𝒰 n (h + fun _ => e) (fun m => {(W m).1, x.1}) ε τ' →
    IsUniform 𝒰 (h + fun _ => e) n Γ → K ≤ n ∧ 0 < (T : ℕ) ∧ ε ∈ Set.Icc 0 1 ∧ 0 < δ ∧ 0 ≤ ℓ → (d + 1) * ℓ ≤ (T : ℕ) * δ →
    (∀ᶠ m in 𝒰, Casts ((Y m).mod (X m)) ((Transport.Frame.rowModuleFunctor _ _).obj (M m)) (κ m) (h m) K δ) → (∀ᶠ m in 𝒰, ∃ v w g, Level (Γ m) (X m) (Y m) (k + (d + 2)) n j T (h m) e x (W m) v w g δ ℓ) →
      |τ M| ≤ C * (δ + ε * ℓ) := by
  obtain ⟨j, j0, C₁, one, wide⟩ := exists_wide d k n
  obtain ⟨C₂, spreads⟩ := exists_grid d j
  have C0 := one_pos.trans_le one
  obtain ⟨E, E0, eE⟩ : ∃ E > (0 : ℝ), E = 2 * n ^ 2 * (3 + C₁) + (n + n ^ 2) * (1 + 2 * C₁) := ⟨_, by positivity, rfl⟩
  refine ⟨j, j0, E * (C₂ + 1) + (n + n ^ 2), by positivity, ?_⟩
  intro P _ 𝕏 𝕐 H 𝒰 𝕋 Γ V X Y h W am e x K T τ τ' ε δ ℓ κ M rank agrees blind uniform ⟨few, T0, ⟨ε0, ε1⟩, δ0, ℓ0⟩ many reads levels
  have more : δ ≤ (C₂ + 1) * δ := le_mul_of_one_le_left δ0.le (by simp)
  suffices ∀ᶠ m in 𝒰, ∃ y : Bed H (𝕋 m) × {F : GrMod (𝕐.all.deg H) (ModuleCat.{0} (𝕋 m).base.Cᵐᵒᵖ) // FormsAsCovers.Rate.Fast.HasRows F}, letI r := (C₂ + 1) * δ
      (∀ a, y.1.R.dim a ≤ (Γ m).R.dim a ∧ ∀ v ω, Hall (Γ m).R a v ω → Hall y.1.R a v ω) ∧ IsWide (h m) e (W m) n (C₁ * r) (r + ℓ + C₁ * r) (Generic.spaces y.2.2) k ∧
      Robustness.Values.Covers y.1 {(W m).1, x.1} (h m + e) n (C₁ * r) (Generic.spaces y.2.2) ∧ Casts ((Y m).mod (X m)) (y.2.1.twist ((k + (2 * d + 3)) • e)) (bare 𝕐 H) (h m) n ((3 + C₁) * r) by
    have _ (m) := Nonempty.intro (Γ m); have _ (m) := Nonempty.intro (Subtype.mk _ (hasRows_rowModule (M m)))
    obtain ⟨y, good⟩ := skolem.1 this
    have u := uniform_of uniform (good.mono fun _ => And.left)
    have a := agrees (M := fun m => Generic.spaces (y m).2.2) (by positivity : 0 < C₁ * ((C₂ + 1) * δ)) u 
      (good.mono fun _ ⟨_, w, c, _⟩ => ⟨w, c.onto, c.flaw, fun y m => c.small y (.inl m), fun _ m => c.kills (.inl m)⟩)
    have b := blind (M := fun m => Generic.spaces (y m).2.2) (by positivity : 0 < C₁ * ((C₂ + 1) * δ)) u (good.mono fun _ l => ⟨l.2.2.1, fun i m => l.2.1.len_le i m (.inl rfl)⟩)
    have c : |τ M - τ fun m => (Generic.spaces (y m).2.2).twist ((k + (2 * d + 3)) • e)| ≤ _ := rank_casts (F := fun m => (y m).2.1.twist ((k + (2 * d + 3)) • e)) (κ := κ) rank (fun m _ => (y m).2.2 _)
      ((reads.and good).mono fun _ l => ⟨l.1, casts_less l.2.2.2.2 few le_rfl, fun i m => le_of_add_le_add_right (l.2.2.1.len_le i ⟨m.1, m.2.trans few⟩ (.inr rfl))⟩)
      (more.trans (le_mul_of_one_le_left (by positivity) (by linarith only [one])))
    replace c := c.trans (show _ ≤ 2 * (n * (n * ((3 + C₁) * ((C₂ + 1) * δ)))) by gcongr)
    have last : E * ((C₂ + 1) * δ) + (n + n ^ 2) * (ε * ℓ) ≤ (E * (C₂ + 1) + (n + n ^ 2)) * (δ + ε * ℓ) := by rw [← sub_nonneg]; ring_nf; positivity
    have := mul_le_of_le_one_left (show 0 ≤ (n + n ^ 2) * (1 + C₁) * ((C₂ + 1) * δ) by positivity) ε1
    have sum {p q r a b c : ℝ} (x : |1 * q - r| ≤ a) (y : |r| ≤ b) (z : |p - q| ≤ c) : |p| ≤ a + b + c := by clear * - x y z; grind
    grw [← last, eE]; linarith only [sum a b c, this]
  filter_upwards [levels] with m ⟨v, w, g, ⟨ι, of, odd⟩, lean, ⟨ray, ample⟩, ⟨small, x0, tx, tw, tg⟩, ⟨𝔸, deg, rows⟩, ignores, dies⟩
  replace am := (am m).nef
  rw [← deg] at ray small tw tg ignores dies am ⊢
  have cv : Nef v := ample.nef; have l0 : 0 < Edge.last d j := by unfold Edge.last; positivity
  obtain ⟨X', ζ, spread⟩ := spreads (𝔸 := 𝔸) lean.1 lean.2 T0 ⟨Nef.times am _, ⟨(ENNReal.ofReal_pos.2 δ0).ne', ENNReal.ofReal_ne_top⟩, by
      grw [ray, ← mul_smul, (rows _ ⟨Nat.le_mul_of_pos_left _ l0, Nat.mul_le_mul_right _ (by rw [add_one_mul]; omega)⟩).1]
      simpa [ENNReal.ofReal_mul' ℓ0, ENNReal.ofReal_mul' δ0.le, ENNReal.ofReal_add] using ENNReal.ofReal_le_ofReal many⟩ tw tg
    (show j • 𝔸.h ∈ fine j v (k + (d + 2)) from ⟨_, ⟨Nat.le_mul_of_pos_left _ j0, le_rfl⟩, (mul_smul ..).trans (congrArg _ ray.symm)⟩)
    (Set.forall_mem_image.2 fun y l => ⟨by rw [ray, ← mul_smul]; exact ⟨cv.gap _ _ l.1, cv.gap _ _ l.2⟩, fun t le => by
      rw [ray, ← mul_smul, ← add_smul]; exact (rows _ ⟨l.1.trans le_self_add, by grw [l.2, le.le, ← add_mul]⟩).2⟩) ignores dies (Tests.Filtration.of_mem x 1) tx.1 (tx.gap 1).of
  rw [add_sub_cancel] at spread
  obtain ⟨Δ, F, fin, good⟩ := wide (Γ m) (δ := (C₂ + 1) * δ) (ℓ := ℓ) of odd (spread.mono (by rw [ENNReal.ofReal_mul' δ0.le, ← ENNReal.ofReal_natCast]; gcongr; simp)) ray ample tx.1 (tx.gap 1).of
    (one_smul ℝ 𝔸.h ▸ (small.dom rfl).of_le am n.cast_inv_le_one).1
    (Set.forall_mem_insert.2 ⟨small.more am (show Nef (𝔸.h + e - 𝔸.h) from (tx.gap 0).of) (by positivity) le_rfl _ rfl, forall_eq.2 ⟨x0, x, rfl,
      .of_nef tx.1 (show Nef ((n : ℝ)⁻¹ • (𝔸.h + e) - x) from ((Nef.add am tx.2).smul (n : ℝ)⁻¹).of (by match_scalars <;> field_simp))⟩⟩) (by positivity) ℓ0
    (Set.forall_mem_image.2 fun y l => have k := rows y ⟨l.1, l.2.trans (Nat.mul_le_mul_right _ le_self_add)⟩
      ⟨k.2.1.trans (ENNReal.ofReal_le_ofReal more), by rw [Generic.Part.elen_mod_obj, gauge_eq]; exact (Rk.mono_left le_top).trans k.1⟩)
  exact ⟨⟨Δ, F, fin⟩, good⟩

end FormsAsCovers.Summit.Prime.Rays.Edge
