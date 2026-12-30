import Gln.GaussianModel.RankTwo.Descent.DirectImage.TwistedDiagonal.Bases
import Gln.GaussianModel.RankTwo.Descent.DirectImage.TwistedDiagonal.GroundField
import Gln.GaussianModel.RankTwo.Descent.DirectImage.SectionCount

noncomputable section
namespace RankTwoForms.Descent.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Image Hulls
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {T₀ T : Set Site} {𝒜 : Finset (Ω.Sub Unit)} {t : Finset (Sys Ω)} {τ a' ε c c' θ θ' γ : ℝ}

theorem exists_plain {C N g : Ω.Sub Unit} (t : T.Countable) (kg : S.const g) (o : On Tᶜ g) (p : 0 < rk g) (kc : S.const C) (l : C ≤ N ⊓ g) (n : On T N) :
    ∃ C', S.const C' ∧ C' ≤ N ∧ (∀ R ⊆ T, On Rᶜ C → On Rᶜ C') ∧ ∀ X Z, On T X → On T Z → exc (C ⊓ X) Z = exc (C' ⊓ X) Z * rk g := by
  obtain ⟨C', k, off, h⟩ := exists_spectator S.rich t kg o kc
  rw [inf_eq_left.2 (l.trans inf_le_right)] at h
  have e (X Z) (x : On T X) (z : On T Z) : exc (C ⊓ X) Z = exc (C' ⊓ X) Z * rk g := by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_assoc, ← h _ x, ← h _ (Class.inf _ x z), sub_mul]
  exact ⟨C', k, by simpa [p.ne', excess_eq_zero₂.2 (l.trans inf_le_left)] using e ⊤ N (Class.top _) n, off, e⟩

variable (S) in
structure Data (T₀ : Set Site) (𝒜 : Finset (Ω.Sub Unit)) (t : Finset (Sys Ω)) (τ a' ε c θ γ : ℝ) where
  O : Base S T₀ t τ ε
  (T' R : Set Site)
  (K P A g M : Ω.Sub Unit)
  O' (l : Finset (Sys Ω)) : Base S ∅ l a' ε
  K' : Finset (Sys Ω) → Ω.Sub Unit
  error : 0 < ε
  jets : 0 < exc O.N K
  countable : T'.Countable ∧ R.Countable
  off : Disjoint (T₀ ∪ O.T) T' ∧ Disjoint (T₀ ∪ O.T ∪ T') R
  room (l) : (O' l).T = T'
  later (l) : O.Extends 𝒜 c θ K (O' l) (K' l)
  on : On R P ∧ On R A ∧ On R g ∧ On (R ∪ O.T) M
  const : S.const P ∧ S.const g ∧ S.const M
  le : M ≤ O.N
  injective : exc g A = rk g
  pos : 0 < rk g
  rank : exc P A ≤ 2 * rk g
  span (Z : Set Site) : Z.Countable → Disjoint Z O.T →
    ∃ U, S.const U ∧ U ≤ O.N ∧ On Zᶜ U ∧ rk U * exc P A ≤ (1 + γ) * (exc O.N K * rk g) ∧ O.N ⊓ g ≤ P ⊓ U ⊔ M
  share (l) : exc (M ⊓ (O' l).N) (A ⊔ K' l) ≤ γ * (exc P A * exc (O.N ⊓ (O' l).N) (K' l))

namespace Data
variable (D : Data S T₀ 𝒜 t τ a' ε c θ γ) (l : Finset (Sys Ω))
set_option linter.unusedSectionVars false

theorem on_twistedDiagonal_components : On D.T' (D.O' l).N ∧ On D.T' (D.O' l).A ∧ On (D.O.T ∪ D.T') (D.K' l) := D.room l ▸ ⟨(D.O' l).on_N, (D.O' l).on_A, (D.later l).on⟩

theorem left : exc (D.O.N ⊓ D.g) D.O.A = exc D.O.N D.O.A * rk D.g := excess_inf_eq_mul_rk₂ D.O.on_N D.O.on_A (by sites [D.on.2.2.1, D.off.2])

theorem drop {C} (h : C ≤ D.g) : exc C (D.A ⊔ D.K' l) = exc C (D.K' l) := by
  have e : D.g ⊓ D.A = ⊥ := by simpa [excess_eq_rank_sub_rank_inf₂] using D.injective
  have ⟨_, _, _, _⟩ := D.on
  have := D.off.2; have := (D.on_twistedDiagonal_components l).2.2
  rw [← rankModulo_inf_sup_of_indep h (by sites) (by sites), e, bot_sup_eq]

theorem right : exc (D.O.N ⊓ D.g ⊓ (D.O' l).N) (D.A ⊔ D.K' l) = exc (D.O.N ⊓ (D.O' l).N) (D.K' l) * rk D.g := by
  rw [inf_right_comm, D.drop l inf_le_right, excess_inf_eq_mul_rk₂ (by sites [D.O.on_N, (D.on_twistedDiagonal_components l).1]) (D.on_twistedDiagonal_components l).2.2 (by sites [D.on.2.2.1, D.off.2])]

@[reducible] def fat : ThickenedDiagonal S T₀ t τ a' ε where
  toBase := times D.O D.error D.countable.2 (by sites [D.off.2]) D.const.2.1 (fun e => by simpa [e] using D.pos) D.on.2.2.1
  T' := D.T'
  countable' := D.countable.1
  off' := by dsimp only; sites [D.off.1, D.off.2]
  N' l := (D.O' l).N
  A' l := (D.O' l).A
  B l := D.A ⊔ D.K' l
  κ' l := (D.O' l).κ
  on_N' l := (D.on_twistedDiagonal_components l).1
  on_A' l := (D.on_twistedDiagonal_components l).2.1
  on_B l := by dsimp only; sites [D.on.2.1, (D.on_twistedDiagonal_components l).2.2]
  later l := ⟨(D.O' l).pos, (D.O' l).box, (D.O' l).tilt, (D.O' l).hull⟩
  mass := exc D.O.N D.K / (D.O.κ * exc D.O.N D.O.A)
  mass_pos := div_pos D.jets (mul_pos D.O.pos (Sys.over_sys.1 D.O.over).2.2)
  unit l := by
    have := D.O.pos; have := D.pos; have := (Sys.over_sys.1 D.O.over).2.2
    dsimp only
    rw [D.right, D.left]
    convert (D.later l).rank using 1
    field_simp

theorem pure {V} (m : V ∈ 𝒜) (v : On T₀ V) (s : T₀.Countable) (lc : c' ≤ c) (lθ : θ ≤ θ') : D.fat.Pure V c' θ' := by
  intro l C k le
  dsimp only at le ⊢
  have ⟨_, _, _⟩ := D.on_twistedDiagonal_components l
  have := D.O.on_N; have := D.O.on_A; have p := D.pos; have := sub_nonneg.2 (rk_le_one V)
  have := exc_nonneg D.O.N D.O.A; have := exc_nonneg (D.O' l).N (D.O' l).A; have := exc_nonneg (D.O.N ⊓ (D.O' l).N) (D.K' l)
  obtain ⟨C', k', le', -, e⟩ := exists_plain ((s.union D.O.countable).union D.countable.1) D.const.2.1 (On.compl D.on.2.2.1 D.off.2) p k
    (le.trans (inf_right_comm ..).le) (by sites)
  replace e := (e ⊤ · (Class.top _))
  simp only [inf_top_eq] at e
  rw [e _ (by sites), D.left, D.right]
  intro h
  have q := (D.later l).share_le V m C' k' le' (le_of_mul_le_mul_right (h.trans (by grw [lc]; linarith)) p)
  refine (excess_mono₃ le_rfl (sup_le_sup_right le_sup_right V)).trans ?_
  grw [e _ (by sites), q, lθ]
  linarith

theorem le_share (o : 1 ∈ t) (p : 0 < τ) (c0 : 0 < c) (θ0 : 0 ≤ θ) (e : ε * (1 + τ ^ 2) ≤ c * τ ^ 2 / 2) {C} (k : S.const C) (le : C ≤ D.O.N) (off : On D.T'ᶜ C) :
    letI j := exc (D.O.N ⊓ (D.O' l).N) (D.K' l)
    (1 - θ) * j ≤ j / (c * τ ^ 2 / 2 * (D.O.κ * exc D.O.N D.O.A)) * (rk D.O.N - rk C) + exc (C ⊓ (D.O' l).N) (D.K' l) := by
  have κ := D.O.pos
  have α := (Sys.over_sys.1 D.O.over).2.2
  have j := exc_nonneg (D.O.N ⊓ (D.O' l).N) (D.K' l)
  generalize u : exc (D.O.N ⊓ (D.O' l).N) (D.K' l) / _ = Λ
  have Λ0 : 0 ≤ Λ := by rw [← u]; positivity
  rw [div_eq_iff (by positivity)] at u
  obtain ⟨X, x, on, -⟩ := exists_isPetridis S.const Λ0 D.countable.1 (D.on_twistedDiagonal_components l).1 D.O.N (D.K' l)
  have min := x.min k le off
  obtain h | h := le_total (c * τ ^ 2 / 2 * (D.O.κ * exc D.O.N D.O.A)) (rk D.O.N - rk X)
  · linarith [mul_le_mul_of_nonneg_left h Λ0, mul_nonneg θ0 j, exc_nonneg (X ⊓ (D.O' l).N) (D.K' l)]
  have flat := (abs_le.1 (D.O.hull 1 o .one (τ ^ 2) (by positivity))).1
  rw [mul_one, S.hull_one (fun _ => p) (by positivity), Sys.hull_sys, Fin.prod_const, min_self, le_sub_iff_add_le, div_div, le_div_iff₀ (by positivity)] at flat
  replace flat := flat.trans (rawHull_le (by positivity) x.mem)
  rw [excess_of_ge₂ x.le] at flat
  have := (D.later l).le_share X x.mem x.le (on _ D.O.on_N (D.on_twistedDiagonal_components l).2.2) (by
    rw [exc_sup_eq_sub_of_le x.le]
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < τ ^ 2 * D.O.κ)
    linarith [mul_le_mul_of_nonneg_right e (mul_pos κ α).le])
  linarith [mul_le_mul_of_nonneg_left (rk_mono x.le) Λ0]

theorem nearlyGeneratesRight_of_twisted (o : 1 ∈ t) (p : 0 < τ) (c0 : 0 < c) (θ0 : 0 ≤ θ) (e : ε * (1 + τ ^ 2) ≤ c * τ ^ 2 / 2) (lc : c' ≤ θ * (c * τ ^ 2 / 2)) : D.fat.NearlyGeneratesRight c' (2 * θ) := by
  intro l k _ _ _ f C on le small
  dsimp only at on le small ⊢
  have ⟨n', _, k'⟩ := D.on_twistedDiagonal_components l
  have ⟨_, _⟩ := D.off
  have ⟨kn, _, α⟩ := Sys.over_sys.1 D.O.over
  have n := D.O.on_N; have := D.on.2.2.1; have := D.pos; have := D.O.pos
  have j := exc_nonneg (D.O.N ⊓ (D.O' l).N) (D.K' l)
  have key (C) := D.le_share l o p c0 θ0 e (C := C)
  generalize u : exc (D.O.N ⊓ (D.O' l).N) (D.K' l) / _ = Λ at key
  have Λ0 : 0 ≤ Λ := by rw [← u]; positivity
  rw [div_eq_iff (by positivity)] at u
  obtain ⟨T, sub, cT, fixed⟩ := on
  have on : On T C := ⟨T, le_rfl, cT, fixed⟩
  have h := le_share_map f (N' := (D.O' l).N) (B := D.A ⊔ D.K' l) (c := Λ) (m := (1 - θ) * exc (D.O.N ⊓ (D.O' l).N) (D.K' l) * rk D.g)
    (cT.union (D.O.countable.union D.countable.2)) (S.const.inf kn D.const.2.1) (by sites) (by sites) (fun C k on le => by
      obtain ⟨C', k, le', off, q⟩ := exists_plain (D.O.countable.union D.countable.1) D.const.2.1 (by sites) D.pos k le (On.inl n)
      have r : rk C = rk C' * rk D.g := by simpa using q ⊤ ⊥ (Class.top _) (Class.bot _)
      rw [D.drop l (inf_le_of_left_le (le.trans inf_le_right)), q _ _ (On.inr n') k', r, Indep.rk_inf (by sites)]
      linarith [mul_le_mul_of_nonneg_right (key C' k le' (off _ Set.subset_union_right (by sites))) D.pos.le]) (On.inl on) le
  grw [D.left, lc] at small
  rw [D.right]
  linear_combination h + Λ * small - θ * rk D.g * u

end Data
end RankTwoForms.Descent.Twist
