import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Automorphisms
import Gln.GaussianModel.AllRanks.Variety.Cover.Sequence

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
variable {K F J σ α β : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] {d : ℕ} {U : Ultrafilter J} [Countable α] [Countable β]

theorem Tower.exists_sequence (X : Tower K F U σ d) (count : ∀ a, (X.scalars a).Countable) {γ : α → F →ₒ F} {c : α → ℚ} {h : ∀ g, IsAuto K (γ g)} {p : ∀ g, 0 < c g}
    (above : ∀ g, X.Above (X.map (h g) (p g))) {R : β → J → J → Prop} (rel : ∀ b, ∀ᶠ n in U, ∀ᶠ i in U, R b n i) :
    ∃ (X' : Tower K F late σ d) (f : ℕ → J), (∀ t i, X'.pad t i = X.pad t (f i)) ∧ X'.κ = X.κ ∘ f ∧ X'.v = X.v ∧ X'.scalars = X.scalars ∧
      (∀ g, X'.Above (X'.map (h g) (p g))) ∧ ∀ b, ∀ᶠ n in late, ∀ᶠ i in late, R b (f n) (f i) := by
  obtain ⟨𝒢, _, _, two⟩ := exists_sequences (U : Filter J)
  have one {R : J → Prop} (h : ∀ᶠ a in U, R a) : ∀ᶠ f in 𝒢, ∀ᶠ m in late, R (f m) := by simpa using two (R := fun a _ => R a) (by simpa)
  have all {α : Type} [Countable α] {p : α → (ℕ → J) → Prop} (h : ∀ a, ∀ᶠ f in 𝒢, p a f) : ∀ᶠ f in 𝒢, ∀ a, p a f := eventually_countable_forall.2 h
  have imp {a : Prop} {p : (ℕ → J) → Prop} (h : a → ∀ᶠ f in 𝒢, p f) : ∀ᶠ f in 𝒢, a → p f := eventually_imp_distrib_left.2 h
  have := fun a => (count a).to_subtype
  choose! C sub fin gen using fun a t (u : ℚ) => X.generate (a := a) (t := t) (u := u)
  refine (eventually_const (f := 𝒢)).1 ?_
  filter_upwards [all fun b => two (rel b),
    all fun t => imp fun z : Pos t => all fun Λ : ℚ => all fun w : ℚ => imp fun p => imp fun l : X.v * monomial d t < w => one ((X.stable z).dimLe Λ p _ (sub_pos.2 l)),
    all fun t => imp fun z : Pos t => all fun Λ : ℚ => all fun w : ℚ => imp fun p => imp fun l : Λ < X.v * monomial d t => imp fun k : (w : ℝ) < 1 => one (stable_lower (X.stable z) p l.le k),
    all fun a => all fun t => all fun ε : ℚ => imp fun x : Pos a => imp fun z : Pos t => imp fun q : 0 < ε => two (X.mul x z (Rat.cast_pos.2 q)),
    all fun g => all fun a => all fun t => all fun ε : ℚ => imp fun x : Pos a => imp fun z : Pos t => imp fun q : 0 < ε => two ((above g).terms x z (Rat.cast_pos.2 q)),
    all fun a => all fun s : X.scalars a => all fun t => imp fun z : Pos t => one (X.smul z s.2),
    all fun a => all fun t => all fun u => imp fun x => imp fun z => imp fun q => imp fun l => all fun w : ℚ => imp fun k => one (gen a t u x z q l w k)]
    with f rel upper lower mul terms smul gen
  refine ⟨⟨fun t i => X.pad t (f i), fun _ _ => X.finite .., fun z _ => X.empty z _, X.κ ∘ f, fun _ => X.κ_pos _, X.v, X.v_pos,
    fun z => isStable_of_rat (by simpa only [add_sub_cancel, comp_apply] using upper _ z) (lower _ z), fun x z q => ?_, X.scalars, X.scalar, fun z m => smul _ ⟨_, m⟩ _ z, fun {a t u} x z q l => ?_⟩,
    f, fun _ _ => rfl, rfl, rfl, rfl, fun g => ⟨fun x t ε z q => ?_, (above g).scalars⟩, rel⟩
  · obtain ⟨ε, q, l⟩ := exists_pos_rat_lt q
    exact (mul _ _ ε x z q).mono fun _ h => h.mono fun _ h => h.trans l.le
  · obtain ⟨w, k, l⟩ := exists_rat_btwn l
    refine ⟨_, sub a t w x z (q.trans k) l, fin a t w x z (q.trans k) l, fun c lt => ?_⟩
    obtain ⟨b, cb, lt⟩ := exists_rat_btwn lt
    exact (gen a t w x z (q.trans k) l b lt).mono fun i h => cb.le.trans (h.trans (excess_mono (mul_le_mul_of_nonneg_left k.le (by simp)) subset_rfl subset_rfl))
  · obtain ⟨ε, q, l⟩ := exists_pos_rat_lt q
    exact (terms g _ _ ε x z q).mono fun _ h => h.mono fun _ h => h.trans l.le

end FormsAsCovers.Blur.True
