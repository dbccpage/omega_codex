import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.FasterModelRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ComparableSheetSides
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ShortLattice.HypothesesHold
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.IrregularityRank
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Join
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology FormsAsCovers.Blur.ModuleRanks
open Grand.Variety (late ev od)
open Whole (levels)
open Diagonal.Seeds (twice)
open Set (Icc)
open scoped ENNReal NNReal Grand.Volume
variable {P I : Type} [Divisors P] {d n r N : ℕ} [NeZero d] {X : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready Ω n} (D : Whole.Data X c) {H : (convex P).Convex}

variable {D} in
set_option maxHeartbeats 1600000 in
abbrev IsJoined.case {U β} {L : I → Compare.Level D.slow D.footed.pull U} {l cell 𝓐 g Λ 𝓑} {level : β → ℚ} {z : Budget r} {s : Whole.Level → I} {ray : Whole.Level → Deg H} {𝕋 A B}
    (left : z.Tames L (s := s) 𝕋 A) (right : z.Tames L (s := s) 𝕋 B) {φ : ∀ q, _ →+* Module.End (𝕋 q).base.Cᵐᵒᵖ ((A q).V × (B q).V)} {W}
    (h : letI := D.hosts.consts
      IsJoined (c := c.toSetup) D.hosts.Z (D.π ∘ c.Θ.Q D.χ) D.hosts.fn levels.1 (·.1.1) (fun q => (D.hosts.nearlyExactPairing q.1.1).pairing) ray 𝓑 level g 𝓐 z.𝓠 z.e₀ Λ z.B (z.δ / 9) φ W)
    (acts : ∀ q x, (A q).both (B q) x = φ q (x, twice (D.label (D.lift g⁻¹)) x)) (row : ℚ → Bool → β)
    (rows : ∀ t ∈ z.𝓠, (∀ o, row t o ∈ 𝓑) ∧ level (row t false) = t ∧ t < level (row t true) ∧ Λ * (level (row t true) - t : ℝ) ≤ z.e₀)
    (le : ∀ q, (L (s q)).Z.1 ≤ ray q) (large : ∀ u, D.footed.Comes u → ∀ x > (0 : ℝ), ∀ᶠ q : Whole.Level in levels, u ≤ x • (ray q).1)
    (deep : ∀ i, Tendsto (s ⟨i, ·⟩) late l) (mem : g.1 ∈ Subtype.val '' (cell : Set (Blur.Diagonal.Label n)))
    (regular : ∀ᶠ q in levels, (B q).IsRegular (𝕋 q) (L (s q)).ample r z.ξ z.s z.η) (υ : ∀ q, Deg (L (s q)).H) (eq : ∀ q, (υ q).1 = D.tilt z.κ q.1.1 g)
    (ties : ∀ b ∈ 𝓑, letI t := level b; t ∈ z.𝓠 → ∀ᶠ q in levels, letI a := (t : ℝ) • (L (s q)).p + (t : ℝ) • υ q
      Compare.IsNearIsoToQuotients (((A q).top (B q)).row a) ((W t b q).map (φ q (origins D g (-t)))) ((A q).ker (B q) · |>.row a) z.η) : Case L l z cell 𝓐 :=
  letI := D.hosts.consts
  have fixed {q E x} (m : x ∈ D.exact E) := (acts q x).trans (congrArg (φ q ⟨x, ·⟩) (D.label_exact _ x m))
  have base (t a i b j o q E x) (m : x ∈ D.exact E) (le : E ≤ (level b - level a : ℝ) • (ray q).1) : W t a q ≤ (W t b q).comap ((A q).both (B q) x) := fixed m ▸
    h.base t a i b j o q x (m.1.elim fun _ k => Summit.Model.Over.IsCleared.sections_le_of_le le (k.2 ▸ D.fn_mem k.1))
      (Whole.Data.x_eq_y (Whole.Data.move_exact (Whole.Data.move_exact m TestsBoundedBy.even) TestsBoundedBy.odd) _)
  { s, deep, g, mem, 𝕋, A, B, left, right, regular, υ, eq, φ
    W b t o := W t (row b o)
    keeps b m := by
      obtain ⟨i, e, lt, near⟩ := rows b m
      exact ⟨acts, fun t _ o q k => (h.full t _ q k).trans_eq (congrArg (Submodule.comap · _) (fixed ((D.isBase (ι := Empty) (E := nofun) (h := nofun) nofun).const k)).symm),
        fun t m => h.near t m _ (i _) _ (i _) (e.trans_lt lt).le (by rwa [e]),
        fun t _ u c x m => (large u c _ (sub_pos.2 (Rat.cast_lt.2 (e.trans_lt lt)))).mono fun q => base t _ (i _) _ (i _) (e.trans_lt lt).le q u x m,
        fun r i t j _ o e m a ⟨y, k, l⟩ s a₁ s' a₂ v b₁ v' b₂ near unit comm e₁ e₂ => h.ratios _ r i t j ⟨e, a, s, s', v, v', m, ⟨a₁, a₂⟩, ⟨b₁, b₂⟩, near, unit, comm, e₁, e₂⟩ y k l⟩
    base t _ a i b j o q x m := base t _ ((rows a i).1 _) _ ((rows b j).1 _) (by rwa [(rows a i).2.1, (rows b j).2.1]) q _ x m
      (by rw [(rows a i).2.1, (rows b j).2.1]; exact smul_le_smul_of_nonneg_left (le q) (mod_cast sub_nonneg.2 o))
    ties t m := by have := ties _ ((rows t m).1 false); rw [(rows t m).2.1] at this; exact this m }

theorem weighs_of [Variety.Consts (Middle.Legs c.toSetup) X.self.Fn] {far T m} {E : Middle.Scene c.toSetup X N far} {U : Middle.Input E T m} {Good : Bool → Prop} {v : Bool → ℝ}
    {cell : Set c.𝔾} {u a : ℚ} {ε C : ℝ} {t : Whole.Tolerance n Ω} {𝓙 : Finset ℕ} {σ : Bool → (∀ q, (E.L q).Mod) → ℝ} {ρ : ℕ → (∀ q, (E.L q).Mod) → ℝ}
    (rank : ∀ i, Ranks.IsRank E.T.𝒰 N (σ i)) (flaws : ∀ k ∈ 𝓙, Ranks.IsRank E.T.𝒰 N (ρ k)) (pos : 0 < ε)
    (has : ∀ j, Good j → ∀ S : U.Sheet, S.IsBuilt → ∀ ν, ∀ g ∈ cell, ∀ M, S.Alike M ν j g a t.w t.τ t.δ t.K t.η t.𝓐 → ∀ e ∈ Icc 0 u, letI M' := Whole.read S ⟨e - a, M.gen, M.rel⟩
      (∀ i, |ν * σ i M' - cond i (v j) (-v j)| ≤ ε) ∧ ∀ k ∈ 𝓙, |ν * ρ k M' - 0| ≤ ε)
    (cancel : ∀ S : U.Sheet, S.IsBuilt → ∀ M : Formal _ S.k, E.terms.Good M.gen → (∀ x ∈ M.gen, x.src = none) → ∀ η > 0, (∀ k ∈ 𝓙, ρ k (Whole.read S M) < η) →
      |σ true (Whole.read S M) + σ false (Whole.read S M)| ≤ C * η) : Whole.Weighs U Good v cell u a ε (1 + 2 * C) t := by
  refine ⟨_, rank true, fun j good S B e le r r0 h => ?_⟩
  obtain ⟨ν, -, bound⟩ := h.le
  have re := mul_pos r0 (pos.trans_le le)
  have sign := bound σ (cond · (v j) (-v j)) rank (by simpa using pos.le) fun g m M k e i => (has j good S h.built ν g m M k e i).1
  have sum : |σ true (S.reading.mod E.terms B) + σ false (S.reading.mod E.terms B)| ≤ _ :=
    cancel S h.built (E.terms.lift B) (E.terms.good_row ⟨h.fits.finite.subset Set.subset_union_left, fun _ m => h.fits.row (.inl m)⟩) (Set.forall_mem_image.2 h.src)
      (2 * (r * e)) (by positivity) fun n o =>
      (bound (fun _ => ρ n) (fun _ => 0) (fun _ => flaws n o) (by simpa using pos.le) (fun g m M k e i _ => (has j good S h.built ν g m M k e i).2 n o) true).trans_lt (by linarith only [re])
  have x := sign true; have y := sign false
  simp only [cond, abs_le] at x y sum ⊢
  constructor <;> linarith only [x, y, sum.1, sum.2]

end FormsAsCovers.Summit.Robustness.Join
