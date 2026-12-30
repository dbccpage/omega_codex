import Gln.GaussianModel.RankTwo.SignComparison.Twist.GenericSolutions.Defs
import Gln.GaussianModel.RankTwo.SignComparison.Twist.GenericSolutions.GeneralSection
import Gln.GaussianModel.RankTwo.SignComparison.Twist.Scaling.AlgebraicLatticeAbsorption

noncomputable section
namespace RankTwoForms.Same.Twist.Solve
open GaussianFoundations GaussianFoundations.Galois Maass Points Heights Filter
variable {Ω K : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor K] [ValuedField K] {T : Set Site} {Γ N N' J : K.Sub Unit} {s : Leg} {σ η ε Λ : ℝ}

theorem exists_iso {P : Type} {A A' B : P → K.Sub Unit} [HasLim A] [HasLim A'] [HasLim B] (h : (sampledSystem₂ N A).Iso (sampledSystem₂ N' A')) (c : On T Γ) (b : ∀ z, On T (B z))
    (n : On Tᶜ N) (a : ∀ z, On Tᶜ (A z)) (n' : On Tᶜ N') (a' : ∀ z, On Tᶜ (A' z)) (l : J ≤ Γ ⊓ N) :
    ∃ J' ≤ Γ ⊓ N', (sampledSystem₂ J A).Iso (sampledSystem₂ J' A') ∧ ∀ z, exc J' (B z ⊔ A' z) = exc J (B z ⊔ A z) := by
  let C (x : P × Bool) := bif x.2 then B x.1 else ⊥
  have o {U} (b : ∀ z, On U (B z)) : ∀ x, On U (C x) | (_, true) => b _ | (_, false) => Class.bot _
  have : HasLim C := have ⟨_, u, h⟩ := ‹HasLim B›.out; .of_on u (o h)
  have := HasLim.comp A (Prod.fst (β := Bool)); have := HasLim.comp A' (Prod.fst (β := Bool))
  have i := (Samp.Iso.refl (sampledSystem₂ Γ C)).mul (h.comp Prod.fst)
  rw [Samp.comp_sampled, Samp.comp_sampled, sampledSystem_mul c (o b) n fun _ => a _, sampledSystem_mul c (o b) n' fun _ => a' _] at i
  obtain ⟨_, i, u⟩ := Sample.IsLattice.iso_sub i (Samp.isSub_sampled_of_le l)
  obtain ⟨J', l, rfl⟩ := Samp.isSub_iff.1 u
  exact ⟨J', l, by have := i.comp (·, false); rw [Samp.comp_sampled, Samp.comp_sampled] at this; simpa [C] using this,
    fun z => by have := congrFun i.rank_eq (z, true); rw [Samp.rank_sampledSystem, Samp.rank_sampledSystem] at this; simpa [C] using this.symm⟩

variable {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {𝓢 : Component.Surface K Q.P} (F : 𝓢.Fits Q) {W Y Z : Sys (Fun K)} {M : Samp K Q.P}

theorem ae_le : 𝓢.w.ae ≤ (𝓢.w + 𝓢.g).ae ∧ 𝓢.g.ae ≤ (𝓢.w + 𝓢.g).ae := sup_le_iff.1 𝓢.ae_eq.le

include F

theorem isLattice_add (h : IsBoth Q 𝓢 s Z M) : (Q.leg s).IsLattice (𝓢.w + 𝓢.g) Z M :=
  have ⟨N, A, B, l, w, g, e, i⟩ := h
  ⟨_, ⟨N, A, B, l, Scale.values_add F w g, e, rfl⟩, i⟩

theorem hull_add_le (h : (Q.leg s).IsLattice (𝓢.w + 𝓢.g) Z M) (l : 0 ≤ Λ) : M.hull (𝓢.w + 𝓢.g) Λ ≤ M.hull 𝓢.w (2 * Λ) := by
  obtain ⟨_, ⟨N, A, B, _, b, -, rfl⟩, i⟩ := h
  rw [← i.hull_eq _, ← i.hull_eq _, Samp.hull_sampled (A := B), Samp.hull_sampled (A := B)]
  refine Weight.hull_le_hull _ fun J _ => le_of_eq ?_
  have e {v} (g : Q.IsGeneric v) (l : v.ae ≤ (𝓢.w + 𝓢.g).ae) : v.share B J = (sys (Fun.const K J) A).rank := by
    rw [← ((Sample.evaluates_sys b J).of_le l).isLattice.mean_rank (g.twist _), Samp.mean_rank_sampled]
  change _ * (𝓢.w.share B J + 𝓢.g.share B J) = _
  rw [e F.generic ae_le.1, e F.gauss ae_le.2]; ring

theorem Solvable.exists_le {A : Ω.Sub Unit} {B} {X : Space K Q.P} (h : Solvable (Fun.const K).range T (Fun.const K Γ) (fnOver S (legEmb S f s) A) W Y σ η ε)
    (t : T.Countable) (c : On T Γ) (a : On T A) (b : (Q.leg s).Values 𝓢.g (fnOver S (legEmb S f s) A) B) (x : X.Valid) (d : Disjoint T X.sites)
    (l : IsBoth Q 𝓢 s W X.toSample₂) : ∃ J ≤ Γ ⊓ X.source, 𝓢.g.share (fun z => B z ⊔ X.kernel z) J ≤ (η + ε) * X.rank ∧
      ∀ ⦃Z M Λ⦄, Z.Over (Fun.const K).range ⊤ → (Q.leg s).IsLattice (𝓢.w + 𝓢.g) Z M → 0 ≤ Λ →
        (sampledSystem₂ J X.kernel * M).hull (𝓢.w + 𝓢.g) Λ ≤ (sampledSystem₂ J X.kernel * M).hull 𝓢.w (2 * Λ) ∧
        |(sampledSystem₂ J X.kernel * M).hull 𝓢.w Λ / Z.rank - σ * X.rank * (Y * Z).hull (Fun.const K).range Λ| ≤ ε * Λ * X.rank := by
  have w : (Q.leg s).IsGeneric 𝓢.w := F.generic.twist _
  have g : (Q.leg s).IsGeneric 𝓢.g := F.gauss.twist _
  have ⟨lw, lg⟩ := ae_le (𝓢 := 𝓢)
  have r : W.rank = X.rank := by simp [← ((isLattice_add F l).of_le lw).mean_rank w, x.rank_toSample]
  obtain ⟨_, e, i⟩ := isLattice_add F l
  obtain ⟨N, C, D, U, u, d', n, o, o', v, rfl, rfl⟩ := e.exists_off t
  replace a : On T (fnOver S (legEmb S f s) A) := (fnEmb S _).on a
  obtain ⟨_, ⟨J, -, rfl⟩, le, share, hull⟩ := h.exists t ((Fun.const K).on c) a ((Fun.const K).on (On.compl n d')) (On.compl o d')
  obtain ⟨B', _, b', on⟩ := g.exists_values_on (fnOver_mem S _ A) a
  have := HasLim.of_on u o'; have := x.hasLim
  obtain ⟨J', j, i, e⟩ := exists_iso (J := J) i c on (On.compl n d') (fun z => On.compl (o' z) d') (On.compl x.source_on d)
    (fun z => On.compl (x.kernel_on z) d) (by simpa using le)
  rw [Sys.rank_sys] at r
  refine ⟨J', j, ?_, fun Z M Λ z m p => ?_⟩
  · have : 𝓢.g.share (fun z => B z ⊔ X.kernel z) J' ≤ 𝓢.g.share (fun z => B' z ⊔ D z) J + 𝓢.g fun z => dist (B' z) (B z) := by
      rw [Weight.share, Weight.share, ← Weight.map_add]
      refine 𝓢.g.mono fun z => ?_
      grw [← e, excess_triangle₄ J' (B' z ⊔ X.kernel z), excess_sup_le₂, excess_eq_zero₂.2 (le_sup_right (a := B z) (b := X.kernel z)), add_zero, ← excess_le_dist₂]
      gcongr; simp
    rw [(g.values_iff b).1 b', add_zero, g.share_eq (b'.sup fun ε p => (v ε p).imp fun _ h => ⟨h.1, lg h.2⟩)] at this
    exact r ▸ this.trans share
  have l := ((Sample.evaluates_sys v J).isLattice.iso i).mul m
  refine ⟨hull_add_le F l p, ?_⟩
  rw [(l.of_le lw).hull_eq_rawHull w, ← r]
  exact hull z p

end RankTwoForms.Same.Twist.Solve
