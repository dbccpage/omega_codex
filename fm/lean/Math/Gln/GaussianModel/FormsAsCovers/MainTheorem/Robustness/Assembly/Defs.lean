import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.Geometry
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.Statement

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Whole
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Far.Halves Set Covers
open Grand.Variety (late emb)
open scoped Grand.Volume NNReal
variable {P : Type} [Divisors P] {d n N : ℕ} [NeZero d] {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} {D : Data X c} {H : (convex P).Convex}

variable (L n) in
structure Tolerance where
  (w τ : ℚ) (δ : ℝ) (K : ℝ≥0) (η : ℝ)
  𝓐 : Finset (Op (Sht (matrices L) n))
  𝓛 : Finset ℚ

def ReachesTolerance (N : ℕ) (Φ : Tolerance n L → Prop) : Prop := ∀ᶠ w in 𝓝[>] 0, ∃ τ, ∃ δ > 0, ∀ K, ∀ η > 0, ∃ (𝓐 : _) (𝓛 : Finset ℚ), ↑𝓛 ⊆ Icc (1 / 16 : ℚ) N ∧ Φ ⟨w, τ, δ, K, η, 𝓐, 𝓛⟩

section
variable [Variety.Consts (Middle.Legs c.toSetup) X.self.Fn] {far : Bool} {E : Middle.Scene c.toSetup X N far} {T : ℚ} {m : ℝ≥0} {U : Middle.Input E T m}

structure Spreads (S : U.Sheet) (B : Formal c.R S.k) (j : Bool) (cell : Set c.𝔾) (u a : ℚ) (ε e r : ℝ) (t : Tolerance n L) : Prop where
  built : S.IsBuilt
  fits : B.Fits (Blur.ModuleRanks.sections _) u
  src : ∀ x ∈ B.gen, x.src = none
  fit : Ranks.IsFit E.T.𝒰 N (S.reading.mod E.terms B)
  le : ∃ ν > 0, ∀ (σ : Bool → _) (s : Bool → ℝ), (∀ i, Ranks.IsRank E.T.𝒰 N (σ i)) → s true + s false ≤ ε →
    (∀ g ∈ cell, ∀ M, S.Alike M ν j g a t.w t.τ t.δ t.K t.η t.𝓐 → ∀ e ∈ Icc 0 u, ∀ i, letI M' : Formal _ S.k := ⟨e - a, M.gen, M.rel⟩
      |ν * σ i (Subs.sp (S.reading.top M') (S.reading.bot M')) - s i| ≤ ε) → ∀ i, σ i (S.reading.mod E.terms B) ≤ r * (s i + e)

variable (U) in
def Weighs (Good : Bool → Prop) (v : Bool → ℝ) (cell : Set c.𝔾) (u a : ℚ) (ε C : ℝ) (t : Tolerance n L) : Prop := ∃ σ, Ranks.IsRank E.T.𝒰 N σ ∧
  ∀ j, Good j → ∀ (S : U.Sheet) (B), ∀ e ≥ ε, ∀ r > 0, Spreads S B j cell u a ε e r t → |σ (S.reading.mod E.terms B) - r * v j| ≤ r * (C * e)
end

variable (N) in
structure Heights (b : Numbers) where
  𝓑 : Finset (ℝ × ℝ)
  pos : 0 < N
  mem : ∀ t ∈ Finset.Icc 1 N, ((t : ℝ), (t : ℝ)) ∈ 𝓑
  range : ∀ t ∈ 𝓑, t.1 = t.2 ∧ b.T ≤ t.2 ∧ t.2 + 2 * b.T ≤ b.K

structure Covering (p : PolarisationData D H) (S : Scales) (b : Numbers) (T : ℚ) (k : ℕ) (𝓣 : Finset ℚ) (ε : ℝ) where
  eqT : T = b.T
  half : b.T ≤ 1 / 2
  one : 1 ≤ b.K
  Y : Level → X.Over
  z : Fin k → Level → Deg H
  small (i q) : 0 ≤ (z i q).1 ∧ In b.T (S.N q • p.Z) (z i q)
  M (q : Level) : Bool → (Y q).Mod H
  R (q : Level) (a : Deg H) : Submodule (Y q).Cᵐᵒᵖ ((total (M q)).obj a)
  covers (q : Level) : Presented ((p.geometry S half).degrees q) b (b.step d) (range (z · q |>.1)) (R q) (Y q).flat.flat
  rows : ∀ t ∈ 𝓣, 2 * b.T ≤ t ∧ t ≤ b.K
  J : Site ↪ Site
  off : (Bridge.placed Middle.taken)ᶜ ⊆ range J
  alike (q : Level) : letI Z := S.N q • p.Z; Covers.Alike (p.Q + p.h + Z) p.Q Z (fun e => nearIn (X := X) (range (emb D.half.B.L (moved D.own X D.half.change).F)) (e • Z.1))
    (J.trans third) ((fun t : ℚ => t - b.T) '' 𝓣) (Icc 0 b.K) ε (M q) (R q)
  stretch : ℚ

namespace Covering
variable {p : PolarisationData D H} {S : Scales} {b : Numbers} {T : ℚ} {k : ℕ} {𝓣 : Finset ℚ} {ε : ℝ} (W : Covering p S b T k 𝓣 ε) (B : Heights N b) (U : Set (X.self.all.Alg H))
  (Z : Level → Set (RamanujanBound.Axes.Form (X.self.all.deg H)))

abbrev setting := (p.geometry S W.half).setting (fun _ => X.self.C) U Z B.pos (.inr (B.range · · |>.1)) B.mem (s := 2 * b.T) (𝓣 := 𝓣) (ε := ε) W.covers W.eqT W.half W.one (z := W.z)
  (fun i q => ⟨⟨i, rfl⟩, (W.small i q).1, by simpa only [one_smul] using (W.small i q).2⟩)
  (fun t m => by obtain ⟨e, x, y⟩ := B.range t m; rw [e, min_self, max_self, div_one]; exact ⟨by linarith only [x], y, by norm_num⟩)
  (fun t m => ⟨W.rows t m, (B.range · · |>.1)⟩) W.off (fun q => by
    have sub : Icc (2 * b.T - 2 * b.T) (b.K - 2 * b.T) ⊆ Icc 0 b.K := Icc_subset_Icc (sub_self _).ge (by linarith only [b.mem.1])
    simp only [one_smul]
    exact ⟨fun t m _ x => (W.alike q).graph t m _ (sub x), fun t m _ x _ y => (W.alike q).base t m _ (sub x) _ (sub y)⟩) W.stretch

theorem isRun : letI := D.hosts.consts; IsRun p (W.setting B U Z) S.N :=
  letI := D.hosts.consts
  ⟨⟨rfl, rfl⟩, rfl, fun _ => one_smul .., fun _ => rfl, S.top, rfl, rfl, fun ⟨_, m⟩ => by
    obtain ⟨t, -, rfl⟩ := (@Finset.mem_image _ _ (_) _ _ _).1 m
    change min (t.1 : ℝ) t.1 / 1 + 2 * b.T - 2 * b.T ∈ _
    simpa using Finset.mem_Icc.1 t.2⟩
end Covering

def Data.Reads (D : Data X c) (slack : ℝ) : Prop := ∃ (N K : ℕ) (C : ℝ), 0 < N ∧ N + 3 ≤ K ∧ ∀ m a : ℝ, ∃ B > (0 : ℝ), ∀ ε > 0, ∃ δ ∈ Ioc (0 : ℝ) 8⁻¹, ∃ u > 0, ∃ ε₀ > 0,
  ∀ β ∈ (D.factor slack).moves, ∃ cell ∈ 𝓝 1, ∀ x > (0 : ℝ), ∃ ξ > 0, ∀ᶠ κ in 𝓝[>] 0, ∀ᶠ j in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ H in Summit.Fibres.polars P, ∀ ⦃h : Deg H⦄, X.IsBig H →
  majorant ≤ H.1 → (∀ g ∈ D.labels, SameDegrees H H (D.turn g)) →
  Summit.Transport.IsAmple (X.self.all.rich H) h → Diagonal.IsLarge h.1 → h.1 ∈ Icc 0 (m • majorant) → ∀ᶠ y : ℝ in 𝓝[>] 0, ∃ Δ > 0,
  ∀ ⦃Z : Deg H⦄, Z.1 ∈ (D.factor slack).bases → ∀ p : PolarisationData D H, p.j = j ∧ p.κ = κ ∧ p.r = r ∧ p.h = y • h ∧ p.Z = Z →
  ∀ ⦃I : Type⦄ (S : Robustness.Scale I H), (D.slowFactor slack).IsGood S h Z β a Δ ε₀ → ∀ z : I → Deg H, (∀ i, S.𝒵 i = {(z i).1}) → ∀ᶠ η in 𝓝[>] 0,
  ∀ b : Numbers, b.K = K + d + 4 → b.T ≤ ξ → b.η = η → b.s ≤ 1 → Summit.Transport.cost d 1 * b.s ≤ 1 → ∃ (U V : _) (Φ : ℚ → Tolerance n L → Prop),
  (∀ a₀ : ℚ, 8 * (K * x) ≤ a₀ → ReachesTolerance N (Φ a₀)) ∧ ∀ 𝓑 : Heights N b,
  ∀ ⦃scales T 𝓣 e⦄ (W : Covering p scales b T 1 𝓣 e) (s : Level → I) ⦃Y : Level → X.Over⦄ (E : ∀ q, Bool → (Y q).Cx H), (∀ i, Tendsto (s ⟨i, ·⟩) late S.l) →
    (∀ q, scales.N q = S.N (s q) ∧ (∀ l, W.z l q = z (s q)) ∧ ∀ j g, In (b.range d) (p.Q + p.h + scales.N q • p.Z) g → Summit.Model.dim (W.M q j) g = (E q j).obj.chi g) →
    (∃ k ≥ (1 : ℝ), ∃ x, ∀ j q, Summit.Transport.IsThick (E q j) ∧ Summit.Transport.size (k • (p.Q + p.h + S.N (s q) • p.Z)) (E q j) ≤ x) →
    letI := D.hosts.consts; letI A := W.setting 𝓑 U V; ∃ (γ : _) (v : Bool → ℝ), (∀ j, Tendsto (fun q => S.t (s q) (E q j).obj.chi) levels (𝓝 (B * v j))) ∧
      ∀ a₀ t, Φ a₀ t → (∀ x ∈ t.𝓛, ((x : ℝ), (x : ℝ)) ∈ 𝓑.𝓑) →
        Weighs (A.input γ) (fun j => Inner.IsInner K δ a₀ levels (A.cover (W.isRun 𝓑 U V).window j)) v cell u a₀ ε C t

end FormsAsCovers.Summit.Robustness.Whole
