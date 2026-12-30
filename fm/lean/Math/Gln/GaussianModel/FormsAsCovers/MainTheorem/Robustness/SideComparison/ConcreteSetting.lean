import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.AlmostRegularApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ShortLattice.HypothesesHold
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.IrregularityRank
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.PolytopeSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.SlowerModelLevels

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Join
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology FormsAsCovers.Blur.ModuleRanks
open Grand.Variety (late)
open Whole (levels)
open Diagonal.Seeds (twice)
open Set (Icc)
open scoped ENNReal NNReal Grand.Volume
variable {P I : Type} [Divisors P] {d n r k R N : ℕ} [NeZero d] {X : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready Ω n} {D : Whole.Data X c} {H : (convex P).Convex}

omit [NeZero d] in
theorem AreLinked.exists_unit {a b : Deg H} : AreLinked (X.self.all.deg H) a b → ∃ u : X.self.Fnˣ, u.1 ∈ X.self.secs ↑(b - a) ∧ u⁻¹.1 ∈ X.self.secs ↑(a - b)
  | ⟨u, x, y⟩ => ⟨u.map (X.self.fn.comp X.self.all.value).toMonoidHom, ⟨_, Tests.Filtration.value_mem x, rfl⟩, _, Tests.Filtration.value_mem y, rfl⟩

variable (p : Whole.PolarisationData D H) (S : Robustness.Scale I H)

variable (N) in
structure Course where
  scales : Whole.Scales
  s : Whole.Level → I
  deep (i : ℕ × ℕ) : Tendsto (s ⟨i, ·⟩) late S.l
  eq (q : Whole.Level) : scales.N q = S.N (s q)
  rows : (p.net scales).Rows N
  𝕋 : Whole.Level → Summit.Near.EvenSiteBaseChange X.self
  U : Set (X.self.all.Alg H)
  V : Whole.Level → Set (RamanujanBound.Axes.Form (X.self.all.deg H))

namespace Course
variable {p S} (Γ : Course N p S)

abbrev scene := (p.net Γ.scales).scene D.hosts (Γ.𝕋 · |>.base.C) Γ.U Γ.V D.owns Γ.rows

abbrev toOver := (p.net Γ.scales).toOver D.hosts (U := Γ.U) (Z := Γ.V) (X₁ := D.slow) D.owns Γ.rows (Γ.𝕋 · |>.base.C) (D.slower.slower D.fn_mem)
  fun q => p.cZ.smul (zero_le_two.trans (Γ.scales.two q))

abbrev level (q : Whole.Level) := slowLevel p S (Γ.s q)
abbrev copier (q : Whole.Level) := Values.slowCopier (Γ.𝕋 q) D.slower
abbrev stage (q : Whole.Level) := Values.stage (Γ.copier q) (Γ.level q).ample (Values.kind _ H ∅)
abbrev polar (q : Whole.Level) : Deg H := fibre p + height S (Γ.s q) • p.Z

theorem height_eq (q) : height S (Γ.s q) = Γ.scales.N q - 1 := by rw [height, ← Γ.eq, max_eq_right (by linarith only [Γ.scales.two q])]

theorem sub_polar (q : Whole.Level) : (p.net Γ.scales).h q.1 + (p.net Γ.scales).ray q - Γ.polar q = (p.κ : ℝ) • p.ϑ q.1.1 := by
  dsimp only [polar]; rw [Γ.height_eq]; module

theorem link (q : Whole.Level) : AreLinked (X.self.all.deg H) (Γ.polar q) ((p.net Γ.scales).h q.1 + (p.net Γ.scales).ray q) := areLinked_unit D (congrArg _ (Γ.sub_polar q))

theorem isRank {σ} (h : Ranks.IsRank levels (L := Γ.stage) k σ) : letI := D.hosts.consts; Ranks.IsRank levels (L := Γ.scene.L) k fun M => σ fun q => (slower H D.same).res (M q) :=
  isRank_lift D (𝕋 := Γ.𝕋) (p.net Γ.scales).ample (⟨Γ.U, Γ.V ·, ∅⟩) Γ.link h

theorem eventually_le (u) (h : D.footed.Comes u) (x : ℝ) (pos : x > 0) : ∀ᶠ q : Whole.Level in levels, u ≤ x • ((p.net Γ.scales).ray q).1 :=
  (((Whole.tendsto_levels Γ.scales.top).const_mul_atTop pos).eventually (Whole.Data.eventually_le p.base h)).mono fun _ l => l.trans_eq (mul_smul ..)

variable {T : ℚ} {m : ℝ≥0}

def Suits (k R : ℕ) (z : I → Deg H) : letI := D.hosts.consts; Middle.Input Γ.scene T m → Prop := letI := D.hosts.consts
  fun U => (∀ q, Nonempty (Whole.IsOdd (Γ.𝕋 q) (D.hosts.nearlyExactPairing q.1.1) (Short.allRows U q))) ∧
    ∀ j ∈ Icc 1 k, U.Clears R j fun q => j • ((p.net Γ.scales).h q.1 + (p.net Γ.scales).ray q) + z (Γ.s q)

set_option maxHeartbeats 1600000 in
theorem eventually_killed {z : I → Deg H} {η : ℝ} (eq : ∀ i, S.𝒵 i = {(z i).1}) (wide : k ≤ N ∧ 2 * (R + 1) + d + 1 ≤ N) (pos : 0 < η)
    (up : ∀ᶠ q : Whole.Level in levels, 0 ≤ (Γ.polar q).1 ∧ ∀ g ∈ S.𝒵 (Γ.s q), 0 ≤ g) : letI := D.hosts.consts
    ∀ {U : Middle.Input Γ.scene T m} {F : U.Sheet} {M : Formal _ F.k}, Γ.Suits k R z U → F.IsBuilt → Γ.scene.terms.Good M.gen → (∀ x ∈ M.gen, x.src = none) →
      letI A q : (Γ.stage q).Mod := (slower H D.same).res (Whole.read F M q); (∀ j ∈ Finset.Icc 1 (2 * (R + 1)), Ranks.irr (L := Γ.stage) levels j A < η) →
      Ranks.IsFit levels (L := Γ.stage) N A ∧ ∃ B, ∀ᶠ q : Whole.Level in levels, ∃ (M' : _) (f : A q ⟶ M'), IsKilled (𝕋 := Γ.copier q) k (Γ.polar q) B (S.𝒵 (Γ.s q)) M' ∧
        ∀ j ∈ Finset.Icc 1 (R + 1), RamanujanBound.isoError (f.app (j • Γ.polar q)) ≤ torsionSplittingConstantCost d (R + 1) * η ∧ Ranks.koszulHomologyLength₃ (Γ.level q).ample.axes (A q) (j • Γ.polar q) ≤ torsionSplittingConstantCost d (R + 1) * η := by
  let := D.hosts.consts
  intro U F M suits built good src
  obtain ⟨frame, blocks⟩ := Whole.exists_frame built good src (K := R) (by omega) fun j : Icc 1 k => suits.2 j j.2
  have beds (q) := Whole.IsOdd.isBed (𝕋 := Γ.𝕋 q) (S := D.hosts.nearlyExactPairing q.1.1) (v := Whole.parts U F.ω q)
    (let o := (suits.1 q).some; ⟨o.j, o.ρ, o.eq, o.same, o.closed, o.injects, fun b => o.spans (F.ω, b)⟩) p.big.nonneg (Whole.full_parts U F.ω q) (blocks q).some
  have fit := isFit_res D (𝕋 := Γ.𝕋) (am := (Γ.level · |>.ample)) (p.net Γ.scales).ample (⟨Γ.U, Γ.V ·, ∅⟩) Γ.link (Whole.isFit_read F good.1)
  refine fun reg => ⟨fit, Join.eventually_killed (isTurn_same D) (𝕋 := Γ.𝕋) (ample := (p.net Γ.scales).ample) (κ := (⟨Γ.U, Γ.V ·, ∅⟩)) frame beds (Γ.level · |>.ample) Γ.link wide pos
    (fun _ _ => Whole.val_one) (fun q => ?_) up ((Finset.eventually_all _).2 fun j i =>
      (fit.tendsto_irr (n := j) (Nat.ne_of_gt (Finset.mem_Icc.1 i).1) ((Nat.add_le_add_right (Finset.mem_Icc.1 i).2 d).trans_lt wide.2)).eventually_le_const (reg j i))⟩
  rintro _ ⟨j, i, a, e, rfl⟩
  obtain rfl : a = _ := Subtype.ext ((eq _).le e)
  exact ⟨⟨j, Finset.mem_Icc.1 i⟩, rfl⟩

set_option maxHeartbeats 1600000 in
theorem tames {z : I → Deg H} {θ : ℝ} {ν l} {K Λ δ η : ℝ≥0} (eq : ∀ i, S.𝒵 i = {(z i).1}) (mesh : θ ∈ Icc 0 (1 / 32)) (lt : Short.slope (2 * frank n - 2) r K m Λ * θ < δ) (row : R < N)
    (le : l ≤ k) (pos : 0 < η) (up : ∀ᶠ q : Whole.Level in levels, 0 ≤ (Γ.polar q).1 ∧ ∀ g ∈ S.𝒵 (Γ.s q), 0 ≤ g) : letI := D.hosts.consts
    ∀ {U : Middle.Input Γ.scene T m} {F : U.Sheet} {𝓑 M x}, Γ.Suits k R z U → F.IsSlim Γ.toOver 𝓑 M x ν Γ.polar r θ K Λ → Γ.scene.terms.Good {x} → ∀ᶠ q : Whole.Level in levels,
      (F.side Γ.toOver 𝓑 M x ν q).IsTame (Γ.copier q) (Γ.polar q) (S.𝒵 (Γ.s q)) l (R + 1) r θ (Short.bound d (2 * frank n - 2) N K m (d + 2)) δ η := by
  let := D.hosts.consts
  intro U F 𝓑 M x suits slim good
  refine (Whole.Net.isTame (R := p.net Γ.scales) (B := D.hosts) (𝕋 := Γ.𝕋) (C := D.slower) (sub := D.fn_mem) (k := l) (g := fun (_ : Unit) q => z (Γ.s q)) mesh lt row pos (up.mono fun _ => And.left)
    (up.mono fun q h => ⟨fun _ => h.2 _ ((eq _).ge rfl), (Γ.link q).exists_unit⟩) slim suits.1 good fun _ j i => suits.2 j ⟨i.1, i.2.trans le⟩).mono fun q h => ?_
  rwa [Set.range_const, ← eq] at h

abbrev _root_.FormsAsCovers.Summit.Robustness.Whole.Covering.course {scales b l 𝓣 ε} (W : Whole.Covering p scales b T l 𝓣 ε) (B : Whole.Heights N b) (U : Set (X.self.all.Alg H))
    (V : Whole.Level → Set (RamanujanBound.Axes.Form (X.self.all.deg H))) (s : Whole.Level → I) (deep : ∀ i, Tendsto (s ⟨i, ·⟩) late S.l) (eq : ∀ q, scales.N q = S.N (s q)) : Course N p S :=
  ⟨scales, s, deep, eq, (p.plane scales).rows B.pos (.inr (B.range · · |>.1)) B.mem, W.copier, U, V⟩

set_option maxHeartbeats 1600000 in
theorem _root_.FormsAsCovers.Summit.Robustness.Whole.Covering.suits {scales b l 𝓣 ε} (W : Whole.Covering p scales b T l 𝓣 ε) (B : Whole.Heights N b) (U V s deep eq) {z : I → Deg H} {i}
    (same : ∀ q, W.z i q = z (s q)) (long : k + 2 * D.footed.e + 3 ≤ R) (lt : R < N) (comes : ∀ᶠ i in S.l, D.footed.Comes (S.N i • p.Z - z i).1) :
    letI := D.hosts.consts; (W.course (S := S) B U V s deep eq).Suits k R z ((W.setting B U V).input Covers.freeCoverPerm) := by
  let := D.hosts.consts
  refine ⟨(⟨W.isOdd B U V ·⟩), fun j m => ?_⟩
  have := W.clears B U V (k := j) m.1 (by have := m.2; omega) lt i (((Whole.tendsto_levels deep).eventually comes).mono fun q h => by rwa [same, eq])
  simp only [same] at this
  exact this

structure IsTrue (σ : Bool → (∀ q, (Γ.stage q).Mod) → ℝ) (k R r : ℕ) (θ ξ b s v : ℝ) (δ η : ℝ≥0) (bound : ℝ → ℝ≥0) (B : ∀ q, Side D.slow H (Γ.copier q).base.Cᵐᵒᵖ) : Prop where
  finite (q : Whole.Level) : (B q).G.IsFinite ∧ (B q).N ≤ (B q).G
  tame : ∀ᶠ q in levels, (B q).IsTame (Γ.copier q) (Γ.polar q) (S.𝒵 (Γ.s q)) k R r θ b δ η
  bounded (t : ℝ) : ∀ᶠ q in levels, QuaternionForms.Rk ((B q).G.row (t • Γ.polar q)) ⊥ ≤ bound t
  regular : ∀ᶠ q in levels, (B q).IsRegular (Γ.copier q) (Γ.level q).ample r ξ s η
  rank (i : Bool) : |σ i (fun q => (B q).G.sp (B q).N) - cond i v (-v)| ≤ η

end Course
end FormsAsCovers.Summit.Robustness.Join
