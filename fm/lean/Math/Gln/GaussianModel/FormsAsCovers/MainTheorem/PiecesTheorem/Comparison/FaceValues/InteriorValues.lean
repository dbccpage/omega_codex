import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.Measure
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.KernelMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Interior.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.SubmoduleRoundings
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.CellTests

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda Prime.Hulls
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat steady_mem)
open Prime.Strong (Shuts)
open Matrix (replicateCol blockDiagonal')
open scoped Matrix
open Prime.Strong (splits_top)
open Summit.Generic (Scale)
variable {P F Ω' ι : Type} [OpField F] [OpField Ω'] [Divisors P] [Fintype ι] [DecidableEq ι] {d n : ℕ} [NeZero d] [NeZero n] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {a b o : Deg H} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω'} (Γ : Plane S φ T.reserved) {B : Prime.Ground} {A : B.Tame tripleUltrafilter} (N : Sites T A)
  {𝓢 : Subring (Up Γ.E)} (loc : 𝓢 →+* N.splits.ring) (A' : B.Tame tripleUltrafilter) (cell : Bool → B.Cell tripleUltrafilter)
variable {Γ N loc A' cell}
open Model.Over (IsTaut IsRegular)

variable {E : Y.Sheaf H} {L : Flat fun _ => E.M} {k : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)} {j : Op A'.L →+* Up Γ.E} {h w z z' : Deg H} {𝒱 : Ultrafilter ℕ}
  {θ : ℕ → ℕ → Transport.Test H} {c η γ : ℝ} {x : Fin (d + 1) → ℝ}

abbrev DensityRay.widen (ω : DensityRay X 𝒱 h z z' θ c) {𝒯 U p} (norm : Summit.Strong.HasNorm X 𝒯 U ∅ p c) (grows : Summit.Strong.Grows 𝒯) (cv : IsConvex p.1 ∧ IsConvex w.1) {r : ℝ} (pos : 0 < r)
    {n : ω.κ → ℝ} (top : Tendsto n ω.𝒰 atTop) (tall : ∀ᶠ i in ω.𝒰, letI l := long h 0 z z' ω.u ω.p i
      IsConvex (l.1 - U) ∧ IsConvex (l - r • (Tests.Space.polar H + n i • p)).1 ∧ ω.test i ∈ 𝒯 l) : DensityRay X 𝒱 (h + w) z z' θ c :=
  { ω with
    norm := ⟨𝒯, U, p, r, n, norm, cv.1, pos, top, tall.mono fun _ k => ⟨(k.1.add cv.2).congr fun _ => by dsimp [long]; ring, (k.2.1.add cv.2).congr fun _ => by dsimp [long]; ring,
      grows (cv.2.congr fun _ => by dsimp [long]; ring) k.2.2⟩⟩ }

theorem DensityRay.Values.congr {ω : DensityRay X 𝒱 h z z' θ c} {zeros other} (values : ω.Values j R b zeros η x)
    (same : ∀ r : Fin (d + 1), ∀ t ∈ Finset.Icc (d + 2 + r.1) (measureCount d (d + 2 + r.1)), zeros (t • h + b) = other (t • h + b)) : ω.Values j R b other η x :=
  fun L g taut onto γ le r _ few => (values L g taut onto γ le r few).imp fun _ => .imp_right fun k U shows => k U fun t m a p e => by
    subst e; exact same r t m ▸ shows t m _ p rfl

set_option maxHeartbeats 800000 in
theorem DensityRay.Values.eventually_label [HasLengths E.M] {ω : DensityRay X 𝒱 (h + w) z z' θ c} {zeros} (values : ω.Values j R b zeros η x) (le : η ≤ γ) (γ0 : 0 < γ) (big : X.IsBig H)
    {M M₀ : Y.Mod H} {L' : Flat fun _ => M} {L₀ : Flat fun _ => M₀} {g : E.M ⟶ M} {g₀ : E.M ⟶ M₀} {U J : GradedSubmodules E.M} (t : IsTaut E.M ∧ IsTaut M ∧ IsTaut M₀)
    (onto : ∀ a, Function.Surjective (g.app a) ∧ Function.Surjective (g₀.app a)) (ker : ∀ a, (g.app a).hom.ker = J.1 a ∧ (g₀.app a).hom.ker = U.1 a)
    (solves : ∀ a p, Solves Γ L' j (R a p) g (zeros a) (fun _ => ⊥) γ) {𝒯 D} {p u : Deg H} {s ρ δ δ' ε : ℝ} (norm : Summit.Strong.HasNorm X 𝒯 D ∅ p s) (pos : 0 < s ∧ 0 < ρ ∧ 0 < ε)
    (cv : IsConvex p.1) (mem : ∀ᶠ i in ω.𝒰, ω.test i ∈ 𝒯 (long h 0 z z' ω.u ω.p i))
    (tall : ∀ n : ℝ, ∀ᶠ i in ω.𝒰, letI l := long h 0 z z' ω.u ω.p i; IsConvex (l.1 - D) ∧ IsConvex (l - ρ • (Tests.Space.polar H + n • p)).1) {r : Fin (d + 1)} {α β : ℕ} {K χ}
    (whole : ∀ i, ∃ a b : ℕ, ω.u i + ω.p i = (β + 1) * 2 ^ a ∧ ω.u i = (α + 1) * 2 ^ b) {η₁ η₂} (small : η₁ ≤ γ ∧ η₂ ≤ γ)
    (close : AreClose L U J h w z z' ω.𝒰 ω.u ω.p η₁ ω.ray 𝒯 u ((d + 2 + r.1) • (h + w) + (b + o)) δ)
    (rounds : Summit.Strong.HasRoundings (V := L₀.wide) (fun _ => ⊥) K h z z' u α β 𝒯 χ η₂ δ') :
    ∀ᶠ i in ω.𝒰, |x r - θ (ω.depth i) (ω.storey i) (Products.Rough.shift u χ)| ≤ (144 * c * densityMeasureCostConstant d + s * Scale.slack d) * γ + δ + δ' + 2 * ε := by
  obtain ⟨⟨K', -, worth⟩, ⟨ν, lim, close⟩, ν', lim', rounds⟩ := And.intro (values L' g t.2.1 (onto · |>.1) γ le r Set.countable_empty) (And.intro close rounds)
  obtain ⟨n, like⟩ := (norm.like (Y := Y) (ω := ν ⊔ ν') pos.1 cv pos.2.1 (by simpa using! lim.max lim') γ0.le pos.2.2).exists
  filter_upwards [worth ⊥ (fun _ _ a p _ => solves a p) lim, close ε pos.2.2, rounds ω.ray whole (A := ⊤) (U := ⊥) (fun _ => rfl) rfl, mem, tall n]
    with i worth close ⟨Q₀, same, label⟩ mem tall
  obtain ⟨Q, Q', one, two, near⟩ := close K (K'.trans T.free)
  replace one := Mirrors.face L₀ big t.1 t.2.2 (onto · |>.2) (ker · |>.2) one
  replace worth : |x r - ω.test i Q'.chi| ≤ _ := worth (Q'.weaken (by linarith only [small.1, γ0]) le_rfl) (Mirrors.face (Q := Q') L' big t.1 t.2.1 (onto · |>.1) (ker · |>.1) two)
  replace like : |ω.test i Q.chi - ω.test i Q₀.chi| ≤ _ := like _ tall.1 tall.2 (cond · (Q.weaken small.1 le_sup_left) (Q₀.weaken small.2 le_sup_right))
    (fun a b s m => (one a b s m).trans (same a b s m).symm) _ mem
  replace label : |ω.test i Q₀.chi - _| ≤ δ' := label _ mem
  specialize near _ mem
  rw [abs_le] at worth like label near ⊢
  constructor <;> linarith only [worth, like, label, near]

variable (X) in
set_option maxHeartbeats 1600000 in
theorem exists_labelled : ∃ count : ℕ, ∃ C > (0 : ℝ), ∀ {H : (convex P).Convex} {𝒯 D} {p e q : Deg H} {s ρ : ℝ}, Summit.Strong.HasNorm X 𝒯 D ∅ p s → Summit.Strong.HasNorm X 𝒯 0 {e.1} p 0 →
    Summit.Strong.Grows 𝒯 → 0 < s → IsConvex p.1 → 0 ≤ p.1 → IsConvex e.1 → 0 ≤ e.1 → 0 ≤ q.1 → X.Negligible p q → 0 < ρ →
    ∀ {F Ω : Type} [OpField F] [OpField Ω] {Y : X.Over} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω} {Γ : Plane S φ T.reserved} {B : Prime.Ground}
      {A A' : B.Tame tripleUltrafilter} {N : Sites T A} {j : Op A'.L →+* Up Γ.E} {E : Y.Sheaf H} [HasLengths E.M] {M M₀ : Y.Mod H} {L : Flat fun _ => E.M} {L' : Flat fun _ => M} {L₀ : Flat fun _ => M₀}
      {o b h w z z' u f : Deg H} {k k' : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)} (R' : ∀ a : Deg H, IsConvex a.1 → N.Row L' (a + o) (k' a))
      {π : ∀ a, Matrix (Fin (k' a)) (Fin (k a)) (Op A.L)} {g : E.M ⟶ M} {g₀ : E.M ⟶ M₀} {U J rest : GradedSubmodules E.M} {𝒱 θ c} {ω : DensityRay X 𝒱 (h + w) z z' θ c} {x : Fin (d + 1) → ℝ}
      {α β : ℕ} {K} {Y' : X.Over} {Q : Y'.Cx H} {σ slope η γ δ v error : ℝ}, letI χ := σ • Q.obj.chi
    ω.Values j R b (fun a => (π a *ᵥ · = 0)) η x → η ≤ γ → 0 < γ → IsDyadic L Γ o z z' ω.𝒰 ω.u ω.p slope →
    (∀ i, ∃ a b : ℕ, ω.u i + ω.p i = (β + 1) * 2 ^ a ∧ ω.u i = (α + 1) * 2 ^ b) → (∀ᶠ i in ω.𝒰, ω.test i ∈ 𝒯 (long h 0 z z' ω.u ω.p i)) →
    (∀ n : ℝ, ∀ᶠ i in ω.𝒰, letI l := long h 0 z z' ω.u ω.p i; IsConvex (l.1 - D) ∧ IsConvex (l - ρ • (Tests.Space.polar H + n • p)).1 ∧ ∀ j ≤ count, IsConvex (l - j • (e - q)).1) →
    IsTaut M ∧ IsTaut M₀ → (∀ a, Function.Surjective (g.app a) ∧ Function.Surjective (g₀.app a)) → (∀ a, (g.app a).hom.ker = J.1 a ∧ (g₀.app a).hom.ker = U.1 a) →
    (∀ a p, ∃ Z, NearSectionPair.IsMatrix g (R a p).1.1 (R' a p).1.1 Z ∧ (π a).map A.ι = ((R' a p).U.map (emb _ (Up F)) * Z * (R a p).V.map (emb _ (Up F))).map N.Φ) → IsConvex f.1 →
    Transport.IsAmple (Y.all.rich H) h → IsConvex w.1 → IsConvex b.1 → (∀ r : Fin (d + 1), ∃ c v : Deg H, IsConvex c.1 ∧ 0 ≤ v.1 ∧ c + v = (d + 2 + r.1) • (h + w) + b ∧
      c + o = u + (d + 2 + r.1) • f ∧ Halves T U J rest c h o v w e γ count ∧ Summit.Strong.HasRoundings (V := L₀.wide) (fun _ => ⊥) K h z z' (c + o) α β 𝒯 χ γ δ) →
    (∀ᶠ m in 𝒱, ∀ᶠ n in atTop, |θ m n (Products.Rough.shift u χ) - v| ≤ error) →
    |∑ r, Summit.Generic.twistWeights d (d + 2) r * x r - v| ≤ C * ((c + s) * γ + |δ|) + error := by
  obtain ⟨count, C, C0, close⟩ := exists_close X
  obtain ⟨W, hW⟩ : ∃ W, ∑ r, |Summit.Generic.twistWeights d (d + 2) r| = W := ⟨_, rfl⟩
  have W0 : 0 ≤ W := hW ▸ by positivity
  refine ⟨count, (W + 1) * ((144 * |densityMeasureCostConstant d| + |Scale.slack d| + 3) * (C + 1)), by positivity, ?_⟩
  intro H 𝒯 D p e q s ρ norm edge grows s0 cp p0 ce e0 q0 tiny ρ0 F Ω _ _ Y _ _ S T φ Γ B A A' N j E _ M M₀ L L' L₀ o b h w z z' u f k k' R R' π g g₀ U J rest 𝒱 θ c ω x α β K _ Q
    σ slope η γ δ v error values le γ0 bed whole mem tall taut onto ker mat cf am cw cb halves mean
  have poly (θ : Transport.Test H) {f : Deg H} (cv : IsConvex f.1) (u) (k : ℕ) : ∑ r, Summit.Generic.twistWeights d k r * θ (Products.Rough.shift (u + (k + r.1) • f) (σ • Q.obj.chi)) =
      θ (Products.Rough.shift u (σ • Q.obj.chi)) := by simpa only [map_smul, LinearMap.smul_apply] using Summit.Strong.sum_twists (σ • θ) Q cv u k
  generalize σ • Q.obj.chi = χ at *
  have more : γ ≤ (C + 1) * γ := le_mul_of_one_le_left γ0.le (by linarith only [C0])
  have c0 := ω.pos
  have each (r : Fin (d + 1)) : ∀ᶠ i in ω.𝒰, |x r - θ (ω.depth i) (ω.storey i) (Products.Rough.shift (u + (d + 2 + r.1) • f) χ)| ≤
      (144 * |densityMeasureCostConstant d| + |Scale.slack d| + 3) * (C + 1) * ((c + s) * γ + |δ|) := by
    obtain ⟨a, v, ca, v0, sum, twist, halves, rounds⟩ := halves r
    have near := close norm edge grows s0.le cp p0 ce e0 q0 tiny ρ0 bed halves am cw ca (sum ▸ Divisors.add_mem ((convex P).Convex.nsmul_mem (Divisors.add_mem am.nef cw) _) cb) v0 γ0 tall
    rw [add_right_comm a o v, sum, add_assoc _ b] at near
    refine (values.eventually_label (le.trans more) (γ0.trans_le more) bed.fit.big ⟨bed.taut, taut⟩ onto ker
      (fun a p => let ⟨_, m, e⟩ := mat a p; solves_kernel (R' a p) bed.taut taut.1 m e j (γ0.le.trans more)) norm ⟨s0, ρ0, mul_pos s0 γ0⟩ cp mem
      (fun n => (tall n).mono fun _ => .imp_right And.left) whole ⟨by linarith only [γ0], more⟩ near rounds).mono fun i l => ?_
    grw [← twist, l]
    nth_grw 1 [le_abs_self (densityMeasureCostConstant d), le_abs_self (Scale.slack d), le_abs_self δ]
    rw [← sub_nonneg]; ring_nf; positivity
  obtain ⟨i, each, mean⟩ := ((eventually_all.2 each).and (ω.follows (Q := fun m n _ _ => |θ m n (Products.Rough.shift u χ) - v| ≤ error)
    (mean.mono fun _ k => k.mono fun _ k _ _ => .of_forall fun _ => k))).exists
  refine (abs_sub_le ..).trans (add_le_add ?_ mean)
  rw [← poly _ cf u (d + 2), ← Finset.sum_sub_distrib]
  grw [Finset.abs_sum_le_sum_abs, Finset.sum_le_sum fun r _ => (congrArg abs (mul_sub ..).symm).trans_le ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (each r) (abs_nonneg _))),
    ← Finset.sum_mul, hW, mul_assoc (W + 1)]
  exact mul_le_mul_of_nonneg_right (by simp) (by positivity)

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
