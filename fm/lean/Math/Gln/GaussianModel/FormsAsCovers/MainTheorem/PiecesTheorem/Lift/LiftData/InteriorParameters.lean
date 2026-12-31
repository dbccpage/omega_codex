import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Conclusion.PieceLift
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.LiftData.InteriorLayout
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.EdgeHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.EmptyBase

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Interior

open Filter Topology Prime.Lift
open GaussianFoundations.Laurent (Op)
open Products.Lat (grid)
open Products.Steps (tick)
open Transport (Dom IsAmple)

local notation "Cv" => Grand.Limit.IsConvex

theorem ample_of_wide {P ι : Type} [Grand.Limit.Divisors P] {d} [NeZero d] {X : Summit.Model P d} {H} {F : Products.Lat.Frame ι X H} (r : rows F) (k : IsWide (tiny r)) (n) :
    IsAmple (X.self.all.rich H) (value n r) := Split.ample_of (k n) ((congrArg (fun a : Deg H => Cv a.1)
  (show degree F n (point r) + twoFactorBound r = degree F n (point r) + term n (tiny r) + twoFactorBound r - term n (tiny r) by abel)).mp (r.2.2 n))

theorem isTiny_pred {P : Type} [Grand.Limit.Divisors P] {H : (convex P).Convex} {h g : Deg H} {n} (k : Rays.Edge.IsTiny h (n + 1) g) : Rays.Edge.IsTiny h n g :=
  ⟨k.1, (congrArg (fun a : Deg H => Cv a.1) (show h - (n + 1) • g + g = h - n • g by module)).mp (k.2.add k.1)⟩

variable (d n₀ level : ℕ) [NeZero d] [Grand.HasField n₀] [NeZero n₀] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld n₀))] [NeZero level]

set_option maxHeartbeats 2400000 in
theorem exists_viewed (L₁ R₁ : ℕ) : ∃ b K o T q J L : ℕ, (L₁ ≤ L ∧ L ⊔ Summit.Generic.reach d ≤ K ∧ 0 < J) ∧ ∀ K₀ ≥ Summit.Generic.reach d, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    Rays.lag d + (d + 2) ∣ N → ∃ (M W₀ R : ℕ) (G₀ : ℝ), R₁ ≤ R ∧ ∀ c > (0 : ℝ), ∀ m₀ ≥ (0 : ℝ), ∀ α > (0 : ℝ), ∃ t₀ T₁ : ℕ, ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ L₂ : ℝ, ∀ L₀ > (0 : ℝ), ∀ k ≥ (0 : ℝ), ∀ x₀ B₃ ε₀ : ℝ,
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ μ₁ : ℝ in 𝓝[>] 0, ∀ ρ₂ > (0 : ℝ), ∀ᶠ δ₂ : ℝ in 𝓝[>] 0, ∀ᶠ μ₂ : ℝ in 𝓝[>] 0, ∀ {P : Type} [Grand.Limit.Divisors P] {supportCondition φ ψ σ σ'}
    {pr pr' : P → FormsAsCovers.Graph.Pair n₀} (Φ₁ : Summit.Generic.PullbackFormula (N := level) supportCondition pr φ σ) (Φ₂ : Summit.Generic.PullbackFormula (N := level) supportCondition pr' ψ σ'), ∀ᶠ H in Fibres.polars P,
    ∀ {ι : Type} {X : Summit.Model P d} {F : Products.Lat.Frame ι X H} {E : Products.Lat.Stage F} {𝒬 : Term.Query E} {x : 𝒬.Spot} {I π D₁ D₂ z₁ z₂ β} (Z : Sited I π D₁ D₂ z₁ z₂ β x) {a : ℕ},
    I.k = Rays.lag d + (d + 2) ∧ I.μ₁ = μ₁ ∧ I.μ₂ = μ₂ → M ≤ I.M ∧ t₀ ≤ I.T ∧ K₀ + 2 * d + 2 ≤ a → (∀ θ ∈ [I.θ₁, I.θ₂], 0 ≤ θ ∧ T₁ * a * θ ≤ 1) → (I.θ₁ ≤ 1 ∧ I.θ₂ ≤ 1) ∧
    ∀ᶠ n in F.𝒰, ∀ (V : View x.own n) [Algebra ℚ (Op V.A.L)] [∀ (c : V.B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {𝕄 : (((E.pow 𝒬.ν').pow 𝒬.ν).Y n).Mod H} {𝕌 : Products.GradedSubmodules 𝕄} {w o₁ h size}
      {Y : Term.Piece V.Z 𝕌 w o₁ h size} {f} {bed : Term.RegularPieceModule Y f} {aim : bed.AdaptedRay N} {p W₁ C₁ C₂ l₁ ε₁ G} (test : (Y.tuple p).Test (𝒮 := tripleUltrafilter) C₂) (O : Frame (Y.tuple p))
      (ours : aim.PieceTestData p (I.A * 2 ^ π.Δ.i + Z.f.s) W₁ K₀ C₁ l₁ ε₁ G test.t) {z g₀ : Deg H} {ξ L₃ t₁ t₂ τ B₂ y m'} {ω : Term.Terms P} {faces : Z.B.Faces V},
      letI Λ := Z.f.layout; letI long := I.k • value n Λ.v + value n Λ.e; letI g₁ := g₀ + (Rays.lag d + (2 * d + 3)) • value n Λ.e
      ∀ (S : Setting p z aim.Θ.W aim.Θ.Φ (value n Λ.g) J), V.w = m' / x.m → O.row = Y.row → w.step = 2 ^ π.Δ.i ∧ w.q = π.q ∧ F.deg (tick .one π.q 1) n + term n (I.k • Z.f.ν) = h →
      aim.Θ.z ≤ z ∧ Cv (aim.Θ.Φ - aim.Θ.z).1 →
      ours.IsLargeOrder Φ₁ ξ g₀ y ω → (ω.L₀ = L₀ ∧ ω.γ = γ ∧ ω.L = L₂) ∧ (Z.B.k • z₁ n).1 ∈ ω.𝓦 ∧ ω.a ≤ a → 0 < G ∧ y ∈ Set.Icc 0 x₀ ∧ W₀ ≤ W₁ ∧ m' ≤ m₀ →
      0 ≤ (value n Λ.e).1 ∧ Cv ((value n Λ.e).1 - ω.D) → Dom (X.self.all.rich H) (k • long) g₁ → Cv (z₁ n).1 ∧ 0 ≤ z₁ n →
      (∃ v : Deg H, 0 ≤ v ∧ X.Negligible aim.Θ.Φ v ∧ Cv (z₁ n - v).1 ∧ Cv (F.deg (grid I.u₁ 1 0 0) n - (z₁ n - v)).1) →
      Strong.IsFinite X.self L₃ Φ₁ ξ aim.Θ.z aim.Θ.W t₁ → HasFull X aim.Θ.z aim.Θ.W long t₁ L₀ →
      TestTriple X Φ₁ Φ₂ aim.Θ.z aim.Θ.W long (value n Λ.g) (shifted t₁ g₁) t₂ τ (L₀ * Transport.cost d k) B₂ B₃ →
      (∀ m, S.D.n' m = (b + 1) * S.D.n m ∧ S.D.n' m ≤ aim.Θ.β * (m + 1) ∧ S.D.w m + 1 = N * (aim.Θ.β * (m + 1))) → (∀ i, S.R i = (faces i).inner) ∧ S.corner = F.deg (Z.B.corner Z.f.b) n →
      (∀ s ∈ Transport.injective X.self H, S.T.ev s ∈ Transport.injective X.self H) → Λ.Holds o T q K L R c V faces S.x (value n Λ.v) (value n Λ.e) (value n Λ.g) (value n Λ.base) →
      (∀ {a b : Deg H} {s δ}, Joins a b (fun _ => s) → QuaternionForms.Mx.rk ((S.R false).act (a + S.corner) (b + S.corner) fun _ => s) -
        QuaternionForms.Mx.rk ((S.R true).act (a + S.corner) (b + S.corner) fun _ => s) ≤ δ → NearlyAnnihilatesKer a b s S.π δ) →
      Sees (Products.GradedSubmodules.quot (x.own.N n)) Y.inner (fun i => F.deg ((x.own.add (Z.B.corner Z.f.b)).far i) n) (x.own.unit n · / V.w) → (c * (μ₁ * m') ≤ δ ∧ c * (μ₂ * m') ≤ δ₂) ∧
          ∀ {υ : Type} [Countable υ] {𝒰 : Ultrafilter υ} {π} (map : 𝒰.map π = tripleUltrafilter) (c : V.B.Cell 𝒰) {ε u₁ val u e₁ e₂ e₃},
            letI ends (b : Bool) := b.toNat • value n (Interior.flat (grid (I.q₀ * (I.k * I.T)) (I.q₀ * (I.k * I.T)) 0 0, Λ.top)); letI huge := Summit.Far.Lift.huge d
            V.B.SplitsAt 𝒰 → huge * |ε| * B₂ ≤ 1 → |ε| ≤ ε₀ →
            (∀ Θ : Strong.Ray X.self H N, Θ.𝔹.h = long ∧ Θ.z = aim.Θ.z ∧ Θ.W = aim.Θ.W ∧ Θ.β = aim.Θ.β →
              TestValueConditions Θ S (c.along π map) ⟨o, T, q, K, δ⟩ δ₂ (shifted t₁ g₁) t₂ τ (value n Λ.base) ends ρ ρ₂ u₁ val u e₁ e₂ e₃) →
            ∃ (c' : V.B.Cell 𝒰) (U : _), c.Embeds c' ∧ (Y.tuple p).IsLift c' map U ∧
              letI f (b) := (cond b 0 d + 1 : ℕ) * (Interior.rank Y.inner (ends b) (ends b) - S.length ε (ends b) (val b) / (2 * (d + 1)))
              |O.tilt (c'.along π map) (Ground.Cell.limit U) - (f true - O.l * f false)| ≤
                (4 * d + 5) * ((ρ₂ + |ε| * (B₂ * ((Summit.Generic.Scale.slack d + 1) * ρ₂) + e₂) / huge) / (2 * (d + 1))) ∧
              G * test.t (c'.along π map) ⊥ U + y * ((∑ k, ((Summit.Far.Lift.numbers d).z k).re * u₁ k + ε * u - (weightNorm d * e₁ + |ε| * e₃)) / (huge * (2 * (d + 1)))) ≤
                G * test.t (c'.along π map) ⊥ ⊤ + G₀ * (γ * (10 * m₀)) + 3 * α := by
  obtain ⟨L, eL⟩ : ∃ L, L₁ + Summit.Generic.reach d + (d + 2 + (Summit.Far.Lift.numbers d).o) = L := ⟨_, rfl⟩
  obtain ⟨b, K, o, T, q, J, wide, J0, whole⟩ := exists_whole d n₀ level L
  refine ⟨b, K, o, T, q, J, L, by omega, fun K₀ big => (whole K₀ big).mono fun N whole _ dvd => ?_⟩
  obtain ⟨j, j0, rim', r₀, G₀, whole⟩ := whole dvd
  obtain ⟨R, eR⟩ : ∃ R, (N + N + K₀ + (rim' + j)) * (Rays.lag d + (d + 2)) + r₀ + R₁ = R := ⟨_, rfl⟩
  refine ⟨j, K₀ + 2 * d + 2 + j, R, G₀, by omega, fun c c0 m₀ m0 α α0 => ?_⟩
  obtain ⟨r, T₁, γ₁, γ0, whole⟩ := whole (10 * m₀) (by positivity) α α0
  refine ⟨N + K₀ + r + (Rays.lag d + (2 * d + 3)), T₁ + 1, fun γ mem L₂ L₀ L0 k k0 x₀ B₃ ε₀ => (whole γ mem L₂ L₀ L0 k k0 x₀ B₃ ε₀).mono fun ρ whole => ?_⟩
  have tiny (x : ℝ) {y : ℝ} (p : 0 < y) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), x * (δ * m₀) < y :=
    (((by fun_prop : Continuous fun δ => x * (δ * m₀)).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).eventually_lt_const p
  filter_upwards [whole, eventually_mem_nhdsWithin] with δ whole δ0
  filter_upwards [Ioc_mem_nhdsGT one_pos, tiny c δ0, tiny 11 δ0, tiny 1 γ0] with μ₁ ⟨μ0, μ1⟩ l₁ l₂ l₃ ρ₂ pos
  filter_upwards [whole ρ₂ pos, eventually_mem_nhdsWithin] with δ₂ whole pos
  filter_upwards [Ioc_mem_nhdsGT μ0, tiny c pos] with μ₂ ⟨ν0, less⟩ l₄ P _ _ _ _ _ _ _ _ Φ₁ Φ₂
  filter_upwards [whole Φ₁ Φ₂] with H whole
  rintro ι X F E 𝒬 x I π _ _ z₁ _ _ Z a ⟨lag, rfl, rfl⟩ large θs
  have small {j : ℕ} (l : j ≤ (T₁ + 1) * a) : j * I.θ₁ ≤ 1 ∧ j * I.θ₂ ≤ 1 :=
    have k (θ m) := (mul_le_mul_of_nonneg_right (mod_cast l : (j : ℝ) ≤ _) (θs θ m).1).trans (θs θ m).2; ⟨k _ (.head _), k _ (.tail _ (.head _))⟩
  have more := Nat.le_mul_of_pos_right (T₁ + 1) (show 0 < a by omega)
  refine ⟨by simpa using small (j := 1) (by omega), ?_⟩
  filter_upwards [Z.divided (small more) T₁.succ_pos (j := j) (Finset.mem_Icc.2 (by omega))] with n divided
  intro V _ _ _ _ w _ h _ Y _ bed aim p _ _ _ _ _ G test O ours z g₀ ξ L₃ t₁ t₂ τ B₂ y m' ω faces S ew rows ⟨es, eq, eh⟩ pole gauged terms ⟨G0, ratio, room, light⟩ round dom plus ⟨_, spare⟩ finite full sixPartsOrZero
    depths ⟨inner, corner⟩ halves holds dies sees
  let _ : Grand.Variety.Consts (E.Y n).C V.K := V.consts
  have _ := V.serves
  have m0 : 0 < m' := (div_pos_iff_of_pos_right x.pos).1 (ew ▸ V.pos)
  have weight (μ : ℝ) : μ * x.m * V.w = μ * m' := by rw [ew, mul_assoc, mul_div_cancel₀ _ x.pos.ne']
  have first : c * (I.μ₁ * m') ≤ δ := by grw [light, l₁]
  have second : c * (I.μ₂ * m') ≤ δ₂ := by grw [light, l₄]
  refine ⟨⟨first, second⟩, fun {_ _ _ _} map cell ε u₁ val u e₁ e₂ e₃ splits bound small' worths => ?_⟩
  have ticks := Z.f.ticks n
  rw [eh] at ticks
  have step : aim.Θ.𝔹.h = I.k • value n Z.f.layout.v := (congrArg (·.h) aim.axes).trans (aim.𝔸.deg.trans ((congrArg (· • h) es).trans ticks.1))
  have base : ours.S.o = value n Z.f.layout.base := ours.twist.trans ticks.2.1
  have av := ample_of_wide Z.f.layout.v (fun n => (congrArg _ (map_nsmul (term n) (2 ^ π.Δ.i) Z.f.ν)).mpr (Robustness.Values.ample_nsmul (Z.f.wide n) (by positivity))) n
  have ae := ample_of_wide Z.f.layout.e Z.f.wide n
  obtain ⟨mem, g, tiny, rest⟩ := divided (γ := γ₁) V.pos (by rw [weight]; grw [light]; rwa [one_mul] at l₃) sees
  choose cut card isCut degs using Y.exists_cut
  have each : ∀ i, c * (cond i (I.μ₁ * x.m) (I.μ₂ * x.m) * V.w) ≤ δ := Bool.rec (by rw [Bool.cond_false, weight]; exact le_trans (by gcongr) first) (by rwa [Bool.cond_true, weight])
  have rim := Z.edge_condition (T := T₁ * a) (small (Nat.mul_le_mul_right a T₁.le_succ)) (aim.Θ.le.1.trans aim.Θ.le.2) plus spare
  have div : Rays.Edge.Divided Y.inner (I.k • value n Z.f.layout.v) (j • I.k • value n Z.f.layout.v + value n Z.f.layout.base) T₁ γ₁ (Z.B.k • z₁ n) (Z.B.ρ n).e (Z.B.ρ n).s :=
    ⟨mem, g, isTiny_pred tiny, rest⟩
  have ends (i) := holds.sees_endpoint_value (W := (E.pow 𝒬.ν').pow 𝒬.ν) (B := Z.B) (Λ := Z.f.layout) (L := L) (V := V)
    (S := S) (δ := δ₂) (l := d + (Summit.Far.Lift.numbers d).o) inner corner i (by omega) (by rw [weight]; exact second)
  have middle := holds.see (W := (E.pow 𝒬.ν').pow 𝒬.ν) (B := Z.B) (Λ := Z.f.layout) (L := L) (V := V)
    (S := S) inner corner true (y := 0) (x := 0) (a := I.k) (b := 1) (l := Summit.Generic.reach d) (by simp; omega) (by omega) (each true)
    (show _ = value n Z.f.layout.base by rw [zero_smul, zero_smul, zero_add, zero_add]) (congrArg _ (one_smul ..))
  have cv : Cv (value n Z.f.layout.base).1 := (congrArg (fun a : Deg H => Cv a.1) base).mp ours.S.cv
  have same : Transport.Same (X.self.all.axes H) aim.Θ.𝔹 := (congrArg _ aim.axes).mpr aim.𝔸.same
  have plan (Θ : Strong.Ray X.self H N) (axes) (k) := holds.plan (W := (E.pow 𝒬.ν').pow 𝒬.ν) (B := Z.B) (Λ := Z.f.layout) (L := L) (V := V)
   
    (Θ := aim.Θ) (Θ' := Θ) (S := S) (K₀ := K₀) (j₀ := j) (rim := rim') (r := (r₀, r)) (ℓ := 10 * m₀) inner corner ⟨same, axes⟩ ⟨step, k⟩ av ae
    ⟨mem.1.1, cv⟩ lag (by rw [lag]; dsimp only; omega) ⟨each, by grw [weight, light, l₂]⟩ (le_of_eq_of_le (b := (4 + 6 * I.μ₁) * x.m * V.w) (by ring) (by grw [weight, light, μ1]; norm_num)) sees dies
  have lean := bed.isLean (𝓑 := ⊥) fun _ _ m => ⟨1, (Submodule.mem_bot ℚ).1 m ▸ Strong.monomial_one _⟩
  have key := whole test ours O (S := S) (v := value n Z.f.layout.v) (e := value n Z.f.layout.e) (W' := (Z.B.ρ n).e) (sec := (Z.B.ρ n).s) (u₁ := u₁) (val := val) (u := u) (e₁ := e₁) (e₂ := e₂)
    (e₃ := e₃) (t := t₁) (L₂ := L₃) (s := t₂) (τ := τ) (B₂ := B₂) (cut := cut) (ends := fun b => b.toNat • value n (flat (grid (I.q₀ * (I.k * I.T)) (I.q₀ * (I.k * I.T)) 0 0, Z.f.layout.top)))
    map cell splits lean gauged terms ⟨⟨G0, ratio, small'⟩, by omega⟩ (step.trans (congrArg (· • _) lag)) ⟨ae.nef, round⟩
  rw [step, base] at key
  obtain ⟨c', U, embeds, lift, tilt, le⟩ := key dom finite full sixPartsOrZero bound halves ⟨rfl, pole⟩ depths
    (fun b => ⟨(congrArg (IsCut Y.G (cut b)) (congrFun rows b)).mpr (isCut b),
      fun i m => (degs b i m).trans (congrArg _ ((congrArg (· • h) eq).trans ticks.2.2))⟩) rim div ends middle fun Θ axes k => ⟨plan Θ axes k.1, worths Θ k⟩
  beta_reduce at tilt
  rw [card, card] at tilt
  exact ⟨c', U, embeds, lift, tilt.trans_eq (congrArg (· * _) (by simp; ring)), le⟩

end FormsAsCovers.Summit.Prime.Interior
