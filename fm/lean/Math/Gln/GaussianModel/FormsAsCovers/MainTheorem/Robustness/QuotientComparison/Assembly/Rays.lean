import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.ComparableQuotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.GroundConstantShifts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RayComparison.RaysOnLine

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Topology Robustness.Degrees Robustness.Covers
open Grand.Limit (Divisors IsConvex)
open Products.Rough (shift)
open Transport (IsAmple)
variable {P : Type} [Divisors P] {d N S : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} [Fact (X.IsBig H.1)] {z W U : Deg H} {t : Generic.Test (X.self.all.axes H)} {Θ : Set P}
  {𝓦 : Set (P → ℝ)} {K a σ : ℝ} (Λ : SlopedWallSystem N z W t Θ U 𝓦 K a σ S)

def SlopedWallSystem.AgreesAlongRays {ι : Type} (Γ : Plot ι X H) (𝒳 : Finset (ℝ × ℝ × ℝ)) (Z : Deg H) (E i J o M : ℕ) (n : ℕ → ℕ) (s : ℕ → Deg Λ.H') (x C η θ' B ω θ α : ℝ) : Prop :=
  letI A m := Γ.w + (n m : ℝ) • Z + Γ.u
  ∀ ⦃𝒰 : Ultrafilter ℕ⦄ ⦃𝕋 : ℕ → Summit.Near.EvenSiteBaseChange X.self⦄ ⦃T : ∀ m, Robustness.Link.ShiftRepresentation (𝕋 m).base.flat⦄ ⦃τ⦄ ⦃Y : ℕ → X.F⦄ (am : ∀ m, IsAmple (X.self.all.rich H) (A m)),
    (𝒰 : Filter ℕ) ≤ atTop → (∀ m q, (T m).op q ∈ Set.range (𝕋 m).base.flat.change.j) → SlopedWallSystem.Reads E i J Λ n A s 𝒰 T (x • Λ.test E n (o • Λ.ray E n s ·)) τ →
    (∀ᶠ m in 𝒰, Y m ∈ Robustness.Link.monomials X ↑((Γ.D : ℝ)⁻¹ • (n m : ℝ) • Z)) →
    Rays.HasComparableRanks 𝒰 (fun m => Γ.order 𝒳 (am m) (Λ.k.mid (n m • (Λ.w i).K)) (Y m)) M C η θ' B ω θ α τ

def SlopedWallSystem.Decides (ι : Type) (𝒳 : Finset (ℝ × ℝ × ℝ)) (𝓑 : Set X.F) (w q : Deg H) (Z : ℕ → Deg H) (E J o M : ℕ) (δ x C η α : ℝ) (ω : ℝ → ℝ) : Prop :=
  ∀ᶠ γ : ℝ in 𝓝[>] 0, letI u := γ • FormsAsCovers.Tests.Space.polar H; ∀ᶠ i in atTop, ∃ s : ℕ → Deg Λ.H',
    (∀ ⦃n : ℕ → ℕ⦄, (∀ m, m < n m) → SlopedWallSystem.Bears E i 1 γ δ Λ n (fun m => w + (n m : ℝ) • Z i + u) (s <| n ·)) ∧
    ∀ (B) ⦃T⦄, Set.Infinite T → T ⊆ taken → ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ θ' in 𝓝[>] 0, ∃ y ≥ (0 : ℝ), ∃ 𝓛 : ι → _, (∀ l, Robustness.Compare.HasFraction T θ' (u + y • Z i) (𝓛 l)) ∧
      ∃ R, ∀ D, letI Γ : Plot ι X H := ⟨w, q, u, R, D, 𝓛, T, 𝓑⟩; Γ.IsFree (Z i) ∧ ((∀ t ∈ (Robustness.Exact.plan (d + 1)).steps, (⌊t * D⌋₊ / D : ℝ) = t) →
        ∀ ⦃n : ℕ → ℕ⦄, (∀ m, m < n m) → Λ.AgreesAlongRays Γ 𝒳 (Z i) E i J o M n (s <| n ·) x C η θ' B (ω B) θ α)

variable {P₀ : Type} [Divisors P₀] {d₀ : ℕ} {X₀ : Summit.Model P₀ d₀} {H₀ : (convex (P₀ × ℝ)).Convex} {ρ : P → P₀}

abbrev scaleOf (τ : ℕ → Transport.Test H₀) (z : Deg H₀) : Robustness.Scale ℕ H₀ :=
  { l := atTop, N i := i + 1, top := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop, 𝒵 i := {((i + 1 : ℝ) • z).1}, t := τ }

structure SlopedWallSystem.Based (f : X₀.Hom X (· ∘ ρ)) (dom : H₀.1 ∘ Prod.map ρ id ∈ Deg Λ.H') (F : Robustness.Factor X₀.line) (τ : Bool → ℕ → Transport.Test H₀) (c : Bool → ℝ) (Q h : Deg H₀)
    (Z z : ℕ → Deg H₀) (𝓣 : Finset ℚ) (J k e E : ℕ) (t : ℚ) (δ α r σ : ℝ) : Prop where
  pos : 0 < k ∧ 0 < (t : ℝ) ∧ 0 < e ∧ 0 < σ
  letters : F.letters ⊆ Set.range X₀.toLine.change.hom
  test (i : ℕ) {Y : X.line.Over} (V : Y.Cx Λ.H') : ((i + 1 : ℝ) • Λ.τ) V.obj.chi = ∑ b, c b * τ b i (V.obj.chi ∘ f.line.isPull.deg dom)
  nef : IsAmple (X₀.line.self.all.rich H₀) h ∧ Cvx Q
  each (l : ℕ) : Cvx (Z l) ∧ 0 ≤ (Z l).1 ∧ 0 ≤ (z l).1 ∧ IsLean (Z l).1 t (t / E * σ) ∧ In 1 (Z l) (z l)
  above (l : ℕ) : f.line.isPull.deg dom (z l) = (e : ℝ)⁻¹ • (Λ.w l).K ∧
    Cvx (f.line.isPull.deg dom (Z l) - (t : ℝ) • Λ.k.tips - (t : ℝ) • ((2 : ℝ) • Λ.k.up (Λ.F 1) + (E : ℝ)⁻¹ • Λ.Ω l))
  decided : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ l in atTop, ∀ (b) ⦃ω⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ᶠ θ in 𝓝[>] 0, Decided F (scaleOf (τ b) (z l)) (c • h) Q (Z l) J 𝓣 k δ θ α r ω

omit [NeZero d] [Fact (X.IsBig H.1)] in
theorem IsAbove.exists_above {H'} (k : IsAbove X H H') (large : ∃ δ > (0 : ℝ), δ • Grand.Limit.majorant ≤ H.1) {u : P × ℝ → ℝ} (c : Grand.Limit.IsConvex u) : ∃ C > (0 : ℝ), u ≤ C • H'.1 := by
  obtain ⟨⟨δ, δ0, l⟩, C, le⟩ := And.intro large (Divisors.exists_le c)
  refine ⟨max C 1 * (δ⁻¹ + 1), by positivity, fun x => (le_of_abs_le (le x)).trans (le_of_le_of_eq (mul_le_mul le_sup_left ?_ (Grand.Limit.majorant_pos x).le (by positivity)) (mul_assoc ..).symm)⟩
  have H0 := (mul_pos δ0 (Grand.Limit.majorant_pos x.1)).le.trans (l x.1)
  rw [add_one_mul]
  exact add_le_add ((le_inv_mul_iff₀ δ0).2 ((le_add_of_le_of_nonneg (l x.1) (abs_nonneg x.2)).trans (k.le x))) ((le_add_of_nonneg_left H0).trans (k.le x))

set_option maxHeartbeats 3200000 in
variable (d) in
theorem exists_decides (J : ℕ) : ∃ o M N₁ N₂ : ℕ, ∃ c ≥ (0 : ℝ), ∀ r > (0 : ℝ), ∀ᶠ C : ℝ in atTop, ∀ {P₀ P : Type} [Divisors P₀] [Divisors P] {d₀} {X₀ : Summit.Model P₀ d₀}
    {X : Summit.Model P d} {ρ} (f : X₀.Hom X (· ∘ ρ)) (J₀ R : ℕ) {𝓣 : Finset ℚ} {q₀ U₀}, d₀ ≤ d → 2 * (d₀ + 2) * stretch d ≤ R → (∀ t ∈ 𝓣, (t : ℝ) ∈ Set.Icc 0 1) →
    Robustness.Link.IsPoly X (U₀ ∘ ρ) → Robustness.Link.IsPoly X (q₀ - U₀ ∘ ρ) → (∃ (Y : X.Over) (T : Robustness.Link.ShiftRepresentation Y), ∀ q, T.op q ∈ Set.range Y.change.j) →
    ∃ (ι : Type) (_ : Finite ι), ∀ δ > 0, ∀ ε > 0, ∃ η > 0, ∃ ζ > (0 : ℝ), ∃ ω : ℝ → ℝ, (∀ B, 0 < ω B) ∧
    ∀ {H H₀} [Fact (X.IsBig H.1)] {y W U q : Deg H} {N S t' Θ 𝓦 K a σ'} (Λ : SlopedWallSystem (X := X) N y W t' Θ U 𝓦 K a σ' S) {k e E : ℕ} {dom F τ b Q h Z z t α σ 𝓑} {V : ℕ → Deg H},
      Λ.Based (H₀ := H₀) f dom F τ b Q h Z z 𝓣 J₀ k e E t δ α r σ → HasBase f F 𝓑 → (∃ δ > (0 : ℝ), δ • Grand.Limit.majorant ≤ H.1) →
      M ≤ N ∧ (E : ℝ) = R * k * t * e ∧ 2 * (σ + 1) ≤ ζ * E → ((k : ℝ) • Q).1 = U₀ ∘ Prod.fst ∧ U₀ ∘ ρ ≠ 0 ∧ q.1 = q₀ ∧ 0 ≤ q₀ ∧ Cvx ((R : ℝ) • q - U) →
      (∀ l, V l = (E / t : ℝ) • Λ.k.mid (f.line.isPull.deg dom (Z l)) ∧ ∀ a b c : ℝ, a • FormsAsCovers.Tests.Space.polar H + b • V l + c • q = 0 → a = 0 ∧ b = 0) →
      ∀ x, |x| ≤ 1 → Λ.Decides ι (coords d N₁ N₂) 𝓑 ((R : ℝ) • q) q V E J o M (σ + 1) x C η (c * (R * k * t * (∑ p, |b p|) * |α|) + ε) ω := by
  obtain ⟨o, M, N₁, N₂, c, c0, main⟩ := exists_comparableQuotients_bound d (Rays.opened d) J
  refine ⟨o, M + 1, N₁, N₂, c, c0, fun r r0 => (main r r0).mono fun C main P₀ P _ _ d₀ X₀ X ρ f J₀ R 𝓣 q₀ U₀ le large unit pU pq exists_shift_rep => ?_⟩
  obtain ⟨ι, _, main⟩ := main f Bool J₀ (W := (R : ℝ) • q₀) le unit (by simpa using poly_smul (poly_add pq pU) R.cast_nonneg) pU pq
  refine ⟨ι, ‹_›, fun δ δ0 ε ε0 => ?_⟩
  obtain ⟨η, η0, main⟩ := main δ δ0 ε ε0
  obtain ⟨ζ, main, ζ0, ζ1⟩ := (main.and (Ioc_mem_nhdsGT one_pos)).exists
  choose ω ω0 alike using main
  refine ⟨η, η0, ζ, ζ0, ω, ω0, ?_⟩
  intro H H₀ _ y W U q N S t' Θ 𝓦 K a σ' Λ k e E dom F τ b Q h Z z t α σ 𝓑 V based base major ⟨long, eE, slight⟩ ⟨eQ, ne, eq, q0, high⟩ free x x1
  clear main; subst eq
  let π := f.line.isPull.deg dom
  obtain ⟨k0, t0, e0, σ0⟩ := based.pos
  have s1 := one_le_stretch d; have s0 := stretch_pos d; have d0 := d₀.cast_nonneg (α := ℝ)
  have wide : 2 * (d₀ + 2 : ℝ) ≤ (stretch d)⁻¹ * R := (le_inv_mul_iff₀' s0).2 large
  have R1 : (1 : ℝ) ≤ R := by nlinarith only [large, s1, d0]
  have E0 : (0 : ℝ) < E := by rw [eE]; positivity
  have up {a} (c : Cvx a) : Cvx (π a) := f.line.isPull.convex c
  have poly {u} : Robustness.Link.IsPoly X u → Grand.Limit.IsConvex u := fun ⟨_, _, p, e⟩ => e ▸ X.isConvex p
  have cq : Cvx q := ((poly pq).add (poly pU)).congr fun _ => sub_add_cancel ..
  have rest : Cvx (Λ.k.up q - (k : ℝ) • π Q) := (Summit.Line.isConvex_fst (poly pq)).congr fun p => congrArg (q.1 p.1 - ·) (congrFun eQ (ρ p.1, p.2)).symm
  obtain ⟨u, s, s0', lean, middle, above, round⟩ := exists_lean Λ.k
  have am : IsAmple (X.line.self.all.rich Λ.H') u := add_sub_cancel (FormsAsCovers.Tests.Space.polar Λ.H') u ▸ (Robustness.ExactTestTheory.ample_polar (Y := X.line.self)).add round
  have mid : Λ.k.mid u = FormsAsCovers.Tests.Space.polar H ∧ Λ.k.mid Λ.k.tips = 0 ∧ ∀ a, Λ.k.mid (Λ.k.up a) = a := ⟨Subtype.ext middle, Subtype.ext (funext fun _ => abs_zero), fun _ => rfl⟩
  filter_upwards [eventually_times s one_pos, self_mem_nhdsWithin] with γ flat (γ0 : 0 < γ)
  obtain ⟨m, m0, -, room⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((am.smul (mul_pos (inv_pos.2 s0) γ0)).eventually ((2 * (d₀ + 2) * k : ℝ) • π h))).exists
  obtain ⟨c', decided, c'0, tiny⟩ := (based.decided.and (Ioc_mem_nhdsGT (inv_pos.2 m0))).exists
  filter_upwards [decided] with l decided
  obtain ⟨⟨cZ, Z0, z0, leanZ, small⟩, ⟨ez, ribs⟩, eV, free⟩ := And.intro (based.each l) (And.intro (based.above l) (free l))
  have cut : Cvx (π (Z l) - (t : ℝ) • Λ.k.tips) := (ribs.add ((((Λ.k.convex_up₂ (Λ.nef.2.1 1)).smul zero_le_two).add ((Λ.nef.2.2.1 l).smul (inv_pos.2 E0).le)).smul t0.le)).congr (sub_add_cancel ..)
  have leanπ : IsLean (π (Z l)).1 t (t / E * σ) := fun p => leanZ (ρ p.1, p.2)
  have u0 : 0 ≤ (γ • u).1 := smul_nonneg γ0.le (Λ.k.big.nonneg.trans above)
  let G : Fixed X Λ.H' ((R : ℝ) • q.1) (k * (t / E * σ)) := ⟨(R : ℝ) • Λ.k.up q, Λ.k.up q, γ • u, (k : ℝ) • π (Z l), Λ.k.tips, k * t, R, ⟨rfl, rfl⟩, am.smul γ0,
    ⟨γ, γ0, le_add_of_nonneg_of_le (smul_nonneg R.cast_nonneg fun _ => q0 _) (smul_le_smul_of_nonneg_left above γ0.le)⟩,
    ⟨γ * s, by positivity, .flat q.1, mul_zero γ ▸ lean.smul γ0.le, by push_cast; exact leanπ.smul k.cast_nonneg⟩,
    ⟨Λ.k.convex_up₂ cq, ((Λ.k.convex_up₂ cq).smul (show 0 ≤ (stretch d)⁻¹ * R - 1 by linarith only [wide, d0])).congr, (cut.smul k.cast_nonneg).congr (by push_cast; module)⟩,
    (Λ.k.exists_above major ((up cZ).smul k.cast_nonneg)).imp fun _ => .imp_right (⟨smul_nonneg k.cast_nonneg fun _ => Z0 _, ·⟩),
    ⟨by push_cast; positivity, by positivity⟩, Λ.k.big, let ⟨_, z, l⟩ := Λ.k.exists_above major X.line.isBig_first.convex; ⟨_, inv_pos.2 z, (inv_smul_le_iff_of_pos z).2 l⟩⟩
  let μ : Middle H Λ.H' := ⟨Λ.k.mid, fun _ => rfl, Λ.k.polar⟩
  have eZ : μ.μ G.Z = (R * e : ℝ)⁻¹ • V l := by rw [eV, smul_smul]; exact (map_smul ..).trans (congrArg (· • _) (by rw [eE]; field_simp))
  have eu : μ.μ G.u = γ • FormsAsCovers.Tests.Space.polar H := (map_smul ..).trans (congrArg _ mid.1)
  have ew : μ.μ G.w = (R : ℝ) • q ∧ μ.μ G.q = q := ⟨rfl, rfl⟩
  have decisive : Decisive f dom μ G F 𝓑 (scaleOf (τ true) (z l)) τ (c' • h) Q (Z l) (fun i => (i + 1 : ℝ) • z l) J₀ 𝓣 k δ α r := by
    refine ⟨decided, base, based.letters, ⟨based.nef.1.smul c'0, based.nef.2, cZ⟩, fun zero => ne (funext fun p => (congrFun eQ (ρ p, 0)).symm.trans (mul_eq_zero_of_right _ congr($(zero).1 (p, 0)))),
      u0, ⟨mod_cast k0, rfl⟩, large, ?_, .of_forall fun i => ⟨⟨i + 1, by simp⟩, rfl, smul_nonneg (by positivity) z0, ?_⟩, atTop_neBot, ?_, exists_shift_rep⟩
    · exact ((((Λ.k.convex_up₂ cq).smul (sub_nonneg.2 wide)).add (rest.smul (show (0 : ℝ) ≤ 2 * (d₀ + 2) by positivity))).add (((show Cvx (m • ((stretch d)⁻¹ * γ) • u - (2 * (d₀ + 2) * k : ℝ) • π h) from room).smul (inv_pos.2 m0).le).add
        (((up based.nef.1.nef).smul (show (0 : ℝ) ≤ 2 * (d₀ + 2) * k by positivity)).smul (sub_nonneg.2 tiny)))).congr (by
          simp only [G, π, map_add, _root_.map_smul, smul_sub m⁻¹, inv_smul_smul₀ m0.ne']; module)
    · have N0 := (i.cast_add_one_pos (α := ℝ)).le; have more := (cZ.smul (sub_nonneg.2 (Nat.one_le_cast.2 k0))).smul N0
      exact ⟨(more.add (small.1.smul N0)).congr, (more.add (small.2.smul N0)).congr⟩
    simp only [eZ, eu, ew, Submodule.mem_span_triple, not_exists]
    exact ⟨fun a b c e' => γ0.ne' (free γ (-(a * (R * e : ℝ)⁻¹)) (-(b * R + c)) (by rw [← e']; module)).1,
      fun a b c e' => (show 0 < (R * e : ℝ)⁻¹ by positivity).ne' (free (-(a * γ)) _ (-(b * R + c)) (by rw [← e']; module)).2⟩
  have V0 : 0 ≤ (V l).1 := eV ▸ smul_nonneg (div_pos E0 t0).le fun _ => Z0 _
  have bears ⦃n : ℕ → ℕ⦄ (late : ∀ m, m < n m) : SlopedWallSystem.Bears E l 1 γ (σ + 1) Λ n (fun m => (R : ℝ) • q + (n m : ℝ) • V l + γ • FormsAsCovers.Tests.Space.polar H)
      fun m => G.w + G.u + (n m * (E / t) : ℝ) • (π (Z l) - (t : ℝ) • Λ.k.tips) := by
    refine ⟨⟨γ0, by positivity⟩, late, fun m => ?_, fun m => ?_, fun m => by simp only [G, π, map_add, map_sub, _root_.map_smul, mid, eV]; module,
      γ, γ0, fun m => le_add_of_nonneg_left (add_nonneg (smul_nonneg R.cast_nonneg q0) (smul_nonneg (n m).cast_nonneg V0))⟩
    · exact (((Λ.k.convex_up₂ high).add (round.smul γ0.le)).add (ribs.smul (show (0 : ℝ) ≤ n m * (E / t) by positivity))).congr (by
        simp only [G, π, Ribs.least, map_sub, _root_.map_smul]; match_scalars <;> field_simp)
    refine (((IsLean.flat ((R : ℝ) • q.1)).add (lean.smul γ0.le)).add (IsLean.smul (u := (π (Z l) - (t : ℝ) • Λ.k.tips).1) (t := 0) (δ := t / E * σ)
      (fun p => by obtain ⟨_, _⟩ := leanπ p; constructor <;> simp <;> linarith) (by positivity))).mono (by simp) ?_
    linarith only [flat, Nat.one_le_cast (α := ℝ).2 (Nat.one_le_of_lt (late m)), show n m * (E / t) * (t / E * σ) = (n m * σ : ℝ) by field_simp]
  refine ⟨fun n => G.w + G.u + (n * (E / t) : ℝ) • (π (Z l) - (t : ℝ) • Λ.k.tips), bears, fun B T inf sub => ?_⟩
  refine (alike B (fun p => x * (R * k * t) * b p) (fun i : ℕ => (x * (R * k * t)) • (i + 1 : ℝ) • Λ.τ) decisive ⟨eQ, rfl⟩
    (le_of_eq_of_le (by simp only [G]; push_cast; ring) (mul_le_mul_of_nonneg_right ((div_le_iff₀ E0).2 (show σ ≤ _ by linarith only [slight, σ0])) G.pos.1.le)) ⟨inf, sub⟩
    fun i _ V _ => by rw [LinearMap.smul_apply, based.test, Finset.smul_sum]; simp only [smul_eq_mul, mul_assoc]).mono fun θ near => near.mono fun θ' ⟨y, y0, 𝓛, fractions, aims⟩ => ?_
  have plot (D) : G.plot μ D 𝓛 T 𝓑 = ⟨(R : ℝ) • q, q, γ • FormsAsCovers.Tests.Space.polar H, R, D, 𝓛, T, 𝓑⟩ := by rw [← eu]; rfl
  simp only [plot] at aims
  refine ⟨y * (R * e : ℝ)⁻¹, by positivity, 𝓛, by rwa [mul_smul, ← eZ, ← eu], R, fun D => ⟨?_, fun whole n late 𝒰 𝕋 rotors τ' Y ample top grounded reads units => ?_⟩⟩
  · have p : (R * e : ℝ) ≠ 0 := by positivity
    simpa only [eZ, smul_inv_smul₀ p] using (aims D).1.smul p
  have count (m) : ((e * n m - 1 : ℕ) + 1 : ℝ) = e * n m := mod_cast Nat.sub_add_cancel (Nat.mul_pos e0 (Nat.zero_lt_of_lt (late m)))
  have pos : 0 < N ∧ 0 < E := ⟨by omega, mod_cast E0⟩
  have key := (aims D).2 whole (v := (e * n · - 1)) (e := (n · • (Λ.w l).K)) (Y := Y) (fun m => (bears late).linePolarisation pos ⟨slight, ζ1⟩ m rfl) rotors ample (Nat.le_of_succ_le long)
    ((tendsto_atTop_mono (fun m => Nat.le_sub_one_of_lt ((late m).trans_le (Nat.le_mul_of_pos_left _ e0))) tendsto_id).mono_left top) (fun m => ⟨(bears late).ample E m, grounded m⟩) reads.2 <|
    units.mono fun m unit => by
      refine ⟨⟨?_, ?_, fun χ => ?_⟩, ?_, (bears late).small E m, ?_⟩ <;> simp only [count]
      · simp only [Ribs.ray, G, eE]; match_scalars <;> field_simp; ring
      · rw [_root_.map_smul, ez, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ]; congr 1; field_simp
      · have key (v : ℝ) : x * (E * n m * v) = x * (R * k * t) * (e * n m * v) := by rw [eE]; ring
        exact key _
      · change _ ≤ (((3 * N * (E * n m)).toPNat' : ℕ) : ℝ)
        rw [(bears late).circle pos]
        exact le_of_eq_of_le (by simp only [G]; push_cast; rw [eE]; ring) (Nat.cast_le.2 (Nat.le_mul_of_pos_left (E * n m) (by omega)))
      rwa [eZ, smul_smul (G.R * _ : ℝ), show G.R * (e * n m) * (R * e : ℝ)⁻¹ = n m by simp only [G]; field_simp]
  refine fun V m h => (key.mono M.le_succ le_rfl V m h).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ c0) le_rfl)
  simp only [abs_mul, ← Finset.mul_sum, Nat.abs_cast, abs_of_pos t0]
  exact (mul_le_mul_of_nonneg_left (le_abs_self α) (by positivity)).trans (by grw [x1, one_mul])

end FormsAsCovers.Summit.Prime.Strong
