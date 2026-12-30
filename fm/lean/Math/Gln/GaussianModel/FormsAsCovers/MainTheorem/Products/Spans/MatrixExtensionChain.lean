import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.OrdinaryConstructions.RealStepChain
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.WongExtensions

namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing ZeroObject FormsAsCovers.Hall FormsAsCovers.Hall.Angles FormsAsCovers.Hall.Angles.Regular FormsAsCovers.Hall.Angles.Ordinary
open FormsAsCovers.Hall.Angles.Ordinary renaming Action → Acts
variable {r : ℕ} {𝒮 : Stock}

structure Seeds (𝒮 : Stock) where
  Fits : Datum → Prop
  P : Datum → ℕ → MorphismProperty 𝒮.𝒞
  closed (d : Datum) : Spans.IsClosed (P d)
  seed (d : Datum) : Fits d → ∃ n > 0, ∃ x : pow (pow (𝒮.O 0) n) d.a ⟶ pow (pow (𝒮.O d.η) n) d.b, P d n x

inductive Seeds.Made (S : Seeds 𝒮) : ℕ → List (Arrow 𝒮.𝒞) → ℝ → Prop
  | nil : S.Made 0 [] 1
  | cons {l V N d n x} : S.Made l V N → S.Fits d → S.P d n x.hom → S.Made (l + 1) (x :: V) (N * n * (d.η * d.b))

private structure Probe (r : ℕ) (𝒮 : Stock) (d : Datum) where
  s : Setting r
  α : Acts 𝒮 s
  (σ τ : Stability s.D)
  is : d.IsDatumFor σ τ
  (θ v : ℝ)
  X : s.D
  hall (n : ℕ) {N : s.D} (g : N ⟶ pow X n) : d.a * (σ.rankFn θ).r g ≤ d.b * (σ.rankFn θ).r ((s.T d.η).map g) + n * v

variable (r) in
theorem Seeds.exists_matrix (S : Seeds 𝒮) (d : Datum) (ok : S.Fits d) {ε : ℝ} (pos : 0 < ε) : ∃ x, IsBasic 𝒮 x ∧ ∃ n > (0 : ℕ), S.P d n x.hom ∧
    ∀ (s : Setting r) (α : Acts 𝒮 s) X,
    (∀ t : s.D → ℝ, TriAdditive t → t (α.cone X x) = n * (d.b * t ((s.T d.η).obj X) - d.a * t X)) ∧ ∀ σ τ, d.IsDatumFor σ τ →
      σ.mass (α.cone X x) ≤ n * ((d.a + 2 * d.b) * d.C) * τ.mass X ∧ ∀ θ,
        (τ.above θ X → σ.above (θ - π) (α.cone X x)) ∧ (τ.below θ X → σ.below (θ + π) (α.cone X x)) ∧
        σ.rk (θ - π) (α.cone X x) ≤ n * ((d.a + 2 * d.b) * d.C) * (τ.mass (τ.lo (θ - π / 2) X) + ε * τ.mass X) ∧
        σ.rk θ (α.cone X x) ≤ n * ((d.a + 2 * d.b) * d.C) * (τ.mass (τ.hi (θ - π / 2) X) + ε * τ.mass X) := by
  obtain ⟨η0, -, C0⟩ := d.pos
  obtain ⟨n, n0, x, hx, generic⟩ := Spans.exists_uniform (ι := Probe r 𝒮 d) (D := (·.s.D)) (Φ := fun i => i.α.on i.X) (F := fun i => i.σ.rankFn i.θ) (X := 𝒮.O 0) (Y := 𝒮.O d.η)
    (·.σ.isNorm) d.a d.b (S.closed d) (S.seed d ok) (v := (·.v)) (s := fun i => (d.a + 2 * d.b) * d.C * i.τ.mass i.X) (fun i => by rw [dim_rankFn]; exact i.σ.rk_le_mass ..)
    (fun i => by rw [i.σ.mass_iso (i.α.unit _), i.σ.mass_iso (i.α.twist ..)]; grw [i.is.step.mass, i.is.le]; linarith)
    (fun i => by simpa using i.hall 1 (0 : i.X ⟶ _)) (fun δ' δ0 => by
      obtain ⟨δ, δ1, less⟩ := exists_pos_mul_lt δ0 d.a
      obtain ⟨e, e0, small⟩ := exists_pos_mul_lt δ1 d.C
      obtain ⟨w, w0, w1⟩ := exists_pos_rat_lt e0
      refine ⟨_, fun n => (exists_diagonal r (𝒮.sec d.η w) n).imp fun z h i N g => ?_⟩
      obtain ⟨u, f, h⟩ := h i.s i.α i.X
      obtain ⟨M, g', l, l'⟩ := i.α.grows (δ := δ) i.is.speed C0 η0 w0 (by grw [w1, small]) i.θ (g ≫ u.hom)
      rw [RankFn.comp_iso] at l
      grw [RankFn.le_of_left _ (f := biproduct.desc fun l => g ≫ (i.α.on i.X).map (z l)) (g := biproduct.desc _) f (by ext; simp [h])] at l'
      grw [l, mul_add, i.hall n g', l', ← less.le, mul_assoc]; simp) pos
  refine ⟨.mk x, ⟨_, η0, _, _, _, rfl, rfl⟩, n, n0, hx, fun s α X => ?_⟩
  have e₀ : (α.on X).obj (pow (𝒮.O 0) n) ≅ pow X n := powMap .. ≪≫ powIso (α.unit X) n
  have e₁ := powMap (α.on X) _ d.a ≪≫ powIso e₀ d.a
  have e₂ := powMap (α.on X) _ d.b ≪≫ powIso (powMap (α.on X) _ n ≪≫ powIso (α.twist d.η X) n ≪≫ (powMap (s.T d.η) X n).symm) d.b
  obtain ⟨q, T⟩ : ∃ q : _ ⟶ α.cone X (.mk x), IsTri ((α.on X).map x) q := (IsTri.cone _).choose_spec
  replace T : IsTri (e₁.inv ≫ (α.on X).map x ≫ e₂.hom) (e₂.inv ≫ q) := T.of_iso e₁ e₂ (.refl _)
  refine ⟨fun t add => ?_, fun σ τ is => ⟨?_, fun θ => ⟨fun u => ?_, fun l => ?_, ?_, ?_⟩⟩⟩
  · have := add T.isExt
    simp only [additive_pow add, add.iso (powMap (s.T d.η) X n)] at this; linarith
  · grw [σ.isNorm.le₃ T.isExt, norm_pow σ.isNorm _ d.a, norm_pow σ.isNorm _ d.b, is.step.mass, norm_pow σ.isNorm, is.le]; linarith
  · replace u := is.step.above (cuts_pow u.cuts n).2
    exact T.isExt.above₃ (cuts_pow u.cuts d.a).2 ((cuts_pow (is.step.turns.above u).cuts d.b).2.mono (by linarith [two_le_pi]))
  · replace l : σ.below _ (pow X n) := is.step.upper (cuts_pow l.cuts n).1
    exact T.isExt.below₃ (cuts_pow l.cuts d.a).1 (cuts_pow (is.step.up l).cuts d.b).1
  · have k := generic ⟨s, α, σ, τ, is, θ, d.a * (d.C * τ.mass (τ.lo (θ - π / 2) X)), X, fun n _ g => by grw [is.step.low g, is.le, (mass_cut_pow ..).1]; linarith⟩
    simp only [dim_rankFn, σ.rk_iso (α.unit X)] at k
    grw [is.step.rk_low T, RankFn.iso_comp, RankFn.comp_iso, rk_pow, is.le, (mass_cut_pow ..).1]; linarith
  · have e (n) := (σ.rk_iso (θ := θ) (powMap (s.T d.η) X n)).trans (rk_pow ..)
    have k := generic ⟨s, α, σ, τ, is, θ, d.a * σ.rk θ X - d.b * σ.rk θ ((s.T d.η).obj X) + 2 * d.b * (d.C * τ.mass (τ.hi (θ - π / 2) X)), X,
      fun n _ g => by grw [is.step.high g, e, rk_pow, is.le, (mass_cut_pow ..).2]; linarith⟩
    simp only [dim_rankFn, σ.rk_iso (α.unit X)] at k
    grw [is.step.rk_high T, RankFn.iso_comp, RankFn.comp_iso, e, is.le, (mass_cut_pow ..).2]; linarith

variable (r) in
theorem Seeds.exists_construction (S : Seeds 𝒮) (l : List Datum) (ok : ∀ d ∈ l, S.Fits d) :
    ∀ φ ψ R, ψ < φ → ∃ C ≥ 0, ∀ ε > 0, ∃ V : Construction 𝒮, ∃ N > (0 : ℝ), S.Made l.length V.1 N ∧ ∀ (s : Setting r) (α : Acts 𝒮 s) X,
    (∀ z : CentralCharge r, z (s.χ (α.apply V X)) = N * fold l z (s.χ X)) ∧ ∀ σ τ, Chain l σ τ →
      (τ.above (-R) X → σ.mass (σ.lo (-φ) (α.apply V X)) ≤ N * (C * τ.mass (τ.lo (-ψ) X) + ε * τ.mass X)) ∧
      (τ.below R X → σ.mass (σ.hi φ (α.apply V X)) ≤ N * (C * τ.mass (τ.hi ψ X) + ε * τ.mass X)) := by
  induction l with intro φ ψ R lt
  | nil =>
    refine ⟨1, zero_le_one, fun ε pos => ⟨⟨[], by simp⟩, 1, one_pos, .nil, fun s α X => ⟨by simp [Action.apply, fold], ?_⟩⟩⟩
    rintro σ _ ⟨⟩; simp only [one_mul]
    have p := mul_nonneg pos.le (σ.mass_nonneg X)
    exact ⟨fun _ => le_add_of_le_of_nonneg (σ.monotone_mass_lo X (by angles)) p, fun _ => le_add_of_le_of_nonneg (σ.antitone_mass_hi X lt.le) p⟩
  | cons d l ih =>
  have := two_le_pi
  obtain ⟨η0, b0, D0⟩ := d.pos
  obtain ⟨χ, lt, lt'⟩ := exists_between lt
  obtain ⟨C, C0, ih⟩ := ih (fun _ m => ok _ (.tail _ m)) φ χ (R + π) lt'
  obtain ⟨δ, δ0, _, _⟩ : ∃ δ > 0, δ ≤ χ - ψ ∧ δ ≤ 1 := ⟨_, lt_min (sub_pos.2 lt) one_pos, min_le_left .., min_le_right ..⟩
  obtain ⟨Θ₁, c₁, p₁, k₁⟩ := exists_ranks r (-(R + π)) (-χ) (Iic (-ψ - π / 2)) fun t ⟨_, _⟩ => ⟨t + δ - π / 2, mem_Iic.2 (by angles), abs_lt.2 ⟨by angles, by angles⟩⟩
  obtain ⟨Θ₂, c₂, p₂, k₂⟩ := exists_ranks r χ (R + π) (Ici (ψ + π / 2)) fun t ⟨_, _⟩ => ⟨t - δ + π / 2, mem_Ici.2 (by angles), abs_lt.2 ⟨by angles, by angles⟩⟩
  refine ⟨C * max c₁ c₂ * ((d.a + 2 * d.b) * d.C) / (d.η * d.b), by positivity, fun ε pos => ?_⟩
  obtain ⟨ζ, ζ0, small⟩ := exists_pos_mul_lt pos ((C * max c₁ c₂ + 1) * ((d.a + 2 * d.b) * d.C) / (d.η * d.b))
  obtain ⟨V, N, N0, made, ih⟩ := ih ζ ζ0
  obtain ⟨x, basic, n, n0, hx, h⟩ := S.exists_matrix r d (ok _ (.head _)) ζ0
  refine ⟨⟨x :: V.1, List.forall_mem_cons.2 ⟨basic, V.2⟩⟩, N * n * (d.η * d.b), by positivity, made.cons (ok _ (.head _)) hx, fun s α X => ?_⟩
  obtain ⟨cl, h⟩ := h s α X
  obtain ⟨cl', ih⟩ := ih s α (α.cone X x)
  refine ⟨fun z => (cl' z).trans ?_, fun σ τ ⟨ρ, chain, is⟩ => ?_⟩
  · rw [show s.χ (α.cone X x) = (n : ℝ) • ((d.b : ℝ) • s.χ ((s.T d.η).obj X) - (d.a : ℝ) • s.χ X) from funext fun k => cl (s.χ · k) fun _ _ _ t => congrFun (s.additive t) k,
      s.χ_twist, d.eq]
    simp [fold, step_apply, move]; ring
  obtain ⟨mass, h⟩ := h ρ τ is
  have m0 := τ.mass_nonneg X
  constructor <;> intro b
  · replace b := ((h _).1 b).mono (θ := -(R + π))
    have m := k₁ _ (n * ((d.a + 2 * d.b) * d.C) * (τ.mass (τ.lo (-ψ) X) + ζ * τ.mass X)) (b.between_lo (-χ)) fun θ _ => by
      have := (h (θ + π)).2.2.1; rw [add_sub_cancel_right] at this
      grw [ρ.rk_lo_le, this]; gcongr; exact τ.monotone_mass_lo X (by linarith [mem_Iic.1 θ.2])
    refine ((ih σ ρ chain).1 b).trans ?_
    have := τ.mass_nonneg (τ.lo (-ψ) X)
    grw [le_max_left c₁ c₂] at m; grw [m, mass, ← small.le]; exact le_of_eq (by field_simp; ring)
  · replace b := (h _).2.1 b
    have m := k₂ _ (n * ((d.a + 2 * d.b) * d.C) * (τ.mass (τ.hi ψ X) + ζ * τ.mass X)) (b.between_hi χ) fun θ _ => by
      grw [ρ.rk_hi_le, (h θ).2.2.2]; gcongr; exact τ.antitone_mass_hi X (by linarith [mem_Ici.1 θ.2])
    refine ((ih σ ρ chain).2 b).trans ?_
    have := τ.mass_nonneg (τ.hi ψ X)
    grw [le_max_right c₁ c₂] at m; grw [m, mass, ← small.le]; exact le_of_eq (by field_simp; ring)

end FormsAsCovers.Summit.Products.Spans
