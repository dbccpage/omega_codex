import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.Square.Main

noncomputable section
namespace FormsAsCovers.Blur.Skoda
open Grand GaussianFoundations.Laurent QuaternionForms Filter Topology MeasureTheory Diagonal
open GaussianFoundations GaussianFoundations.Galois
open Grand.Variety (late)

variable {L : GaussianFoundations.Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {𝓖 : Setting L n} {𝔞 𝔟 : ℝ → ℝ × ℝ → Set S.R} {D : ℝ × ℝ} {b : S.R} {ε : ℝ}

variable (S) in
structure IsMonomial (b : S.R) : Prop where
  unit : IsUnit b
  scalar (g : 𝔖) : g • b = b
  root {k : ℕ} : k ≠ 0 → UltraPower.map late (S.root k) b ^ k = b

theorem IsMonomial.term (m : IsMonomial S b) (fr) {k : ℕ} (z : k ≠ 0) : S.term fr b 1 k = b := by
  have e {l c} (p : IsPow (UltraPower.map late (S.root k) b) l c) : c = UltraPower.map late (S.root k) b ^ l := by
    induction p with
    | zero => simp
    | succ _ _ _ e => rw [e, ← map_smul, m.scalar, pow_succ]
  rw [Square.term, e (isPow_tensorPower ..), one_mul, Nat.floor_natCast, m.root z]

theorem Decides.monomial (h : Decides S 𝓖) (f : IsFiltration S 𝔞) (p : 0 < D.1) (q : 0 < D.2) (unit : ∃ σ ∈ 𝔞 1 D, IsUnit σ) (mem : b ∈ S.sec D) (m : IsMonomial S b)
    (ex : Exceeds S 𝓖 𝔞 D b) (e : 0 < ε) (D') : S.G (S.im (S.theta (ε • D) * b) D') (⨆ f ∈ 𝔞 (1 - ε) ((1 + ε) • D), S.im f D') = 0 :=
  tendsto_nhds_unique (tendsto_nhds_of_eventually_eq ((eventually_ne_atTop 0).mono fun _ z => by rw [m.term _ z])) (h 𝔞 f D p q unit b mem m.unit ex ε e D' default)

variable (𝔞 𝔟) in
def join (θ : ℝ) (D : ℝ × ℝ) : Set S.R := {f | ∃ a b, θ ≤ a + b ∧ f ∈ 𝔞 a D ∧ f ∈ 𝔟 b D}

theorem IsFiltration.join (f : IsFiltration S 𝔞) (g : IsFiltration S 𝔟) : IsFiltration S (join 𝔞 𝔟) where
  le _ _ _ := fun ⟨_, _, _, m, _⟩ => f.le _ _ m
  zero _ _ m := ⟨0, 0, by simp, f.zero _ m, g.zero _ m⟩
  anti _ l _ := fun ⟨a, b, k, m⟩ => ⟨a, b, l.trans k, m⟩
  mul := fun ⟨_, _, _, x, y⟩ ⟨_, _, _, x', y'⟩ => ⟨_, _, by linarith, f.mul x x', g.mul y y'⟩
  root z := fun ⟨_, _, l, x, y⟩ => ⟨_, _, by grw [l, mul_add], f.root z x, g.root z y⟩

theorem Decides.sum (h : Decides S 𝓖) (f : IsFiltration S 𝔞) (g : IsFiltration S 𝔟) (p : 0 < D.1) (q : 0 < D.2) (unit : ∃ σ ∈ 𝔞 1 D, IsUnit σ) (mem : b ∈ S.sec D)
    (m : IsMonomial S b) (ex : ∀ (P : Places S 𝓖) w, Measurable w → P.Below w 𝔞 D → P.Below w 𝔟 D → ∀ᵐ x ∂P.μ, w x ≤ QuaternionForms.mean (P.val x (S.theta (-D) * b)))
    (e : 0 < ε) (D') : S.G (S.im (S.theta (ε • D) * b) D') (⨆ f ∈ 𝔞 ((1 - ε) / 2) ((1 + ε) • D) ∪ 𝔟 ((1 - ε) / 2) ((1 + ε) • D), S.im f D') = 0 := by
  have left {θ D s} (m : s ∈ 𝔞 θ D) : s ∈ join 𝔞 𝔟 θ D := ⟨θ, 0, by simp, m, g.zero _ (f.le _ _ m)⟩
  refine bot_unique ((S.G.anti_right (biSup_mono fun s ⟨a, b, l, x, y⟩ => ?_)).trans (h.monomial (f.join g) p q (unit.imp fun _ => .imp_left left) mem m
    (fun P w k l => ex P w k (fun θ o s m => l θ o s (left m)) fun θ o s m => l θ o s ⟨0, θ, by simp, f.zero _ (g.le _ _ m), m⟩) e D').le)
  exact (le_total b a).imp (fun _ => f.anti _ (by linarith) x) fun _ => g.anti _ (by linarith) y

end FormsAsCovers.Blur.Skoda
