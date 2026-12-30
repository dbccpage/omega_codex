import Gln.GaussianModel.TensorProducts.Polarisation.QuadraticErrorBoundsCost.Basic

noncomputable section
namespace GaussianTensorProducts.Polar.IsPolarisationBoundedCost
open Grand.Limit Real Finset

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R t : ι → ℝ} {y : ι → Cls P} {G : ι → Set P} {B H K : ι → P → ℝ}

theorem size_gauge (b : Bounded R fun i => exp |t i|) : BoundedSize R fun i (p : P) => majorant (flow (t i) p) := by
  obtain ⟨C, h⟩ := majorant_flow P
  refine ⟨_, (Bounded.const |C|).mul (b.rpow (abs_nonneg C)), fun i p => ?_⟩
  have := majorant_pos p
  grw [norm_of_nonneg (majorant_pos _).le, h, ← exp_mul, mul_comm |t i|]
  gcongr <;> exact le_abs_self C

theorem vol_gauge (t : ℝ) : vol (fun p : P => majorant (flow t p)) = exp (-(half n * t)) * vol (majorant (P := P)) := by
  have := deg_flow t (prod_mem_grade (s := (univ : Finset (Fin (2 * half n)))) fun _ _ => (isConvex_majorant (P := P)).isDivisor)
  rw [prod_const, card_fin, map_pow, IsMap.pull_cl] at this
  rw [vol, this, Complex.re_ofReal_mul, vol]

theorem replace (e : Err R G B y) (k : Kills R G B fun i p => H i p - K i p) (a : Normed R H) (b : Normed R K) (j : ℕ) :
    IsNegligibleClass R fun i => y i * cl (H i) ^ j - y i * cl (K i) ^ j := by
  induction j with
  | zero => exact .of_eq (by simp)
  | succ j ih => exact ((ih.mul (.cl a)).add ((k.err e).mul ((Bdd.cl b).pow j))).congr fun i => by rw [cl_sub]; ring

theorem exists_le {κ : Type} (e : κ → ι) {x y : κ → Cls P} (h : IsNegligibleClass (fun k => R (e k)) fun k => x k - y k) :
    ∃ δ : ι → ℝ, Negligible R δ ∧ (∀ i, 0 < δ i) ∧ ∀ k, (deg (x k)).re ≤ (deg (y k)).re + δ (e k) :=
  let ⟨δ, d, z, l⟩ := h.deg.exists_uniform e; ⟨δ, d, z, fun k => by simpa [add_comm] using (Complex.re_le_norm _).trans (l k)⟩

theorem of_errors {𝒯 : Theory R P} {δ k ε : ι → ℝ} {F : ι → Set ((P → ℝ) × (P → ℝ))} (d : Negligible R δ) (bt : Bounded R fun i => exp |t i|) (bk : Bounded R k)
    (be : Bounded R ε) (pos : ∀ i, 0 ≤ ε i) (pos' : ∀ i, 0 ≤ k i) (cH : ∀ i, IsConvex (H i)) (sH : BoundedSize R H)
    (flat : (𝒯.full.comp (Sigma.fst (β := fun i => F i))).IsFlat (·.2.1.1) (·.2.1.2)) (lB : ∀ i p, B i p ≤ ε i * majorant (flow (t i) p))
    (lF : ∀ i, ∀ f ∈ F i, ∀ p, f.2 p ≤ k i * majorant (flow (t i) p)) (cK : ∀ i, IsConvex (K i)) (lK : ∀ i p, |K i p| ≤ k i * majorant (flow (t i) p))
    (kills : Kills R 𝒯.good B fun i p => H i p - K i p) : ∃ η : ι → ℝ, Negligible R η ∧ (∀ i, 0 ≤ η i) ∧ ∀ i, ∀ x ∈ errors (H i) (B i) (𝒯.good i) (δ i) (F i),
    IsPolarisationBoundedCost (H i) (const P * (ε i * k i * k i ^ (half n - 1) * k i ^ (half n - 1) * (exp (-(half n * t i)) * vol (majorant (P := P))) + η i)) x := by
  have nH := Normed.of_convex cH sH
  have nK : Normed R K := .of_convex cK (((size_gauge bt).mul bk).of_le fun i p => (lK i p).trans (le_abs_self _))
  let κ := Σ i, {V // (∀ p, 0 ≤ V p) ∧ Dominates (H i) V ∧ ∀ p, V p ≤ B i p}
  have abs (x : κ) (p) : |x.2.1 p| ≤ B x.1 p := (abs_of_nonneg (x.2.2.1 p)).trans_le (x.2.2.2.2 p)
  have under : Under (fun x : κ => R x.1) (·.2.1) (B ·.1) := .of_le abs
  have nV : Normed (fun x : κ => R x.1) (·.2.1) := ((Normed.of_convex (fun x : κ => x.2.2.2.1.1) ((sH.comp _).add
    ((((size_gauge bt).mul be).comp fun x : κ => x.1).of_le fun x p => ((abs x p).trans (lB ..)).trans (le_abs_self _)))).sub (nH.comp _)).congr (by simp)
  let ν := {x : κ // ∀ p ∈ 𝒯.good x.1, x.2.1 p ≤ δ x.1 * majorant p}
  have e : Err (fun x : ν => R x.1.1) (𝒯.good ·.1.1) (B ·.1.1) fun x => cl x.1.2.1 :=
    .idle (nV.comp fun x : ν => x.1) (under.comp _) ⟨_, d.comp _, fun x p m => (abs_of_nonneg (x.1.2.2.1 p)).trans_le (x.2 p m)⟩
  obtain ⟨η, a, z, idle⟩ := exists_le (R := R) (fun x : ν => x.1.1) (replace e (kills.comp _) (nH.comp _) (nK.comp _) (1 + (half n - 1) + (half n - 1)))
  let μ := Σ x : κ, {f : F x.1 // ∀ p ∈ 𝒯.good x.1, x.2.1 p ≤ |f.1.1 p| + δ x.1 * majorant p}
  have f := (flat.comp fun x : μ => ⟨x.1.1, x.2.1⟩).mono (V := (·.1.2.1)) ⟨_, _, .const 1, d.comp fun x : μ => x.1.1, fun x p m => by
    rw [one_mul]; exact (abs_of_nonneg (x.1.2.2.1 p)).trans_le (x.2.2 p m)⟩
  obtain ⟨η', a', z', flat'⟩ := exists_le (R := R) (fun x : μ => x.1.1) <|
    replace (.flat (nV.comp fun x : μ => x.1) (under.comp _) f) (kills.comp fun x : μ => x.1.1) (nH.comp _) (nK.comp _) (half n - 1 + (half n - 1))
  simp only [pow_add, pow_one, ← mul_assoc] at idle flat'
  refine ⟨_, a.add a', fun i => (add_pos (z i) (z' i)).le, fun i _ ⟨V, x, head, le, h⟩ => ?_⟩
  have bound {Y} (c : IsConvex Y) (l) := vol_gauge (P := P) (t i) ▸ deg_le ((isMap_flow P (t i)).convex isConvex_majorant) ⟨_, head.2⟩ c (cK i) (cK i) (pos i) (pos' i)
    (pos' i) (pos' i) (fun p => (le p).trans (lB i p)) l (le_of_abs_le <| lK i ·) (le_of_abs_le <| lK i ·)
  obtain ⟨l, rfl⟩ | ⟨f, m, b, l, rfl⟩ := h
  · exact (plain head).le (mul_le_mul_of_nonneg_left ((idle ⟨⟨i, V, head.1, head.2, le⟩, l⟩).trans
      (add_le_add (bound (cK i) (le_of_abs_le <| lK i ·)) (le_add_of_nonneg_right (z' i).le))) (const_pos P).le)
  have c := flat.convex ⟨i, f, m⟩
  exact (term head (by simpa using IsConvex.zero) c b).le (mul_le_mul_of_nonneg_left ((flat' ⟨⟨i, V, head.1, head.2, le⟩, ⟨f, m⟩, l⟩).trans
    (add_le_add (bound c (lF i f m)) (le_add_of_nonneg_left (z i).le))) (const_pos P).le)

variable (P) in
def growth (k : ℝ) : ℝ :=
  big k ^ 2 * big k ^ (power P + 3) * const P * (big k ^ 3 * (big k ^ 3) ^ (half n - 1) * (big k ^ 3) ^ (half n - 1) * vol (majorant (P := P)))

theorem price_exists_negligible_errorBound {Y Y' E : ι → P → ℝ} {k ε M M' : ι → ℝ} (h : HasGaugedErrorSizePrice R H Y Y' t k ε y) (bt : Bounded R fun i => exp |t i|) (bk : Bounded R k) (be : Bounded R ε)
    (pos : ∀ i, 0 ≤ ε i) (bM : Bounded R M) (bM' : Bounded R M') (cH : ∀ i, IsConvex (H i)) (cE : ∀ i, IsConvex (E i))
    (lE : ∀ i p, |E i p| ≤ majorant (flow (t i) p)) (eq : ∀ i p, K i p = H i p + E i p + M i * Y i p + M' i * Y' i p) (size : BoundedSize R K)
    (rest : ∀ i, IsConvex fun p => K i p - H i p) :
    ∃ δ : ι → ℝ, Negligible R δ ∧ ∀ i, IsPolarisationBoundedCost (K i) (exp (-(half n * t i)) * (ε i * growth P (k i)) + δ i) (y i) := by
  obtain ⟨𝒯, B, L, δ, F, d, s, flat, lB, lF, cL, lL, k₁, k₂, k₃⟩ := h
  have o (i) := big_pos (k i)
  have cube (i) : big (k i) * (k i + 1) ≤ big (k i) ^ 3 ∧ k i ≤ big (k i) ^ 3 := by
    have := le_big (k i); have := two_le_big (k i)
    exact ⟨by rw [pow_succ']; gcongr; nlinarith, (le_big _).trans (le_self_pow₀ (one_le_big _) (by simp))⟩
  obtain ⟨η, e, z, h⟩ := of_errors (H := fun i p => big (k i) * K i p) (K := fun i p => big (k i) * (L i p + E i p)) d bt (bk.big.pow 3) be pos
    (fun i => (pow_pos (o i) 3).le) (fun i => (((rest i).add (cH i)).const_mul (o i).le).congr (by simp)) (size.mul bk.big) flat lB
    (fun i f m p => (le_of_abs_le (lF i f m p)).trans (mul_le_mul_of_nonneg_right (cube i).2 (majorant_pos _).le)) (fun i => ((cL i).add (cE i)).const_mul (o i).le)
    (fun i p => by have := o i; have := majorant_pos (flow (t i) p); grw [abs_mul, abs_of_pos (o i), abs_add_le, lL, lE, ← (cube i).1]; linarith)
    ((((k₁.add (k₂.const_mul bM)).add (k₃.const_mul bM')).const_mul bk.big).congr fun i p => by rw [eq]; ring)
  refine ⟨_, (((bk.big.pow 2).mul (bk.big.pow (power P + 3))).mul (.const (const P))).mul_negligible e, fun i => ?_⟩
  have l : IsConvex fun p => big (k i) * K i p - k i * H i p :=
    (((rest i).const_mul (o i).le).add ((cH i).const_mul (sub_nonneg.2 (le_big (k i))))).congr fun _ => by ring
  have := const_pos P; have := vol_nonneg (isConvex_majorant (P := P)); have := o i; have := pos i; have := z i
  exact (scale (o i) (sums (s i) (by positivity) fun _ _ ⟨V, x, head, le, m⟩ =>
    h i _ ⟨V, x, head.mono l, le, m.imp_right (.imp fun _ f => ⟨f.1, f.2.1.mono l, f.2.2⟩)⟩)).le (le_of_eq (by unfold growth; ring))

end GaussianTensorProducts.Polar.IsPolarisationBoundedCost
