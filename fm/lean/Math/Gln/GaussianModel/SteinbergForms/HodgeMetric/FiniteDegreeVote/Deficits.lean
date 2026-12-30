import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.TwistedLayers

namespace SteinbergForms.HodgeMetricFramesVote

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι κ J : Type} [MulAction G P] [Finite ι] [Finite κ] [Fintype J] {S : Variety Ω G P}
  {F : S.Ground} (X : Setup F)

inductive Setup.Built : ∀ {ι : Type} [Finite ι], (X.Y → Ω.Sub ι) → Prop
  | const {A : Ω.Sub Unit} : F.const A → Built fun _ => A
  | K {T} (ψ) : T ∈ F.frames → S.Fits T ψ → Built fun y => T.K (X.pt y) ψ
  | inf {ι : Type} [Finite ι] {A B : X.Y → Ω.Sub ι} : Built A → Built B → Built (A ⊓ B)
  | sup {ι : Type} [Finite ι] {A B : X.Y → Ω.Sub ι} : Built A → Built B → Built (A ⊔ B)
  | range {ι κ : Type} [Finite ι] [Finite κ] {b} {f : X.Y → Ω.Map ι κ} : X.Form b f → Built fun y => (f y).range
  | preimage {ι κ : Type} [Finite ι] [Finite κ] {b A} {f : X.Y → Ω.Map ι κ} : X.Form b f → Built A → Built fun y => (f y).preimage (A y)

structure Degrees where
  sites : Set Site
  countable : sites.Countable
  mean : (X.Y → ℝ) → ℝ
  vol : ℝ → ℝ
  deficit {ι : Type} [Finite ι] : ℝ → (X.Y → Ω.Sub ι) → ℝ
  mean_le {f g : X.Y → ℝ} {c} : (∀ y, f y ∈ Set.Icc 0 1) → (∀ y, g y ∈ Set.Icc 0 1) → (∀ y, f y ≤ g y + c) → mean f ≤ mean g + c
  vol_mono {B b} : 0 < B → 0 ≤ b → vol B ≤ vol (B + b)
  nonneg {ι : Type} [Finite ι] {B} (A : X.Y → Ω.Sub ι) : 0 < B → 0 ≤ deficit B A
  top {ι : Type} [Finite ι] {B} : 0 < B → deficit (ι := ι) B (fun _ => ⊤) ≤ 0
  bot {B} : 0 < B → deficit (ι := Unit) B (fun _ => ⊥) ≤ 0
  exact {ι κ : Type} [Finite ι] [Finite κ] {B b} {f : X.Y → Ω.Map ι κ} (A C) : 0 < B → 0 ≤ b → X.Form b f → (∀ y, On sitesᶜ (f y).graph) →
    deficit B (fun y => A y ⊓ (f y).preimage (C y)) + deficit (B + b) (fun y => C y ⊔ (f y).image (A y)) ≤ deficit B A + deficit (B + b) C +
      (vol (B + b) - vol B) * (mean (fun y => rk (C y ⊔ (f y).image (A y))) - mean fun y => rk (C y))
  general {ι : Type} [Finite ι] {A : X.Y → Ω.Sub ι} {R : Set Site} {ε} : X.Built A → R.Countable → (∀ y, On Rᶜ (A y)) → 0 < ε →
    ∃ (g : Ω.Map Unit ι) (ρ : _), X.Form 0 (fun _ => g) ∧ On Rᶜ g.graph ∧ ((∀ y, ρ y ∈ Set.Icc 0 1) ∧ mean ρ ≤ ε) ∧
      ∀ y, 1 ≤ exc ⊤ (A y) → rk (g.preimage (A y)) ≤ ρ y

theorem rk_mem {Ω : Lin} [Ranked Ω] (A : Ω.Sub Unit) : rk A ∈ Set.Icc 0 1 := ⟨rk_nonneg A, rk_le_one A⟩

theorem dist_mem (A B : Ω.Sub Unit) : dist A B ∈ Set.Icc 0 1 := ⟨dist_nonneg, by linarith [dist_eq_rk A B, rk_le_one (A ⊔ B), rk_nonneg (A ⊓ B)]⟩

variable {X}

theorem Setup.Built.finsetSup {I : Type} (s : Finset I) {A : I → X.Y → Ω.Sub Unit} (h : ∀ i, X.Built (A i)) : X.Built fun y => s.sup (A · y) := by
  induction s using cons_induction with
  | empty => exact .const (Class.bot _)
  | cons a s _ ih => simpa only [sup_cons, Pi.sup_def] using (h a).sup ih

namespace Degrees

variable (D : Degrees X) {B b e ε : ℝ} {Δ T : Ω.Sub Unit} {ι : J → Type} [∀ j, Finite (ι j)]

theorem inf_le {ι : Type} [Finite ι] {g : Ω.Map ι κ} (p : 0 < B) (h : X.Form 0 fun _ => g) (o : (On D.sitesᶜ).HasMap g) (A C) :
    D.deficit B (fun y => A y ⊓ g.preimage (C y)) ≤ D.deficit B A + D.deficit B C :=
  (le_add_of_nonneg_right (D.nonneg _ p)).trans (by simpa using D.exact A C p le_rfl h fun _ => o)

theorem inter_le (p : 0 < B) (A : ∀ j, X.Y → Ω.Sub (ι j)) (f : ∀ j, Mat κ (ι j)) :
    D.deficit B (fun y => .inter fun j => (A j y).comap (f j)) ≤ ∑ j, D.deficit B (A j) := by
  have e : @univ J (.ofFinite J) = univ := by congr!
  simp only [Lin.Sub.inter, e, ← Lin.Map.preimage_ofMat]
  induction (univ : Finset J) using cons_induction with
  | empty => exact D.top (ι := κ) p
  | cons a s _ ih => simp only [inf_cons, inf_comm _ (s.inf _)]; grw [D.inf_le p (X.mat _) (.ofMat _), ih, sum_cons, add_comm]

theorem pow_le (p : 0 < B) (A : X.Y → Ω.Sub Unit) : D.deficit B (fun y => (A y).pow κ) ≤ Nat.card κ * D.deficit B A :=
  have := Fintype.ofFinite κ; (D.inter_le (ι := fun _ : κ => Unit) p (fun _ => A) fun i => .pull fun _ => i).trans (by simp)

theorem const (p : 0 < B) (c : F.const T) (o : On D.sitesᶜ T) : D.deficit B (fun _ => T) ≤ 0 := by
  obtain ⟨f, h, off, rfl⟩ := X.const c D.countable o
  have := D.exact (fun _ => ⊤) (fun _ => ⊥) p le_rfl h fun _ => off
  simp only [add_zero, bot_sup_eq, top_inf_eq, sub_self] at this
  linarith [D.top (ι := Unit) p, D.bot p, D.nonneg (fun _ => f.preimage ⊥) p]

theorem sum_le [LinearOrder J] {f : ∀ j, X.Y → Ω.Map (ι j) Unit} {A : J → X.Y → Ω.Sub Unit} (p : 0 < B) (q : 0 ≤ b) (h : ∀ j, X.Form b (f j))
    (o : ∀ j y, On D.sitesᶜ (f j y).graph) (d : F.const Δ) (od : On D.sitesᶜ Δ) (t : F.const T) (ot : On D.sitesᶜ T)
    (a : ∀ j y, (f j y).image (T.pow _) = A j y) (l : ∀ y, exc (univ.sup (A · y)) Δ ≤ e) :
    ∑ j, D.deficit B (fun y => T.pow _ ⊓ (f j y).preimage (below Δ (A · y) j)) ≤ (D.vol (B + b) - D.vol B) * e := by
  refine (sum_le_sum fun j _ => ?_).trans ((sum_earlier fun s : Finset J => (D.vol (B + b) - D.vol B) * D.mean (fun y => rk (Δ ⊔ s.sup (A · y))) -
    D.deficit (B + b) fun y => Δ ⊔ s.sup (A · y)).trans_le ?_)
  · have := D.exact (fun _ => T.pow _) (fun y => below Δ (A · y) j) p q (h j) (o j)
    simp only [a, below, sup_insert, sup_comm (A j _), sup_assoc] at this ⊢
    linarith [(D.pow_le (κ := ι j) p _).trans (mul_nonpos_of_nonneg_of_nonpos (by simp) (D.const p t ot))]
  · have := mul_le_mul_of_nonneg_left (D.mean_le (c := e) (fun y => rk_mem (Δ ⊔ univ.sup (A · y))) (fun _ => rk_mem Δ)
      (fun y => by rw [sup_comm]; exact sub_le_iff_le_add'.1 (l y))) (sub_nonneg.2 (D.vol_mono p q))
    simp only [sup_empty, sup_bot_eq]
    linarith [D.const (B := B + b) (by positivity) d od, D.nonneg (B := B + b) (fun y => Δ ⊔ univ.sup (A · y)) (by positivity)]

omit [Tensor Ω] [Complete Ω] in
theorem sigma_eq (A : ∀ j, Ω.Sub (ι j)) : Lin.Sub.sigma A = univ.inf fun j => (Lin.Map.ofMat (.pull (⟨j, ·⟩))).preimage (A j) := by
  simp only [Lin.Sub.sigma, Lin.Sub.inter, Lin.Map.preimage_ofMat]; congr!

theorem sigma_le (p : 0 < B) (A : ∀ j, X.Y → Ω.Sub (ι j)) : D.deficit B (fun y => .sigma (A · y)) ≤ ∑ j, D.deficit B (A j) := D.inter_le p A _

theorem exists_near {Q C : ∀ j, X.Y → Ω.Sub (ι j)} {K : X.Y → Ω.Sub Unit} {R : Set Site} (p : 0 < B) (q : 0 < ε) (r : R.Countable)
    (sub : D.sites ⊆ R) (t : F.const T) (ot : On D.sitesᶜ T) (c : ∀ j, X.Built (C j)) (o : ∀ j y, On Rᶜ (C j y)) (k : ∀ y, On R (K y)) (l : ∀ y, K y ≤ T)
    {𝓖} (h : ∀ᶠ y in 𝓖, ∑ j, (exc ((K y).pow _) (Q j y) + exc (Q j y) (C j y ⊔ (K y).pow _)) ≤ e ∧ 1 ≤ ∑ j, exc ⊤ (C j y)) :
    ∃ A ρ, D.deficit B A ≤ ∑ j, D.deficit B (Q j) ∧ ((∀ y, ρ y ∈ Set.Icc 0 1) ∧ D.mean ρ ≤ ε) ∧ ∀ᶠ y in 𝓖, dist (A y) (K y) ≤ ρ y + e := by
  have pow (K : Ω.Sub Unit) : K.pow (Σ j, ι j) = .sigma fun j => K.pow (ι j) := by ext; simp [Sigma.forall]
  have built : X.Built fun y => .sigma (C · y) := by
    simp only [sigma_eq]
    induction (univ : Finset J) using cons_induction with
    | empty => simpa using Setup.Built.preimage (X.mat (0 : Mat (Σ j, ι j) _)) (.const (Class.top _))
    | cons a s _ ih => simp only [inf_cons]; exact ((c a).preimage (X.mat _)).inf ih
  have on (y) : On Rᶜ (.sigma (C · y)) := Class.sigma _ (o · y)
  obtain ⟨g, ρ, f, off, mean, small⟩ := D.general built r on q
  refine ⟨fun y => T ⊓ g.preimage (.sigma (Q · y)), ρ, by grw [D.inf_le p f (On.mono off (by simpa)), D.const p t ot, D.sigma_le p, zero_add],
    mean, h.mono fun y h => ?_⟩
  grw [dist_preimage off (on y) (k y) (l y), small y (by rw [← pow_top, pow, excess_sigma]; simpa using h.2), ← h.1, pow, ← sigma_sup, excess_sigma, excess_sigma, sum_add_distrib]

end SteinbergForms.HodgeMetricFramesVote.Degrees
