import Gln.GaussianModel.SteinbergForms.Theta.Torus.Basic

noncomputable section
namespace SteinbergForms.Reduction
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Abelian Theta Theta.Polarised
open Fintype (card)
open scoped ComplexOrder

variable {V ι α : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} {y z : Polarised A} {c w ε ν ν' : ℝ}

theorem dist_le_of_share {a b q : ℝ} (z : 0 ≤ a) (o : a ≤ 1) (l : q * a ≤ b) (u : b ≤ q * a + (1 - q)) : a ≤ b + (1 - q) ∧ b ≤ a + (1 - q) := by
  constructor <;> nlinarith

section
variable [Countable V]

variable (A) in
theorem exists_code : ∃ f : Polarised A → ℕ, ∀ y z, f y = f z → y.Λ = z.Λ ∧ y.frame = z.frame := by
  have : Countable Qbar := Set.countable_univ_iff.1 ((Algebraic.countable ℚ Qbar).mono fun x _ => (AlgebraicClosure.isAlgebraic ℚ).1 x)
  obtain ⟨f, i⟩ := exists_injective_nat (Finset V × (ι → ι → Qbar))
  choose s e using fun y : Polarised A => y.lattice.fg
  exact ⟨fun y => f (s y, y.frame), fun y z h => ⟨by rw [← e, ← e, show s y = s z from congr($(i h).1)], congr($(i h).2)⟩⟩

scoped instance : TopologicalSpace (Polarised A) := .induced (fun y => ((exists_code A).choose y, y.pol, y.weight)) inferInstance

scoped instance : SecondCountableTopology (Polarised A) :=
  have : SecondCountableTopology (Matrix ι ι ℂ) := inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))
  TopologicalSpace.secondCountableTopology_induced ..

theorem continuous_data : Continuous fun y : Polarised A => ((exists_code A).choose y, y.pol, y.weight) := continuous_induced_dom

@[fun_prop] theorem continuous_pol : Continuous fun y : Polarised A => y.pol := continuous_data.snd.fst

theorem continuous_weight (i) : Continuous fun y : Polarised A => y.weight i := (continuous_apply i).comp continuous_data.snd.snd

theorem eventually_same (y : Polarised A) : ∀ᶠ z in 𝓝 y, z.Λ = y.Λ ∧ z.frame = y.frame :=
  (tendsto_pure.1 (nhds_discrete ℕ ▸ continuous_data.fst.tendsto y)).mono fun z => (exists_code A).choose_spec z y

end

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [Complete K] [SteinbergRankThree.AdicAction σ K] (num : Qbar →+* SteinbergRankThree.Half.Cl)

theorem rowKer_le {κ : σ → Type} [∀ i, Fintype (κ i)] (R : Chart κ) (f a) (p : 0 < c) (wt : ∀ i, y.weight i ≤ c * z.weight i) (l : c * ν ≤ max ν' 0) :
    rowKer (y.rows num f (a, ν')) K R ≤ rowKer (z.rows num f (a, ν)) K R := by
  refine Controls.rowKer_le (.of_rows (.of_forall fun i d => (em' (Finsupp.weight z.weight d < ν * σ.N i)).imp (fun h => funext fun _ => ite_eq_right h) fun h =>
    ⟨d, funext fun _ => (ite_eq_left h).trans (ite_eq_left ?_).symm⟩))
  have : Finsupp.weight y.weight d ≤ c * Finsupp.weight z.weight d := by
    simp only [weight_eq, Finset.mul_sum, mul_left_comm c]; gcongr; exact wt _
  have := (σ.N i).cast_nonneg (α := ℝ)
  have := weight_nonneg z.weight_pos d
  obtain l | l := le_max_iff.1 l
  · dsimp only; nlinarith
  nlinarith [nonpos_of_mul_nonpos_right l p]

variable [A.Algebraic] [Finite α]

variable (K) in
theorem count_between {w' : ℝ} (h : 0 < w) (h' : 0 < w') (o : 0 < c) (same : z.Λ = y.Λ ∧ z.frame = y.frame) (pol : (w' • y.pol - w • z.pol).PosDef)
    (lo : ∀ i, y.weight i ≤ c * z.weight i) (hi : ∀ i, z.weight i ≤ c * y.weight i) (a : α → V) {u ν v : α → ℝ} (l : ∀ k, c * u k ≤ ν k) (l' : ∀ k, c * ν k ≤ v k) :
    let δ := 1 - A.vol y.Λ (w • z.pol) / A.vol y.Λ (w' • y.pol)
    ((y.adic K num w').comap fun k => (a k, v k)).Below ((z.adic K num w).comap fun k => (a k, ν k)) δ ∧
      ((z.adic K num w).comap fun k => (a k, ν k)).Below ((y.adic K num w').comap fun k => (a k, u k)) δ := by
  obtain ⟨b, R, f, e⟩ := z.exists_adic_eq K num h
  obtain ⟨B, Q, q, e'⟩ := y.exists_adic_eq K num h'
  obtain ⟨n, bot⟩ := b.exists_rowKer_eq_bot h f num 0
  have s : y.Sections num b.cls (z.framed b.sec) := ⟨by simpa only [Sec, Polarised.pull, same] using (b.sections num).1, (b.sections num).2⟩
  have key (ν : α → ℝ) Y :=
    have i := B.inside h' q s (same.1 ▸ b.classes h) pol (b.sized h) f (Option.elim · (0, c * n) fun k => (a k, ν k))
    dist_le_of_share (Config.count_nonneg ..) (Config.count_le_one ..) (i.ge Y (bot_unique ((rowKer_le num R _ _ o lo (le_max_left ..)).trans bot.le))) (i.le Y)
  have mono {P P' : α → _} (l : ∀ k, rowKer (μ := fun _ => ι →₀ ℕ) (P k) K R ≤ rowKer (P' k) K R) : (Config.ofRows K R P).Below (.ofRows K R P') 0 :=
    (Config.ofRows K R id).below_of_le (p := P) (q := P') l
  rw [same.1] at key
  rw [e, e']
  exact ⟨(Config.Below.trans (fun Y => (key v Y).2) (mono fun k => rowKer_le num R _ _ o lo (le_max_of_le_left (l' k)))).mono (add_zero _).le,
    ((mono fun k => rowKer_le num R _ _ o hi (le_max_of_le_left (l k))).trans fun Y => (key u Y).1).mono (zero_add _).le⟩

def Steady {X : Type} [TopologicalSpace X] (c : X → Config K α) : Prop := ∀ x, ∀ ε > 0, ∀ᶠ z in 𝓝 x, (c z).Below (c x) ε ∧ (c x).Below (c z) ε

variable [Countable V] [Nonempty ι] {X : Type} [TopologicalSpace X] {y : X → Polarised A} {w : X → ℝ} {ν : X → α → ℝ} (a : α → V)

variable (K) in
theorem steady_adic (cy : Continuous y) (cw : Continuous w) (cν : Continuous ν) (h : ∀ x, 0 < w x) : Steady fun x => ((y x).adic K num (w x)).comap fun k => (a k, ν x k) := by
  intro x ε e
  have := Fintype.ofFinite α
  have w0 := h x
  have v0 := A.vol_pos (Λ := (y x).Λ) ((y x).posDef.smul w0)
  have vol : Continuous (A.vol (y x).Λ) := by unfold Torus.vol; fun_prop
  have size : 0 < (y x).size := mul_pos (A.vol_pos (y x).posDef) (Finset.prod_pos fun i _ => (y x).weight_pos i)
  let u (c : ℝ) k := (ν x k - (c - 1)) / c
  let v (c : ℝ) k := c * ν x k + (c - 1)
  obtain ⟨c, o, small, share⟩ : ∃ c > (1 : ℝ),
      ∑ k, (max (v c k) (max (u c k) 0) - max (u c k) 0) * max (v c k) (max (u c k) 0) ^ (card ι - 1) / ((c * w x) ^ card ι * (y x).size) < ε / 3 ∧
      1 - A.vol (y x).Λ (w x • (y x).pol) / A.vol (y x).Λ ((c * w x) • (y x).pol) < ε / 3 := Eventually.exists_gt <| .and
    (ContinuousAt.eventually_lt (tendsto_finsetSum _ fun _ _ => ContinuousAt.tendsto (by dsimp only [u, v]; fun_prop (disch := positivity))) continuousAt_const (by simpa [u, v]))
    (ContinuousAt.eventually_lt (by fun_prop (disch := simp [v0.ne'])) continuousAt_const (by simpa [v0.ne']))
  have c0 := one_pos.trans o
  have w1 := mul_pos c0 w0
  let C := (y x).adic K num (c * w x)
  have anti (a) {ν ν'} (l : ν ≤ max ν' 0) : C.ker (a, ν') ≤ C.ker (a, ν) := by
    obtain ⟨b, R, -, e : C = _⟩ := (y x).exists_adic_eq K num w1
    exact e ▸ rowKer_le num R _ _ one_pos (by simp) (by rwa [one_mul])
  have mid : (C.comap fun k => (a k, u c k)).Below (C.comap fun k => (a k, v c k)) (ε / 3) := (Config.below_sum _ _ _).mono ((Finset.sum_le_sum fun k _ =>
    le_trans (excess_mono₃ (anti _ le_rfl) (anti _ (le_max_of_le_left (le_max_left ..)))) ((y x).excess_adic_ker_le K num w1 (a k) (le_max_right ..) (le_max_right ..))).trans small.le)
  have pos : ((c * w x) • (y x).pol - w x • (y x).pol).PosDef := sub_smul (c * w x) (w x) (y x).pol ▸ (y x).posDef.smul (by nlinarith)
  have lt i := lt_mul_of_one_lt_left ((y x).weight_pos i) o
  have wt i : Continuous fun x => (y x).weight i := (continuous_weight i).comp cy
  have le {f g : X → ℝ} (l : f x < g x) (a : Continuous f) (b : Continuous g) := (a.continuousAt.eventually_lt b.continuousAt l).mono fun _ => le_of_lt
  suffices all : ∀ᶠ z in 𝓝 x, (C.comap fun k => (a k, v c k)).Below (((y z).adic K num (w z)).comap fun k => (a k, ν z k)) (ε / 3) ∧
      (((y z).adic K num (w z)).comap fun k => (a k, ν z k)).Below (C.comap fun k => (a k, u c k)) (ε / 3) from
    all.mono fun z k => ⟨((k.2.trans mid).trans all.self_of_nhds.1).mono (add_thirds ε).le, ((all.self_of_nhds.2.trans mid).trans k.1).mono (add_thirds ε).le⟩
  filter_upwards [(cy.tendsto x).eventually (eventually_same _),
    (Continuous.tendsto (f := fun z => (c * w x) • (y x).pol - w z • (y z).pol) (by fun_prop) x).eventually (eventually_posDef pos),
    eventually_all.2 fun i => le (lt i) continuous_const ((wt i).const_mul c), eventually_all.2 fun i => le (lt i) (wt i) continuous_const,
    eventually_all.2 fun k => le (f := fun _ => c * u c k) (g := (ν · k)) (by simpa [u, mul_div_cancel₀ _ c0.ne']) continuous_const (by fun_prop),
    eventually_all.2 fun k => le (f := (c * ν · k)) (g := fun _ => v c k) (by simpa [v]) (by fun_prop) continuous_const,
    le (f := fun z => 1 - A.vol (y x).Λ (w z • (y z).pol) / A.vol (y x).Λ ((c * w x) • (y x).pol)) share (by fun_prop) continuous_const] with z same pol lo hi l l' k
  exact (count_between K num (h z) w1 c0 same (pol (((y x).posDef.smul w1).1.sub ((y z).posDef.smul (h z)).1)) lo hi a l l').imp (·.mono k) (·.mono k)

omit [SteinbergRankThree.Datum] in
theorem steady_family {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) [HasAdic W] (γ) (cy : Continuous y) (cw : Continuous w) (cν : Continuous ν) (h : ∀ x, 0 < w x) :
    Steady fun x => ((y x).family W γ (w x)).comap fun k => (a k, ν x k) := by
  obtain ⟨_, K, _, _, _, _, ⟨j⟩⟩ := HasAdic.out (W := W)
  refine fun x ε e => (steady_adic K (j.num.comp γ) a cy cw cν h x ε e).mono fun z => .imp (fun b Y => ?_) fun b Y => ?_ <;>
    simpa only [← (y x).map_family W γ j (h x) fun k => (a k, ν x k), ← (y z).map_family W γ j (h z) fun k => (a k, ν z k), ← Config.map_comap, Config.count_map]
      using b fun k => j.toSitedFieldEmbedding (Y k)

end SteinbergForms.Reduction
