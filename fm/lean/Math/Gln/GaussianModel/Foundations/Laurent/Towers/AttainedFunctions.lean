import Gln.GaussianModel.Foundations.Laurent.Towers.AnalyticFunctions
import Gln.GaussianModel.Foundations.Laurent.Towers.Sheets
import Gln.GaussianModel.Foundations.Laurent.Towers.States

noncomputable section
namespace GaussianFoundations.Laurent.Dirichlet.AnalyticTower
open Set Function Filter Topology Metric Ser

variable {F : Type} [OpField F] {G : Type} [Group G] [MetricSpace G] [MeasurableSpace G] [CGroup G] (𝒟 : Disc F G) {j : Irrep G → ℂ} (T : Tower j)
  {d i l : ℕ} {δ ε K : ℝ} {u v : (ℕ → ℝ × G) → ℝ}

variable (F) in
def domain (δ : ℝ) : Set (Points F) := {p | ∃ s, Over T δ s p}

def Exceeds (d : ℕ) (δ r : ℝ) (a : ℕ → Frame) (X : Points F → Ser (Ser F)) (u : (ℕ → ℝ × G) → ℝ) : Prop :=
  ∀ ⦃s p⦄, Over T δ s p → near 𝒟 d p a (fun i => (s i).2) r * X p ∈ Val (u s)

def Attains (d : ℕ) (δ : ℝ) (u : (ℕ → ℝ × G) → ℝ) : Prop :=
  ∃ a Z e, Centred 𝒟 d (origin C T δ) δ a Z ∧ ∀ n : ℕ, ∃ X, Poly d X ∧ X (origin C T δ) = Z ∧ Exceeds 𝒟 T d δ δ a X (n * u · / δ - e)

def Attained (d : ℕ) (u : (ℕ → ℝ × G) → ℝ) : Prop := ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, Attains 𝒟 T d δ (u · - ε)

def excess (τ : Tower.Term G) (i l : ℕ) (s : ℕ → ℝ × G) : ℝ := τ.eval j (s i) (s l) - τ.eval j (T.centre i) (T.centre l)

variable {𝒟} [𝒟.HasEquivalentFibres]

theorem attained_zero (o : 0 < d) : Attained 𝒟 T d 0 := fun ε pos => eventually_mem_nhdsWithin.mono fun δ (k : 0 < δ) => by
  obtain ⟨a, h, -⟩ := Frame.exists_family ℕ (0 : F)
  have v := near_val (𝒟 := 𝒟) (a := a) (g := 1) (δ := δ) ((over_origin C T k).le d)
  refine ⟨a, _, d * (4 * depth δ (T.hi d) * 𝒟.D), centred_near h o k, fun n => ⟨_, .const _ (Val.series v), rfl, fun s p w => ?_⟩⟩
  have : 0 ≤ n * ε / δ := by positivity
  exact Val.mul_le (near_val (w.le d)) v (by simp [neg_div]; linarith)

variable [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G] (h : 𝒟.Solved j K) (τ : Tower.Term G)
include h

theorem exists_powers (li : l < i) (lt : i < d) (pos : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ b : ℕ → Frame, Pairwise (b · ⫫ b ·) → ∃ e, ∀ m : ℤ, ∃ S,
    Analytic d (domain F T δ) S ∧ S (origin C T δ) = near 𝒟 d (origin C T δ) b 1 δ ∧
      Exceeds 𝒟 T d δ (7 * δ) b S fun s => (m * excess T τ i l s - |(m : ℝ)| * ε) / δ - e := by
  filter_upwards [eventually_mem_nhdsWithin, eventually_lt (C (F := F)) T li, eventually_eval (C (F := F)) T i l τ (half_pos pos)]
    with δ (o : 0 < δ) deep close b f
  set B := (depth δ (T.hi d) : ℝ)
  refine ⟨B + 2 * (|K| * B + d * (2 * B * 𝒟.D)), fun m => ?_⟩
  obtain ⟨Θ, θ, -⟩ := 𝒟.exists_outer (f := fun g => (((m : ℂ) • τ.C) * τ.rep.hom g).trace.re) (by have := τ.rep.continuous; fun_prop) (f li.ne')
    (Apart.zero (R := F)).symm
  have bound {s} {p : Points F} (w : Over T δ s p) {r} (k : r ≤ 7 * δ) (σ : Side) : σ.mul (near 𝒟 d p b (fun i => (s i).2) r) (ev (p i) (p l) (Θ σ)) ∈
      Val ((σ.sign * m * (τ.eval j (s i) (s l) - τ.b) - |(m : ℝ)| * ε / 2) / δ - σ.sign * m * τ.b' * (p i).n - |K| * B - d * (2 * B * 𝒟.D)) := by
    rw [← near_mul f lt (li.trans lt) σ, σ.assoc]
    refine σ.val (near_val (w.le d)) ((h _ _ (deep w) θ σ).mono (e' := |K| * B) (fun _ => sub_le_sub_left ?_ _) fun g n => ?_) (by rw [mul_neg, neg_add_eq_sub])
    · gcongr; exacts [le_abs_self K, w.le d i lt]
    have := abs_lt.1 (close w g (n.out.trans_le (by linarith)))
    rw [sub_le_iff_le_add, div_le_iff₀ o]
    cases σ <;> cases abs_cases (m : ℝ) <;> simp <;> nlinarith
  have z := over_origin (C (F := F)) T o
  set x := origin (C (F := F)) T δ
  have central := bound z (r := δ) (by linarith) .right
  let k := ⌊m * τ.b'⌋
  refine ⟨fun p => (x i).val ^ (-k) • (p i).val ^ k • (ev (p i) (p l) (Θ .left) * (ev (x i) (x l) (Θ .right) * near 𝒟 d x b 1 δ)), ?_, ?_, fun s p w => ?_⟩
  · have le : ∀ p ∈ domain F T δ, (p i).n ≤ B := fun _ ⟨_, w⟩ => w.le d i lt
    exact (((Analytic.ev lt le (li.trans lt) (fun _ ⟨_, w⟩ => deep w) (θ.plane _)).mul (.const (Val.series central))).var lt le k).smul _
  · simpa [smul_smul, zpow_ne_zero, Side.flip] using θ.cancel (deep z) .left (near 𝒟 d x b 1 δ)
  rw [mul_smul_comm, mul_smul_comm, ← mul_assoc (near ..)]
  refine Val.mono (Val.smul (Val.smul (Val.mul (bound w le_rfl .left) central))) ?_
  have : (m * τ.b' - k) * ((p i).n - (x i).n) ≤ B := by
    nlinarith [Int.floor_le (m * τ.b'), Int.lt_floor_add_one (m * τ.b'), w.le d i lt, (p i).one_le, (x i).one_le]
  simp only [ord_zpow, Point.ord_val, Side.sign, excess]; push_cast; linear_combination this

theorem attains_of_sums (li : l < i) (lt : i < d) (pos : 0 < ε) (c : ContinuousOn u (states T)) : ∀ᶠ δ in 𝓝[>] 0, ∀ {a Z} e, Centred 𝒟 d (origin C T δ) δ a Z →
    (∀ n : ℕ, ∃ (I : Finset ℤ) (X : ℤ → Points F → Ser (Ser F)), (∀ m, Poly d (X m)) ∧ ∑ m ∈ I, X m (origin C T δ) = Z ∧
      ∀ m ∈ I, Exceeds 𝒟 T d δ δ a (X m) fun s => (n * u s - m * excess T τ i l s + |(m : ℝ)| * ε) / δ - e) → Attains 𝒟 T d δ u := by
  filter_upwards [eventually_mem_nhdsWithin, exists_powers T h τ li lt pos] with δ (o : 0 < δ) powers a Z e z H
  choose I X poly sum big using H
  have lies : Lies univ ((a, Z), X) := lies_prod.2 ⟨Nominal.lies _, lies_pi.2 fun n => lies_pi.2 fun m => (poly n m).lies⟩
  obtain ⟨w, -, sites⟩ := (lies.apart (.of_fixed (smul_zero (A := F))) (disjoint_empty _)).exists_frame
  obtain ⟨b, f, fresh⟩ := Frame.exists_family ℕ w
  replace fresh (i) := apart_prod.1 (Apart.symm ⟨_, sites, Frame.apart_iff.1 (fresh i).symm⟩)
  choose e' S an centre ex using powers b f
  refine ⟨a, _, e + e' + d * (2 * depth δ (T.hi d) * 𝒟.D), z.align f (fun i => (fresh i).1) lt.pos o, fun n => ?_⟩
  have le : ∀ p ∈ domain F T δ, ∀ i < d, ((p i).n : ℝ) ≤ depth δ (T.hi d) := fun _ ⟨_, w⟩ => w.le d
  have al : Analytic d (domain F T δ) fun p => align 𝒟 d p a b δ := by
    suffices ∀ k ≤ d, Analytic d (domain F T δ) fun p => align 𝒟 k p a b δ from this d le_rfl
    intro k l
    induction k with
    | zero => exact .const (one_mem _)
    | succ k q => simpa only [align, all, Disc.c_self, Disc.fibre_apply] using (Analytic.emb l (le · · k l) (𝒟.poles.meromorphic.series ..)).mul (q (by omega))
  obtain ⟨M, top⟩ := isCompact_states.bddAbove_image c
  obtain ⟨P, poly', eq, small⟩ := (al.mul (.sum (I n) fun m => ((poly n m).analytic le).mul (an m))).exists_poly ⟨_, over_origin C T o⟩ (n * M / δ - e - e')
  refine ⟨P, poly', by simp only [eq, centre, ← Finset.sum_mul, sum], fun s p w => ?_⟩
  have : n * u s / δ ≤ n * M / δ := by gcongr; exact top ⟨s, w.mem, rfl⟩
  rw [← sub_sub_self (align 𝒟 d p a b δ * ∑ m ∈ I n, X n m p * S m p) (P p), mul_sub]
  refine sub_mem ?_ (Val.mul_le (near_val (w.le d)) (small p ⟨s, w⟩))
  rw [← mul_assoc (near ..), (align_facts d δ 𝒟 p z.frames f (fun i l => (apart_prod.1 (fresh l).1).1.symm.apply i) lt.pos).1, Finset.mul_sum]
  refine sum_mem fun m k => ?_
  rw [(near_apart fun i _ => ((((fresh i).2.symm.apply n).apply m).apply p).symm).commute.mul_mul_mul_comm, mul_assoc (align ..)]
  exact Val.mul_le (Val.mul (align_val (w.le d)) (big n m k w)) (ex m w) (le_of_eq (by ring))

theorem attained_add (k : T.Harmonic u) : ∀ᶠ d in atTop, ∀ v, ContinuousOn v (states T) → Attained 𝒟 T d v → Attained 𝒟 T d (v + u) := by
  induction k with
  | add k _ p q => filter_upwards [p, q] with d p q v c a using add_assoc v _ _ ▸ q _ (c.add (harmonic_continuousOn k)) (p v c a)
  | @term τ i l li =>
    refine (eventually_gt_atTop i).mono fun d lt v c a ε pos => ?_
    filter_upwards [a _ (half_pos pos), attains_of_sums T h τ li lt (half_pos pos) ((c.add (harmonic_continuousOn (.term τ li))).sub (continuousOn_const (c := ε)))]
      with δ ⟨a, Z, e, z, H⟩ k
    refine k e z fun n => ?_
    obtain ⟨X, poly, eq, big⟩ := H n
    exact ⟨{↑n}, fun _ => X, fun _ => poly, by simpa, fun m i s p w => Val.mono (big w) (le_of_eq (by simp [Finset.mem_singleton.1 i, excess]; ring))⟩

end GaussianFoundations.Laurent.Dirichlet.AnalyticTower
