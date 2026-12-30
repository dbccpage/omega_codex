import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.ScalarPoincareSeries
import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.TaylorCauchyEstimate

namespace SteinbergForms.Lam.Graphs
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal Pointwise
open Finset
open SteinbergRankThree.Picard (IsTimes IsSect IsPower IsNet Line IsSemiample units bounded_mono inv_ell_pos)
open Minors (canonicalPowerProduct₂ PiLine piPolar canons_ω canons_pos)

noncomputable section

theorem exists_of_filters {α ι : Type*} {p : ι → Prop} {Q : ι → α → Prop} {R : α → Prop} (h : ∀ 𝓕, (∀ i, p i → ∀ᶠ x in 𝓕, Q i x) → ∀ᶠ x in 𝓕, R x) :
    ∃ (l : ℕ) (q : Fin l → ι), (∀ c, p (q c)) ∧ ∀ x, (∀ c, Q (q c) x) → R x := by
  obtain ⟨S, fin : Finite S, h⟩ := (hasBasis_iInf_principal_finite fun i : Subtype p => {x | Q i x}).eventually_iff.1
    (h _ fun i m => mem_iInf_of_mem ⟨i, m⟩ (mem_principal_self _))
  obtain ⟨l, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  exact ⟨l, (e.symm ·), (e.symm · |>.1.2), fun x k => h (Set.mem_iInter₂.2 fun i m => by simpa using k (e ⟨i, m⟩))⟩

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V : Type} [Fintype V]

def rel (γ : GL (Fin (m + 1)) ℚ_[ℓ]) (z : Hs m) : ℝ≥0 := ‖slash (peakDeg m) γ peak z‖₊ / canon z ^ peakDeg m

theorem rel_le_one (γ z) : rel γ z ≤ 1 := div_le_one_of_le₀ (slash_peak_le ..) zero_le

theorem exists_peaks (R) : ∃ s : Finset _, ∀ z ∈ region (Hs m) R, ∃ γ ∈ s, rel γ z = 1 := (exists_finset_peaks (m := m) id 0 1 R).imp fun s h z r => by
  obtain ⟨γ, k⟩ := exists_smul_mem_chamber z
  refine (h γ.toGL z r).imp fun δ => .imp_right fun l => (rel_le_one ..).antisymm ((one_le_div (pow_pos (canon_pos _) _)).2 ?_)
  rw [id, nnnorm_slash, ← Hs.sl_smul, nnnorm_peak k] at l; simpa using l

def share (γ : V → Fin 2 → GL (Fin (m + 1)) ℚ_[ℓ]) (n : V → Fin 2 → ℕ) (z : V → Hs₂) : ℝ≥0 := ∏ v, ∏ j, rel (γ v j) (z v j) ^ n v j

theorem share_anti {n k : V → Fin 2 → ℕ} (l : k ≤ n) (γ z) : share γ n z ≤ share γ k z :=
  Finset.prod_le_prod fun v _ => Finset.prod_le_prod fun j _ => pow_le_pow_right_of_le_one' (rel_le_one ..) (l v j)

def canonicalComponentNorm (n : V → Fin 2 → ℕ) (z : V → Hs₂) : ℝ≥0 := ∏ v, ∏ j, canon (z v j) ^ n v j

theorem multiplicativeWeight_add (n k) (z : V → Hs₂) : canonicalComponentNorm (n + k) z = canonicalComponentNorm n z * canonicalComponentNorm k z := by simp only [canonicalComponentNorm, Pi.add_apply, pow_add, prod_mul_distrib]

theorem multiplicativeWeight_pos (n) (z : V → Hs₂) : 0 < canonicalComponentNorm n z := prod_pos fun _ _ => prod_pos fun _ _ => pow_pos (canon_pos _) _

theorem exists_share (γ) (n : V → Fin 2 → ℕ) : ∃ u : _ → Cl, IsFn ⊥ u ∧ ∀ z, ‖u z‖₊ = share γ n z * canonicalComponentNorm n z ^ peakDeg m :=
  ⟨fun z => ∏ v, ∏ j, slash (peakDeg m) (γ v j) peak (z v j) ^ n v j, .prod fun v _ => .prod fun j _ =>
    ((isFn_slash isFn_peak _ _).comp ((isFn_apply j).comp (isFn_apply (A := fun _ => Hs₂) v))).pow _, fun z => by
      simp only [share, canonicalComponentNorm, ← prod_pow, ← prod_mul_distrib, pow_right_comm _ _ (peakDeg m), ← mul_pow]; simp [rel]⟩

theorem share_decay (γ) (A : V → Fin 2 → ℕ) : ∃ B, ∀ z, share γ (2 • (A + 1)) z ≤ B / (tower A z * height z) := by
  choose c l using fun v j => Diag.exists_height_smul (γ v j)⁻¹
  refine ⟨∏ v, ∏ j, ((ℓ : ℝ≥0) ^ c v j * ℓ ^ 2) ^ (A v j + 1), fun z => (le_div_iff₀ (mul_pos (one_pos.trans_le (one_le_tower ..)) (height_pos z))).2 ?_⟩
  have : height z ≤ tower 1 z := height_pi_le.2 ⟨one_le_tower .., fun v => height_pi_le.2 ⟨one_le_tower .., fun j => by
    simp only [tower, Pi.one_apply, pow_one, ← Fintype.prod_prod_type']
    exact le_trans (by simp) (prod_le_prod_of_subset_of_one_le (subset_univ {(v, j)}) fun _ _ _ => one_le_height _)⟩⟩
  grw [this]; simp only [share, tower, ← prod_mul_distrib]
  refine Finset.prod_le_prod fun v _ => Finset.prod_le_prod fun j _ => le_trans (le_of_eq (by simp; ring))
    (pow_le_pow_left' (a := rel (γ v j) (z v j) ^ 2 * height (z v j)) ?_ _)
  have := l v j (γ v j • z v j)
  rw [inv_smul_smul] at this
  grw [this, mul_left_comm, ← mul_pow, rel, nnnorm_slash_div, peak_mul_height]

variable (L : Label K (V → Hs₂) (V → Γ) (V → LeafGroup)) (e : Edge V) (U : Set Gd) (p : Fin 2 → ℕ) (A : V → Fin 2 → ℕ) (μ : PiLine V) (u : ℝ) (δ : D'ˣ)
  (Ψ q : σ → (V → LeafGroup) → (V → Hs₂) → Cl)

structure Seed : Prop extends Sums L μ u Ψ q where
  le (R g) : (Ψ · g) ∈ SteinbergRankThree.Picard.bounded σ u R (μ.ω g)
  decay : ∃ B, ∀ R g, (Ψ · g) ∈ SteinbergRankThree.Picard.bounded σ u R fun z => B / (tower A z * height z) * μ.ω g z
  vanish (R g) : ∀ ε ≠ δ, e.addr ε g ∈ U → (Ψ · g) ∈ SteinbergRankThree.Picard.bounded σ u R fun z => μ.ω g z * univ.sup fun j => e.dist ε j z ^ p j

variable {L e U p A μ u δ Ψ q} {a : V}

theorem Seed.mul {ν : PiLine V} {f U'} (h : Seed L e U p A μ u δ Ψ q) (t : IsTimes q) (k : IsSect 0 ν u f) (l : ∀ R g ε, e.addr ε g ∈ U' \ U →
    (f · g) ∈ SteinbergRankThree.Picard.bounded σ u R fun z => ν.ω g z * univ.sup fun j => e.dist ε j z ^ p j) : Seed L e U' p A (μ + ν) u δ (Ψ * f) (q * f) := by
  have this {R g x y c} (a : (Ψ · g) ∈ SteinbergRankThree.Picard.bounded σ u R x) (b : (f · g) ∈ SteinbergRankThree.Picard.bounded σ u R y) (e : ∀ z, x z * y z = c z) :
      (fun i z => Ψ i g z * f i g z) ∈ SteinbergRankThree.Picard.bounded σ u R c := by
    filter_upwards [a, b] with i a b z r; rw [nnnorm_mul, ← e, mul_pow]; exact mul_le_mul' (a z r) (b z r)
  exact ⟨h.1.mul t k, fun R g => this (h.le R g) (k.mem R g) fun _ => rfl, h.decay.imp fun B h R g => this (h R g) (k.mem R g) fun _ => mul_assoc ..,
    fun R g ε n m => by_cases (fun o => this (h.vanish R g ε n o) (k.mem R g) fun _ => mul_right_comm ..)
      fun o => this (h.le R g) (l R g ε ⟨m, o⟩) fun _ => (mul_assoc ..).symm⟩

omit [Fintype V] in
theorem spanWeight_eq_one {S g z} (h : ∀ δ, e.addr δ g ∈ U → (∀ j, e.dist δ j z < 1) → e.dist δ ∉ S) : spanWeight p (e.leaves U) S g z = 1 :=
  finprod_mem_eq_one_of_forall_eq_one (by rintro _ ⟨m, δ, rfl, k⟩; exact by_contra fun n => h δ k (e.lt_one_of_ne p n) m)

variable (start : e.start = .inl a) (pos : ∀ j, 0 < p j)
include start pos

theorem semiample (s : Sparse graphSpread U) (S g) : IsSemiample fun z => e.twist p z * spanWeight p (e.leaves U) S g z := fun R => by
  unfold spanWeight
  have l : ∀ θ ∈ {θ | θ ∈ S ∧ g ∈ e.leaves U θ}, ∃ δ, e.dist δ = θ ∧ e.addr δ g ∈ U := fun _ h => h.2
  generalize {θ | θ ∈ S ∧ g ∈ e.leaves U θ} = A at *
  have f : IsFn ⊥ fun z : V → Hs₂ => (e.start.elim z Prod.snd, z e.tip) := start ▸ (isFn_apply (A := fun _ => Hs₂) a).prodMk (isFn_apply _)
  choose! δ a b using l
  obtain ⟨R', r⟩ := f.exists_mapsTo R
  obtain ⟨N, q, h⟩ := (nef_graphs m (Fin 2)).choose_spec.choose_spec ((fun θ => unitMat (δ θ)) '' A) (Set.forall_mem_image.2 fun x u =>
    Set.forall_mem_image.2 fun y v n z => (s _ _ (b x u) (b y v) (ne_of_apply_ne _ n) z).imp fun _ => le_sup_left.trans) p pos R'
  refine (SemiNef.mul (.of_nefOn (Nef.prod (s := univ) (fun j _ => (e.nef_ends (isFn_fst.comp f) j).pow (p j)) R))
    (σ := fun z => (∏ j, e.ends j z ^ ((nef_graphs m (Fin 2)).choose * p j)) *
      ∏ᶠ γ ∈ (fun θ => unitMat (δ θ)) '' A, univ.sup fun j => gap (γ j • e.start.elim z Prod.snd j) (z e.tip j) ^ p j)
    ⟨N, q, h.comp f r⟩).congr fun z _ => ?_
  simp only [Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, ← mul_assoc]; congr 1
  · rw [← prod_mul_distrib]; exact prod_congr rfl fun j _ => by rw [graphTwist]; ring
  rw [finprod_mem_image fun x u y v h => by rw [← a x u, ← a y v]; unfold Edge.dist Edge.base; rw [show unitMat (δ x) = _ from h]]
  exact finprod_mem_congr rfl fun θ u => by conv_rhs => rw [← a θ u]; unfold Edge.dist Edge.base; simp only [Pi.smul_apply']

def alone (c : IsCompact U) (s : Sparse graphSpread U) := cross (fun _ : Unit => e) (fun _ => e.bears_of_sparse c s) (fun _ => p) fun _ => pos

variable [DecidableEq V]

omit start pos in
variable (e p) in
def twists : V → Fin 2 → ℕ := (fun v j => e.deg v * (graphTwist * p j)) + 1

variable (o : 0 < u)
include o

variable (L A) in
theorem exists_seed (γ : V → Fin 2 → GL (Fin (m + 1)) ℚ_[ℓ]) (hμ : ∀ g z, μ.ω g z = canonicalComponentNorm (2 • (A + 1) + twists e p) z ^ peakDeg m) :
    ∀ᶠ R in atTop, ∀ U, IsCompact U → Sparse graphSpread U → ∀ δ, ∀ Z ⊆ L.window, MeasurableSet Z →
    (∀ γ : V → Γ, ∀ g ∈ Z, γ • g ∈ Z → ∀ z ∈ region (V → Hs₂) R, γ • z ∈ region _ R → γ = 1) →
    (∀ g ∈ Z, ∀ ε, e.addr ε g ∈ U → (∃ z ∈ region _ R, ∀ j, e.dist ε j z < 1) ∨ e.dist ε = e.dist δ → ε = δ) →
    ∃ Ψ q, Seed L e U p A μ u δ Ψ q ∧ IsPower 0 μ u q ∧
      ∀ g z (η : V → Γ), η⁻¹ • g ∈ Z → (∀ v j, rel (γ v j) ((η⁻¹ • z) v j) = 1) → (g, z) ∈ units 0 μ u q := by
  classical
  obtain ⟨B, decay⟩ := share_decay γ A
  have one (z) : share γ (2 • (A + 1)) z ≤ 1 := (share_anti (k := 0) (fun _ _ => Nat.zero_le _) γ z).trans (by simp [share])
  have small (η) (p : 0 < η) : ∀ᶠ R in atTop, ∀ z ∉ region _ R, share γ (2 • (A + 1)) z ≤ η := by
    obtain ⟨R, l⟩ := pow_unbounded_of_one_lt (B / η) one_lt_ell
    refine (eventually_ge_atTop R).mono fun _ le z n => (decay z).trans (div_le_of_le_mul₀ zero_le zero_le ?_)
    grw [← one_le_tower, one_mul]; exact (div_le_iff₀' p).1 (l.le.trans (le_of_not_ge fun l => n (region_mono le (mem_region_iff_height.2 l))))
  obtain ⟨R₀, far⟩ := (small _ inv_ell_pos).exists
  filter_upwards [SteinbergRankThree.Picard.exists_extension σ (V → LeafGroup) (piPolar V).ample R₀ inv_ell_pos, eventually_ge_atTop R₀] with R ext big U c s δ Z sub meas apart near
  obtain ⟨⟨x, fx, nx⟩, y, fy, ny⟩ := And.intro (exists_share γ (2 • (A + 1))) (exists_share γ (2 • (A + 1) + twists e p))
  replace ny (g z) := (ny z).trans (congrArg _ (hμ g z).symm)
  have top (g z) : ‖y z‖₊ ≤ share γ (2 • (A + 1)) z * μ.ω g z := (ny g z).trans_le (mul_le_mul_left (share_anti le_self_add ..) _)
  generalize hN : peakDeg m = N at nx hμ
  obtain ⟨W, hW⟩ := exists_eq (a' := spanWeight p (e.leaves U) {e.dist δ}ᶜ)
  have wt : IsWeight fun (_ : σ) g z => e.twist p z * W g z := by simpa only [alone, cross, pow_one, hW] using! ((alone (e := e) pos c s).isSemiAfterTwist_twist_weight (σ := σ) () {e.dist δ}ᶜ).3.1
  have eq (g) : (fun z => ‖x z‖₊ * (e.twist p z * W g z) ^ N) * (piPolar V).ω ^ 1 = fun z => share γ (2 • (A + 1)) z * μ.ω g z * W g z ^ N := by
    ext1 z
    have : (piPolar V).ω z = canonicalComponentNorm 1 z ^ N := by simp only [← hN, canonicalComponentNorm, Pi.one_apply, pow_one, ← prod_pow]; rfl
    rw [hμ, multiplicativeWeight_add, twists, multiplicativeWeight_add, Pi.mul_apply, pow_one, this, nx, show e.twist p z = canonicalComponentNorm _ z from (twist_eq start p g z).trans (canons_ω ..)]
    ring
  obtain ⟨f, times, le, close⟩ := ext 1 one_pos u o (fun g z => ‖x z‖₊ * (e.twist p z * W g z) ^ N)
    (fx.nef.isNef.1.mul (wt.pow N))
    (fun g => by simpa only [hW, Pi.mul_def, Pi.pow_def] using fx.nef.semiample.mul ((semiample start pos s {e.dist δ}ᶜ g).pow N))
    (fun g => if g ∈ Z then (y ^ expo u ·) else 0)
    (fun _ _ => ⟨{Z}, by simpa, by simp +contextual⟩) (fun g i => by split_ifs; exacts [fy.pow _, isFn_zero]) fun g => by
      split_ifs with m; swap; exact zero_mem _
      rw [eq]; refine Eventually.of_forall fun i z r => ?_
      simpa [show W g z = 1 from hW ▸ spanWeight_eq_one fun ε a b n => n (congrArg _ (near g m ε a (.inl ⟨z, r, b⟩)))] using pow_le_pow_left' (top g z) _
  simp only [eq] at le close
  have W₁ (g z) : W g z ≤ 1 := hW ▸ (alone (e := e) pos c s).weight_le_one () _ g z
  let Ψ i g z := if g ∈ Z then f g i z else 0
  have bound {R g τ} (l : g ∈ Z → ∀ z, share γ (2 • (A + 1)) z * μ.ω g z * W g z ^ N ≤ τ z) : (Ψ · g) ∈ SteinbergRankThree.Picard.bounded σ u R τ := by
    simp only [Ψ]; split_ifs with m; exacts [bounded_mono le_rfl (fun z _ => l m z) (le R g), zero_mem _]
  obtain ⟨q, power, sums, unit⟩ := exists_power (L := L) (μ := μ) (Ψ := Ψ) o (fun g z => by rw [hμ]; exact pow_pos (multiplicativeWeight_pos ..) _) fy one small top far sub
    (fun γ g a b z x y => apart γ g a b z (region_mono big x) (region_mono big y)) (times.ite meas) (fun g n => by ext; simp [Ψ, n])
    (fun R g => bound fun _ z => by grw [W₁, one_pow, mul_one]) fun g m => by
      simpa only [Ψ, m, ite_true] using bounded_mono (τ := (ℓ : ℝ≥0)⁻¹ • μ.ω g) le_rfl (fun z _ => by
        simp only [Pi.smul_apply, smul_eq_mul]; grw [W₁, one]; simp) (close g)
  refine ⟨Ψ, q, ⟨sums, fun R g => bound fun _ z => by grw [W₁, one]; simp, ⟨B, fun R g => bound fun _ z => by grw [W₁, decay, one_pow, mul_one]⟩,
    fun R g ε n a => bound fun m z => ?_⟩, power, fun g z η m e => unit g z η m (by rw [ny (η⁻¹ • g)]; simp only [share, e, one_pow, prod_const_one, one_mul])⟩
  grw [one, one_mul, pow_le_of_le_one zero_le (W₁ g z) (by simp [← hN, peakDeg])]
  rw [hW]; exact mul_le_mul_right ((alone pos c s).weight_le (v := ()) (θ := e.dist ε) (A := {e.dist δ}ᶜ) (fun k => n (near g m ε a (.inr k))) ⟨ε, rfl, a⟩ z) _

variable (σ) in
theorem exists_ideal_net (c : IsCompact U) (s : Sparse graphSpread U) : letI μ := (canonicalPowerProduct₂ V (twists e p)).1; ∃ (l : ℕ) (f : Fin l → σ → _),
    (∀ c, IsPower 0 μ u (f c) ∧ ∀ R g ε, e.addr ε g ∈ U → (f c · g) ∈ SteinbergRankThree.Picard.bounded σ u R fun z => μ.ω g z * univ.sup fun j => e.dist ε j z ^ p j) ∧
      ∀ g z (γ : V → Γ), spanWeight p (e.leaves U) .univ (γ • g) (γ • z) = 1 → ∃ c, (g, z) ∈ units 0 μ u (f c) := by
  let X := alone (e := e) pos c s
  obtain ⟨ν, hν⟩ := exists_eq (a' := (canonicalPowerProduct₂ V fun v j => e.deg v * (graphTwist * p j)).1)
  obtain ⟨i, -⟩ := σ.𝒰.nonempty_of_mem univ_mem
  let ξ : PiLine V := { ν with
    ω g z := ν.ω g z * X.weight () .univ g z
    keeps γ g z := by rw [← mul_assoc, ν.keeps, X.weight_smul]
    step R := (ν.step R).map₂ ((X.isWeight (σ := σ) () .univ).step R) (· * · i)
    nef g := by simpa only [hν, ← twist_eq start] using! semiample start pos s .univ g }
  obtain ⟨l, h⟩ := ((Minors.wide_canons (ι := V) le_rfl).add_left ξ).exists_isNet (σ := σ)
  obtain ⟨f, net⟩ := h u o
  rw [twists, map_add, AddSubmonoid.coe_add, ← hν]
  generalize (canonicalPowerProduct₂ V 1).1 = μ at net
  refine ⟨l, f, fun c => ⟨one_mul (f c) ▸ (net.power c).trans (.of_le rfl fun g z => mul_le_mul_left (mul_le_of_le_one_right' (X.weight_le_one ..)) _),
    fun R g ε a => bounded_mono le_rfl (fun z _ => (mul_right_comm ..).trans_le (mul_le_mul_right (X.weight_le (Set.mem_univ _) ⟨ε, rfl, a⟩ z) _))
      ((net.power c).1.mem R g)⟩, fun g z γ k => (net.cover (g, z)).imp fun c h => ?_⟩
  simpa [units, ξ, (X.weight_smul () γ g z).symm.trans k] using h

omit start pos o in
theorem exists_separate (n : e.start ≠ .inl e.tip) (c : IsCompact U) {C} (k : IsCompact C) (δ x R) : ∃ O, IsClosed O ∧ ∀ᶠ g in 𝓝 x, e.addr δ g ∈ interior O ∧
    (g ∈ C → ∀ ε, e.addr ε g ∈ U ∩ O → (∃ z ∈ region _ R, ∀ j, e.dist ε j z < 1) ∨ e.dist ε = e.dist δ → ε = δ) := by
  classical
  obtain ⟨y⟩ : Nonempty (V → Hs₂) := inferInstance
  obtain ⟨R', r⟩ := exists_region (update y e.tip (e.base δ y))
  obtain ⟨E, near⟩ := e.finite_near c k (R ⊔ R')
  obtain ⟨O, m, closed, sub⟩ := exists_mem_nhds_isClosed_subset ((E.erase δ).eventually_all.2 fun ε m =>
    eventually_ne_nhds (a := e.addr δ x) (b := e.addr ε x) (by simpa [Edge.addr, shift] using Lists.toQuotientGroup_injective.ne (ne_of_mem_erase m).symm))
  refine ⟨O, closed, ?_⟩
  filter_upwards [(e.continuous_addr δ).tendsto x (interior_mem_nhds.2 m), (E.erase δ).eventually_all.2 fun ε m =>
    ((e.continuous_addr ε).tendsto x).eventually_mem (closed.compl_mem_nhds fun k => sub k ε m rfl)] with g a b
  refine ⟨a, fun m ε o h => by_contra fun ne => b ε (mem_erase.2 ⟨ne, ?_⟩) o.2⟩
  obtain ⟨z, r, l⟩ | h := h
  · exact near g m z (region_mono le_sup_left r) ε o.1 l
  · exact near g m _ (region_mono le_sup_right r) ε o.1 (by rw [h]; simp [Edge.dist, e.base_update n])

variable (L A) in
theorem exists_seeds (ne : e.start ≠ .inl e.tip) (c : IsCompact U) (s : Sparse graphSpread U) :
    letI μ := (canonicalPowerProduct₂ V (peakDeg m • (2 • (A + 1) + twists e p) + twists e p)).1
    ∃ (l : ℕ) (q : Fin l → _), IsNet μ u q ∧ ∀ c, ∃ δ Ψ, Seed L e U p A μ u δ Ψ (q c) := by
  classical
  rw [map_add, map_nsmul, AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul]
  have first (γ) := exists_seed L A start pos o γ (μ := peakDeg m • (canonicalPowerProduct₂ V (2 • (A + 1) + twists e p)).1) fun g z => by rw [Line.nsmul_ω, canons_ω, canonicalComponentNorm]
  have second {U} := exists_ideal_net (U := U) σ start pos o
  generalize peakDeg m • (canonicalPowerProduct₂ V (2 • (A + 1) + twists e p)).1 = μ₁, (canonicalPowerProduct₂ V (twists e p)).1 = μ₂ at first second ⊢
  set μ := μ₁ + μ₂
  obtain ⟨R, cover⟩ := IsLamination.cocompact (P := V → Hs₂) (Γ := V → Γ) L.isOpen_window L.nonempty
  suffices ∀ 𝓕 : Filter ((V → Γ) × (V → LeafGroup) × (V → Hs₂)), (∀ {q δ Ψ}, IsPower 0 μ u q → Seed L e U p A μ u δ Ψ q → ∀ᶠ x in 𝓕, x.2 ∉ units 0 μ u q) →
      ∀ᶠ x in 𝓕, x.1⁻¹ • x.2.1 ∈ closure L.window → x.1⁻¹ • x.2.1 ∈ L.window → x.1⁻¹ • x.2.2 ∉ region (V → Hs₂) R by
    obtain ⟨l, q, a, h⟩ := exists_of_filters (p := fun q => IsPower 0 μ u q ∧ ∃ δ Ψ, Seed L e U p A μ u δ Ψ q)
      (Q := fun q (x : (V → Γ) × (V → LeafGroup) × (V → Hs₂)) => x.2 ∉ units 0 μ u q) fun 𝓕 h => this 𝓕 fun {q δ Ψ} a b => h q ⟨a, δ, Ψ, b⟩
    refine ⟨l, q, ⟨(a · |>.1), fun x => ?_⟩, (a · |>.2)⟩
    obtain ⟨γ, a, b⟩ := cover x.1 x.2
    rw [← inv_inv γ] at a b
    by_contra! n; exact h (γ⁻¹, x) n (subset_closure a) a b
  intro 𝓕 good
  generalize hC : closure L.window = C
  refine IsCompact.induction_on (s := C) (hC ▸ L.bounded) (.of_forall nofun) (fun _ _ l h => h.mono fun _ h m => h (l m))
    (fun _ _ a b => (a.and b).mono fun _ h m => m.elim h.1 h.2) fun x _ => ?_
  obtain ⟨⟨S, peaks⟩, E, near⟩ := And.intro (exists_peaks R) (e.finite_near c L.bounded R)
  let F := Fintype.piFinset fun _ : V => Fintype.piFinset fun _ : Fin 2 => S
  obtain ⟨R', seed⟩ := (F.eventually_all.2 fun γ _ => first γ).exists
  obtain ⟨Y, y, mem, apart⟩ := exists_apart (V → Hs₂) (V → Γ) R' x
  choose O closed sep using (exists_separate ne c L.bounded · x R')
  obtain ⟨Z, sep, z, mem⟩ := _root_.eventually_nhds_iff.1 (((insert 1 E).eventually_all.2 fun δ _ => sep δ).and (y.mem_nhds mem))
  refine ⟨Z, mem_nhdsWithin_of_mem_nhds (z.mem_nhds mem), Eventually.mono (p := fun x : (V → Γ) × _ × (V → Hs₂) => ∀ γ ∈ F, ∀ δ ∈ insert 1 E, x.1⁻¹ • x.2.1 ∈ Z ∩ L.window →
    (∀ v j, rel (γ v j) ((x.1⁻¹ • x.2.2) v j) = 1) → spanWeight p (e.leaves (U \ interior (O δ))) .univ (x.1⁻¹ • x.2.1) (x.1⁻¹ • x.2.2) ≠ 1)
      (F.eventually_all.2 fun γ f => (eventually_all_finset _).2 fun δ d => ?_) fun x h a b r => ?_⟩
  · obtain ⟨Ψ, q, seed, power, unit⟩ := seed γ f _ (c.inter_right (closed δ)) (s.mono le_rfl Set.inter_subset_left) δ (Z ∩ _) Set.inter_subset_right
      (z.inter L.isOpen_window).measurableSet (fun γ g a b => apart γ g (sep _ a.1).2 (sep _ b.1).2) fun g m => ((sep g m.1).1 δ d).2 (subset_closure m.2)
    obtain ⟨l, f, sect, net⟩ := second (c.diff (isOpen_interior (s := O δ))) (s.mono le_rfl Set.sdiff_subset)
    have this (k) := good (by simpa only [zero_add] using power.mul (sect k).1) (seed.mul (U' := U) power.1.1 (sect k).1.1 fun R g ε m =>
      (sect k).2 R g ε ⟨m.1, fun k => m.2 ⟨m.1, interior_subset k⟩⟩)
    filter_upwards [eventually_all.2 this] with x h a b w
    obtain ⟨k, m⟩ := net _ _ _ w
    exact h k (by simpa only [zero_add] using SteinbergRankThree.Picard.units_mul ⟨unit _ _ _ a b, m⟩)
  generalize x.1⁻¹ • x.2.1 = g at *; generalize x.1⁻¹ • x.2.2 = y at *
  choose γ f one using fun v j => peaks _ (mem_region_pi.1 (mem_region_pi.1 r v) j)
  replace h (δ d) := h γ (Fintype.mem_piFinset.2 fun v => Fintype.mem_piFinset.2 (f v)) δ d ⟨a, b⟩ one
  refine h 1 (by simp) (spanWeight_eq_one fun δ m l _ => ?_)
  have d := mem_insert_of_mem (b := 1) (near g (subset_closure b) y r δ m.1 l)
  refine h δ d (spanWeight_eq_one fun ε m' l' _ => ?_)
  obtain ⟨j, far⟩ := s _ _ m.1 m'.1 (by rintro rfl; exact m'.2 ((sep g a).1 δ d).1) (e.start.elim y Prod.snd)
  exact ((lt_add_one _).trans_le (le_sup_right.trans far)).not_ge
    (spread_le_of_gap ((gap_triangle _ (y e.tip j) _).trans_lt (max_lt (l j) ((gap_comm ..).trans_lt (l' j)))))

end

end SteinbergForms.Lam.Graphs
