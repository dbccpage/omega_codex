import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Koszul.Action
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Koszul.SingleLeaf
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Koszul

noncomputable section

namespace SteinbergRankThree

open GaussianFoundations Maass RankTwoForms Half Lam Cuts Filter Topology MeasureTheory MulOpposite Finset
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H κ α : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  [Group Γ] [MulAction Γ P] [MulAction Γ H] {ρ : σ → H → P → ℝ≥0} {μ : Picard.Line P Γ H} {v w : ℝ} {q : κ → σ → H → P → Cl}

theorem Lam.Cuts.schwarz_le_dip_pow_mul [OpensMeasurableSpace H] (L : Cuts K P H) (n : IsNef ρ) (R ε) :
    ∀ᶠ t in atBot, ∀ s ∈ L.ball (R + 1) t, L.Le s ρ → L.Le s fun i g z => lowerOnPatch .univ R 1 g z ^ expo ε i * ρ i g z := by
  obtain ⟨𝕜₀, field⟩ := L.exists_field n
  obtain ⟨𝕜, le, sc⟩ := ((eventually_ge_atTop 𝕜₀).and n.schwarz).exists
  obtain ⟨u, sc⟩ := sc R _ L.bounded
  filter_upwards [eventually_lt_atBot (0 - u), eventually_lt_atBot (-ε - u)] with t a b s m l
  have o : L.LeOver 𝕜 s ρ := by simpa using (field s 0 (by simpa using l)).enlarge le
  refine ⟨l.1, 𝕜, (Models.var ()).leOver (s := fun _ => s) (fun _ => n.1) (fun _ => o) ?_⟩
  filter_upwards [L.shadow_obeys 𝕜 (fun _ : Unit => s) _, (Models.var ()).bdd (s := fun _ => s) (𝕜 := 𝕜) m (.of_forall fun _ _ _ h => h _)] with x ob small R' δ d
  filter_upwards [sc, small, ob.2.2 () R, ob.2.2 () R', size_le_inv_pow_exponent (lt_sub_iff_add_lt.1 a) (lt_sub_iff_add_lt.1 b)] with i sc small f f' le
  refine ⟨f.1, fun z r => le_mul_of_one_le_of_le (one_le_size.2 d.le) ?_⟩
  simp only [lowerOnPatch]; split_ifs with k
  · grw [sc _ (subset_closure (ob.1 i)) 1 _ _ (by simpa using f) small z k.2, ← size_add, le]
  · simpa using f'.2 z r

namespace Picard

variable [LinearOrder κ]

theorem models_approx [OpensMeasurableSpace H] (L : Cuts K P H) (h : ∀ c, IsTimes (q c)) (π : SimpleFunc H H) (e : Finset κ → α) (S : Finset κ) :
    L.Models (fun s => ∑ c ∈ S, (-1 : ℤ) ^ #(S.filter (· < c)) • L.approx (q c) (s (e (S.erase c))) π) fun i g f => koszul (q · i (π g)) (fun S => f (e S)) S := by
  classical
  refine (Models.sum (F := S) fun c _ => (Models.sum (F := π.range) fun g _ => ((Models.var (e (S.erase c))).mul ((h c).isMult g)).only
    (π.measurableSet_fiber g)).intSmul ((-1) ^ #(S.filter (· < c)))).congr (fun _ => rfl) fun i g f => sum_congr rfl fun c _ => ?_
  simp [mul_assoc]

namespace IsNet

variable [Fintype κ] (h : IsNet μ w q) (pos : 0 < w) (v0 : 0 < v)
include h pos v0

theorem koszul_near [OpensMeasurableSpace H] (L : Cuts K P H) (n : IsNef ρ) (nef : ∀ k, IsNef (μ.term ρ v w k)) {f : Finset κ → L.Fun}
    (l : ∀ S, L.Le (f S) (μ.term ρ v w #S)) (e : kos (fun c => L.times (q c)) f = 0) (R t) :
    ∃ x : Finset κ → L.Fun, (∀ S, L.Le (x S) (μ.term ρ v w #S)) ∧ ∀ S, f S - kos (fun c => L.times (q c)) x S ∈ L.ball R t := by
  classical
  have Q (c) := (h.power c).toIsTimes
  choose b bdd using fun R => (eventually_all.2 fun S : Finset κ => (nef #S).1.eventually_le R L.bounded).exists
  obtain ⟨π, far, near⟩ := ((eventually_all.2 fun c => (Q c).times_sub_approx L R (b (R + 1)) t).and
    (eventually_all.2 fun c => steps_fine ((Q c).step R (t - b R)) L.bounded)).exists
  have E := (IsMetric.size (σ := σ) (H := H) t).1.sup <| (IsWeight.of_bounded (ω := fun z => if z ∈ region P R then 0 else 1) fun _ => ⟨1, by aesop⟩).mul <|
    ((IsWeight.const 1).sup (.finsetSup (s := univ ×ˢ π.range) fun a _ => ((Q a.1).isMult a.2).isWeight)).mul
      (.finsetSup (s := univ) fun (S : Finset κ) _ => (nef #S).1)
  have lim (S : Finset κ) : Tendsto (fun π => ∑ c ∈ S, (-1 : ℤ) ^ #(S.filter (· < c)) • L.approx (q c) (f (S.erase c)) π) (steps H) (𝓝 0) := by
    rw [← show _ = (0 : L.Fun) from congrFun e S]; exact tendsto_finsetSum _ fun c _ => ((Q c).tendsto_approx _).zsmul _
  obtain ⟨x, le, eq⟩ := transfer (τ := Sum.elim _ _) (fun S => .var S) (fun S => (models_approx L Q π Sum.inl S).add (.var (.inr S)))
    (fun S => (nef #S).1) (Sum.forall.2 ⟨fun S => (nef #S).1, fun _ => E⟩) l <| by
    filter_upwards [h.exists_depth pos v0 n nef L.bounded] with 𝕜 k
    choose T k using fun R => k R t
    choose π' win fib same small using fun R => ((steps_mem L.isOpen_window.measurableSet).and <|
      (π.range.eventually_all.2 fun g _ => steps_mem (π.measurableSet_fiber g)).and <|
      (eventually_all.2 fun S : Finset κ => steps_fine ((nef #S).step R).fine L.bounded).and <|
      eventually_all.2 fun S => Jets.tendsto_zero.1 (lim S) (R + 1) (T R)).exists
    filter_upwards [L.shadow_obeys 𝕜 f _, eventually_countable_forall.2 fun R => eventually_all.2 fun S =>
      (models_approx L Q (π' R) id S).bdd (𝕜 := 𝕜) (s := f) (small R S) (.of_forall fun _ _ _ k => isFn_koszul (fun c => (Q c).isFn _ _) k _)] with x ob small _ R' _ δ d
    filter_upwards [eventually_all.2 (small R'), eventually_all.2 (ob.2.2 · R'), eventually_all.2 (bdd R),
      (π' R').range.eventually_all.2 fun g _ => eventually_imp_distrib_left.2 fun m : g ∈ L.window =>
        (k R' g (subset_closure m)).and (eventually_all.2 (near · g m))] with i small hf bdd k
    obtain ⟨k, near⟩ := k _ (SimpleFunc.mem_range_self ..) ((win R' _).2 (ob.1 i))
    rw [show π (π' R' (x.g i)) = π (x.g i) from (fib R' _ (π.mem_range_self _) _).2 rfl] at near
    replace same (S : Finset κ) (z) (r : z ∈ region P R') : μ.term ρ v w #S i (x.g i) z = _ := congr($(same R' S _ (ob.1 i)) i ⟨z, r⟩)
    obtain ⟨y, a, c⟩ := k _ (fun S => Sec_mono le_rfl (fun z r => (same S z r).le) (hf S)) small
    replace a (S) : y S ∈ Sec 𝕜 (region P R') (μ.term ρ v w #S i (x.g i)) := Sec_mono le_rfl (fun z r => (same S z r).ge) (a S)
    have one := one_le_size (i := i) |>.2 d.le
    refine ⟨Sum.elim y fun S => x.f i S - Half.koszul (q · i (π (x.g i))) y S, Sum.forall.2 ⟨fun S => Sec_mono le_rfl (fun _ _ => le_mul_of_one_le_left' one) (a S),
      fun S => ⟨(hf S).1.sub (isFn_koszul (fun c => (Q c).isFn _ _) (fun S => (a S).1) _), fun z r => le_mul_of_one_le_of_le one ?_⟩⟩, by simp⟩
    simp only [Sum.elim_inr, Pi.sub_apply]; split_ifs with m
    · have := nnnorm_add_le_of (c S z r) ((koszul_le_mul (q := (q · i (π' R' (x.g i))) - (q · i (π (x.g i)))) (near · z m)
        (fun S => ((a S).2 z r).trans (bdd S _ (subset_closure (ob.1 i)) z m)) S).trans_eq (by rw [← size_add, sub_add_cancel]))
      simpa [Koszul.sub_koszul] using this
    · have le (S : Finset κ) := le_sup (f := fun S : Finset κ => μ.term ρ v w #S i (x.g i) z) (mem_univ S)
      rw [one_mul]; exact le_sup_of_le_right <| nnnorm_sub_le_of (le_mul_of_one_le_of_le le_sup_left (((hf S).2 z r).trans (le S))) <|
        koszul_le_mul (fun c => le_sup_of_le_right (le_sup_of_le (b := (c, π (x.g i))) (by simp) le_rfl)) (fun S => ((a S).2 z r).trans (le S)) S
  refine ⟨fun S => x (.inl S), fun S => le _, fun S => ?_⟩
  rw [← eq S, add_sub_right_comm, ← neg_sub]; simp only [kos, ← sum_sub_distrib, ← smul_sub]
  exact add_mem (neg_mem (sum_mem fun c _ => zsmul_mem (far c _ ((le (.inl _)).bdd ((bdd _ _).mono fun _ l g m => l g (subset_closure m)))) _))
    ((le (.inr S)).bdd (.of_forall fun i g _ z r => by simp [r]))

variable [IsLamination P Γ H] (L : Label K P Γ H) {p : Polarisation P Γ} (wide : IsWide p.ω ρ) {j : ℕ → Cocycle σ P Γ}
  (same : ∀ k, (j (k + 1)).Same (j k * μ.cocycle w)) {f : Finset κ → L.Fun} (e : kos (fun c => L.times (q c)) f = 0)
include wide same e

theorem koszul_le (keeps : ∀ k, (j k).Keeps (μ.term ρ v w k)) (m : ∀ S, f S ∈ L.sections (j #S) ∧ L.Le (f S) (μ.term ρ v w #S)) :
    ∃ x : Finset κ → L.Fun, (∀ S, x S ∈ L.sections (j #S) ∧ L.Le (x S) (μ.term ρ v w #S)) ∧ kos (fun c => L.times (q c)) x = f := by
  lamination_instances P Γ H
  have Q (c) := (h.power c).toIsSect
  have wd (k) : IsWide p.ω (μ.term ρ v w k) := μ.isWide_term wide v w k
  let A := kosMap fun c => L.times (q c)
  refine L.solve A (M := A.ker ⊓ .pi .univ fun S => L.sections (j #S)) (wd #·) (wd #·) (keeps #·) (keeps #·)
    (continuous_pi fun S => continuous_finsetSum _ fun c _ => (continuous_zsmul _).comp (((Q c).continuous_times (L := L.toCuts)).comp (continuous_apply (S.erase c))))
    (fun s m S => m.2 S trivial) (fun x m => ⟨kos_kos (fun a b => (Q a).commute_times (Q b).1) x, fun S _ => kos_mem fun c u => ?_⟩)
    (fun τ u x l S => Le.sum fun c m => Le.sign ?_ _) ?_ f ⟨e, fun S _ => (m S).1⟩ fun S => (m S).2
  · dsimp only; rw [← card_erase_add_one u]
    exact (Q c).times_mem_sections (fun γ => (same _ γ).mono fun i e => by rw [← e]; ext; simp) (m _)
  · refine (Q c).le_times (l _) ((wd _).1.mul u) fun R g => ((Q c).le R g).mono fun i l z r => ?_
    simp only [Line.zero_ω, one_pow, mul_one] at l
    simp only [Pi.mul_apply, Line.term]; grw [l z r, ← card_erase_add_one m]; exact le_of_eq (by ring)
  filter_upwards [wide.shade (Γ := Γ) p.ample] with ε n τ sh R s m l
  replace n := (n τ sh).1
  obtain ⟨t, k⟩ := (eventually_all.2 fun S : Finset κ => L.schwarz_le_dip_pow_mul (μ.isNef_term n v w #S) R ε).exists
  obtain ⟨x, a, b⟩ := h.koszul_near pos v0 L.toCuts n (μ.isNef_term n v w) (fun S => (l S).trans fun _ _ _ => (mul_right_comm ..).le) m.1 (R + 1) t
  refine ⟨x, fun S => (a S).trans fun _ _ _ => (mul_right_comm ..).le, fun S => (k S _ (b S) (.sub ((l S).trans fun _ _ _ => (mul_right_comm ..).le)
    (.sum fun c m => Le.sign ?_ _))).trans fun i g z => ?_⟩
  · refine (Q c).le_times (a _) (μ.isNef_term n ..).1 fun R g => ((Q c).le R g).mono fun i l z r => ?_
    simp only [Line.zero_ω, one_pow, mul_one] at l
    simp only [Line.term]; grw [l z r, ← card_erase_add_one m]; exact le_of_eq (by ring)
  · simp only [Line.term]; grw [← sh.mul_dip_one_le_dip]; exact le_of_eq (by ring)

theorem koszul_of_eq {τ : ℕ → σ → H → P → ℝ≥0} (eq : ∀ k, ∀ᶠ i in σ.𝒰, ∀ g z, τ k i g z = ρ i g z * μ.ω g z ^ (expo v i + k * expo w i))
    (keeps : ∀ k, (j k).Keeps (τ k)) (m : ∀ S, f S ∈ L.T (j #S) (τ #S)) :
    ∃ x : Finset κ → L.Fun, (∀ S, x S ∈ L.T (j #S) (τ #S)) ∧ kos (fun c => L.times (q c)) x = f := by
  choose t l using fun S => mem_span_le.1 (m S).2
  obtain ⟨T, le⟩ := Finite.exists_le t
  obtain ⟨x, u, k⟩ := h.koszul_le pos v0 L wide same (f := op (dilate K (-T)) • f) (by rw [kos_smul, e, smul_zero])
    (fun k => (keeps k).congr ((eq k).mono fun _ => funext₂)) fun S => ⟨Submodule.smul_mem _ _ (m S).1,
      (le_dilate.2 (l S)).mono fun _ => (eq #S).mono fun i e _ _ _ _ => by grw [le S]; simp [size_neg, e, Line.term]⟩
  refine ⟨op (dilate K T) • x, fun S => Submodule.smul_mem _ _ ⟨(u S).1, Submodule.subset_span ?_⟩, ?_⟩
  · exact (u S).2.mono fun _ => (eq #S).mono fun i e _ _ _ _ => (e ..).ge
  · rw [kos_smul, k, smul_smul, ← op_mul, ← dilate_add]; simp

omit same in
theorem koszul {j : Cocycle σ P Γ} (keeps : j.Keeps ρ) : (∀ S, f S ∈ L.T (j * μ.cocycle (v + #S * w)) (ρ * μ.weight (v + #S * w))) →
    ∃ x : Finset κ → L.Fun, (∀ S, x S ∈ L.T (j * μ.cocycle (v + #S * w)) (ρ * μ.weight (v + #S * w))) ∧ kos (fun c => L.times (q c)) x = f := by
  have eq (k : ℕ) : ∀ᶠ i : σ in σ.𝒰, expo (v + k * w) i = expo v i + k * expo w i := by
    filter_upwards [scaledExponent_add v0.le (by positivity : 0 ≤ k * w), eventually_exponent_nat_mul k w] with i a b; rw [a, b]
  refine h.koszul_of_eq pos v0 L wide (j := fun k => j * μ.cocycle (v + k * w)) (τ := fun k => ρ * μ.weight (v + k * w)) (fun k γ => ?_) e
    (fun k => (eq k).mono fun i e g z => e ▸ rfl) fun k => keeps.mul (μ.keeps_weight _)
  filter_upwards [eq k, eq (k + 1)] with i a b
  ext z; change _ * _ ^ _ = _ * _ ^ _ * _ ^ _; rw [a, b]; ring

end IsNet

end Picard

end SteinbergRankThree
