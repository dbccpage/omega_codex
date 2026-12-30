import Gln.GaussianModel.Ramanujan.Labels.Digits.BasicStates
import Gln.GaussianModel.Ramanujan.Labels.Digits.TestStatistic
import Gln.GaussianModel.Foundations.Sites.Supports

noncomputable section

namespace RamanujanBound.Labels
open GaussianFoundations MeasureTheory Filter Real Entropy Finset

namespace Digits
variable {Γ Ω G : Type} [Group Γ] [MulAction Γ Ω] [MeasurableSpace Ω] [Group G] {a : Γ → Ω → G}

theorem exists_family (L : Lin) [Sited L] [Complete L] [IsGaussian L] {S : Finset G} {Ω₀ : Set Ω} {r N : ℕ} {R : Fin (r + 1) → Bool → Ω → Ω → Prop}
    {p C η β ε : ℝ} (T : ∀ v, Stage a S Ω₀ (R v) p C η N) (n : ℕ) (hN : 0 < N) (hβ : 0 < β) (size : β ^ 2 * (p * N ^ 4) = 1 / 288)
    (short : C * N ^ 3 ≤ p * N ^ 4) (small : ∀ j ≤ n, 2 * (β * √(j * η) + β / (N ^ 2 : ℕ) * √(j * (C * N ^ 3))) ≤ ε) :
    ∃ Φ : Family L a S Ω₀ ε n, log (Nat.card Φ.U) ≤ (r + 1) * (C * N ^ 4) ∧ ∀ v, ∀ ω₀ ∈ Ω₀, ∀ A B,
      (∀ ω ∈ Ω₀ ∩ A, R v true ω₀ ω) → (∀ ω ∈ Ω₀ ∩ B, R v false ω₀ ω) → Φ.Tells (r + 1) (Ω₀ ∩ A) (Ω₀ ∩ B) := by
  have hw := pow_pos hN 2
  let pl (j : Fin (n + 1)) := Fin.ofNat (r + 1) j
  let f := Fin.ofNat (n + 1)
  have ne {i j} (l : i < j) (l' : j < n) : f i ≠ f j := by simp [f, Fin.ext_iff, Nat.mod_eq_of_lt, l'.le, (l.trans l').le, l.ne]
  obtain ⟨M, sites, -, disj, on⟩ := IsGaussian.product (L := L) fun j => (T (pl j)).X
  let ϖ (y : ∀ v, Equiv.Perm (T v).X) (j) (x : ∀ j, (T (pl j)).X) := y (pl j) (x j)
  have un (y j) : Uniform (ϖ y j) := fun g =>
    ((Lens.apply (A := fun j => (T (pl j)).X) j).uniform fun x => g (y _ x)).trans (uniform_equiv (y _) g)
  have on (y j) (P : Var _) : (M.flag (P.comap (ϖ y j))).In (On (sites j) ·) := by
    simpa using on (P := P.comap (ϖ y j)) (I := {j}) fun x x' h => by simp [ϖ, h j rfl]
  let P (y) (u : ∀ v, (T v).U) (j i) := ((T (pl j)).P (u _) i).comap (ϖ y j)
  let Q (y u j i) := (range j).sup fun ν => P y u (f ν) i
  have mP (y u j) : Monotone (P y u j) := fun _ _ l => Var.comap_mono _ ((T _).mono _ l)
  have mQ (y u j) : Monotone (Q y u j) := fun _ _ l => sup_mono_fun fun _ _ => mP _ _ _ l
  have odd : Monotone fun i : ℕ => 2 * i + 1 := fun _ _ _ => by dsimp only; omega
  refine ⟨{
    Y := ∀ v, Equiv.Perm (T v).X, U := ∀ v, (T v).U
    act g := Equiv.mulLeft fun v => (T v).act g
    act_mul g p h q r := Equiv.ext fun y => funext fun v => by simp [(T v).act_mul g p h q r, mul_assoc]
    u := simplePi fun v => (T v).u
    sites j := sites (f j)
    disjoint i j l l' := disj (ne l l')
    ψ y u j := state M β (N ^ 2) fun i => P y u (f j) (2 * i + 1)
    on y u t j _ := state_in M (On.closed _) (fun _ => on _ _ _) t
    prod y u j := state M β (N ^ 2) fun i => Q y u j (2 * i + 1)
    prod_zero _ _ := state_bot M hβ hw
    prod_succ y u j l s _ t ht := ?_, move γ ω y h h' m j l := ?_ }, ?_, fun v ω₀ h₀ A B hA hB y j l => ?_⟩
  · simp only [Q, range_add_one, sup_insert, sup_comm (P ..)]
    refine state_sup M hβ hw ((mQ y u j).comp odd) ((mP y u _).comp odd) (fun i => (Var.H_sup_le ..).antisymm ?_) ht
    let e := Lens.apply (A := fun j => (T (pl j)).X) (f j)
    have := info_mono (k := (Q y u j (2 * i + 1)).val) (c := (P y u (f j) (2 * i + 1)).val) (k' := e.rest) (c' := e.get)
      (fun x x' h => Var.val_finsetSup.2 fun ν m => by
        have := congrFun (e.rest_eq_iff.1 h) (f ν)
        rw [Lens.apply_set, Function.update_of_ne (ne (mem_range.1 m) l)] at this
        simp [P, ϖ, this]) fun x x' (h : x _ = x' _) => by simp [P, ϖ, h]
    rw [info_comm e.rest, e.info_rest, info_eq, ← Var.H_sup] at this
    exact sub_nonpos.1 this
  · have move {i} (l : i < 2 * N ^ 2) (j) := (T (pl j)).move γ ω h h' m i l
    rw [distance_comm]
    refine (distance_weave M hβ hw (mQ ..) (mQ ..) (fun i l => extra_sup_sup (η := η) fun ν => ?_) (fun i l => extra_sup_sup fun ν => ?_)
      (extra_sup_sup fun ν => (extra_comap (un _ _) ..).trans_le ((T _).short _))).trans (by rw [card_range]; exact small j l)
    · have := (move l (f ν)).1
      rwa [← extra_comap (un y _), Var.comap_comap] at this
    · have := (move l (f ν)).2
      rwa [← extra_comap (un y _), Var.comap_comap] at this
  · rw [Nat.card_pi, Nat.cast_prod, log_prod fun v _ => Nat.cast_ne_zero.2 Nat.card_pos.ne']
    exact (sum_le_sum fun v _ => (T v).card).trans_eq (by simp)
  obtain ⟨i, hi, rfl⟩ : ∃ i ∈ Set.Ico j (j + (r + 1)), pl (f i) = v := by
    obtain ⟨i, m, e⟩ := mem_image.1 ((Nat.image_Ico_mod j (r + 1)).ge (mem_range.2 v.2))
    rw [mem_Ico] at m
    exact ⟨i, m, Fin.ext (by simp [pl, f, Nat.mod_eq_of_lt (by omega : i < n + 1), e])⟩
  obtain ⟨A', B', V, large, reads⟩ := (T (pl (f i))).reads ω₀ h₀
  let M' := pull M (un y (f i))
  obtain ⟨t, on, test⟩ := exists_test_reads (C := On (sites (f i))) M' (on y _) hβ hw (V := V) (by grw [← large]; linarith) A' B' (N ^ 4)
  have key (yes ω) (h : ω ∈ Ω₀) (k : R (pl (f i)) yes ω₀ ω) : ∃ ψ, t.chance ψ ∈ (bif yes then Set.Ioi (5 / 6) else Set.Iio (1 / 6)) ∧
      (state M β (N ^ 2) fun k => P y (fun v => (T v).u ω) (f i) (2 * k + 1)).distance ψ ≤ 1 / 6 := by
    obtain ⟨D, r, l, l'⟩ := reads ω h yes k
    have m := (T (pl (f i))).mono ((T _).u ω)
    refine ⟨_, test yes D r, ?_⟩
    rw [state_congr M (M' := M') (P' := fun k => (T _).P ((T _).u ω) (2 * k + 1)) fun _ _ => rfl]
    refine (distance_near M' hβ hw (η := p * N ^ 4 + p * N ^ 4) (m.comp odd) monotone_const (fun k _ => ?_) fun k lt => ?_).trans_eq ?_
    · exact (extra_mono le_rfl (m (Nat.zero_le _))).trans (le_add_of_le_of_nonneg l ((extra_nonneg ..).trans l))
    · exact (extra_mono (m (by dsimp only; omega)) le_rfl).trans ((extra_triangle ..).trans (add_le_add (((T _).short _).trans short) l'))
    · rw [← sqrt_sq hβ.le, ← sqrt_mul (sq_nonneg _), show β ^ 2 * (p * N ^ 4 + p * N ^ 4) = (1 / 12) ^ 2 by linarith, sqrt_sq] <;> norm_num
  refine ⟨i, hi, t, on, fun ω h => ?_, fun ω h => ?_⟩
  · obtain ⟨ψ, c : 5 / 6 < t.chance ψ, d⟩ := key _ ω h.1 (hA ω h)
    have := (chance_sub_le t ψ _).trans ((distance_comm ..).trans_le d)
    exact le_trans (by linarith) (sub_le_comm.1 this)
  · obtain ⟨ψ, c : t.chance ψ < 1 / 6, d⟩ := key _ ω h.1 (hB ω h)
    exact (sub_le_iff_le_add.1 ((chance_sub_le t _ ψ).trans d)).trans (by linarith)

end Digits

open Digits in
theorem hasLogarithmicTests_of_adelic_action (L : Lin) [Sited L] [Complete L] [IsGaussian L] {Γ Ω : Type} [Group Γ] [MulAction Γ Ω] [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (c : AdelicCoords Γ Ω) (sep : ∀ ω ω', c.real.u ω = c.real.u ω' → (∀ (ℓ : ℕ) [Fact ℓ.Prime], (c.adic ℓ).u ω = (c.adic ℓ).u ω') → ω = ω')
    (μ : Measure Ω) [IsFiniteMeasure μ] : HasLogarithmicTests L c.a μ := by
  intro S κ _ P ε hε
  obtain ⟨Ω₀, m, small, bdd, r, δ, hδ, apart⟩ := exists_apart (place c) (place_injective c sep) μ P hε
  choose K one bdd using bdd
  obtain ⟨p, hp, h⟩ := ((eventually_gt_atTop 0).and
    (eventually_all.2 fun v : Fin (r + 1) => (place c v).exists_stage S (one v) (bdd v) (half_pos hδ))).exists
  choose κ' _ Q fine h using h
  obtain ⟨C, hC, h⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 h)).exists
  refine ⟨Ω₀, _, inferInstance, simplePi Q, r + 1, m, small, fun D => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (|D| * (1 + (r + 1) * C))
  have k₀ : (0 : ℝ) < k := hk.trans_le' (by positivity)
  set η := (ε / 4) ^ 2 * (288 * p) / k
  have hη : 0 < η := by positivity
  have big {x : ℝ} (h : 0 < x) : ∀ᶠ N : ℕ in atTop, C ≤ x * N := (tendsto_natCast_atTop_atTop.const_mul_atTop h).eventually_ge_atTop C
  obtain ⟨N, hN, n₁, n₂, T⟩ := ((eventually_gt_atTop 0).and ((big hp).and ((big hη).and (eventually_all.2 fun v => h v η hη)))).exists
  obtain ⟨β, hβ, sq⟩ : ∃ β > 0, β ^ 2 = (288 * p * N ^ 4)⁻¹ := ⟨_, sqrt_pos.2 (by positivity), sq_sqrt (x := (288 * p * N ^ 4)⁻¹) (by positivity)⟩
  obtain ⟨Φ, card, tells⟩ := exists_family L (ε := ε) (fun v => (T v).some) (k * N ^ 4) hN hβ (by rw [sq]; field_simp) (by grw [n₁]; linarith) fun j l => by
    have root {x y : ℝ} (p : 0 ≤ x) (e : x ^ 2 * y = (ε / 4) ^ 2) : x * √y = ε / 4 := by
      rw [← sqrt_sq p, ← sqrt_mul (sq_nonneg _), e, sqrt_sq (by positivity)]
    grw [l, n₂]
    rw [root hβ.le (by simp only [sq, η]; push_cast; field_simp), root (by positivity) (by simp only [div_pow, sq, η]; push_cast; field_simp)]
    linarith
  refine ⟨_, Φ, ?_, fun ω h ω' h' ne => ?_⟩
  · have := log_natCast_nonneg (Nat.card Φ.U)
    push_cast
    grw [← hk, mul_assoc]; gcongr
    exacts [le_abs_self D, by linarith [one_le_pow₀ (n := 4) (Nat.one_le_cast (α := ℝ).2 hN)]]
  obtain ⟨v, i, far⟩ := apart ω h ω' h' ne
  refine tells v ω h _ _ (fun x k => congrFun k.2 v) fun x k => ⟨i, ?_⟩
  have := fine v x k.1 ω' h' (congrFun k.2 v) i
  simp only [← dist_eq_norm] at far this ⊢
  linarith [dist_triangle_left ((place c v).c.u ω i) ((place c v).c.u ω' i) ((place c v).c.u x i)]

end RamanujanBound.Labels
