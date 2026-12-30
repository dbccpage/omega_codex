import Gln.Motives.AbelianVarieties.Shtukas.State.BetaVirtualLattice
import Gln.Motives.AbelianVarieties.Shtukas.State.LatticeTransferenceShortVectors
open scoped FiniteCoverTheory.Flags

set_option linter.unusedVariables false
namespace ShtukaTheory.State
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology Adic Finset
open AbelianMotives.Flags.U (cadd dil size pair len)

theorem pow_dvd_of_mul {l n e : ℕ} {d v : ℤ} (hl : 0 < l) (hd : d ≠ 0) (le : d.natAbs ≤ 2 ^ e)
    (h : (l : ℤ) ^ (n + e) ∣ d * v) : (l : ℤ) ^ n ∣ v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rw [← Nat.cast_pow, Int.natCast_dvd, ← Nat.factorization_prime_le_iff_dvd (by positivity) (by simp [*])] at h ⊢
  intro p hp
  have a := h p hp
  have b := Nat.factorization_le_of_le_pow (le.trans (Nat.pow_le_pow_left hp.two_le e))
  rw [Int.natAbs_mul, Nat.factorization_mul (by simpa) (by simpa)] at a
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply] at a ⊢
  rcases (l.factorization p).eq_zero_or_pos with z | z
  · simp [z]
  · nlinarith

section
variable {I : Index} {S : I → System} {φ : Fibre I S} {ι : Type} [Fintype ι] {X X' : I → Type} [∀ i, AddCommGroup (X i)]
  [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X i)] [∀ i, Finite (X' i)] {b : ι → K φ X'}

theorem IsStateFlag.rank_inf {a : K φ X} (h : IsStateFlag a) {D : ι → ∀ i, AddSubgroup (X' i)} (k : ∀ j, IsFibreBox (b j) (D j))
    {f : ι → ∀ i, X i →+ X' i} (m : ∀ j, IsShearInvariantPair a (b j) (f j)) {A B : ∀ i, AddSubgroup (X i)}
    (le : ∀ᶠ i in I.𝒰, ∀ x ∈ A i, (∀ j, f j i x ∈ D j i) ∧ ((∀ j, f j i x = 0) → x ∈ B i)) : rank a B ≤ rank a A := by
  classical
  have anti {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] {a : K φ X} (h : IsStateFlag a) {A B : ∀ i, AddSubgroup (X i)}
      (le : ∀ᶠ i in I.𝒰, A i ≤ B i) : rank a B ≤ rank a A :=
    le_of_eq_of_le (congrArg (-U.pair _ ·) ((same_iff (tame_quot h.sample _).normed (tame_quot h.sample _).normed).1
      (.of_eq (le.mono fun i le => by simp only [sup_of_le_right le])))) (h.rank_anti (D := fun i => A i ⊔ B i) fun _ => le_sup_left)
  have key (s : Finset ι) : (rank a fun i => A i ⊓ s.inf fun j => (f j i).ker) ≤ rank a A := by
    induction s using Finset.induction with
    | empty => simp
    | insert j s _ ih =>
      have r := (m j).rank_le' h (k j).st (fun i => A i ⊓ s.inf fun j => (f j i).ker) fun _ => ⊥
      have q := anti (k j).st (A := fun i => (A i ⊓ s.inf fun j => (f j i).ker).map (f j i)) (B := D j)
        (le.mono fun i le => AddSubgroup.map_le_iff_le_comap.2 fun x hx => (le x hx.1).1 j)
      simp only [bot_sup_eq, AddMonoidHom.comap_bot, (k j).rank_bot, (k j).rank_eq] at r q
      simp only [inf_insert, inf_comm (f j _).ker, ← inf_assoc]
      linarith
  exact (anti h (A := fun i => A i ⊓ univ.inf fun j => (f j i).ker) (le.mono fun i le x hx => (le x hx.1).2 fun j =>
    Finset.inf_le (f := fun j => (f j i).ker) (mem_univ j) hx.2)).trans (key univ)

theorem IsStateFlag.sum_rank_le [DecidableEq ι] {a : K φ fun i => ι → X' i} (h : IsStateFlag a) (k : ∀ j, IsStateFlag (b j))
    (m : ∀ j, IsShearInvariantPair (b j) a fun i => AddMonoidHom.single (fun _ => X' i) j) : ∑ j, rank (b j) (fun _ => ⊥) ≤ rank a fun _ => ⊥ := by
  have key (s : Finset ι) : ∑ j ∈ s, rank (b j) (fun _ => ⊥) ≤ rank a fun _ => .pi s fun _ => ⊥ := by
    induction s using Finset.induction with
    | empty => exact h.rank_nonneg _
    | insert j s n ih =>
      rw [sum_insert n]
      have r := (m j).rank_le' (k j) h (fun _ => ⊤) fun _ => .pi (insert j s : Finset ι) fun _ => ⊥
      rw [rank_top, zero_add] at r
      refine le_trans (add_le_add ((k j).rank_anti fun i x hx => ?_) (ih.trans (h.rank_anti fun i => sup_le ?_ ?_))) r
      · simpa using hx.2 j (by simp)
      · exact fun x hx l hl => hx l (mem_insert_of_mem hl)
      · rintro _ ⟨x, -, rfl⟩ l hl
        simp [ne_of_mem_of_not_mem (mem_coe.1 hl) n]
  exact (key univ).trans (h.rank_anti fun _ => bot_le)

end

theorem zsmul_one_eq_zero {R : Type} [CommRing R] [Adic R] {n : ℕ} {m : ℤ} :
    m • Res.mk R n (1 : R) = 0 ↔ (L R : ℤ) ^ n ∣ m := by
  rw [← Res.val_injective.eq_iff, Res.val_zero, ← Int.natCast_eq_zero, Res.val_zsmul, ← Nat.cast_one, Res.val_natCast]
  push_cast
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_one, Int.dvd_iff_emod_eq_zero]

theorem exists_zsmul_one {R : Type} [CommRing R] [Adic R] {n : ℕ} (x : Res R R n) : ∃ m : ℤ, x = m • Res.mk R n (1 : R) :=
  ⟨Res.val x, (Res.mk_val x).symm.trans ((congrArg (Res.mk R n) (by simp)).trans (map_zsmul (mults R R n).mkQ (Res.val x : ℤ) 1))⟩

set_option maxHeartbeats 1000000 in
theorem state_count {I : Index} {S : I → System} {φ : Fibre I S} {R : Type} [CommRing R] [Adic R] {ι : Type} [Fintype ι] {n : I → ℕ} {t : ι → I → ℕ} {X Z : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Z i)] {Y : ∀ i, (S i).Flag (X i)} {x : ι → ∀ i, Res R R (n i) →+ X i} {f : ∀ i, X i →+ Z i}
    (h : φ.State Y) (hn : I.Modulus n) (ht : ∀ k, t k ≤ n) (m : ∀ k, φ.Mor (fun i => (S i).β R (n i) (t k i)) Y (x k)) (inj : ∀ᶠ i in I.𝒰, ∀ b : ι → ℤ, (∀ k, |b k| < (Adic.L R : ℤ) ^ t k i) → ∑ k, b k • f i (x k i (Submodule.Quotient.mk 1)) = 0 → b = 0) :
    ∑ k, I.lim (fun i => t k i * Real.log (Adic.L R) / I.U i) ≤ φ.rk Y f := by
  have := h.finite
  classical
  obtain ⟨C, rows⟩ := exists_rows ι
  have L0 : 0 < L R := zero_lt_one.trans Adic.one_lt
  let g i k := x k i (Res.mk R (n i) 1)
  obtain ⟨u, hu⟩ := Filter.skolem.1 <| inj.mono fun i inj =>
    rows (X i ⧸ (f i).ker) (fun k => QuotientAddGroup.mk' _ (g i k)) (fun k => L R ^ t k i) (L R ^ n i) (by positivity)
      (fun k => by simp only [g, ← map_nsmul (QuotientAddGroup.mk' _), ← map_nsmul (x k i)]; rw [← natCast_zsmul, zsmul_one_eq_zero.2 (by simp)]; simp)
      (fun _ => by positivity) fun b lt e => inj b (mod_cast lt) (by
        simp only [← map_zsmul (QuotientAddGroup.mk' (f i).ker), ← map_zsmul (f i), ← map_sum] at e ⊢
        exact (QuotientAddGroup.eq_zero_iff _).1 e)
  let c := (Fintype.card ι).factorial * C ^ Fintype.card ι
  obtain ⟨N, eN⟩ : ∃ N : I → ℕ, N = fun i => n i + (c + Fintype.card ι * L R * n i) := ⟨_, rfl⟩
  have hN : I.Modulus N := eN ▸ hn.add ((Index.Modulus.const c).add (hn.const_mul _))
  have le : n ≤ N := eN ▸ fun _ => Nat.le_add_right ..
  have b (k) := box_β (φ := φ) (R := R) hN ((ht k).trans le)
  have top := box_β (φ := φ) (R := R) hN le
  obtain ⟨W, w, p, q⟩ := exists_pi (X := fun (_ : ι) i => Res R R (N i)) fun k => (b k).toState
  let ev k i := Pi.evalAddMonoidHom (fun _ : ι => Res R R (N i)) k
  let G i := ∑ k, (x k i).comp ((Res.down R R (N i) (n i)).comp (ev k i))
  let V j i := ∑ k, (u i j k • AddMonoidHom.id _).comp (ev k i)
  have mG : φ.Mor W Y G := Fibre.Mor.finsetSum _ fun k _ => mor_comp (m k)
    (mor_comp ((isLattice_β R).down N n (t k) hN le (ht k)) (p k) w (b k).toState (box_β hn (ht k)).toState) w (box_β hn (ht k)).toState h
  have mV (j) : φ.Mor W (fun i => (S i).β R (N i) (n i)) (V j) := by
    refine Fibre.Mor.finsetSum _ fun k _ => mor_comp (mor_β le (m := fun i => u i j k)
      (fun i x => by rw [AddMonoidHom.smul_apply, AddMonoidHom.id_apply, Res.val_zsmul]; exact Int.mod_modEq ..) fun a ha => ?_) (p k) w (b k).toState top.toState
    filter_upwards [hu, (Real.tendsto_exp_atTop.comp (I.tendsto.const_mul_atTop ha)).eventually_ge_atTop C] with i hu big
    rw [abs_mul, abs_of_pos (a := _ / _) (by positivity), ← mul_div_assoc]
    exact ((div_le_iff₀ (by positivity)).2 (mod_cast hu.2.1 j k)).trans big
  have eV (i j) (v : ι → ℤ) : V j i (fun k => v k • Res.mk R (N i) 1) = (∑ k, u i j k * v k) • Res.mk R (N i) 1 := by
    simp [V, ev, sum_smul, mul_smul]
  have dn {i s} (hs : s ≤ N i) (m : ℤ) : m • Res.mk R (N i) 1 ∈ (Res.down R R (N i) s).ker ↔ (L R : ℤ) ^ s ∣ m := by
    rw [AddMonoidHom.mem_ker, map_zsmul, Res.down_mk hs, zsmul_one_eq_zero]
  have int {i} (y : ι → Res R R (N i)) : ∃ v : ι → ℤ, y = fun k => v k • Res.mk R (N i) 1 := by
    choose v e using fun k => exists_zsmul_one (y k); exact ⟨v, funext e⟩
  refine le_trans ?_ (mor_rk_le mG w h f)
  rw [rk_eq w.sample w.normed]
  calc _ = ∑ k, rank (pt φ fun i => (S i).β R (N i) (t k i)) fun _ => ⊥ := sum_congr rfl fun k _ => by
        simp [(bx (b k)).rank_bot, idx, Res.index_ker_down R R ((ht k).trans le _)]
    _ ≤ rank (pt φ W) fun _ => ⊥ := (st w).sum_rank_le (fun k => (bx (b k)).st) fun k => (mor_iff (b k).normed w.normed).1 (q k)
    _ ≤ rank (pt φ W) fun i => ⨅ j, (V j i).ker :=
      (st w).rank_inf (fun k => bx (b k)) (fun k => (mor_iff w.normed (b k).normed).1 (p k)) (hu.mono fun i hu y hy => ⟨?_, funext⟩)
    _ ≤ _ := (st w).rank_inf (fun _ => bx top) (fun j => (mor_iff w.normed top.normed).1 (mV j))
      (hu.mono fun i hu y hy => ⟨?_, fun e => AddSubgroup.mem_iInf.2 e⟩)
  · obtain ⟨v, rfl⟩ := int y
    simp only [AddSubgroup.mem_iInf, AddMonoidHom.mem_ker, eV, zsmul_one_eq_zero] at hy
    refine fun k => (dn ((ht k).trans le i) _).2 ((pow_dvd_pow _ (ht k i)).trans
      (pow_dvd_of_mul (e := c + Fintype.card ι * L R * n i) L0 hu.1 ?_ ?_))
    · have d := Matrix.det_le (A := u i) (abv := AbsoluteValue.abs) fun j k =>
        (le_mul_of_one_le_right (abs_nonneg _) (mod_cast Nat.one_le_pow _ _ L0)).trans (hu.2.1 j k)
      have : (u i).det.natAbs ≤ c * (L R ^ n i) ^ Fintype.card ι := by zify; simpa [c, mul_pow, mul_assoc] using d
      rw [pow_add, mul_rotate (Fintype.card ι), pow_mul 2 (L R * n i), pow_mul 2 (L R)]
      exact this.trans (by gcongr <;> exact Nat.lt_two_pow_self.le)
    · have : (u i).det * v k = (u i).adjugate.mulVec ((u i).mulVec v) k := by simp [Matrix.adjugate_mul, Matrix.smul_mulVec]
      rw [this, ← congrFun eN i]
      exact dvd_sum fun j _ => (hy j).mul_left _
  · obtain ⟨v, rfl⟩ := int y
    intro j
    rw [eV, dn (le i), ← Nat.cast_pow]
    refine hu.2.2 j v ?_
    simp only [← map_zsmul (QuotientAddGroup.mk' (f i).ker), ← map_sum]
    refine (QuotientAddGroup.eq_zero_iff _).2 ?_
    simpa only [G, g, ev, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddMonoidHom.finsetSum_apply, Pi.evalAddMonoidHom_apply,
      map_zsmul, Res.down_mk (le i)] using hy

end ShtukaTheory.State
