import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup.Iwasawa

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField IsDedekindDomain Filter Topology
open scoped Pointwise Matrix

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  {a b g u κ : G k n} {S S' : Set (Option (Place k))} {v : Place k} {ψ : AddChar (Adele k) Circle}

open Grp

variable {y y' : ℝ} {H : Subgroup (G k n)} {E : Type} [AddCommMonoid E] [TopologicalSpace E]

theorem supp_mono (h : y ≤ y') : supp k n y ⊆ supp k n y' := fun _ ⟨u, hu, t, κ, hκ, e, h1, h2⟩ =>
  ⟨u, hu, t, κ, hκ, e, h1, le_trans (by gcongr) h2⟩

theorem Uni_mul_mem_supp (h : u ∈ Uni k n) : u * g ∈ supp k n y ↔ g ∈ supp k n y := by
  have key {u g : G k n} (h : u ∈ Uni k n) : g ∈ supp k n y → u * g ∈ supp k n y := fun ⟨u', hu, t, κ, hκ, e, r⟩ =>
    ⟨_, mul_mem h hu, t, κ, hκ, by simp only [e, mul_assoc], r⟩
  exact ⟨fun l => by simpa using key (inv_mem h) l, key h⟩

theorem mul_maximalCompact_mem_supp_iff (h : κ ∈ Kmax k n) : g * κ ∈ supp k n y ↔ g ∈ supp k n y := by
  have key {κ g : G k n} (h : κ ∈ Kmax k n) : g ∈ supp k n y → g * κ ∈ supp k n y := fun ⟨u, hu, t, κ', hκ, e, r⟩ =>
    ⟨u, hu, t, _, mul_mem hκ h, by simp only [e, mul_assoc], r⟩
  exact ⟨fun l => by simpa using key (inv_mem h) l, key h⟩

theorem torus_mem_supp {t} : torus t ∈ supp k n y ↔
    (∀ i, IsInt (t i).1 ∧ ‖(t i).1.1‖ ∈ Set.Icc 1 2) ∧ Real.exp (-y) ≤ ∏ i, ‖(t i).1.2‖ := by
  refine ⟨fun ⟨u, hu, t', κ, hκ, e, h1, h2⟩ => ⟨fun i => ?_, ?_⟩, fun h => ⟨1, one_mem _, t, 1, one_mem _, by simp, h⟩⟩
  · have := iwasawa_unique (t := t) (t' := t') (one_mem _) hu (one_mem _) hκ (by rw [one_mul, mul_one, e]) i
    exact ⟨fun v => (this.2 v).trans_le ((h1 i).1 v), this.1 ▸ (h1 i).2⟩
  · rwa [← norm_det_torus, e, norm_det_snd_mul, norm_det_snd_mul, (norm_det_of_mem_maximalCompact hκ).2, det_of_mem_Uni hu, Prod.snd_one,
      finNorm_one, one_mul, mul_one, norm_det_torus]

theorem mul_mem_supp (h : g ∈ supp k n y) (ha : infPart a = 1) (int : ∀ i j, IsInt (a i j))
    (le : Real.exp (-y') ≤ absDet a) : g * a ∈ supp k n (y + y') := by
  obtain ⟨u, hu, t, κ, hκ, rfl, h1, h2⟩ := h
  obtain ⟨u', hu', t', κ', hκ', e, fin, -⟩ := iwasawa_At (g := κ * a * κ⁻¹) (mem_At_finite_iff.2 (by simp [ha]))
  have one (i) : (t' i).1.1 = 1 := by simpa [torus_apply] using fin none (by simp) i i
  have it (i) : IsInt (t' i).1 := by
    have : (κ * a * κ⁻¹ * κ'⁻¹ : G k n) i i ∈ intAdeles k := mul_entry_mem (mul_entry_mem (mul_entry_mem
      (isInt_of_mem_maximalCompact hκ) int) (isInt_of_mem_maximalCompact (inv_mem hκ))) (isInt_of_mem_maximalCompact (inv_mem hκ').1) i i
    rwa [e, mul_inv_cancel_right, mul_torus_apply, (mem_Uni.1 hu'.1).2, one_mul] at this
  have ed : absDet a = ∏ i, ‖(t' i).1.2‖ := by
    simpa [absDet_mul, absDet_inv, absDet_of_mem_maximalCompact hκ, absDet_of_mem_maximalCompact hκ'.1, absDet_of_mem_Uni hu'.1, absDet_torus, one]
      using congrArg absDet e
  refine ⟨_, mul_mem hu (torus_conj_mem_Uni t hu'.1), t * t', _, (Kmax k n).mul_mem hκ'.1 hκ, ?_,
    fun i => ⟨(h1 i).1.mul (it i), by simpa [one] using (h1 i).2⟩, ?_⟩
  · rw [show u * torus t * κ * a = u * torus t * (κ * a * κ⁻¹) * κ by group, e, map_mul]; group
  · simp only [neg_add, Real.exp_add, Pi.mul_apply, Units.val_mul, Prod.snd_mul, finNorm_mul, Finset.prod_mul_distrib, ← ed]
    exact mul_le_mul h2 le (Real.exp_nonneg _) ((Real.exp_nonneg _).trans h2)

theorem absDet_of_mem_supp (h : g ∈ supp k n y) : absDet g ∈ Set.Icc (Real.exp (-y)) (4 ^ n) := by
  obtain ⟨u, hu, t, κ, hκ, rfl, h1, h2⟩ := h
  rw [absDet_mul, absDet_mul, absDet_of_mem_Uni hu, absDet_of_mem_maximalCompact hκ, one_mul, mul_one, absDet_torus, ← Fin.prod_const]
  have p (i) := finNorm_nonneg (t i).1
  refine ⟨h2.trans ?_, ?_⟩ <;> gcongr with i
  · exact fun i _ => p i
  · exact le_mul_of_one_le_left (p i) (one_le_pow₀ (h1 i).2.1)
  · exact fun i _ => mul_nonneg (sq_nonneg _) (p i)
  · exact (mul_le_of_le_one_right (sq_nonneg _) (h1 i).1.finNorm_le).trans (by nlinarith [(h1 i).2.1, (h1 i).2.2])

theorem lastRow_of_mem_supp (h : g ∈ supp k n y) {i : Fin n} (hi : i.1 + 1 = n) (j) : IsInt (g i j) ∧ ‖(g i j).1‖ ≤ 2 := by
  obtain ⟨u, hu, t, κ, hκ, rfl, h1, -⟩ := h
  rw [mul_assoc, mul_apply_of_mem_Mir (Uni_le_Mir hu) _ hi, torus_mul_apply, Prod.fst_mul, norm_mul]
  exact ⟨(h1 i).1.mul (isInt_of_mem_maximalCompact hκ i j), (mul_le_of_le_one_right (norm_nonneg _) (norm_le_of_mem_maximalCompact hκ i j)).trans (h1 i).2.2⟩

theorem Grp.isInt_factorial_mul {t : (Adele k)ˣ} (h : IsInt t.1) {M : ℕ} (le : ‖t.1.2‖⁻¹ ≤ M) :
    IsInt ((M.factorial : Adele k) * t⁻¹.1) := fun v => by
  have e := val_eq_ideleOrd t v
  obtain ⟨l, hl⟩ : ∃ l : ℕ, ideleOrd t v = l := Int.eq_ofNat_of_zero_le (by
    have := h v
    rw [e, ← WithZero.exp_zero, WithZero.exp_le_exp] at this
    omega)
  rw [hl] at e
  have pos := AutomorphicGLn.Converse.placeNorm_pos₈ v
  have := (le_inv_of_le_inv₀ (finNorm_pos t) (h.finNorm_le_of_divides e.le)).trans le
  have dvd : ResidueFieldSize v ^ l ∣ M.factorial := Nat.dvd_factorial (pow_pos (mod_cast pos) l) (mod_cast this)
  have lt : Valued.v ((ResidueFieldSize v : Adele k).2 v) ≤ WithZero.exp (-1 : ℤ) := by
    have ne := val_natCast_ne_zero (q := ResidueFieldSize v) (mod_cast pos.ne') v
    have := (val_natCast_lt_one_iff (v := v)).2 (Nat.minFac_dvd (ResidueFieldSize v))
    rw [← WithZero.exp_zero, ← WithZero.log_lt_iff_lt_exp ne] at this
    rw [← WithZero.log_le_iff_le_exp ne]
    omega
  rw [Prod.snd_mul, fin_mul_apply, map_mul, val_inv, mul_inv_le_iff₀ (val_pos t v), one_mul, e]
  refine ((isMul_self _).of_dvd dvd v).trans ?_
  rw [Nat.cast_pow, Prod.pow_snd, fin_pow_apply, map_pow]
  exact (pow_le_pow_left' lt l).trans_eq (by rw [← WithZero.exp_nsmul]; simp)

theorem exists_compact_supp (y) : ∃ C, IsCompact C ∧ ∀ g ∈ supp k n y, ∃ u ∈ Uni k n, u * g ∈ C := by
  obtain ⟨M, hM⟩ := exists_nat_ge (Real.exp y)
  let C : Set (Adele k) := {x | IsInt x ∧ ‖x.1‖ ≤ 2} ∪ (principal k (M.factorial : k)⁻¹ * ·) '' {x | IsInt x ∧ ‖x.1‖ ≤ M.factorial}
  have hC : IsCompact C := (isCompact_box _).union ((isCompact_box _).image (continuous_const_mul _))
  have mem (t : Fin n → (Adele k)ˣ) (h : ∀ i, (t i).1 ∈ C) (i j) : torus t i j ∈ C := by
    rw [torus_apply]; split_ifs; exacts [h i, .inl (by simp)]
  refine ⟨_, (isCompact_of_entries hC).mul isCompact_maximalCompact₃, ?_⟩
  rintro _ ⟨u, hu, t, κ, hκ, rfl, h1, h2⟩
  refine ⟨_, inv_mem hu, torus t, ⟨mem t fun i => .inl ⟨(h1 i).1, (h1 i).2.2⟩,
    mem t⁻¹ fun i => .inr ⟨_, ⟨isInt_factorial_mul (h1 i).1 (le_trans ?_ hM), ?_⟩, ?_⟩⟩, κ, hκ, by group⟩
  · rw [inv_le_comm₀ (finNorm_pos _) (Real.exp_pos _), ← Real.exp_neg]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← finNorm_prod] at h2
    exact h2.trans (mul_le_of_le_one_right (finNorm_nonneg _) (IsInt.prod fun i _ => (h1 i).1).finNorm_le)
  · rw [Prod.fst_mul, fst_inv, norm_mul, norm_inv, Prod.fst_natCast, Complex.norm_natCast]
    exact div_le_self (by positivity) (h1 i).2.1
  · dsimp only
    rw [← mul_assoc, ← map_natCast (principal k), ← map_mul, inv_mul_cancel₀ (mod_cast M.factorial_ne_zero), map_one, one_mul]
    rfl

theorem IsTest.compactMod {p₀} {F : G k n → ℂ} (h : IsTest p₀ ψ y F) : CompactMod (Uni k n) F :=
  (exists_compact_supp y).imp fun _ l => ⟨l.1, fun g ne => l.2 g (h.support ne)⟩

theorem IsTest.mono {p₀} {F : G k n → ℂ} (h : IsTest p₀ ψ y F) (le : y ≤ y') : IsTest p₀ ψ y' F :=
  { h with support := h.support.trans (supp_mono le) }

theorem Grp.exists_compact_global [IsImaginaryQuadratic k] {C : Set (G k n)} (hC : IsCompact C) :
    ∃ C', IsCompact C' ∧ ∀ g, (∃ u ∈ Uni k n, u * g ∈ C) → ∃ u ∈ global k n ⊓ Uni k n, u * g ∈ C' := by
  obtain ⟨U, -, hU, h⟩ := exists_compact_Uni (k := k) (n := n)
  refine ⟨_, hU.mul hC, fun g ⟨u, hu, hg⟩ => ?_⟩
  obtain ⟨γ, hγ, l⟩ := h _ (inv_mem hu)
  exact ⟨γ, hγ, _, l, _, hg, by group⟩

theorem CompactMod.global [IsImaginaryQuadratic k] {F : G k n → ℂ} (h : CompactMod (Uni k n) F) :
    CompactMod (Adelic.global k n ⊓ Uni k n) F := by
  obtain ⟨C, hC, h⟩ := h
  exact (exists_compact_global hC).imp fun _ l => ⟨l.1, fun g ne => l.2 g (h g ne)⟩

def IsPeriodic (F : G k n → E) : Prop := ∀ u ∈ global k n ⊓ Uni k n, ∀ g, F (u * g) = F g

instance : Countable (Cosets H) :=
  have : Countable ↥(global k n ⊓ H) := (Subgroup.inclusion_injective inf_le_left).countable
  Quotient.countable

theorem IsWhittaker.isPeriodic {p₀} {F : G k n → ℂ} (h : IsWhittaker ψ F) (hψ : IsChar p₀ ψ) : IsPeriodic F :=
  fun u hu g => by rw [h u hu.2, generic_of_global hψ hu.1, one_mul]

theorem cosets_eq {a b : ↥(global k n ⊓ H)} : (⟦a⟧ : Cosets H) = ⟦b⟧ ↔ b.1 * a.1⁻¹ ∈ Uni k n :=
  Quotient.eq.trans QuotientGroup.rightRel_apply

omit [AddCommMonoid E] [TopologicalSpace E] in
theorem Grp.periodic_eq {F : G k n → E} (h : IsPeriodic F) (ha : a ∈ global k n) (hb : b ∈ global k n) (hu : b * a⁻¹ ∈ Uni k n) (g) :
    F (a * g) = F (b * g) := by
  rw [← h _ (Subgroup.mem_inf.2 ⟨mul_mem hb (inv_mem ha), hu⟩), ← mul_assoc, inv_mul_cancel_right]

omit [AddCommMonoid E] [TopologicalSpace E] in
theorem IsPeriodic.out {F : G k n → E} (h : IsPeriodic F) (a : ↥(global k n ⊓ H)) (g) :
    F ((⟦a⟧ : Cosets H).out.1 * g) = F (a.1 * g) :=
  periodic_eq h (Quotient.out (⟦a⟧ : Cosets H)).2.1 a.2.1 (cosets_eq.1 (Quotient.out_eq _)) g

theorem orbitSum_eq_tsum {F : G k n → E} (h : IsPeriodic F) {ι : Type*} (γ : ι → G k n) (mem : ∀ i, γ i ∈ global k n ⊓ H)
    (inj : ∀ i j, γ j * (γ i)⁻¹ ∈ Uni k n → i = j)
    (surj : ∀ a ∈ global k n ⊓ H, F (a * g) ≠ 0 → ∃ i, a * (γ i)⁻¹ ∈ Uni k n) : orbitSum H F g = ∑' i, F (γ i * g) := by
  let f (i) : Cosets H := ⟦⟨γ i, mem i⟩⟧
  have hf : f.Injective := fun i j e => inj i j (cosets_eq.1 e)
  refine (hf.tsum_eq fun c hc => ?_).symm.trans (tsum_congr fun i => h.out _ g)
  exact (surj _ c.out.2 hc).imp fun i hi => (cosets_eq.2 hi).trans c.out_eq

theorem orbitSum_mul {F : G k n → E} (h : IsPeriodic F) (ha : a ∈ global k n ⊓ H) (g) : orbitSum H F (a * g) = orbitSum H F g := by
  simp only [orbitSum, ← mul_assoc]
  refine (orbitSum_eq_tsum h (fun c : Cosets H => c.out.1 * a) (fun c => mul_mem c.out.2 ha) (fun c d e => ?_) fun b hb _ => ?_).symm
  · rw [← c.out_eq, ← d.out_eq, cosets_eq]
    simpa [mul_assoc] using e
  · refine ⟨⟦⟨_, mul_mem hb (inv_mem ha)⟩⟧, ?_⟩
    rw [mul_inv_rev, ← mul_assoc]
    exact (cosets_eq (b := ⟨_, mul_mem hb (inv_mem ha)⟩)).1 (Quotient.out_eq _)

theorem orbitSum_right (F : G k n → E) (g a) : orbitSum H F (g * a) = orbitSum H (fun x => F (x * a)) g := by
  simp only [orbitSum, mul_assoc]

theorem Grp.encard_cosets_le (H : Subgroup (G k n)) (C : Set (G k n)) :
    {c : Cosets H | ∃ u ∈ global k n ⊓ Uni k n, u * c.out.1 ∈ C}.encard ≤ (↑(global k n) ∩ C).encard := by
  choose! u hu hC using fun c (h : c ∈ {c : Cosets H | ∃ u ∈ global k n ⊓ Uni k n, u * c.out.1 ∈ C}) => h
  refine Set.encard_le_encard_of_injOn (f := fun c => u c * c.out.1)
    (fun c h => ⟨(global k n).mul_mem (hu c h).1 c.out.2.1, hC c h⟩) fun c hc d hd e => ?_
  rw [← c.out_eq, ← d.out_eq, cosets_eq, eq_inv_mul_of_mul_eq e.symm]
  simpa [mul_assoc] using (mul_mem (inv_mem (hu d hd)) (hu c hc)).2

theorem finite_cosets [IsImaginaryQuadratic k] (H) {F : G k n → ℂ} (h : CompactMod (Uni k n) F) {C : Set (G k n)}
    (hC : IsCompact C) : {c : Cosets H | ∃ g ∈ C, F (c.out.1 * g) ≠ 0}.Finite := by
  obtain ⟨C', hC', h⟩ := h.global
  refine ((finite_global_inter (hC'.mul hC.inv)).finite_of_encard_le (encard_cosets_le H _)).subset fun c ⟨g, hg, ne⟩ => ?_
  obtain ⟨u, hu, l⟩ := h _ ne
  exact ⟨u, hu, _, l, _, Set.inv_mem_inv.2 hg, by group⟩

theorem exists_card_cosets_le [IsImaginaryQuadratic k] {C : Set (G k n)} (hC : IsCompact C) : ∃ M : ℕ, ∀ H g,
    {c : Cosets H | ∃ u ∈ Uni k n, u * (c.out.1 * g) ∈ C}.encard ≤ M := by
  obtain ⟨C', hC', h⟩ := exists_compact_global hC
  obtain ⟨M, hM⟩ := (finite_global_inter (hC'.mul hC'.inv)).exists_encard_eq_coe
  refine ⟨M, fun H g => (Set.encard_le_encard fun c hc => ?_).trans ((encard_cosets_le H {γ | γ * g ∈ C'}).trans ?_)⟩
  · exact (h _ hc).imp fun u l => ⟨l.1, by simpa [mul_assoc] using l.2⟩
  obtain e | ⟨γ, h1, h2⟩ := (↑(global k n) ∩ {γ : G k n | γ * g ∈ C'}).eq_empty_or_nonempty
  · simp [e]
  exact hM ▸ Set.encard_le_encard_of_injOn (f := (· * γ⁻¹))
    (fun a l => ⟨mul_mem l.1 (inv_mem h1), _, l.2, _, Set.inv_mem_inv.2 h2, by group⟩) (mul_left_injective _).injOn

theorem summable_cosets [IsImaginaryQuadratic k] (H) {F : G k n → ℂ} (h : CompactMod (Uni k n) F) (g) :
    Summable fun c : Cosets H => F (c.out.1 * g) :=
  summable_of_hasFiniteSupport ((finite_cosets H h (isCompact_singleton (x := g))).subset fun _ ne => ⟨g, rfl, ne⟩)

theorem continuous_orbitSum [IsImaginaryQuadratic k] (H) {F : G k n → ℂ} (h : CompactMod (Uni k n) F) (c : Continuous F) :
    Continuous (orbitSum H F) := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  obtain ⟨C, hC, mem⟩ := exists_compact_mem_nhds g
  have fin := finite_cosets H h hC
  refine ContinuousAt.congr (f := fun g => ∑ c ∈ fin.toFinset, F (c.out.1 * g)) (Continuous.continuousAt (by fun_prop)) ?_
  filter_upwards [mem] with g hg
  exact (tsum_eq_sum fun c hc => by_contra fun ne => hc (fin.mem_toFinset.2 ⟨g, hg, ne⟩)).symm

end AutomorphicGLn.Family
