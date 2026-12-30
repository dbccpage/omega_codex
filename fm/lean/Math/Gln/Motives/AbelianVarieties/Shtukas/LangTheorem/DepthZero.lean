import Gln.Motives.AbelianVarieties.Shtukas.LangTheorem.Fixed
import Gln.Motives.AbelianVarieties.Shtukas.LangTheorem.Lattice
open scoped FiniteCoverTheory.Flags

noncomputable section
set_option linter.unusedSectionVars false
namespace ShtukaTheory.Lang
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Function Fibre Finset Module Topology

variable {I : Index} {S : I → System} {R M Q : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q] {T T' : ℝ}

theorem internal_zero (W : HeightedPlaceSystem) (ω : I → W.Place) : Internal (W.fibre I ω 0) := fun Y Y' => by
  let D (Δ : ℝ) i f := dist ((W.red (ω i) Δ).flag (W.move (shear f) (W.oplus (Y i) (Y' i)))) ((W.red (ω i) Δ).flag (W.oplus (Y i) (Y' i)))
  refine ⟨fun k i f => D 0 i f ≤ 1 / (k + 1) * √(I.U i), fun f => ?_⟩
  change (∀ ε > 0, ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ i in I.𝒰, D (c * 0) i (f i) ≤ ε * √(I.U i)) ↔ _
  clear_value D
  simp only [MulZeroClass.mul_zero, eventually_const]
  exact ⟨fun h k => h _ (by positivity), fun h ε hε =>
    let ⟨k, lt⟩ := exists_nat_one_div_lt hε; (h k).mono fun i h => h.trans (by gcongr)⟩

variable [StateTheory] [ElementFunctorNoiseTheory] [Module.Free R M] [Module.Finite R M] [Module.Free R Q] [Module.Finite R Q]

theorem N_congr {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y Z : ∀ i, (S i).Flag (X i)} (h : φ.State Y)
    (e : φ.Same Y Z) : φ.N Y = φ.N Z :=
  have := h.finite
  ((h.N_le_iff (h.congr e)).2 (h.self.congr (.refl _) e)).antisymm (((h.congr e).N_le_iff h).2 (h.self.congr e (.refl _)))

def Fixed (φ : Fibre I S) (Z : (I → ℝ) → ∀ i, (S i).Boxes R M) (g : I → M →ₗ[R] Q) (T : ℝ) : Prop :=
  ∀ᶠ ν in atTop, ∀ n t, I.PowSize R n ν → t ≤ n → I.PowSize R t T →
    ∀ s : I → ℝ, (∀ i, 0 < s i) → φ.partMod (Z s) g n t = φ.partMod (Z 1) g n t

theorem Fixed.mono {φ : Fibre I S} {Z : (I → ℝ) → ∀ i, (S i).Boxes R M} {g : I → M →ₗ[R] Q} (h : Fixed φ Z g T)
    (l : ∀ s : I → ℝ, (∀ i, 0 < s i) → φ.IsLattice (Z s)) (le : T' ≤ T) : Fixed φ Z g T' := by
  filter_upwards [h, eventually_ge_atTop (2 * T)] with ν h big n t' hn lt' ht' s hs
  have p := ht'.pow_nonneg
  obtain ⟨t, lt, ht⟩ := hn.exists_pow_le (p.trans le) (by linarith)
  have key {Y Y'} (l : φ.IsLattice Y) (l' : φ.IsLattice Y') (h : φ.partMod Y g n t = φ.partMod Y' g n t) :
      φ.partMod Y g n t' ≤ φ.partMod Y' g n t' := by
    refine le_inf (fun w m => ?_) inf_le_right
    obtain ⟨y, hy, rfl⟩ := (l.balls.map_proj hn.modulus lt' ht').ge m.1
    have mv {y} (hy : y ∈ φ.ball Y T) (z : φ.proj n (φ.act g y) = 0) := (l'.balls.map_proj hn.modulus lt ht).ge
      (h.le ⟨proj_mem_N l hn.modulus lt ht hy, (proj_act ..).symm.trans z⟩).1
    obtain ⟨e, he⟩ := I.exists_powSize R (sub_nonneg.2 le)
    have su := he.intSize_pow
    generalize (fun i => (Adic.L R : ℤ) ^ e i) = u at su
    have z0 := (proj_act n g y).trans m.2
    obtain ⟨z, hz, e⟩ := mv (l.mem_of_le hy le) z0
    obtain ⟨z', hz', e'⟩ := mv (l.mem_of_le (l.smul_mem su.int_sizeLE hy) (by simp))
      (by rw [act_smul, Fibre.smul_def, proj_act, z0, map_zero])
    obtain rfl : z' = u • z := l'.injOn hn big (l'.mem_of_le hz' (by linarith))
      (l'.mem_of_le (l'.smul_mem su.int_sizeLE hz) (by linarith)) (by simp only [e', Fibre.smul_def, proj_act, e])
    exact e ▸ proj_mem_N l' hn.modulus lt' ht' (l'.balls.cancel su hz (by simpa using hz'))
  have l1 := l 1 fun _ => one_pos
  exact (key (l s hs) l1 (h n t hn lt ht s hs)).antisymm (key l1 (l s hs) (h n t hn lt ht s hs).symm)

theorem dim_partMod {φ : Fibre I S} {Y : ∀ i, (S i).Boxes R M} {g : I → M →ₗ[R] Q} (l : φ.IsLattice Y) (cl : φ.Closed Y g) (T) :
    ∀ᶠ ν in atTop, ∀ n t, I.PowSize R n ν → t ≤ n → I.PowSize R t T → dim (φ.partMod Y g n t) = φ.hdim (φ.part Y g T) := by
  obtain ⟨a, h⟩ := l.balls.closed cl
  filter_upwards [eventually_ge_atTop (T + a)] with ν big n t hn le ht
  rw [partMod, ← h hn le ht big, ((l.inside T).inf_closed cl).dim_proj hn (inf_le_left.trans (l.balls.mono (ht.pow_le hn le)))]

variable [HeightAverageLaws] {O : Type} [Ring O] [Algebra R O] [Module.Free R O] [Module.Finite R O] [Nontrivial O]

theorem isMark_unit {N : System} (ex : N.Exact) {u : O} (h : IsUnit u) {n t : ℕ} (le : t ≤ n) :
    IsMark R N n (finrank R O) (N.along (Res.map n (.toSpanSingleton R O u)) (N.β R n t)) := by
  obtain ⟨u, rfl⟩ := h
  have b := finBasis R O
  obtain ⟨j⟩ := b.index_nonempty
  exact (IsMark.β le).along ex _ (Res.map n (b.coord j ∘ₗ .mulRight R (↑u⁻¹ * b j)))
    (Res.mk_surjective.forall.2 fun r => congrArg (Res.mk R n) (by simp)) (Res.basis b n) j.pos

theorem many_of_fixed (hC : Count.CountTheorem) (W : HeightedPlaceSystem) (ω : I → W.Place) {Z : (I → ℝ) → I → W.Boxes R O}
    {g : I → O →ₗ[R] Q} (l : ∀ s : I → ℝ, (∀ i, 0 < s i) → (W.fibre I ω 0).IsLattice (Z s))
    (average : ∀ {n t : I → ℕ}, I.Modulus n → t ≤ n → ∃ (w : I → Weight) (g : I → AlgebraicPrime → O),
      (∀ i, AlgebraicPrime.LocConst (g i)) ∧ (∀ i v, IsUnit (g i v)) ∧ ∀ s : I → ℝ, (∀ i, 0 < s i) →
      (W.generic I).Same (fun i => Z s i (n i) (t i)) fun i => W.avg (w i) (s i) fun v =>
        ((finrank R O : ℝ) • W.along (Res.map (n i) (.toSpanSingleton R O (g i v))) (W.β R (n i) (t i))))
    (cl : (W.fibre I ω 0).Closed (Z 1) g) (onto : ∀ᶠ i in I.𝒰, Surjective (g i)) (hT : 0 ≤ T)
    (fix : Fixed (W.fibre I ω 0) Z g T) : Many (W.fibre I ω 0) (Z 1) g T := by
  intro δ hδ
  have r0 : (0 : ℝ) < finrank R O := Nat.cast_pos.2 (finBasis R O).index_nonempty.some.pos
  obtain ⟨ε, hε, rfl⟩ : ∃ ε > 0, finrank R O * (7 * finrank R O + 6) * ε = δ :=
    ⟨δ / (finrank R O * (7 * finrank R O + 6)), by positivity, mul_div_cancel₀ _ (by positivity)⟩
  refine ⟨ε, hε, fun ν₀ => ?_⟩
  have l1 := l 1 fun _ => one_pos
  obtain ⟨n, ν, hn, fix, dm, lν, lε, lT⟩ := I.exists_large R (fix.and <| (dim_partMod l1 cl T).and <|
    (eventually_gt_atTop ν₀).and <| (eventually_ge_atTop ε).and (eventually_ge_atTop T))
  obtain ⟨b, lb, hb⟩ := hn.exists_pow_le hε.le lε
  obtain ⟨t, lt, ht⟩ := hn.exists_pow_le hT lT
  specialize fix n t hn lt ht
  have r1 := inv_pos.2 r0
  obtain ⟨w, u, lc, un, av⟩ := average hn.modulus lt
  choose α _ μ Λ v flow eΛ using fun i => exists_flow W (W.red (ω i) 0) (w i) (lc i)
  let C i (z : O) := W.along (Res.map (n i) (.toSpanSingleton R O z)) (W.β R (n i) (t i))
  let Y (s : I → ℝ) i := (W.red (ω i) 0).flag (Z s i (n i) (t i))
  have st (s) (hs) : (W.atZero ω).State (Y s) := HeightedPlaceSystem.state_zero ((l s hs).state hn.modulus lt)
  have s1 := st 1 fun _ => one_pos
  obtain ⟨u₀, pu, m, s, one, H⟩ := fixed_vectors hC R O Q T hn lb hb hε
  have H := H (fun _ => W.exact) (fun i => W.exact_zero (ω i) le_rfl) (fun _ => ∅) (C := fun i a => C i (u i (v i a)))
    (ρ := T - (finrank R O : ℝ)⁻¹ * (W.fibre I ω 0).hdim ((W.fibre I ω 0).part (Z 1) g T)) flow
    (fun i a => isMark_unit W.exact (un _ _) (lt i)) onto (by simp) (s1.smul r1.le)
  obtain ⟨J, x, c, z, fr, lc, mor, big⟩ := H fun j _ => by
    let σ i := s i (j i) / finrank R O
    have pσ (i) : 0 < σ i := div_pos (one_pos.trans_le (one _ _)) r0
    have sσ := st σ pσ
    have zσ := (l σ pσ).state hn.modulus lt
    have e : (W.atZero ω).Same (fun i => (((finrank R O)⁻¹ : ℝ) • Y σ i)) fun i => Λ i (s i (j i)) _ fun a => C i (u i (v i a)) :=
      ((HeightedPlaceSystem.same_zero.1 ((W.generic_finer _).same (av σ pσ))).smul _).trans <| .of_eq <| .of_forall fun i => by
        rw [W.avg_dil _ (pσ i) r0, System.Hom.flag_dil, inv_dil_dil r0, mul_div_cancel₀ _ r0.ne', eΛ]
    have un := (under_iff (f := fun i => Res.map (n i) (g i)) zσ (l1.state hn.modulus lt)).2 ((fix σ pσ).le.trans inf_le_left)
    simp only [Under, HeightedPlaceSystem.rk_zero, System.Hom.flag_oplus _ _ _ W.exact] at un
    rw [← HeightedPlaceSystem.atZero]
    rw [under_iff ((sσ.smul r1.le).congr e) (s1.smul r1.le), ← N_congr (sσ.smul r1.le) e,
      ← under_iff (sσ.smul r1.le) (s1.smul r1.le), ← (sσ.smul r1.le).rk_congr e, ← (sσ.smul r1.le).rk_congr e, Under]
    simp only [← System.dil_oplus]
    rw [(sσ.oplus s1).rk_smul r1.le, sσ.rk_smul r1.le, sσ.rk_smul r1.le, s1.rk_smul r1.le, ← mul_add]
    refine ⟨mul_le_mul_of_nonneg_left un r1.le, ?_⟩
    rw [← HeightedPlaceSystem.rk_zero, ← HeightedPlaceSystem.rk_zero, ← zσ.dim_N, ← zσ.dim_map_N, eq_sub_of_add_eq (zσ.def_N.dim_map _),
      (l σ pσ).dim_N hn.modulus lt ht, mul_sub, inv_mul_cancel_left₀ r0.ne', ← dm n t hn lt ht, ← fix σ pσ]
    exact ⟨le_rfl, le_rfl⟩
  have pc (j) := mul_pos r0 (pu.trans_le (lc j))
  have mor (j) : (W.atZero ω).Mor (fun i => ((finrank R O * c j : ℝ) • ((W.R (ω i) 0).β R (n i) (b i)))) (Y 1) (ray R n (x j)) := by
    have := (mor j).smul (finrank R O)
    simp only [dil_inv_dil r0, GaussianFoundations.Flag.smul_smul _ r0.le (pu.le.trans (lc j))] at this
    exact this
  have B := box_β (φ := W.atZero ω) (R := R) hn.modulus lb
  have bZ := l1.box n t hn.modulus lt
  have low (j) : finrank R O * c j ≤ 1 := le_of_not_gt fun gt => by
    have wh := HeightedPlaceSystem.mor_zero.1 bZ.mor_whole
    simp only [System.Hom.flag_whole] at wh
    have z0 : (W.atZero ω).State _ := state_zero s1.sample
    have m : (W.atZero ω).Mor _ _ (ray R n (x j)) := mor_of_raise B z0 (sub_pos.2 gt).le (by
      unfold raise
      simp only [sub_add_cancel, FiniteCoverTheory.Flags.flag_zero_add]
      exact wh.comp (mor j) (B.smul (pc j).le) s1 (state_whole s1.sample zero_le_one))
    have := sum_le_rk (κ := Unit) (x := fun _ => x j) (u := 1) (f := fun _ => .id) z0 hn.modulus lb hb (by simp)
      (fun _ => by simpa [inv_dil_dil (sub_pos.2 gt)] using m.smul (finrank R O * c j - 1)⁻¹)
      (fr.mono fun _ h => h.comp (injective_of_subsingleton fun _ : Unit => j))
    simp [Fibre.rk, hε.not_ge] at this
  refine ⟨n, b, ν, J, x, hn, lν, lb, hb, z, fr, fun j => (near_iff l1 hn.modulus lb lt hb ht).2 <|
    (box_β hn.modulus lb).mor_of_smul bZ (pc j) one_pos (HeightedPlaceSystem.mor_zero.2 ?_), ?_⟩
  · have e (i) : (W.red (ω i) 0).flag (W.β R (n i) (b i)) = (W.R (ω i) 0).β R (n i) (b i) :=
      System.Hom.flag_chart _ (isChart_digits (lb i)) _
    simp only [System.Hom.flag_dil, e, GaussianFoundations.Flag.one_smul]
    exact mor j
  · have a := mul_le_mul_of_nonneg_left big r0.le
    have b := mul_le_mul_of_nonneg_right (sum_le_sum (s := univ) fun j _ => low j) hε.le
    rw [sub_sub_cancel, mul_sub, mul_inv_cancel_left₀ r0.ne'] at a
    simp only [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at b
    linarith

end ShtukaTheory.Lang
