import Gln.GaussianModel.LanglandsGroup.SlopeSteps.SmallFields
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Curve.SlopePreserving

namespace LanglandsGroupTheory.Steps
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Rigid GaussianFoundations.Rules Lin.Sub Filter Topology
open SteinbergRankThree (SmallField)
open SteinbergRankThree.Constants (HasFewerSections frequently_hasFewerSections)

variable {L L' : Lin} [World L] [World L'] {Z : Flow} {a b s : ℝ}

theorem exists_kernel (C : Square L Z) [C.Wide] : ∃ K : L.Sub Unit, C.Alg K ∧ Bdl K ∧ K ≠ ⊥ ∧ ∃ a < 0, SlopesLe 0 ⊥ K a := by
  obtain ⟨F, -⟩ := C.exists_factor Set.countable_empty 0
  obtain ⟨ψ, bump, p, cont, adj, pos, -⟩ := C.exists_bump one_pos
  replace pos := mass_pos p cont pos
  obtain ⟨h, q, small⟩ := exists_pos_mul_lt F.width_pos (mass ψ)
  have o := (IsOpenProfile.of_continuous p cont).smul q.le
  have b := (F.ht_bump bump q F.width_pos.le le_rfl 1).1
  simp only [F.T_width, inf_top_eq, show Z.shift 1 ψ = ψ by ext; simp [Flow.shift]] at b
  refine ⟨_, F.alg_K _, b, fun e => ?_, -comass (h • ψ), ?_, slopesLe_zero.2 fun X x _ l => by simpa [rk_bot] using F.comass_mul_le o x l⟩
  · have := F.rk_K (p.smul q.le)
    rw [e, rk_bot, mass_smul, max_eq_left (by linarith)] at this
    linarith
  · rw [comass_smul, ← mass_adj, adj]; exact neg_neg_of_pos (mul_pos q pos)

theorem exists_top (C : Square L Z) [C.Wide] (p : 0 < s) (l : s < b) : ∃ I : L.Sub Unit, C.Alg I ∧ High ⊥ I (-b) ∧ s * rk I < ht I := by
  obtain ⟨K, alg, bdl, ne, c, neg, le⟩ := exists_kernel C
  obtain ⟨t, lo, hi⟩ := exists_between l
  have t0 := p.trans lo; have b0 := p.trans l; have h := isSubbundlePair_bot bdl
  let A := {a | step ⊥ K a ≠ ⊥}
  have some : A.Nonempty := ((tendsto_step_atBot h).eventually_ne ne).exists
  have bound : c ∈ upperBounds A := fun a m => not_lt.1 fun l => m (step_eq_left h le l)
  obtain ⟨a, m, top⟩ := exists_lt_of_lt_csSup some (b := sSup A * b / t)
    ((div_lt_iff₀ t0).2 (mul_lt_mul_of_neg_left hi ((csSup_le some bound).trans_lt neg)))
  have zero : step ⊥ K (a * t / b) = ⊥ := not_not.1 (notMem_of_csSup_lt (s := A) ((lt_div_iff₀ b0).2 ((div_lt_iff₀ t0).1 top)) ⟨c, bound⟩)
  have low := slopesLe_zero.1 (zero ▸ slopesLe_step h (a * t / b)) _ (bundle_step h a) bot_le (step_le h a)
  have a0 := (bound m).trans_lt neg
  obtain ⟨u, e⟩ := exists_exp Z (div_pos b0 (neg_pos.2 a0))
  replace e : Z.exp u * -a = b := by rw [e, div_mul_cancel₀ _ (neg_pos.2 a0).ne']
  replace alg := C.alg_step C.Alg.bot alg h a
  refine ⟨_, C.alg_tr u alg, e ▸ High.tr (by simpa using High.step h a) alg u, ?_⟩
  rw [(C.tr u).rk_eq alg, (C.ht_tr alg (bundle_step h a) u).2]
  rw [ht_bot, rk_bot, div_mul_eq_mul_div, le_div_iff₀ b0] at low
  refine (mul_lt_mul_of_pos_right lo ((rk_nonneg _).lt_of_ne' (mt rk_eq_zero.1 m))).trans_le (le_of_mul_le_mul_left ?_ b0)
  linear_combination mul_le_mul_of_nonneg_left low (Z.exp_pos u).le - t * rk (step ⊥ K a) * e

theorem high_of_hasFewerSections {A : L.Sub Unit} {B : L'.Sub Unit} (s : HasFewerSections A B) (h : High ⊥ A a) : High ⊥ B a := by
  have x := h0_sub_h1 ⊥ A (-a); have y := h0_sub_h1 ⊥ B (-a)
  simp only [s.ht_eq, s.rk_eq, rk_bot, ht_bot] at x y
  exact ⟨isSubbundlePair_bot s.bdl, (slopesGe_iff (isSubbundlePair_bot s.bdl)).2 (by linarith [s.sub (-a), (slopesGe_iff h.1).1 h.2])⟩

theorem eventually_top [Integers.Large L] {Θ : Integers.Theta L} (N : Cover Θ Z) :
    ∀ᶠ 𝔽 : SmallField N in atTop, ∀ {s b : ℝ}, 0 < s → s < b → ∃ I : L.Sub Unit, 𝔽.field I ∧ High ⊥ I (-b) ∧ s * rk I < ht I := by
  suffices ∀ᶠ 𝔽 : SmallField N in atTop, ∀ s b : ℚ, (0 : ℝ) < s → (s : ℝ) < b → ∃ I : L.Sub Unit, 𝔽.field I ∧ High ⊥ I (-b) ∧ s * rk I < ht I from
    this.mono fun 𝔽 all s b p l => by
      obtain ⟨s', lo, l⟩ := exists_rat_btwn l
      obtain ⟨b', mid, hi⟩ := exists_rat_btwn l
      obtain ⟨I, i, high, low⟩ := all s' b' (p.trans lo) mid
      exact ⟨I, i, high.mono (neg_le_neg hi.le), (mul_le_mul_of_nonneg_right lo.le (rk_nonneg I)).trans_lt low⟩
  simp only [eventually_countable_forall (ι := ℚ), eventually_imp_distrib_left]
  intro s b p l
  obtain ⟨D, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  obtain ⟨I, i, high, low⟩ := exists_top R.curve.square p l
  obtain ⟨c, stable, (m : N.field (c I)), d⟩ := ((frequently_hasFewerSections R.keeps R.swaps).and_eventually <|
    Eventually.and (R.alg_le_above i) (R.ext.eventually_dom I)).exists
  obtain ⟨T, n, -, pack, fin⟩ := exists_turn Set.finite_empty fun _ : Unit => c I
  have st := (stable _ d high.bundle_of_high).trans (.turn pack n (stable _ d high.bundle_of_high).bdl)
  exact (eventually_mem (N.act.turn_mem n m) (fin ())).mono fun 𝔽 m => ⟨_, m, high_of_hasFewerSections st high, by rwa [st.rk_eq, st.ht_eq]⟩

end LanglandsGroupTheory.Steps
