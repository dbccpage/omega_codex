import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Forms.InvariantExtension
namespace SteinbergForms.Definite.Wang.Signs
open Crossing Filter GaussianFoundations.Ideles MeasureTheory Module Forms
variable [Datum] {U : Wide} {V : Subgroup (Full D)ˣ} {e : LeafGroup → ℝ} {a : Place F → ℂ} {φ : auto} {x : NormOneGroup D FullAdeleRing}

variable (U V e) in
structure IsSignSelectingTest : Prop where
  test : IsTest U e
  periods : Periods V e
  sign {φ : auto} : φ ∈ fixedBy V → Unsigned (op e φ).1

theorem op_times {p} [Fact p.Prime] (P : SplitPrime D p) (i : Integrable e) (c) : op (times P e c) φ ∈ translates (op e φ) := by
  rw [show times P e c = (∑ i, fun u => e ((Full.toGc (P.full.sl (square P i)))⁻¹ * u)) + (-c) • e by ext; simp [times, sub_eq_add_neg],
    op_add (integrable_finsetSum' _ fun _ _ => i.comp_mul_left _) (i.smul _), op_sum fun _ => i.comp_mul_left _, op_smul i, LinearMap.add_apply, LinearMap.sum_apply]
  exact add_mem (sum_mem fun _ _ => (op_left i ..).symm ▸ shift_mem _) (Submodule.smul_mem _ _ (by simpa using shift_mem (φ := op e φ) 1))

theorem IsSignSelectingTest.exists_rigid (s : IsSignSelectingTest U V e) {φ} (f : IsForm a φ) (ne : act e φ x ≠ 0) : ∃ e, IsSignSelectingTest U V e ∧ act e φ x ≠ 0 ∧
    ∀ᶠ v in cofinite, ∀ (p) [Fact p.Prime] (P : SplitPrime D p), P.place = v → P.full.Integral → ∀ c, ∀ ψ ∈ image e, ψ ≠ 0 → heckeOperatorOnForms P c ψ = 0 → p ^ m * ‖a v‖ ^ 2 = c := by
  obtain ⟨e, ⟨s, ne⟩, least⟩ := (measure fun e => finrank ℂ (image e)).wf.has_min {e | IsSignSelectingTest U V e ∧ act e φ x ≠ 0} ⟨e, s, ne⟩
  refine ⟨e, s, ne, ?_⟩
  have := s.1.finite
  have i := s.1.isFinite.integrable
  filter_upwards [eventually_isTest s.1, (isForm_act s.1 f).trace] with v test tr p _ P eq int c ψ mem nz zero
  refine by_contra fun no => least (times P e c) ⟨⟨test p P eq int c, fun g m u => by simp only [times, ← mul_assoc, s.periods g m],
    fun m => unsigned_of_mem (fixed_op s.1 _) (s.sign m) (op_times P i c)⟩, fun z => ?_⟩ ((Submodule.finrank_mono (image_times i)).trans_lt (finrank_map_lt nz mem zero))
  have := (congrFun (conv_times (P := P) (c := c) i (isAuto f).isPeriodic) x).symm.trans z
  rw [heckeSquareSub_apply, sub_eq_zero] at this
  exact no (Complex.ofReal_injective (mul_right_cancel₀ ne ((sum_square ((isAuto f).act i) (tr p P eq int) x).symm.trans this)))

variable (N : Nest U.group V)
include N

theorem IsSignSelectingTest.le_span (S : IsSignSelectingTest U V e) : (fixedBy V).map (op e) ≤ .span ℂ {φ | φ ∈ fixedBy V ∧ ∃ b, IsForm b φ.1} := by
  have t := S.1
  obtain ⟨M, pos, le⟩ := level_of N.level
  let W := (fixedBy V).map (op e)
  have fix : W ≤ fixedBy V := Submodule.map_le_iff_le_comap.2 fun _ => op_mem t N.le
  have := finite_forms t pos
  have := Submodule.finiteDimensional_of_le (S₁ := W) (S₂ := (action t).range ⊓ ofLevel M)
    (le_inf (op_eq t ▸ LinearMap.map_le_range) fun _ m => mem_ofLevel.2 fun k l => fix m k (le l))
  let ι := {v // ∃ (p : ℕ) (_ : Fact p.Prime) (P : SplitPrime D p), P.place = v ∧ P.full.Integral ∧ Supported P e ∧ (∀ φ ∈ fixedBy V, Unramified P φ.1) ∧
    ∀ h ∈ U.group, ∃ z, P.full.glAt (h * central z) ∈ integralGL ℚ_[p]}
  choose p prime P place int s u wide using fun i : ι => i.2
  refine (Forms.le_span W P (by simpa only [place] using Subtype.val_injective) (fun i _ m => u i _ (fix m)) ?_).trans (Submodule.span_mono ?_)
  · rintro i _ ⟨φ, f, rfl⟩
    refine ⟨hecke (P i) (neighbour (P i)) φ, fun h m => ?_, by rw [op_eq t, hecke_action t (s i) (u i _ f)]⟩
    simpa only [shift_mul, shift_central, f h m] using (u i _ f).shift_hecke (isEven_neighbour _) (wide i h (N.le m)).choose_spec
  rintro ψ ⟨mem, tr⟩
  choose! b tr using fun v h => tr ⟨v, h⟩
  refine ⟨fix mem, b, ψ.2.1, ψ.2.2, mem.elim fun φ e => e.2 ▸ fixed_op t φ, mem.elim fun φ e => e.2 ▸ S.sign e.1, ⟨M, pos, fun g k m => congr(($(fix mem k (le m))).1 g)⟩, ?_⟩
  filter_upwards [t.support, eventually_level pos, eventually_wide U] with v s l w q _ Q eq i
  exact hasTrace_of_place (eq.trans (place ⟨v, _⟩).symm) i (int _)
    (tr v ⟨q, _, Q, eq, i, s q Q eq i, fun _ a g k m => congr(($(a _ (le (l q Q eq i k m)))).1 g), w q Q eq i⟩)

theorem exists_living (t : IsTest U e) (f : φ ∈ fixedBy V) (ne : act e φ.1 x ≠ 0) : ∃ ψ ∈ translates φ ⊓ fixedBy V, ∀ h ∈ U.group, act e ψ.1 (x * h) ≠ 0 := by
  obtain ⟨M, pos, le⟩ := deeply_iff.1 N.level
  let S := V.subgroupOf U.group
  have : S.FiniteIndex := ⟨mt (Subgroup.relIndex_eq_zero_of_le_left le) (U.finite pos).1⟩
  let L (h) : auto →ₗ[ℂ] ℂ := LinearMap.proj x ∘ₗ res ∘ₗ action t ∘ₗ shift h
  obtain ⟨ψ, mem, all⟩ := Dual.exists_forall_mem_ne_zero_of_forall_exists (K := ℂ) (M := auto) (translates φ ⊓ fixedBy V) (fun q : U.group ⧸ S => L q.out.1)
    fun q => ⟨_, ⟨shift_mem _, N.shift_mem q.out⁻¹.2 f⟩, show act e (fun g => φ.1 (g * q.out.1 * q.out.1⁻¹)) x ≠ 0 by simpa⟩
  refine ⟨ψ, mem, fun h m => ?_⟩
  obtain ⟨s, o⟩ := QuotientGroup.mk_out_eq_mul S ⟨h, m⟩
  have : act e (shift (QuotientGroup.mk (s := S) ⟨h, m⟩).out.1 ψ).1 x ≠ 0 := all _
  rw [o, Subgroup.coe_mul, shift_mul, mem.2 s.1.1 s.2] at this
  rwa [t.act_mul m]

theorem IsSignSelectingTest.exists_family (s : IsSignSelectingTest U V e) (le : V ≤ flat ⊓ powers) (f : IsForm a φ.1) (fix : φ ∈ fixedBy V) (ne : act e φ.1 x ≠ 0) (ramanujan : ∀ᶠ v in cofinite, ‖a v‖ ≤ n) :
    ∃ (e : _) (Q : Turns U), IsTest U e ∧ ∫ u, e u = 0 ∧ Q.Commutes e ∧ Nonempty (Q.Family e a) := by
  obtain ⟨e, s, ne, rigid⟩ := s.exists_rigid f ne
  have t := s.1
  have i := t.isFinite.integrable
  obtain ⟨Q, inside, extend⟩ := exists_extension N le t s.periods
  refine ⟨e, Q, t, by_contra fun no => ?_, fun j k m g eq => s.periods g (by simpa [eq, mul_assoc] using mul_mem (inside j) (N.normal (inv_mem m) (inv_mem (inside j)))), ?_⟩
  · obtain ⟨v, prime, rigid, split, small, big⟩ :=
      (frequently_prime.and_eventually (rigid.and (Fibres.eventually_splitPrime.and (ramanujan.and (Fibres.tendsto_pnorm.eventually_gt_atTop (n ^ 2)))))).exists
    generalize pnorm v = p at *
    have := Fact.mk prime
    obtain ⟨P, eq, int⟩ := split p rfl
    obtain ⟨c, pos, map⟩ := exists_map_toGc
    have nz : ∫ g, e (Full.toGc g) ≠ 0 := by
      rw [← integral_map Full.isOpenQuotientMap_toGc.continuous.aemeasurable t.continuous.aestronglyMeasurable, map]; simp [no, pos.ne']
    have := rigid p P eq int (valency p ^ 2) (conv e 1) ((mem_image i).2 ⟨1, ⟨continuous_const, fun _ _ => rfl⟩, rfl⟩)
      (fun z => nz (by simpa [conv, integral_complex_ofReal] using congrFun z 1)) (funext fun _ => by simp [heckeSquareSub_apply, conv, sq])
    replace this : valency p ^ 2 ≤ p ^ m * n ^ 2 := by rify; grw [← this, small]; simp
    grw [← show p ^ m ≤ valency p from Finset.single_le_sum (f := (p ^ ·)) (by simp) (Finset.self_mem_range_succ m), sq] at this
    exact big.not_ge ((Nat.le_self_pow (NeZero.ne m) p).trans (Nat.le_of_mul_le_mul_left this (pow_pos prime.pos m)))
  obtain ⟨ψ, mem, lives⟩ := exists_living N t fix ne
  let ρ := res ∘ₗ action t
  let S := {f | ∃ b φ, φ ∈ fixedBy V ∧ IsForm b φ.1 ∧ ρ φ = f}
  have := t.finite
  have := Submodule.finiteDimensional_of_le ((Submodule.span_le (s := S)).2 (by rintro _ ⟨_, φ, -, -, rfl⟩; exact res_mem t φ) : _ ≤ image e)
  obtain ⟨r, σ, zero, sub, free, le⟩ := Forms.exists_basis (W := .span ℂ S) (x := ρ ψ) (S := S) (fun z => lives 1 (one_mem _) ((mul_one x.1).symm ▸ congrFun z x))
    ⟨a, ψ, mem.2, isForm_of_mem f mem.1, rfl⟩ Submodule.subset_span le_rfl
  have all (j) : ∃ b φ, φ ∈ fixedBy V ∧ IsForm b φ.1 ∧ ρ φ = σ j ∧ (j = 0 → b = a ∧ φ = ψ) := by
    obtain rfl | ne := eq_or_ne j 0
    exacts [⟨a, ψ, mem.2, isForm_of_mem f mem.1, zero.symm, by simp⟩, by simpa only [ne, false_imp_iff, and_true] using! sub j]
  choose b φ fix form eq start using all
  obtain rfl : (fun j => ρ (φ j)) = σ := funext eq
  refine ⟨r, b, (φ ·), form, fun j => ?_, (Submodule.finrank_mono fun f m => ?_).trans le, free, (start 0 rfl).1, fun m => ⟨x, by simpa [start] using lives _ m⟩,
    fun k j g m => congr(($(N.shift_mem m (fix j) _ (inside k))).1 g)⟩
  · filter_upwards [rigid, Fibres.eventually_splitPrime, (isForm_act t (form j)).trace] with v rigid split tr prime
    generalize pnorm v = p at split prime
    have := Fact.mk prime
    obtain ⟨P, place, int⟩ := split p rfl
    simpa [prime.ne_zero] using (rigid p P place int (p ^ m * ‖b j v‖ ^ 2) (ρ (φ j)) (res_mem t _) (free.ne_zero j)
      (funext fun x => (heckeSquareSub_apply x).trans (sub_eq_zero.2 (sum_square ((isAuto (form j)).act i) (tr p P place int) x)))).symm
  obtain ⟨φ, fix, rfl⟩ := extend f m
  rw [LinearMap.congr_fun (op_eq t)]
  refine (Submodule.span_le (p := (Submodule.span ℂ S).comap ρ)).2 ?_ (s.le_span N ⟨φ, fix, rfl⟩)
  exact fun φ ⟨m, b, f⟩ => Submodule.subset_span ⟨b, φ, m, f, rfl⟩

end SteinbergForms.Definite.Wang.Signs
