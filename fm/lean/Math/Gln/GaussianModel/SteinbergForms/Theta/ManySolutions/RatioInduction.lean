import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.ReducedNeighbourFrame
import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.SmallRatio

noncomputable section
namespace SteinbergForms.Theta.Many
open Abelian Filter Topology Matrix Finset NumberField
open GaussianFoundations (Lin World Neutral)
open Maass (Scale AllFields)
open scoped Classical ComplexOrder Matrix.Norms.Elementwise
open Real (log)

variable [Datum] {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {α : Type} [Fintype α] [AddCommGroup α] (O : Submodule ℤ D) [O.IsLattice ℚ]
  {Y : α → L.Sub Unit} {N q : ℕ} {σ ν m S T : ℝ} {x z : Far} {R : Finset Qbar} {P : QPlace}

theorem eventually_fills : ∀ᶠ s : Finset Qbar in atTop, ∀ P, (∀ x ∈ s, x ∈ padic P) → Fills P O :=
  let ⟨s, h⟩ := exists_fills O
  (eventually_ge_atTop s).mono fun _ l P k => h P fun x m => k x (l m)

namespace Far

def Solves (x : Far) (q : ℕ) (Y : α → L.Sub Unit) (ν m : ℝ) : Prop := ∀ a, IsGrid q x.Λ a → m ≤ x.toPol.solutions W (q ^ 2) ν a Y

variable {W O} [HasAdic W]

theorem Iso.solves (i : z.Iso x) (p : 0 < q) (h : z.Solves W q Y ν m) : x.Solves W q Y ν m := fun a grid => by
  obtain ⟨φ, bij, back⟩ := i.iso
  refine (h _ (grid.map (.ofBijective φ.map bij) fun v => ⟨φ.lattice v, back v⟩)).trans_eq ((φ.equiv W (.id _) back 0 (w := q ^ 2) (by positivity) _ Y).trans ?_)
  change x.toPol.solutions W _ ν (fun i => AddEquiv.ofBijective φ.map bij _ + 0) Y = _
  simp only [AddEquiv.apply_symm_apply, add_zero]

omit [O.IsLattice ℚ] in
theorem Reduced.wlog (h : x.Reduced O N σ) (p : 0 < q)
    (k : ∀ z : Far, z.Reduced O N σ → z.l = x.l → z.s = x.s → z.Plain z.Sᶜ → (∀ R, ∀ S ≥ 1, x.SizeLe R S → z.SizeLe R S) → z.Solves W q Y ν m) : x.Solves W q Y ν m := by
  obtain ⟨B, u, ideal, long, rest⟩ := x.exists_short
  refine fun a grid => (k { x with B, inv := u } ⟨h.1, h.2, h.3, h.4⟩ rfl rfl (fun c m => rest c (mem_compl.1 m)) (fun R S o l w i j => ?_) a grid).trans
    (Polarised.solutions_le (by positivity) (by positivity) rfl rfl ideal)
  by_cases m : (w, i) ∈ x.S
  · simpa only [long _ m] using l w i j
  · obtain e | e := rest _ m j <;> simp only [e] <;> simp [o, zero_le_one.trans o]

theorem weight_mem (x : Far) (i) : x.toPol.weight i ∈ Set.Icc x.l x.s := by rw [toPol_weight]; split <;> simp [x.le]

theorem closure_le (int : ∀ x ∈ R, IsIntegral ℤ x) : Subring.closure R ≤ Legs.Heights.fieldIntegers R := Subring.closure_le.2 fun x m => ⟨Subfield.subset_closure m, int x m⟩

theorem SizeLe.bounds (h : x.SizeLe R S) (int : ∀ x ∈ R, IsIntegral ℤ x) (o : 1 ≤ S) (l : x.l ≤ 1) : Bounds x.toPol S x.l (x.s / x.l) := by
  refine ⟨⟨o, fun i j => ?_, fun e i j => ?_⟩, x.pos, l, (one_le_div x.pos).2 x.le, (div_mul_cancel₀ x.s x.pos.ne').symm ▸ x.weight_mem⟩ <;> rw [toPol_frame, right, of_apply] <;> split
  exacts [(closure_le int (h _ _ _).1).2, isIntegral_zero, (h _ _ _).2 e, by simp; positivity]

theorem SizeLe.exists_bad (h : x.SizeLe R S) (int : ∀ x ∈ R, IsIntegral ℤ x) :
    ∃ N : ℕ, 0 < N ∧ N ≤ ((n.factorial * S ^ n) ^ Fintype.card (InfinitePlace F)) ^ Module.finrank ℚ (Legs.Heights.fld R) ∧
      ∀ P : QPlace, ¬P.p ∣ N → (∀ r ∈ R, r ∈ padic P) → x.B ∈ padics P ∧ x.inv.unit⁻¹.1 ∈ padics P := by
  choose B e using fun w => show ∃ B, (Subring.closure (R : Set Qbar)).subtype.mapMatrix B = x.B w from ⟨.of fun i j => ⟨_, (h w i j).1⟩, rfl⟩
  have det (w) : (x.B w).det ∈ Subring.closure R := by rw [← e, ← RingHom.map_det]; exact (B w).det.2
  have ne (w) := ((isUnit_iff_isUnit_det _).1 (x.inv.apply w)).ne_zero
  refine (Many.exists_bad R (x := ∏ w, (x.B w).det) (closure_le int (prod_mem fun w _ => det w)) (prod_ne_zero_iff.2 fun w _ => ne w) fun σ => ?_).imp
    fun N => .imp_right <| .imp_right fun unit P n sub => ?_
  · rw [map_prod, norm_prod, ← card_univ, ← prod_const]; gcongr with w
    simpa [σ.map_det] using! det_le (A := (x.B w).map σ) (abv := NormedField.toAbsoluteValue ℂ) fun i j => (h w i j).2 σ
  replace sub : Subring.closure R ≤ padic P := Subring.closure_le.2 sub
  refine ⟨mem_padics.2 fun w i j => sub (h w i j).1, mem_padics.2 fun w i j => ?_⟩
  rw [← inv_eq_right_inv (congrFun x.inv.mul_val_inv w), Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply]
  refine mul_mem ?_ (sub (by rw [← e, ← RingHom.map_adjugate]; exact ((B w).adjugate i j).2))
  have := mul_mem (inv_mem_padic (sub (prod_mem fun w _ => det w)) (unit P n)) (sub (prod_mem (t := univ.erase w) fun w _ => det w))
  rwa [← mul_prod_erase _ _ (mem_univ w), mul_inv, inv_mul_cancel_right₀ (prod_ne_zero_iff.2 fun w _ => ne w)] at this

theorem exists_neighbour (s : x.Stable O) (le : O ≤ x.Λ) (f : Fills P x.Λ) (h : x.B ∈ padics P) (k : x.inv.unit⁻¹.1 ∈ padics P) (big : x.s / x.l ≤ P.p) :
    ∃ y : Far, Splits P (x.Sᶜ ×ˢ univ) y.toPol x.toPol ∧ y.Stable O ∧ y.B = x.B ∧ y.S = x.Sᶜ ∧ y.g = x.g ∧ y.l = x.s / P.p ∧ y.s = x.l ∧ ∀ a ∈ x.Λ, P.p • a ∈ y.Λ := by
  have m := stretch_mem (B := x.inv.unit) x.Sᶜ h k
  have pos : (0 : ℝ) < P.p := mod_cast P.prime.pos
  have : (neighbour P x.Λ (stretch x.inv.unit x.Sᶜ 1 0)).IsLattice ℚ := ⟨x.lattice.fg.of_le inf_le_left, top_unique <| x.lattice.span_eq_top.ge.trans <| Submodule.span_le.2 fun a i =>
    (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 P.prime.ne_zero)).1 (Submodule.subset_span (Nat.cast_smul_eq_nsmul ℚ P.p a ▸ f.smul_mem m i))⟩
  have e (a b) : x.toPol.frame * diagonal (fun i => if i ∈ x.Sᶜ ×ˢ univ then a else b) * x.toPol.frame⁻¹ = right (stretch x.inv.unit x.Sᶜ a b) := by
    rw [stretch, right_mul, right_mul, right_diagonal fun c => if c ∈ x.Sᶜ then a else b, toPol_frame, inv_eq_right_inv (B := right x.inv.unit⁻¹.1) (by simp [← right_mul])]
    simp only [mem_product, mem_univ, and_true, mul_assoc, IsUnit.unit_spec]
  refine ⟨⟨neighbour P x.Λ (stretch x.inv.unit x.Sᶜ 1 0), x.g, x.unit, x.B, x.inv, x.Sᶜ, x.s / P.p, x.l, div_pos (x.pos.trans_le x.le) pos, (div_le_comm₀ x.pos pos).1 big⟩,
    ⟨rfl, rfl, fun i => by by_cases m : i.1 ∈ x.S <;> simp [m], inf_le_left, f.relIndex (B := x.inv.unit) _ h k, ?_, ?_, ?_⟩,
    fun d i a j => mem_neighbour.2 ⟨s d i a j.1, by rw [map_mul, mul_assoc]; exact (f.le (le i)).left (mem_neighbour.1 j).2⟩, rfl, rfl, rfl, rfl, rfl, fun _ => f.smul_mem m⟩
  · rw [e]; exact f.isLimit m
  · rw [e, stretch_eq _ _ P.p, Nat.cast_smul_eq_nsmul]; exact f.isLimit_up m (stretch_idem ..)
  · rw [e, stretch_eq _ _ (P.p : Qbar)⁻¹]; exact f.isLimit_down m

end Far

omit [Datum] in
theorem Splits.size {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [DecidableEq ι] {A : Torus V ι} {y z : Polarised A} {S} (h : Splits P S z y) : z.size = y.size := by
  have : (P.p : ℝ) ≠ 0 := mod_cast P.prime.ne_zero
  have e (i) : z.weight i = y.weight i / if i ∈ S then (P.p : ℝ) else 1 := by rw [h.weight]; split <;> simp
  simp only [Polarised.size, Torus.vol, Torus.covol_of_le h.le, h.index, h.pol, e, prod_div_distrib, Fintype.prod_ite_mem, prod_const, Nat.cast_pow]; field

theorem exists_scales (pN : 0 < N) (pσ : 0 < σ) : ∃ B > 0, B⁻¹ ≤ σ ∧ ∃ B' ≥ 0, ∀ x : Far, x.Reduced O N σ →
    ∃ t, ∃ g ∈ rounds (2 * N), x.toPol.pol = t • polar ∅ g ∧ t ≤ B / x.l ∧ (B * x.s)⁻¹ ≤ t ∧ ‖x.toPol.pol‖ ≤ B' / x.l := by
  have bdd {f : Mats → ℝ} (c : ContinuousOn f (rounds (2 * N))) : ∀ᶠ B in atTop, ∀ g ∈ rounds (2 * N), f g ≤ B :=
    let ⟨B, h⟩ := (isCompact_rounds _).bddAbove_image c
    (eventually_ge_atTop B).mono fun _ l g m => (h ⟨g, m, rfl⟩).trans l
  have cont (T) : Continuous fun g => (point ∅).vol T (polar ∅ g) := by unfold Torus.vol; fun_prop
  have pos (T : Submodule ℤ D) [T.IsLattice ℚ] (g) (m : g ∈ rounds (2 * N)) : 0 < (point ∅).vol T (polar ∅ g) := Torus.vol_pos (posDef_polar (holo_far _) (isUnit_of_rounds m))
  obtain ⟨B, o, inv, norm, vol⟩ := ((eventually_ge_atTop 1).and <| (eventually_ge_atTop σ⁻¹).and <| (bdd (continuous_polar ∅).norm.continuousOn).and <|
    (finite_lattices O pN).eventually_all.2 fun T _ => eventually_all.2 fun _ : T.IsLattice ℚ =>
      (bdd ((continuousOn_const (c := σ)).div₀ (cont T).continuousOn fun g m => (pos T g m).ne')).and (bdd ((cont T).div_const σ).continuousOn)).exists
  refine ⟨B, by positivity, inv_le_of_inv_le₀ pσ inv, B * B, by positivity, fun x h => ?_⟩
  obtain ⟨c, pc, g, m, e⟩ := h.round
  replace e : x.toPol.pol = c ^ 2 • polar ∅ g := by rw [Far.toPol_pol, e, polar_smul]
  have size := h.size
  rw [Polarised.size, e, Torus.vol_smul, Far.toPol_Λ] at size
  obtain ⟨a, b⟩ := vol _ h.mem x.lattice
  have := pos x.Λ g m; have := x.pos; have := x.pos.trans_le x.le
  have pow := le_self_pow₀ o (Fintype.card_ne_zero (α := Ix))
  have up : c ^ 2 ≤ B / x.l := (le_div_iff₀ x.pos).2 <| le_of_pow_le_pow_left₀ (Fintype.card_ne_zero (α := Ix)) (by positivity) <| by
    grw [← pow, ← a g m, ← size, ← prod_le_prod₀ (s := univ) (fun _ _ => x.pos.le) fun i _ => (x.weight_mem i).1, prod_const, card_univ, mul_pow]; exact le_of_eq (by field)
  refine ⟨_, g, m, e, up, (inv_le_iff_one_le_mul₀ (by positivity)).2 <| (one_le_pow_iff_of_nonneg (by positivity) (Fintype.card_ne_zero (α := Ix))).1 ?_, ?_⟩
  · grw [mul_pow, mul_pow, ← pow, ← b g m, ← show ∏ i, x.toPol.weight i ≤ x.s ^ Fintype.card Ix from
      (prod_le_prod₀ (fun i _ => (x.toPol.weight_pos i).le) fun i _ => (x.weight_mem i).2).trans_eq (prod_const _)]
    exact le_of_eq (by field_simp; linarith)
  · grw [e, norm_smul_of_nonneg (by positivity), up, norm g m, div_mul_eq_mul_div]

variable (N σ R Y q T m) in
def Holds : Prop := ∀ x : Far, x.Reduced O N σ → x.l ≤ 1 → x.s / x.l ≤ T ^ 4 → x.SizeLe R (T ^ 13) → x.Solves W q Y (2 + 20 / T) m

omit [Datum] in
theorem cost_ratioStepLoss_le_sq {r} (o : 1 ≤ T) (l : log q ≤ T) (s : S ∈ Set.Icc 1 (T ^ 26)) (k : r ∈ Set.Icc 1 (T ^ 8)) : cost q S r ≤ 108 * T ^ 2 := by
  have := s.1; have := k.1; have := Real.log_nonneg k.1; have := Real.log_nonneg o
  grw [cost, l, s.2, k.2, Real.log_pow, Real.log_pow, Real.log_le_self (x := T) (by positivity)]; push_cast; nlinarith

variable [HasAdic W]

theorem holds_start (pN : 0 < N) (pσ : 0 < σ) (int : ∀ x ∈ R, IsIntegral ℤ x) : ∃ η > 0, ∀ c > 0, ∀ᶠ T in atTop, ∀ {α : Type} [Fintype α] [AddCommGroup α] {Y : α → L.Sub Unit} {q : ℕ},
    log q ≤ T → T ^ 7 ≤ q → Fintype.card α ≤ (q ^ 2) ^ Fintype.card Ix → (∀ i, Neutral (Y i)) → Tilts (Fin (2 * Fintype.card Ix)) Y (T ^ 7) c η → Holds W O Y N q σ (c / 2) T R := by
  obtain ⟨B, pB, inv, _, -, scales⟩ := exists_scales O pN pσ
  refine ⟨(8 * 4 ^ Fintype.card Ix * B)⁻¹, by positivity, fun c pc => ?_⟩
  obtain ⟨C, pC, starts⟩ := ((eventually_ge_atTop 0).and <| (finite_lattices O pN).eventually_all.2 fun Λ _ => eventually_all.2 fun _ : Λ.IsLattice ℚ =>
    (Eventually.curry (eventually_swap_iff.1 ((isCompact_rounds (2 * N)).mem_nhdsSet_prod_of_forall (s := {x : _ × ℝ | (polar ∅ x.1).IsHermitian → Starts W Λ (polar ∅ x.1) (c / 12) x.2 (point ∅) B})
      fun g m => (((continuous_polar ∅).tendsto g).prodMap tendsto_id).eventually <| eventually_starts W Λ (point ∅) (posDef_polar (holo_far _) (isUnit_of_rounds m))
        (closure_minimal Submodule.subset_span (Submodule.closed_of_finiteDimensional _) (polar_mem_closure (.inl rfl))) (show 0 < c / 12 by positivity) pB))).mono
      fun _ => Eventually.self_of_nhdsSet).exists
  filter_upwards [eventually_ge_atTop 20, eventually_ge_atTop (108 * C)] with T big big' α _ _ Y q lq short card neutral tilts x red l ratio size a grid
  obtain ⟨t, g, m, e, up, low, -⟩ := scales x red
  have o : 1 ≤ T := by linarith
  have b := size.bounds int (one_le_pow₀ o) l
  obtain ⟨Z, rank, -⟩ := tilts 0 0
  refine le_trans (le_of_eq (by field)) <| (starts _ red.mem x.lattice g m (posDef_polar (holo_far _) (isUnit_of_rounds m)).1 rfl e b up (by rwa [div_mul_cancel₀ _ x.pos.ne'])
    (red.size ▸ inv) grid card neutral tilts ⟨pc.le, by simpa [rank] using GaussianFoundations.rk_mono (le_top (a := Z))⟩ (by positivity) ?_ short).trans
    (Polarised.solutions_anti (by grw [← big]; norm_num))
  have := b.one_le
  change C * _ ≤ _
  grw [cost_ratioStepLoss_le_sq o lq ⟨one_le_pow₀ o, by gcongr; simp⟩ ⟨b.one_le, ratio.trans (by gcongr; simp)⟩, ratio]
  linear_combination T ^ 6 * big'

variable (N R) in
def HasNext (C : ℝ) : Prop := ∀ {x y : Far} {σ} {p : ℕ}, x.Reduced O N σ → y.Stable O → y.Plain y.S → y.g = x.g → y.Λ ≤ x.Λ → 0 < p → (∀ a ∈ x.Λ, p • a ∈ y.Λ) →
  ∃ z : Far, z.Reduced O N y.toPol.size ∧ z.Iso y ∧ z.SizeLe R (C * p)

variable {W O} {C : ℝ}

theorem Holds.neighbour (h : Holds W O Y N q σ m T R) (next : HasNext O N R C) (pq : 0 < q) (red : x.Reduced O N σ) (plain : x.Plain x.Sᶜ) (l : x.l ≤ 1) (f : Fills P x.Λ)
    (int : x.B ∈ padics P ∧ x.inv.unit⁻¹.1 ∈ padics P) (big : x.s / x.l ≤ P.p) (small : P.p ≤ x.s / x.l * T ^ 4) (small' : C * P.p ≤ T ^ 13) (prime : ¬P.p ∣ q) {a} (grid : IsGrid q x.Λ a) :
    ∃ z b, Splits P (x.Sᶜ ×ˢ univ) z x.toPol ∧ (∀ i, b i - a i ∈ x.toPol.Λ ∧ z.Λ.mkQ (b i) ∈ tame z.Λ P.p) ∧ m ≤ z.solutions W (q ^ 2) (2 + 20 / T) b Y := by
  obtain ⟨y, split, stable, eB, eS, eg, el, es, mem⟩ := Far.exists_neighbour red.stable red.mem.1 f int.1 int.2 big
  obtain ⟨z, r, iso, size⟩ := next red stable (by rwa [Far.Plain, eB, eS]) eg split.le P.prime.pos mem
  replace prime := P.prime.coprime_iff_not_dvd.2 prime
  obtain ⟨b, grid, near⟩ := grid.exists_lift split.le prime mem
  rw [split.size, red.size] at r
  refine ⟨_, b, split, fun i => ⟨near i, q, prime.symm, (map_nsmul ..).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 (grid.smul i))⟩,
    iso.solves pq (h z r (z.le.trans (by rwa [iso.s, es])) ?_ fun w i j => (size w i j).imp_right fun h e => (h e).trans small') b grid⟩
  have := x.pos; have := x.pos.trans_le x.le
  grw [iso.s, iso.l, es, el, div_div_eq_mul_div, small]; exact le_of_eq (by field)

variable (W) in
theorem holds_step (pN : 0 < N) (pσ : 0 < σ) (int : ∀ x ∈ R, IsIntegral ℤ x) (next : HasNext O N R C) (p₁ : ℕ) : ∃ E ≥ 0, ∀ᶠ T in atTop,
    ∀ {α : Type} [Fintype α] [AddCommGroup α] {Y : α → L.Sub Unit} {q : ℕ} {m}, 0 < q → (∀ p, p.Prime → p ∣ q → p ≤ p₁) → log q ≤ T → (∀ i, Neutral (Y i)) →
      Holds W O Y N q σ m T R → Holds W O Y N q σ (m - E / T) (T ^ 2) R := by
  obtain ⟨_, -, -, B, pB, scales⟩ := exists_scales O pN pσ
  have fin := finite_lattices O pN
  obtain ⟨E, pE, inh⟩ := ((eventually_ge_atTop 0).and (fin.eventually_all.2 fun Λ _ => eventually_all.2 fun _ : Λ.IsLattice ℚ => eventually_inherits (point ∅) W Λ pB)).exists
  obtain ⟨p₀, le, inh⟩ := ((eventually_ge_atTop p₁).and (fin.eventually_all.2 fun Λ m => eventually_all.2 (inh Λ m))).exists
  obtain ⟨s, sub, fills⟩ := ((eventually_ge_atTop R).and (fin.eventually_all.2 fun Λ _ => eventually_all.2 fun _ : Λ.IsLattice ℚ => eventually_fills Λ)).exists
  obtain ⟨c, pc, primes⟩ := exists_primes s
  obtain ⟨X, primes⟩ := (primes.and (eventually_ge_atTop (p₀ : ℝ))).exists_forall_of_atTop
  refine ⟨Fintype.card Ix + 4 + 648 * E / c, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 8, eventually_ge_atTop C, eventually_ge_atTop (3 * X),
    eventually_ge_atTop (6 / c * (Module.finrank ℚ (Legs.Heights.fld R) * Fintype.card (InfinitePlace F) * (n.factorial + n * 26)))]
    with T b₁ b₂ b₃ b₄ α _ _ Y q m pq small lq neutral holds x red l ratio size
  have o : 1 ≤ T := by linarith
  simp only [← pow_mul, Nat.reduceMul] at ratio size
  refine red.wlog pq fun x red el es plain k a grid => ?_
  replace size := k _ _ (one_le_pow₀ o) size
  simp only [← el, ← es] at l ratio
  have b := size.bounds int (one_le_pow₀ o) l
  have or := b.one_le; have := x.pos; have ps := x.pos.trans_le x.le
  obtain ⟨⟨t, sum, good⟩, large⟩ := primes (x.s / x.l * T ^ 4 / 3) (by grw [← or, ← le_self_pow₀ o (by simp)]; linarith)
  obtain ⟨M, pM, few, unit⟩ := size.exists_bad int
  replace few : log M ≤ c * (x.s / x.l * T ^ 4 / 6) := calc
    _ ≤ c / 6 * (6 / c * (Module.finrank ℚ (Legs.Heights.fld R) * Fintype.card (InfinitePlace F) * (n.factorial + n * 26))) * T := by
      grw [few, Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_le_self (x := T) (by positivity),
        (Real.log_le_self n.factorial.cast_nonneg).trans (le_mul_of_one_le_right (by simp) o)]
      exact le_of_eq (by push_cast; field)
    _ ≤ _ := by grw [b₄, ← or, ← pow_le_pow_right₀ o (show 2 ≤ 4 by simp)]; exact le_of_eq (by ring)
  replace sum : c * (x.s / x.l * T ^ 4 / 6) ≤ ∑ p ∈ t with ¬p ∣ M, log p := by linarith [sum_log_le t (fun p m => (good p m).1) pM]
  obtain ⟨_, _, -, -, -, -, norm⟩ := scales x red
  have past (p) (m : p ∈ t) : p₀ < p := Nat.cast_lt.1 (large.trans_lt (good p m).2.1)
  have main := (inh _ red.mem x.lattice (ν := 2 + 8 / T) (δ := 1 / T) rfl pq (fun p a b => (small p a b).trans le) grid.smul b norm ⟨by positivity, by grw [← b₁]; norm_num⟩
    ⟨by positivity, by grw [← b₁]; norm_num⟩) (S := x.Sᶜ ×ˢ univ) (t := {p ∈ t | ¬p ∣ M}) (l := x.l) (m := m) neutral ps (by simp)
    (fun p m => ⟨(good p (mem_filter.1 m).1).1, past p (mem_filter.1 m).1⟩) fun P m => by
    obtain ⟨m, n⟩ := mem_filter.1 m
    obtain ⟨-, low, up, padic⟩ := good _ m
    replace up : P.p ≤ x.s / x.l * T ^ 4 := by linarith
    obtain ⟨z, b, split, site, many⟩ := holds.neighbour next pq red plain l (fills _ red.mem x.lattice P (padic P rfl)) (unit P n fun r m => padic P rfl r (sub m))
      (by grw [← low, ← b₁]; linarith) up (by grw [b₂, up, ratio]; exact le_of_eq (by ring)) (fun d => ((small _ P.prime d).trans le).not_gt (past _ m)) grid
    exact ⟨z, b, split, site, many.trans (Polarised.solutions_anti (by field_simp; nlinarith))⟩
  refine le_trans ?_ (Polarised.solutions_anti (ν := (1 - 1 / T) * (2 + 8 / T)) (by field_simp; nlinarith))
  have pos := sum.trans_lt' (show 0 < _ by positivity)
  rw [← le_div_iff₀ (by positivity)] at main
  replace main := main.trans (show _ ≤ 648 * E / c / T by
    grw [cost_ratioStepLoss_le_sq o lq ⟨one_le_pow₀ o, le_rfl⟩ ⟨or, ratio⟩, ← sum, ← le_add_of_nonneg_right (show 0 ≤ 8 / T by positivity)]; exact le_of_eq (by field))
  linear_combination main

theorem solves_of_holds (next : HasNext O N R C) (pq : 0 < q) (neutral : ∀ i, Neutral (Y i)) (h : ∃ᶠ T in atTop, Holds W O Y N q σ m T R) (red : x.Reduced O N σ) (l : x.l ≤ 1)
    {ε} (pε : 0 < ε) : x.Solves W q Y 1 (m - ε) := red.wlog pq fun x red el _ plain _ a grid => by
  obtain ⟨δ, pδ, lt⟩ := exists_between (show 0 < min 6⁻¹ (ε / 2 / (Fintype.card Ix + 4)) by positivity)
  obtain ⟨lt, lt'⟩ := lt_min_iff.1 lt
  obtain ⟨p₀, H, inh⟩ := exists_inherits W x.toPol a (w := q ^ 2) (ν := 3 / 2) (by positivity) (by simp) pδ (by linarith)
  obtain ⟨s, fills, mem⟩ := ((eventually_fills x.Λ).and <| eventually_all.2 fun w => eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_ge_atTop {x.B w i j, x.inv.unit⁻¹.1 w i j}).exists
  obtain ⟨c, pc, primes⟩ := exists_primes s
  obtain ⟨X, ⟨t, sum, good⟩, b₁, b₂, b₃⟩ := (primes.and <| (eventually_gt_atTop ((p₀ + q : ℕ) : ℝ)).and <| (eventually_ge_atTop (x.s / x.l)).and <|
    Real.tendsto_log_atTop.eventually_gt_atTop (H / (ε / 2 * (δ * (3 / 2) / x.s / 2)))).exists
  have pX : 0 < X := b₁.trans_le' (Nat.cast_nonneg _)
  obtain ⟨p, i, -⟩ := exists_ne_zero_of_sum_ne_zero ((mul_pos pc pX).trans_le sum).ne'
  obtain ⟨prime, low, -, padic⟩ := good p i
  have past := Nat.cast_lt.1 (b₁.trans low)
  have ps := x.pos.trans_le x.le
  obtain ⟨T, holds, pT, u, v⟩ := (h.and_eventually <| (eventually_gt_atTop 0).and <| ((tendsto_pow_atTop (n := 4) (by simp)).eventually_ge_atTop (p : ℝ)).and <|
    (tendsto_pow_atTop (n := 13) (by simp)).eventually_ge_atTop (C * p)).exists
  have main := inh (S := x.Sᶜ ×ˢ univ) (t := {p}) (l := x.l) (m := m) neutral ps (by simp) (by simp [prime]; omega) fun P e => by
    obtain rfl := mem_singleton.1 e
    obtain ⟨z, b, split, site, many⟩ := holds.neighbour next pq red plain (el ▸ l) (fills P (padic P rfl))
      ⟨mem_padics.2 fun w i j => padic P rfl _ (mem w i j (by simp)), mem_padics.2 fun w i j => padic P rfl _ (mem w i j (by simp))⟩ (b₂.trans low.le)
      (u.trans (le_mul_of_one_le_left (by positivity) ((one_le_div x.pos).2 x.le))) v (Nat.not_dvd_of_pos_of_lt pq (by omega)) grid
    exact ⟨z, b, split, site, many.trans (Polarised.solutions_anti (le_add_of_le_of_nonneg (by linarith) (by positivity)))⟩
  refine le_trans ?_ (Polarised.solutions_anti (ν := (1 - δ) * (3 / 2)) (by linarith))
  rw [lt_div_iff₀ (by positivity)] at lt'
  grw [div_lt_iff₀' (by positivity), low.le, mul_assoc] at b₃
  rw [sum_singleton] at main
  linarith [lt_of_mul_lt_mul_right (main.trans_lt b₃) (by positivity)]

end SteinbergForms.Theta.Many
