import Gln.Motives.AbelianVarieties.Shtukas.Gluing.GluedPointExistence
import Gln.Motives.AbelianVarieties.Shtukas.Noise.IntegralMaps
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAllPlaces
import Gln.Motives.AbelianVarieties.Shtukas.Chart.BetaFlags
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Gluing
open Filter Topology TensorProduct Theta MeasureTheory Index

variable {W : HeightedPlaceSystem} {I : Index}

theorem negligible_exp {δ : I → ℝ} (h : Tendsto δ I.𝒰 (𝓝 0)) : I.Negligible fun i => Real.exp (δ i * I.U i) :=
  fun _ hb => (h.eventually_le_const hb).mono fun i le => (Real.abs_exp _).trans_le (I.exp_mono le i)

theorem negligible_inv {h : I → ℝ} (le : ∀ i, 1 ≤ h i) : I.Negligible fun i => 1 / h i :=
  (SizeLE.const 1).of_le <| .of_forall fun i => by
    rw [one_div, abs_inv]; exact inv_le_one_of_one_le₀ ((le i).trans (le_abs_self _))

variable [StateTheory] [HeightAverageLaws]

theorem lowLattice_β {R : Type} [CommRing R] [Adic R] {s : I → ℝ} : W.LowLattice (fun _ => W.β R) s :=
  ⟨Fibre.isLattice_β R, fun _ _ _ _ => .of_neutral (.of_forall fun _ => W.height_chart _ (Chart.isChart_digits R _ _))⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {M : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M] [Module.Free ℤ_[ℓ] M]
  {X : Family ℓ ι} {G : Subgroup GalQ} {ρ : GalQ → Module.End ℤ_[ℓ] M} {D : Rational X} {a : IsAction G ρ}
  {Y : I → W.Boxes ℤ_[ℓ] M} {n t : I → ℕ}

theorem small_of_le {x : I → X.Pt} {ν : I → ℝ} (h : I.Negligible ν) (le : ∀ᶠ i in I.𝒰, X.h (x i) ≤ ν i) : X.Small x :=
  SizeLE.of_le h <| le.mono fun _ le => (abs_of_nonneg (zero_le_one.trans (X.one_le_h _))).trans_le le

variable (W) in
def moved (ω : W.Place) (Δ : ℝ) {A A' : Type} [AddCommGroup A] [AddCommGroup A'] (y : W.Flag A) (y' : W.Flag A')
    (f : A →+ A') : ℝ := dist ((W.red ω Δ).flag (W.move (shear f) (W.oplus y y'))) ((W.red ω Δ).flag (W.oplus y y'))

def Pair.Fit (Y : W.Boxes ℤ_[ℓ] M) (U δ : ℝ) {n : ℕ} (ω : W.Place) (b : Pair D a κ n) : Prop :=
  X.h b.x ≤ Real.exp (δ * U) ∧
    ∀ k, ∀ t ≤ n, moved W ω U⁻¹ (X.tate W b.x (W.β ℤ_[ℓ]) n t) (X.tate W b.x Y n t) (b.c k) ≤ δ * √U

section
variable {Z₁ Z} (z₁ : X.IsTate W (fun _ : I => W.β ℤ_[ℓ]) Z₁) (z : X.IsTate W Y Z) (hn : I.Modulus n) (ht : t ≤ n)
include z₁ z hn ht

theorem mor_of_rel {b b' : ∀ i, Pair D a κ (n i)} {ω} {Δ Δ' : I → ℝ} {k} (l : (W.fibre I ω Δ).IsLattice Y)
    (hΔ : I.Negligible fun i => Δ i / Δ' i) (r : ∀ᶠ i in I.𝒰, Pair.Rel (Δ' i) (W.pri (ω i)) (b i) (b' i))
    (h : (W.fibre I ω Δ).Mor (fun i => Z₁ i (b i).x (n i) (t i)) (fun i => Z i (b i).x (n i) (t i)) fun i => (b i).c k) :
    (W.fibre I ω Δ).Mor (fun i => Z₁ i (b' i).x (n i) (t i)) (fun i => Z i (b' i).x (n i) (t i)) fun i => (b' i).c k := by
  have cg : X.CongAt W ω Δ (fun i => (b i).x) fun i => (b' i).x :=
    ⟨fun i => Δ' i / Real.log (W.pri (ω i)).p, _, hΔ, r.mono fun i r => ⟨div_pos r.near.pos r.near.log_pos, r.near.cong, by
      rw [← show (W.pri (ω i)).p = W.char (ω i) from AlgebraicPrime.base_p (W.char_spec _), div_mul_cancel₀ _ r.near.log_pos.ne',
        div_mul_cancel₀ _ r.near.pos.ne']⟩⟩
  have gd := r.mono fun i r => X.good (div_pos r.near.pos r.near.log_pos) r.near.cong
  have l₁ : (W.fibre I ω Δ).IsLattice fun _ => W.β ℤ_[ℓ] := Fibre.isLattice_β _
  have sz : I.SizeLE (fun i => (Adic.L ℤ_[ℓ] : ℝ) ^ t i / (Adic.L ℤ_[ℓ] : ℝ) ^ t i) (-0) :=
    (SizeLE.const 1).cast (fun i => (div_self (pow_pos (Adic.pos_real _) _).ne').symm) (by simp)
  have s₁ := (z₁.good (gd.mono fun _ h => h.1) l₁).state hn ht
  have s₁' := (z₁.good (gd.mono fun _ h => h.2) l₁).state hn ht
  have s := (z.good (gd.mono fun _ h => h.1) l).state hn ht
  have s' := (z.good (gd.mono fun _ h => h.2) l).state hn ht
  refine (((z.cong cg l).1 n t t hn ht ht sz).comp (h.comp ((z₁.cong cg l₁).2 n t t hn ht ht sz) s₁' s₁ s) s₁' s s').of_eq
    (r.mono fun i r => ?_)
  rw [r.eq, tw, Module.End.one_eq_id, LinearMap.lTensor_id, Res.map_id]
  rfl

theorem generic_mor_of_heavy (low : W.LowLattice Y fun _ => 1) {x : I → X.Pt} {f} {P : I → W.Place → Prop} {w Δ : I → ℝ}
    (hw : ∀ i, 0 < w i) (hΔ : ∀ i, 0 < Δ i) (neg : I.Negligible fun i => X.h (x i) / (w i * Δ i))
    (heavy : ∀ᶠ i in I.𝒰, HoldsOnMeasureAtLeast W (P i) (w i))
    (h : ∀ ω, (∀ᶠ i in I.𝒰, P i (ω i)) → (W.fibre I ω Δ).IsLattice Y →
      (W.fibre I ω Δ).Mor (fun i => Z₁ i (x i) (n i) (t i)) (fun i => Z i (x i) (n i) (t i)) f) :
    (W.generic I).Mor (fun i => Z₁ i (x i) (n i) (t i)) (fun i => Z i (x i) (n i) (t i)) f := by
  obtain ⟨E, hE⟩ := I.skolem heavy
  let μ (i) : Measure W.Place := ENNReal.ofReal (w i)⁻¹ • volume.restrict (E i)
  have pos : ∀ᶠ i in I.𝒰, 0 < w i * Δ i := .of_forall fun i => mul_pos (hw i) (hΔ i)
  have load : W.Load μ Δ fun i => w i * Δ i := pos.mono fun i p => ⟨p, by
    rw [smul_smul, ← ENNReal.ofReal_mul p.le, mul_comm (w i), mul_inv_cancel_right₀ (hw i).ne']
    exact fun A => mul_le_mul_right (Measure.restrict_le_self A) _⟩
  have lowY : W.LowLattice Y fun i => w i * Δ i := ⟨low.toIsLattice, fun n t hn ht =>
    ((low.low n t hn ht).mono (.of_forall fun i => one_pos.trans_le (X.one_le_h (x i)))
      (negligible_inv fun _ => X.one_le_h _)).mono pos neg⟩
  refine load.mor ((z₁.low x).state hn ht).tame ((z.low x).state hn ht).tame (((z₁.low x).low n t hn ht).mono pos neg).light
    (((z.low x).low n t hn ht).mono pos neg).light fun no => ?_
  obtain ⟨ω, ⟨no, l⟩, m⟩ := exists_mem_of_nearly (A := E) one_pos (hE.mono fun i e => by
    rw [Measure.smul_apply, Measure.restrict_apply_self, smul_eq_mul, ← ENNReal.ofReal_one, ← inv_mul_cancel₀ (hw i).ne',
      ENNReal.ofReal_mul' (hw i).le]
    exact mul_le_mul_right (ENNReal.ofReal_le_of_le_toReal e.2.1) _) (no.and (load.isLattice lowY))
  exact no (h ω ((hE.and m).mono fun i e => e.1.2.2 _ e.2) l)

end

theorem mor_of_linkage [Theta.Theorem W] [X.HasCurves] (low : W.LowLattice Y fun _ => 1) (hn : I.Modulus n) (ht : t ≤ n)
    {δ Δ Γ : I → ℝ} (hδ : Tendsto δ I.𝒰 (𝓝 0)) (hΔ : I.HasSize Δ 0) (hΓ : ∀ i, 0 < Γ i) {b₀ : ∀ i, Pair D a κ (n i)}
    (small : X.Small fun i => (b₀ i).x) (h : ∀ᶠ i in I.𝒰, Linkage W (Pair.Fit (Y i) (I.U i) (δ i)) (Δ i) (Γ i) (b₀ i)) (k) :
    (W.generic I).Mor (fun i => X.tate W (b₀ i).x (W.β ℤ_[ℓ]) (n i) (t i)) (fun i => X.tate W (b₀ i).x (Y i) (n i) (t i))
      fun i => (b₀ i).c k := by
  have (i : I) : Nonempty (Pair D a κ (n i)) := ⟨b₀ i⟩
  obtain ⟨Z₁, z₁⟩ := Theta.Theorem.all X (lowLattice_β (W := W) (I := I) (R := ℤ_[ℓ]))
  obtain ⟨Z, z⟩ := Theta.Theorem.all X low
  obtain ⟨b, hb⟩ := I.skolem h
  have hpos (i) := one_pos.trans_le (X.one_le_h (b i).x)
  have first := generic_mor_of_heavy z₁ z hn ht low (x := fun i => (b i).x) (f := fun i => (b i).c k) hpos
    (fun i => inv_pos.2 (I.U_pos i)) (I.hasSize_U.sizeLE.cast (fun i => by have := hpos i; field_simp) le_rfl)
    (hb.mono fun _ h => h.1) fun ω e l => by
      obtain ⟨b₁, h₁⟩ := I.skolem e
      have small : X.Small fun i => (b₁ i).x := small_of_le (negligible_exp hδ) (h₁.mono fun _ h => h.1.1)
      refine mor_of_rel z₁ z hn ht l (I.hasSize_U.inv₀.div₀ hΔ).sizeLE (h₁.mono fun _ h => h.2) <|
        Fibre.Mor.congr (HeightedPlaceSystem.SameAt.same fun ε hε => ?_) ((W.generic_finer _).same (z₁.small small hn ht).symm)
          ((W.generic_finer _).same (z.small small hn ht).symm)
      filter_upwards [h₁, hδ.eventually_le_const hε] with i h le
      exact (h.1.2 k _ (ht i)).trans (by gcongr)
  exact (generic_mor_of_heavy z₁ z hn ht low (fun i => inv_pos.2 (hΓ i)) hΓ
    (SizeLE.cast small (fun i => by simp [(hΓ i).ne']) le_rfl) (hb.mono fun _ h => h.2) fun ω e l =>
      mor_of_rel z₁ z hn ht l ((SizeLE.const 1).cast (fun i => (div_self (hΓ i).ne').symm) le_rfl) e
        ((W.generic_finer _).mor first)).congr (z₁.small small hn ht) (z.small small hn ht)

theorem negligible_card_compatible_pairs [Theta.Corollary W] [X.HasCurves] (low : W.LowLattice Y fun _ => 1) {ν : ℝ} (hn : I.PowSize ℤ_[ℓ] n ν) (pos : 0 < ν)
    {x : I → X.Pt} {F : ∀ i, Finset (ResiduePairHom ℓ ι M (n i))}
    (h : ∀ c : ∀ i, ResiduePairHom ℓ ι M (n i), (∀ᶠ i in I.𝒰, c i ∈ F i) → X.Small x ∧ ∀ t ≤ n,
      (W.generic I).Mor (fun i => X.tate W (x i) (W.β ℤ_[ℓ]) (n i) (t i)) (fun i => X.tate W (x i) (Y i) (n i) (t i)) c) :
    I.Negligible fun i => (F i).card := by
  by_contra no
  obtain ⟨b, hb, big⟩ := not_sizeLE.1 no
  obtain ⟨r, g⟩ := exists_gen (ℓ := ℓ) (ι := ι) (M := M)
  set J := Fintype.card ι ^ 2 * Module.finrank ℤ_[ℓ] M
  obtain ⟨τ, hτ, lt⟩ := exists_pos_mul_lt hb ((J + 1 : ℕ) + r : ℝ)
  obtain ⟨t, ht, st⟩ := hn.exists_pow_le (lt_min hτ pos).le (min_le_right _ _)
  have sz := ((st.sizeLE.const_mul 2).pow (J + 1)).mul (st.sizeLE.pow r)
  obtain ⟨f, hf⟩ : ∃ f : ∀ i, Fin (J + 1) → ResiduePairHom ℓ ι M (n i), ∀ᶠ i in I.𝒰, (∀ j, f i j ∈ F i) ∧ Indep (ℓ ^ t i : ℕ) (f i) := by
    refine I.skolem (P := fun i f => (∀ j, f j ∈ F i) ∧ Indep (ℓ ^ t i : ℕ) f) ?_
    filter_upwards [big, sz b (lt_of_le_of_lt (by rw [← add_mul]; gcongr; exact min_le_left _ _) lt)] with i big le
    refine (g _).exists_indep (NeZero.pos _) _ ?_
    have := ((le_abs_self _).trans le).trans_lt big
    rw [Nat.abs_cast, Adic.L_padicInt] at this
    exact_mod_cast this
  have each (j) := h (fun i => f i j) (hf.mono fun _ e => e.1 j)
  exact Nat.not_succ_le_self J <| Theta.Corollary.count (f := fun j i => f i j) (each 0).1 low hn.modulus ht (lt_min hτ pos) st
    (fun j => (each j).2 t ht) (hf.mono fun i e => by simpa [Indep] using e.2)

variable (D a) in
def Seed.pair (s : Seed κ M X) (n : ℕ) : Pair D a κ n := ⟨s.x, fun k => Res.map n (s.c k)⟩

theorem heavy_pair_of_fits {s : I → Seed κ M X} {C : ℕ} (small : X.Small fun i => (s i).x) (fits : Fits D W Y ρ s)
    (ok : ∀ᶠ i in I.𝒰, (s i).v.p.Prime ∧ (s i).Ok D G C) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in I.𝒰, HoldsOnMeasureAtLeast W (fun ω => W.char ω = (s i).v.p ∧ ∃ σ : G, σ = W.mover (s i).v ω ∧
      ∀ n, (ℓ : ℝ) ^ n ≤ Real.exp (I.U i) → Pair.Fit (Y i) (I.U i) δ ω (σ • (s i).pair D a n)) ((C : ℝ)⁻¹ / 2) := by
  let R (i ω k) (e : ℕ × ℕ) := let σ := W.mover (s i).v ω
    moved W ω (I.U i)⁻¹ (X.tate W (D.conj σ (s i).x) (W.β ℤ_[ℓ]) e.1 e.2) (X.tate W (D.conj σ (s i).x) (Y i) e.1 e.2)
      (Res.map e.1 (twist (D.gal σ (s i).x) (ρ σ) ((s i).c k))) ≤ δ * √(I.U i)
  let A (i) (e : ℕ × ℕ) := e.2 ≤ e.1 ∧ (ℓ : ℝ) ^ e.1 ≤ Real.exp (I.U i)
  have near := (nearly_eventually_iff_le (p := fun i ω => ∀ k e, A i e → R i ω k e)).1 <|
    (eventually_all.2 fits).mono fun ω h => eventually_all.2 fun k =>
      I.uniform_mem (A := A) (P := fun i => R i (ω i) k) (fun i => ⟨0, le_rfl, by simpa using I.U_nonneg i⟩) fun e he => by
        have hn : I.Modulus fun i => (e i).1 := .of_moderate (L := ℓ) (Nat.one_lt_cast.2 (Fact.out : ℓ.Prime).one_lt)
          ⟨1, (SizeLE.exp 1).of_le (.of_forall fun i => by simpa using (he i).2)⟩
        refine HeightedPlaceSystem.sameAt_of_same (Δ' := fun i => (I.U i)⁻¹) (h k _ (fun i => (e i).2) (fun i => (e i).2) hn
          (fun i => (he i).1) (fun i => (he i).1) ?_) (fun c hc => ?_) δ hδ
        · exact (SizeLE.const 1).cast (fun i => (div_self (pow_pos (Adic.pos_real _) _).ne').symm) (by simp)
        · simpa using (I.tendsto_div 1).eventually_le_const hc
  obtain ⟨i₀, -, ok₀⟩ := ok.exists
  have hC : (0 : ℝ) < C := Nat.cast_pos.2 ((Nat.pos_of_ne_zero (finiteIndex_of_isOpen ok₀.isOpen).1).trans_le ok₀.index)
  filter_upwards [near ((C : ℝ)⁻¹ / 2) (by positivity), ok, small δ hδ] with i near ⟨pr, ok⟩ small
  have ix := (finiteIndex_of_isOpen ok.isOpen).1
  let E := {ω | W.char ω = (s i).v.p ∧ W.mover (s i).v ω ∈ ((s i).H : Set GalQ)}
  let B := {ω | ¬ ∀ k e, A i e → R i ω k e} ∩ E
  have vB : volume B ≤ .ofReal ((C : ℝ)⁻¹ / 2) := by
    refine le_trans ?_ near
    rw [W.anchored_apply ok.isOpen]
    refine le_trans (le_trans (measure_mono ?_) (Measure.le_restrict_apply _ _))
      (le_mul_of_one_le_left' (by exact_mod_cast Nat.pos_of_ne_zero ix))
    exact fun ω h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩
  have vE : volume.real E = ((s i).H.index : ℝ)⁻¹ :=
    (congrArg ENNReal.toReal (volume_mover W pr ok.isOpen.measurableSet)).trans (haar_subgroup ok.isOpen)
  rw [← measure_toMeasurable] at vB
  refine ⟨E \ toMeasurable volume B, (measurableSet_anchor W _ (measurable_mul_const _ ok.isOpen.measurableSet)).diff
    (measurableSet_toMeasurable _ _), le_trans ?_ (le_measureReal_sdiff (ne_top_of_le_ne_top ENNReal.ofReal_ne_top vB)),
    fun ω ⟨m, no⟩ => ⟨m.1, ⟨_, ok.le m.2⟩, rfl, fun n hn => ⟨(D.h_conj ..).trans_le ((le_abs_self _).trans small), fun k t ht => ?_⟩⟩⟩
  · have h1 : volume.real (toMeasurable volume B) ≤ _ := ENNReal.toReal_le_of_le_ofReal (by positivity) vB
    have h2 : (C : ℝ)⁻¹ ≤ ((s i).H.index : ℝ)⁻¹ := inv_anti₀ (by positivity) (Nat.cast_le.2 ok.index)
    linarith
  · rw [Pair.smul_c, Seed.pair, tw_map]
    exact not_not.1 (fun h => no (subset_toMeasurable _ B ⟨h, m⟩)) k (n, t) ⟨ht, hn⟩

end ShtukaTheory.Gluing
