import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.Liouville.Inequality
import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Basic
import Gln.GaussianModel.Foundations.Ideles.Defs

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Thick.Liouville
open Filter GaussianFoundations GaussianFoundations.Ideles Maass Maass.Adic NumberField Real Lin.Sub
open Fintype (card)

variable {τ : Scale} {L : Lin} [World L] {F : Type} [Field F] [NumberField F] {J : τ → Type} (𝓦 : Wide τ F L) (R : Chart J)
  {a b : ∀ i, Matrix (J i) (J i) (𝓞 F)} {v : Place F} {δ : ℝ}

theorem abs_le_of_mem {x : 𝓞 F} {t : ℝ} (h : x ∈ v.asIdeal ^ ⌈t⌉₊) : Spot.abs (some v) (x : F) ≤ exp (-(t * log (pnorm v))) := by
  have o := HeightOneSpectrum.one_lt_absNorm_nnreal v
  have l := (WithZeroMulInt.toNNReal_strictMono o).monotone ((v.intValuation_le_pow_iff_mem x _).2 h)
  rw [← v.valuation_of_algebraMap (K := F)] at l
  refine (NNReal.coe_le_coe.2 l).trans ?_
  have p : (1 : ℝ) < pnorm v := mod_cast o
  trans (pnorm v : ℝ) ^ (-(⌈t⌉₊ : ℝ))
  · rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    change (((pnorm v : NNReal) ^ (-(⌈t⌉₊ : ℤ)) : NNReal) : ℝ) ≤ _; simp
  · rw [rpow_def_of_pos (by linarith), exp_le_exp]; nlinarith [Nat.le_ceil t, log_pos p]

variable (F) in
theorem exists_residues : ∃ C > (0 : ℝ), ∀ n : ℕ, 0 < n → ∀ x : 𝓞 F, ∃ y : 𝓞 F, (n : 𝓞 F) ∣ y - x ∧ house (y : F) ≤ C * n := by
  let B := RingOfIntegers.basis F
  refine ⟨∑ k, house (B k : F) + 1, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => house_nonneg _) one_pos,
    fun n p x => ⟨∑ k, (B.repr x k % n) • B k, ?_, ?_⟩⟩
  · conv => rhs; rhs; rw [← B.sum_repr x]
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ⟨-(B.repr x k / n) • B k, ?_⟩
    simp only [Int.emod_def, zsmul_eq_mul]; push_cast; ring
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) n.cast_nonneg)
    simp only [zsmul_eq_mul, map_sum, map_mul, map_intCast, Finset.sum_mul]
    refine (house_sum_le_sum_house ..).trans (Finset.sum_le_sum fun k _ => ?_)
    grw [house_mul_le, house_intCast, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (house_nonneg _)
    rw [abs_of_nonneg (Int.emod_nonneg _ (by omega))]; exact_mod_cast (Int.emod_lt_of_pos _ (by omega)).le

theorem smul_div_inf {v w} (n : v ≠ w) {r s : ℝ} (p : 0 ≤ r) (q : 0 ≤ s) : r • 𝓦.div v ⊓ s • 𝓦.div w = 0 := by
  have z : (Finsupp.single v r ⊓ .single w s : Spot F →₀ ℝ) = 0 := by
    classical ext; simp only [Finsupp.inf_apply, Finsupp.single_apply, Finsupp.zero_apply]; grind
  simpa [z] using (𝓦.divisor_inf (.single v r) (.single w s)).symm

def Small (a : ∀ i, Matrix (J i) (J i) (𝓞 F)) : Prop := Adic.Admissible fun i => (a i).map (algebraMap _ F)

def oper (a : ∀ i, Matrix (J i) (J i) (𝓞 F)) : L.Map Unit Unit := 𝓦.act (R.kernel fun i => (a i).map (algebraMap _ F))

theorem below_of_house {C : ℝ} (h : ∀ᶠ i in τ.𝒰, ∀ u u', house (a i u u' : F) ≤ exp (C * τ.N i)) :
    Below (fun i => (a i).map (algebraMap _ F)) (.single none (Module.finrank ℚ F * C)) :=
  .of_isIntegral (h.mono fun i h u u' => ⟨(a i u u').2, h u u'⟩)

theorem Small.on (h : Small a) : (On R.sites).HasMap (oper 𝓦 R a) := 𝓦.on_act R h

theorem Small.mor (h : Small a) (m : ∀ᶠ i in τ.𝒰, ∀ u u', a i u u' ∈ v.asIdeal ^ ⌈δ * τ.N i⌉₊) :
    ∀ᶠ C : ℝ in atTop, (oper 𝓦 R a).Mor 0 fun _ => C • 𝓦.div none - (δ * log (pnorm v)) • 𝓦.div v := by
  obtain ⟨D, d⟩ := id h
  filter_upwards [eventually_ge_atTop (D none)] with C l
  have s : Below (fun i => (a i).map (algebraMap _ F)) (.single none C - .single (some v) (δ * log (pnorm v))) := by
    filter_upwards [d, m] with i d m w u u'
    obtain _ | w := w
    · grw [d, l]; simp
    obtain rfl | n := eq_or_ne w v
    · exact (abs_le_of_mem (m u u')).trans_eq (by simp; ring)
    · exact (abs_le_of_mem (t := 0) (x := a i u u') (by simp)).trans_eq (by simp [n])
  refine Lin.Map.mor_iff.2 ⟨𝓦.bdl_graph R h, ?_⟩
  simpa [Degrees.ht_top, oper, Pi.zero_def, -Finsupp.single_mul] using (𝓦.deg_graph R h s.sizeLe).ge

theorem Small.zero : Small (0 : ∀ i, Matrix (J i) (J i) (𝓞 F)) := by simp [Small]

@[simp] theorem oper_zero : oper 𝓦 R 0 = 0 := by simp [oper]

theorem Small.add (h : Small a) (k : Small b) : Small (a + b) := (Adic.Admissible.add h k).congr (.of_forall fun _ => rfl)

theorem Small.sub (h : Small a) (k : Small b) : Small (a - b) := (Adic.Admissible.sub h k).congr (.of_forall fun _ => rfl)

theorem oper_add (h : Small a) (k : Small b) : oper 𝓦 R (a + b) = oper 𝓦 R a + oper 𝓦 R b := 𝓦.act_add R h k

theorem oper_sub (h : Small a) (k : Small b) : oper 𝓦 R (a - b) = oper 𝓦 R a - oper 𝓦 R b := 𝓦.act_sub R h k

variable [∀ i, DecidableEq (J i)]

variable (F) in
def proj (s : ∀ i, Finset (J i)) (i : τ) : Matrix (J i) (J i) (𝓞 F) := .diagonal fun u => if u ∈ s i then 1 else 0

theorem below_proj (s : ∀ i, Finset (J i)) : Below (fun i => (proj F s i).map (algebraMap _ F)) 0 :=
  .of_zero_one fun i u u' => by simp only [Matrix.map_apply, proj, Matrix.diagonal_apply]; split_ifs <;> simp

theorem Small.proj (s : ∀ i, Finset (J i)) : Small (proj F s) := (below_proj s).admissible

variable [∀ i, Fintype (J i)] (poly : τ.Poly fun i => card (J i))

include poly in
theorem Small.mul (h : Small a) (k : Small b) : Small (a * b) := (Adic.Admissible.mul h k poly).congr (.of_forall fun _ => Matrix.map_mul.symm)

theorem oper_mul (h : Small a) (k : Small b) (x) : oper 𝓦 R (a * b) x = oper 𝓦 R a (oper 𝓦 R b x) := by
  simp only [oper, Pi.mul_apply, Matrix.map_mul, 𝓦.act_mul R h k, Lin.Map.mul_apply]

variable (v δ) in
def residue (i : τ) := (Ideal.Quotient.mk (v.asIdeal ^ ⌈δ * τ.N i⌉₊)).mapMatrix (m := J i)

omit [NumberField F] in
theorem residue_eq_iff {i} {a b : Matrix (J i) (J i) (𝓞 F)} :
    residue v δ i a = residue v δ i b ↔ ∀ u u', a u u' - b u u' ∈ v.asIdeal ^ ⌈δ * τ.N i⌉₊ := by
  simp only [← Matrix.ext_iff, ← Ideal.Quotient.eq]; rfl

variable (v) in
theorem exists_small (p : 0 ≤ δ) (a : ∀ i, Matrix (J i) (J i) (𝓞 F)) : ∃ b, Small b ∧ ∀ i, residue v δ i (b i) = residue v δ i (a i) := by
  obtain ⟨C, c, h⟩ := exists_residues F
  have o : 1 < pnorm v := HeightOneSpectrum.one_lt_absNorm v
  choose b d l using fun i u u' => h (pnorm v ^ ⌈δ * τ.N i⌉₊) (by positivity) (a i u u')
  refine ⟨b, (below_of_house (a := b) (C := C + (δ + 1) * log (pnorm v)) (.of_forall fun i u u' => ?_)).admissible,
    fun i => residue_eq_iff.2 fun u u' => Ideal.mem_of_dvd _ (d i u u') ?_⟩
  · have n : (1 : ℝ) ≤ τ.N i := mod_cast τ.N_pos i
    rw [add_mul, exp_add]
    refine (l i u u').trans (mul_le_mul (by nlinarith [add_one_le_exp (C * τ.N i)]) ?_ (by positivity) (by positivity))
    rw [← log_le_iff_le_exp (by positivity), Nat.cast_pow, log_pow, mul_right_comm]
    gcongr; linarith [Nat.ceil_lt_add_one (a := δ * τ.N i) (by positivity)]
  · exact_mod_cast Ideal.pow_mem_pow v.asIdeal.absNorm_mem _

theorem agree_oper (p : 0 ≤ δ) (h : Small a) (k : Small b) (e : ∀ᶠ i in τ.𝒰, residue v δ i (a i) = residue v δ i (b i)) :
    Agree ((δ * log (pnorm v)) • 𝓦.div v) (oper 𝓦 R a) (oper 𝓦 R b) := by
  obtain ⟨C, c, m, n⟩ := ((eventually_ge_atTop 0).and ((h.mor 𝓦 R (v := v) (δ := 0) (by simp)).and
    ((h.sub k).mor 𝓦 R (e.mono fun _ => residue_eq_iff.1)))).exists
  exact ⟨C • 𝓦.div none, smul_div_inf 𝓦 (by simp) c (by positivity), by simpa using m, oper_sub 𝓦 R h k ▸ n⟩

include poly in
theorem exists_agree {S γ : Type} [Fintype S] [Fintype γ] (p : 0 ≤ δ) (h : Small a) {P : S → ∀ i, Finset (J i)}
    (dis : ∀ i, Pairwise fun s t => Disjoint (P s i) (P t i)) (Q : γ → ∀ i, Finset (J i)) (M : ∀ i, Finset (J i)) (cl : S → γ)
    (g e b : ∀ i, Matrix (J i) (J i) (𝓞 F))
    (c : ∀ᶠ i in τ.𝒰, residue v δ i (a i) = residue v δ i (g i * (proj F M i * e i) + ∑ s, proj F (P s) i * (b i * proj F (Q (cl s)) i)))
    {X : γ → L.Sub Unit} {Y : S → L.Sub Unit} (hX : ∀ a, On (↑R.sites)ᶜ (X a)) (hY : ∀ s, On (↑R.sites)ᶜ (Y s)) :
    ∃ φ, Agree ((δ * log (pnorm v)) • 𝓦.div v) (oper 𝓦 R a) φ ∧
      1 - rk (oper 𝓦 R (proj F M)).range - ∑ k, rk (oper 𝓦 R (proj F (Q k))).range * (1 - rk (X k)) -
        ∑ s, rk (oper 𝓦 R (proj F (P s))).range * exc (X (cl s)) (Y s) ≤ rk (φ.preimage (inter fun s => (oper 𝓦 R (proj F (P s))).preimage (Y s))) := by
  choose t ht same using exists_small (J := J) v p
  have E := (Small.proj M).mul poly (ht e)
  have G := (ht g).mul poly E
  have B s := (ht b).mul poly (.proj (Q (cl s)))
  have A : Small (t g * (proj F M * t e) + ∑ s, proj F (P s) * (t b * proj F (Q (cl s)))) :=
    G.add (Finset.sum_induction _ Small (fun _ _ => .add) .zero fun s _ => .mul poly (.proj _) (B s))
  refine ⟨_, agree_oper 𝓦 R p h A (c.mono fun i c => by simp [c, same]), le_trans ?_ (le_rk_of_blocks (e := oper 𝓦 R (proj F M * t e)) cl ((ht b).on 𝓦 R)
    (fun s => (Small.proj (P s)).on 𝓦 R) (fun k => (Small.proj (Q k)).on 𝓦 R) hX hY fun s x z => ?_)⟩
  · gcongr 4; exact Lin.Map.image_le_iff.2 fun x _ => by simp [oper_mul 𝓦 R (.proj M) (ht e)]
  · have : proj F (P s) * ∑ s, proj F (P s) * (t b * proj F (Q (cl s))) = proj F (P s) * (t b * proj F (Q (cl s))) := by
      have k s' : proj F (P s) * proj F (P s') = proj F fun i => P s i ∩ P s' i := by
        funext i; simp only [Pi.mul_apply, proj, Matrix.diagonal_mul_diagonal]; congr 1; funext u; by_cases u ∈ P s i <;> simp [*]
      rw [Finset.mul_sum, Fintype.sum_eq_single s fun s' n => ?_, ← mul_assoc, k]
      · simp
      · rw [← mul_assoc, k]; funext i; simp [proj, Finset.disjoint_iff_inter_eq_empty.1 (dis i n.symm)]
    rw [← oper_mul 𝓦 R (.proj _) A, mul_add, this, oper_add 𝓦 R (.mul poly (.proj _) G) (.mul poly (.proj _) (B s)), Lin.Map.add_apply,
      oper_mul 𝓦 R (.proj _) G, oper_mul 𝓦 R (ht g) E, z, map_zero, map_zero, zero_add, oper_mul 𝓦 R (.proj _) (B s), oper_mul 𝓦 R (ht b) (.proj _)]

end SteinbergRankThree.Coordinates.Many.Thick.Liouville
