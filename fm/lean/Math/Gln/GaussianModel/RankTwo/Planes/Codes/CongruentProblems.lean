import Gln.GaussianModel.RankTwo.Planes.Codes.BoxModularity
import Gln.GaussianModel.RankTwo.Planes.Basic
import Gln.GaussianModel.RankTwo.Planes.PascalLattice.Congruences

noncomputable section
namespace RankTwoForms.Planes.Codes
open GaussianFoundations Maass Lattices Pascal Shadow Filter Matrix Topology NumberField IsDedekindDomain
open GaussianFoundations.Motives (Qbar)
open Letters (Level Linked)
variable {τ : Scale} {T μ : Type} [Finite μ] {s w h a : ℝ} {L : Lin} [World L] {W : AllFields τ L} (F : Frame W (area τ)) {V : L.Div} {Λ Λ' : Submodule FldInt Pt} {P Q : Board}

theorem linked_nonneg {n lip u} (c : Linked W n lip V h P Q u) (l : 0 ≤ lip) : 0 ≤ h := by
  induction c with
  | close a => exact mul_nonneg l ((norm_nonneg' _).trans a)
  | _ => linarith

theorem vanishes_pow {K : Type} [Field K] [NumberField K] (e : K →+* Qbar) {π : K} {S : Finset (HeightOneSpectrum (𝓞 K))} {D : _ → ℝ} (m : Modulus W V)
    (z : 0 ≤ a) (b : ∀ 𝔭 ∈ S, Spot.abs (some 𝔭) π ≤ Real.exp (-D 𝔭)) (l : V ≤ ∑ 𝔭 ∈ S, (a * D 𝔭) • (W.wide e).div (some 𝔭)) :
    W.Vanishes V fun i => e π ^ ⌊a * τ.N i⌋₊ := by
  have r := (Width.N τ).ratio_floor z
  simp only [← map_pow]
  refine AllFields.vanishes_of_abs e (by simpa using Adm.pow (e π) (.of_ratio r)) m.nonneg l fun 𝔭 k c g => ?_
  filter_upwards [(r.mul_const (-D 𝔭)).eventually_lt_const (u := c) (by linarith)] with i k
  rw [div_mul_eq_mul_div, div_lt_iff₀ (mod_cast τ.N_pos i)] at k
  exact (map_pow (NumberField.HeightOneSpectrum.adicAbv K 𝔭) _ _).trans_le ((pow_le_pow_left₀ (Spot.abs_nonneg (some 𝔭) _) (b 𝔭 ‹_›) _).trans
    ((Real.exp_nat_mul ..).ge.trans (Real.exp_le_exp.2 k.le)))

theorem coprime_mu (p : RayPrime) : IsCoprime p.asIdeal (.span {auxMu}) :=
  Ideal.isCoprime_iff_codisjoint.2 (p.ideal.isMaximal.1.not_le_iff_codisjoint.1 (by simpa using p.mu_notMem))

theorem exists_depth (m : Modulus W V) {p : RayPrime} {θ : ℝ} (t : 0 ≤ θ) (l : V ≤ power W p θ) :
    ∃ d : Depth W V, ∀ i, ∃ (π : FldInt) (k : ℕ), d.π ^ d.k i = intEmb π ∧ p.asIdeal ^ k = .span {π} ∧ k ≤ θ * τ.N i := by
  let I : nonZeroDivisors (Ideal FldInt) := ⟨p.asIdeal, mem_nonZeroDivisors_of_ne_zero p.ideal.ne_bot⟩
  obtain ⟨π, E⟩ := (ClassGroup.mk0_eq_one_iff (I ^ classNumber Fld).2).1 (by rw [Subtype.coe_eta, map_pow]; exact pow_card_eq_one)
  change p.ideal.asIdeal ^ classNumber Fld = Ideal.span {π} at E
  have n : π ≠ 0 := fun z => pow_ne_zero _ p.ideal.ne_bot (E.trans (by simp [z]))
  have A := Shear.abs_eq (𝔭 := p.ideal) (x := π) (k := -(classNumber Fld : ℕ)) (by
    rw [p.ideal.valuation_of_algebraMap, p.ideal.intValuation_eq_exp_neg_multiplicity n, ← E, multiplicity_pow_self_of_prime p.ideal.prime])
  have := classNumber_pos Fld
  have t : 0 ≤ θ / classNumber Fld := by positivity
  exact ⟨⟨intEmb π, _, intEmb_ne_zero n, integral_map .., .of_ratio ((Width.N τ).ratio_floor t), m,
    vanishes_pow datum.emb (S := {p.ideal}) (D := fun 𝔭 => classNumber Fld * Real.log 𝔭.asIdeal.absNorm) m t (fun _ h => Finset.mem_singleton.1 h ▸ A.le.trans (by simp))
      ((l.trans (power_le_powerAt ‹_›)).trans_eq (by rw [Finset.sum_singleton, powerAt]; congr 1; field))⟩,
    fun i => ⟨_, classNumber Fld * ⌊θ / classNumber Fld * τ.N i⌋₊, (map_pow ..).symm, by rw [pow_mul, E, Ideal.span_singleton_pow]; rfl, by
      grw [Nat.cast_mul, Nat.floor_le (by positivity)]; exact le_of_eq (by field)⟩⟩

theorem exists_digits {p : RayPrime} {e k : ℕ} {I J : Ideal FldInt} {x : FldInt} (h : .span {x} * I = p.asIdeal ^ e * J) (m : auxMu ^ k ∈ J) :
    ∃ o : ZMod (p.1 ^ e) → FldInt, ∀ b a, a ∈ J ∧ p.split.residuePow e a = b ↔ ∃ t ∈ I, o b + x * t = a := by
  have c := (coprime_mu p).pow (m := e) (n := k) |>.of_isCoprime_of_dvd_right (Ideal.span_singleton_pow auxMu k ▸ Ideal.dvd_span_singleton.2 m)
  have mem {a} : a ∈ p.ideal.asIdeal ^ e ↔ p.split.residuePow e a = 0 := p.ideal_split ▸ p.split.mem_ideal_pow
  obtain ⟨u, U, v, V, E⟩ := c.exists
  replace E : p.split.residuePow e v = 1 := by simpa [mem.1 U] using congrArg (p.split.residuePow e) E
  refine ⟨fun b => b.val * v, fun b a => ?_⟩
  simp only [← eq_sub_iff_add_eq', ← Ideal.mem_span_singleton_mul, h, Ideal.mul_eq_inf_of_isCoprime c]
  rw [Ideal.mem_inf, mem, J.sub_mem_iff_left (J.mul_mem_left _ V), map_sub, map_mul, E, map_natCast, ZMod.natCast_zmod_val, mul_one, sub_eq_zero, and_comm]

variable (Λ Λ') in
def Offsets (p : RayPrime) (e : Fin 2 → ℕ) (o : (∀ j, ZMod (p.1 ^ e j)) → Pt) : Prop :=
  ∀ b a, a ∈ Λ' ∧ (fun j => p.split.residuePow (e j) (a j)) = b ↔ ∃ t ∈ Λ, o b + (p.gen ^ e ·) * t = a

namespace Rows
variable (R : Rows τ T μ Λ)

@[reducible] def bubbles {p e o} (O : Offsets Λ Λ' p e o) : Rows τ T ((∀ j, ZMod (p.1 ^ e j)) × μ) Λ' where
  ι i := Σ _ : ∀ j, ZMod (p.1 ^ e j), R.ι i
  space := .pi fun _ => R.space
  col m := R.col m.2
  pt i u j := o u.1 j + p.gen ^ e j * R.pt i u.2 j
  mem i u := ((O u.1 _).2 ⟨_, R.mem i u.2, rfl⟩).1
  bounded := let ⟨ϱ, b⟩ := R.bounded
    let ⟨C, l⟩ := Finite.exists_le fun x : (∀ j, ZMod (p.1 ^ e j)) × Fin 2 => ‖toAdele (o x.1 x.2)‖ + ‖toAdele (p.gen ^ e x.2)‖ * ϱ
    ⟨C, b.mono fun i b u j => by
      have n : 1 ≤ fldRoot (τ.N i) ^ 2 := one_le_pow₀ (one_le_fldRoot (mod_cast τ.N_pos i))
      grw [map_add, norm_add_le, map_mul, norm_mul_le, b, ← l (u.1, j), add_mul, mul_assoc]
      exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) n) le_rfl⟩
  inj i := by
    rintro ⟨b, u⟩ ⟨c, v⟩ h
    obtain rfl : b = c := ((O b _).2 ⟨_, R.mem i u, congrArg Prod.fst h⟩).2.symm.trans ((O c _).2 ⟨_, R.mem i v, rfl⟩).2
    exact congrArg _ (R.inj i (Prod.ext (funext fun j => by simpa using congr($(h).1 j)) congr($(h).2)))

variable [Basics] [Heights] [Congruences]

theorem dist_bubbles [Ample Λ] [Ample Λ'] (d : Depth W V) {p e o} (O : Offsets Λ Λ' p e o) (hs : 0 < s) (hw : 0 < w) (ha : 1 ≤ a)
    (l : ∀ i, ∃ (π : FldInt) (k : ℕ), d.π ^ d.k i = intEmb π ∧ p.asIdeal ^ k = .span {π} ∧
      1 + (if e 0 = 0 then 0 else k / (s * τ.N i)) + (if e 1 = 0 then 0 else k / (w * τ.N i)) ≤ a) :
    dist ((R.low 0 s w F V).right _) ((R.bubbles O).low 0 (p ^ e 0 * s) (p ^ e 1 * w) F V) ≤ 2 * (a ^ 2 - 1) * (p ^ e 0 * s * (p ^ e 1 * w)) := by
  have := p.2.pos
  have m := d.modulus
  choose π k eq span l using l
  have dvd {i x} : IsIntegral ℤ (x / intEmb (π i)) → d.Dvd i x := eq i ▸ id
  have co i : IsCoprime (π i) auxMu := (Ideal.isCoprime_span_singleton_iff ..).1 (span i ▸ (coprime_mu p).pow_left)
  let B := R.bubbles O
  have down : B.low 0 (p ^ e 0 * s) (p ^ e 1 * w) F V ≤ (R.low 0 (a * s) (a * w) F V).right _ := iSup_le fun Φ => by
    obtain ⟨K, _, z, -, n⟩ := Φ.int.exists_field fldRange
    refine Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (Lin.Sub.mem_right.2 fun b => ?_)
    rw [Acts.op_to_pi _ _ _ (B.entries m Φ)]
    refine R.le_low F d (by positivity) (by positivity) Φ.space ((B.entries m Φ).submatrix (fun _ u => ⟨b, u⟩) fun _ => id) K ?_ (Lin.Map.mem_image.2 ⟨x, trivial, by simp⟩)
    filter_upwards [n] with i n v
    obtain ⟨f, n, f'⟩ := (n v).approx (co i)
    obtain ⟨g, k, c⟩ := Congruences.restrict e (o b) p z (leg_pos hs i) (leg_pos hw i) (l i) (by simpa only [mul_assoc] using n)
    exact ⟨g, IsInt.on (by simpa only [mul_assoc] using k) z, fun u => (dvd (f' _ (B.mem i ⟨b, u⟩))).trans (dvd (c (R.pt i u) _ (span i).le))⟩
  have up : (R.low 0 s w F V).right _ ≤ B.low 0 (a * (p ^ e 0 * s)) (a * (p ^ e 1 * w)) F V := by
    let f (b : ∀ j, ZMod (p ^ e j)) : Mat μ ((∀ j, ZMod (p ^ e j)) × μ) := .of fun x c => if c.1 = b then x c.2 else 0
    suffices ∀ b, R.low 0 s w F V ≤ (B.low 0 (a * (p ^ e 0 * s)) (a * (p ^ e 1 * w)) F V).comap (f b) by
      intro x h
      convert sum_mem fun b (_ : b ∈ Finset.univ) => Lin.Sub.mem_comap.1 (this b (Lin.Sub.mem_right.1 h b))
      ext c; simp [f]
    refine fun b => iSup_le fun Φ => Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (Lin.Sub.mem_comap.2 ?_)
    obtain ⟨K, _, z, -, n⟩ := Φ.int.exists_field fldRange
    have E : Entries (W.Integral V) fun i => .of fun (u : B.ι i) v => if u.1 = b then R.mat Φ.f i u.2 v else 0 :=
      (R.entries m Φ).of_entries (.of_forall fun i u v => (ite_eq_or_eq ..).symm.imp_right fun e => ⟨_, _, e.symm⟩)
    refine B.le_low F d (by positivity) (by positivity) Φ.space E K ?_ (Lin.Map.mem_image.2 ⟨x, trivial, ?_⟩)
    · filter_upwards [n] with i n v
      obtain ⟨f, n, f'⟩ := (n v).approx (co i)
      have res c := ((O c (o c)).2 ⟨0, zero_mem _, by simp⟩).2
      obtain ⟨g, k, c⟩ := Congruences.glue (K := K) e o (fun c => if c = b then f else 0) p
        (fun b c h => (res b).symm.trans (.trans (funext fun j => sub_eq_zero.1 ((map_sub ..).symm.trans (p.split.mem_ideal_pow.1 (p.ideal_split ▸ h j)))) (res c))) z
        (leg_pos hs i) (leg_pos hw i) (l i) fun _ => by split; exacts [n, .zero]
      refine ⟨g, IsInt.on (by simpa only [mul_assoc] using k) z, fun u => .trans ?_ (dvd (c u.1 (R.pt i u.2) _ (span i).le))⟩
      rw [of_apply]; split_ifs
      exacts [dvd (f' _ (R.mem ..)), by simpa using d.dvd_zero]
    · rw [Acts.op_to_pi _ _ _ E]; ext c
      by_cases h : c.1 = b <;> simp only [f, Lin.Map.tuple_apply, Mat.of_app, submatrix, of_apply, h, ite_true, ite_false]
      exacts [rfl, congr($((F.mod V).op_zero Φ.space R.space) x c.2)]
  have a₁ := B.excess_low_le (α := 0) F m (by positivity : 0 < p ^ e 0 * s) (by positivity : 0 < p ^ e 1 * w)
    (le_mul_of_one_le_left (by positivity) ha) (le_mul_of_one_le_left (by positivity) ha)
  have a₂ := R.excess_low_le (α := 0) F m hs hw (le_mul_of_one_le_left hs.le ha) (le_mul_of_one_le_left hw.le ha)
  refine (add_le_add ((excess_mono₃ up le_rfl).trans a₁) (excess_mono₃ down le_rfl)).trans ?_
  grw [excess_right₃, a₂]; simp; linarith

end Rows

namespace Grid
variable (Γ : Grid) {ν : Ideal FldInt} [Letters.Clear ν] (ℓ : Level ν) [Basics] [Heights] [Congruences] {s w : Leg}

theorem alike_frobenius (m : Modulus W V) (p : RayPrime) (e : Fin 2 → ℕ) (z : 0 < h) (o : h ≤ 1) {θ : ℝ} (t : 0 ≤ θ) (l : V ≤ power W p θ)
    (a : e 0 ≠ 0 → θ ≤ h * Q.s) (b : e 1 ≠ 0 → θ ≤ h * Q.w) {υ : Level ν} (dg : υ.1 = (diagonal (p.gen ^ e ·)).map Letters.residue)
    (I : ∀ j, .span {p.gen ^ e j} * Q.ideal j = p.asIdeal ^ e j * P.ideal j) (ax : P.axes * (diagonal (p.gen ^ e ·)).map (fun a : FldInt => toArch a) = Q.axes)
    (eβ : Q.α = 0) (eα : P.α = 0) (es : (P.s : ℝ) = p ^ e 0 * Q.s) (ew : (P.w : ℝ) = p ^ e 1 * Q.w) :
    Γ.Alike ((1 + 16 / Γ.side ^ (2 * fldDeg)) * h) F V P Q ℓ (ℓ * υ) := by
  have mul (y : Pt) : (p.gen ^ e ·) * y = diagonal (p.gen ^ e ·) *ᵥ y := (funext (mulVec_diagonal _ _)).symm
  obtain ⟨O, off, col⟩ : ∃ O, Offsets Q.pts P.pts p e O ∧ ∀ b, colour ℓ (O b) = 0 := by
    choose O H using fun j => exists_digits (I j) (P.aux.choose_spec j)
    choose y m c using fun b : ∀ j, ZMod (p.1 ^ e j) => exists_colour (ℓ * υ) Q (-colour ℓ fun j => O j (b j))
    refine ⟨fun b => (fun j => O j (b j)) + (p.gen ^ e ·) * y b, fun b a => ?_, fun b => by rw [colour_add, mul, ← colour_mul ℓ dg, c, add_neg_cancel]⟩
    simp only [Board.mem_pts (a := a), funext_iff, ← forall_and, H, Classical.skolem]
    simp only [forall_and, ← Board.mem_pts]
    exact (add_left_surjective (y b)).exists.trans (exists_congr fun t => and_congr (add_mem_cancel_left (m b)) (by simp only [Pi.add_apply, Pi.mul_apply, mul_add, add_assoc]))
  have := p.2.pos; have := Γ.mesh_pos; have := Γ.side_pos; have := fldDeg_pos
  obtain ⟨d, D⟩ := exists_depth m t l
  have k {n k : ℕ} {s : ℝ} {i} (q : 0 < s) (a : n ≠ 0 → θ ≤ h * s) (l : k ≤ θ * τ.N i) : (if n = 0 then 0 else k / (s * τ.N i)) ≤ h := by
    split; · exact z.le
    grw [div_le_iff₀ (leg_pos q i), l, a ‹_›, mul_assoc]
  replace D := (Γ.rows τ Q (ℓ * υ)).dist_bubbles (a := 1 + h + h) F d off Q.s.pos Q.w.pos (by linarith) fun i =>
    let ⟨π, n, x, y, l⟩ := D i; ⟨π, n, x, y, add_le_add (add_le_add le_rfl (k Q.s.pos a l)) (k Q.w.pos b l)⟩
  let B := (Γ.rows τ Q (ℓ * υ)).bubbles off
  have u : Γ.unit P = p ^ e 0 * p ^ e 1 * Γ.unit Q := by simp only [unit, es, ew]; ring
  have H : B.Has (Γ.unit P) := u ▸ ((Γ.has_rows (τ := τ) Q (ℓ * υ)).const_mul _).congr fun i => by simp [B]; ring
  have v := Γ.vary_inner (ε := h * Γ.mesh / (8 * fldDeg)) F ℓ 0 (p ^ e 0 * Q.s) (p ^ e 1 * Q.w) m P B rfl H (by positivity) <| by
    filter_upwards [eventually_all.2 fun b => (((coord.toLinearMap.continuous_of_finiteDimensional.tendsto 0).comp
      (tendsto_site P (O b))).comp τ.tendsto_N).norm.eventually_le_const
        (u := h * Γ.mesh / (8 * fldDeg)) (by rw [map_zero, norm_zero]; positivity)] with i n t x ⟨cx, m⟩ c
    obtain ⟨b, y, my, rfl⟩ : ∃ b, ∃ y ∈ Q.pts, O b + (p.gen ^ e ·) * y = x := ⟨_, (off _ x).1 ⟨m, rfl⟩⟩
    rw [colour_add, col, zero_add, mul, ← colour_mul ℓ dg] at cx
    refine ⟨⟨b, t, y, (Γ.mem_tile _).2 ⟨c _ fun j => le_of_eq_of_le ?_ ((norm_le_pi_norm _ j).trans (n b)), cx, my⟩⟩, rfl⟩
    rw [site_add, mul, site_mulVec ax, map_add]; simp
  have v := ((v.join ((Vary.of_dist (coloured_mono B.col) _ _).weaken D).swap).divide (Γ.unit_pos P).le).weaken (h' := (1 + 16 / Γ.side ^ (2 * fldDeg)) * h) <|
    calc _ = h + (8 * h + 8 * h ^ 2) / Γ.side ^ (2 * fldDeg) := by simp only [unit, es, ew]; field
      _ ≤ h + 16 * h / Γ.side ^ (2 * fldDeg) := by gcongr; nlinarith only [z, o]
      _ = _ := by ring
  unfold Alike
  convert v using 2 with X X
  · rw [test, es, ew, eα]
  rw [show coloured B.col X.1 = (coloured (Γ.rows τ Q (ℓ * υ)).col X.1).right _ by ext; simp [B], excess_right₃, u, test, Rows.test, eβ]
  have := Γ.unit_pos Q
  simp; field

theorem alike_directions (m : Modulus W V) {K : Type} [Field K] [NumberField K] (e : K →+* Qbar) (α α' : K)
    {S : Finset (HeightOneSpectrum (𝓞 K))} {D : _ → ℝ} (eS : P.s = s) (eW : P.w = w) (le : (w : ℝ) ≤ s) (z : 0 ≤ h) (o : h ≤ 1)
    (c : ∀ 𝔭 ∈ S, 0 ≤ D 𝔭 ∧ ∀ k : ℕ, (k : ℝ) ≤ s / w →
      Spot.abs (some 𝔭) (Ring.choose α k) ≤ 1 ∧ Spot.abs (some 𝔭) (Ring.choose α k - Ring.choose α' k) ≤ Real.exp (-D 𝔭))
    (l : V ≤ ∑ 𝔭 ∈ S, (h * w * D 𝔭) • (W.wide e).div (some 𝔭))
    (aux : P.ideal 1 ≤ P.ideal 0 ∨ ∀ 𝔭 ∈ S, ∃ x ∉ 𝔭.asIdeal, IsIntegral ℤ (e x / intEmb auxMu)) :
    Γ.Alike (6 / Γ.side ^ (2 * fldDeg) * h) F V { P with α := e α } { P with α := e α' } ℓ ℓ := by
  have hs := s.pos; have hw := w.pos; have := Γ.side_pos
  obtain ⟨B, s', w', _, x, I, a, v⟩ := P
  dsimp only at eS eW; subst s' w'
  let P : Board := ⟨B, s, w, e α, x, I, a, v⟩
  have key α α' (c : ∀ 𝔭 ∈ S, 0 ≤ D 𝔭 ∧ ∀ k : ℕ, (k : ℝ) ≤ s / w →
      Spot.abs (some 𝔭) (Ring.choose α k) ≤ 1 ∧ Spot.abs (some 𝔭) (Ring.choose α k - Ring.choose α' k) ≤ Real.exp (-D 𝔭)) :
      exc ((Γ.rows τ P ℓ).low (e α) s w F V) ((Γ.rows τ P ℓ).low (e α') s w F V) ≤ 3 * h * (s * w) := by
    obtain ⟨π, n, π₀, π₁, n₀, b, H⟩ := Congruences.directions e α α' S D ((one_le_div hw).2 le) c
    have v := vanishes_pow (a := h * w / n) e m (by positivity) b (l.trans_eq (Finset.sum_congr rfl fun _ _ => by congr 1; field))
    have : NumberField e.fieldRange := .of_ringEquiv K _ e.rangeRestrictFieldEquiv
    refine (excess_mono₃ ((Γ.rows τ P ℓ).low_le_low (α' := e α') (s' := (1 + h) * s) (w' := (1 + h) * w) F
      ⟨e π, _, by simpa, π₁.map e.toIntAlgHom, .of_ratio ((Width.N τ).ratio_floor (by positivity)), m, v⟩ (by positivity) (by positivity) e.fieldRange
      fun E k => .of_forall fun i f j => ?_) le_rfl).trans (((Γ.rows τ P ℓ).excess_low_le F m hs hw (by nlinarith) (by nlinarith)).trans
        (by nlinarith [mul_nonneg z (mul_pos hs hw).le]))
    obtain ⟨g, j, d⟩ := H P aux E k _ (leg_pos hw i) ⌊h * w / n * τ.N i⌋₊ f (by convert j using 1; field)
    have N := τ.N_pos i
    have : (w * τ.N i + n * ⌊h * w / n * τ.N i⌋₊ : ℝ) ≤ (1 + h) * w * τ.N i := by grw [Nat.floor_le (by positivity)]; exact le_of_eq (by field)
    exact ⟨g, j.mono (by positivity) (by positivity) (by grw [this]; exact le_of_eq (by field)) this, d⟩
  refine (((Γ.rows τ P ℓ).vary_dist (e α) s w F (e α') s w).divide (Γ.unit_pos P).le).weaken ((div_le_iff₀ (Γ.unit_pos P)).2 ?_)
  refine (add_le_add (key α α' c) (key α' α fun 𝔭 m => ⟨(c 𝔭 m).1, fun k l => ?_⟩)).trans (le_of_eq (by simp only [unit, P]; field))
  obtain ⟨a, b⟩ := (c 𝔭 m).2 k l
  have b := ((NumberField.HeightOneSpectrum.adicAbv K 𝔭).map_sub ..).trans_le b
  refine ⟨?_, b⟩
  simpa [Spot.abs] using (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K 𝔭 _ _).trans (max_le a (b.trans (by simpa using (c 𝔭 m).1)))

theorem alike_linked (m : Modulus W V) {lip u} (l : Γ.lip ≤ lip) (c : Linked W ν lip V h P Q u) :
    Γ.Alike ((1 + 16 / Γ.side ^ (2 * fldDeg)) * h) F V P Q (ℓ * u) ℓ := by
  have := Γ.side_pos
  set C := 1 + 16 / Γ.side ^ (2 * fldDeg)
  have up {h} (z : 0 ≤ h) : h ≤ C * h := le_mul_of_one_le_left z (le_add_of_nonneg_right (by positivity))
  have big {h P Q} {ℓ ℓ' : Level ν} (k : h ≤ 1 → Γ.Alike (C * h) F V P Q ℓ ℓ') : Γ.Alike (C * h) F V P Q ℓ ℓ' :=
    (le_total h 1).elim k fun l => (Γ.alike_one F m).weaken (l.trans (up (by positivity)))
  induction c generalizing ℓ with
  | far => exact (Γ.alike_one F m).weaken (up zero_le_one)
  | close c d e eB es ew eα eA eI =>
    have := (norm_nonneg' _).trans c; have := Γ.one_le_lip.trans l
    rw [mul_one]; exact (Γ.alike_close F ℓ m c d e eB es ew eα.symm eA eI).weaken ((mul_le_mul_of_nonneg_right l ‹_›).trans (up (by positivity)))
  | change A a b c d => exact (Γ.alike_change F ℓ m A a b c d).weaken (up le_rfl)
  | @frobenius P Q u h p e d I ax eα eβ es ew z a b =>
    replace d : u.1 = (diagonal (p.gen ^ e ·)).map Letters.residue := by simp [d]
    replace ax : Q.axes * (diagonal (p.gen ^ e ·)).map (fun a : FldInt => toArch a) = P.axes := by simp [← ax]
    by_cases o : ∀ j, e j = 0
    · simp only [o, pow_zero, one_mul] at I es ew
      exact (Γ.alike_change F ℓ m _ d (by simp [o, Board.pts, funext I]) ax (.basis es.symm ew.symm (.inr rfl) (by simp [eα, eβ]))).weaken (by positivity)
    rw [Fin.forall_fin_two] at o
    obtain ⟨t, t₀, l, a, b⟩ : ∃ t > (0 : ℝ), V ≤ power W p (h * t) ∧ (e 0 ≠ 0 → t ≤ P.s) ∧ (e 1 ≠ 0 → t ≤ P.w) := by
      by_cases k : e 0 ≠ 0 ∧ (e 1 ≠ 0 → (P.s : ℝ) ≤ P.w)
      exacts [⟨P.s, P.s.pos, a k.1, fun _ => le_rfl, k.2⟩, ⟨P.w, P.w.pos, b (by tauto), fun n => le_of_not_ge (by tauto), fun _ => le_rfl⟩]
    have z' : 0 < h := z.lt_of_ne' fun e => m.pos.not_ge (by simpa [e] using divisor_degree_mono l)
    exact big fun o => (Γ.alike_frobenius F ℓ m p e z' o (by positivity) l (fun n => by grw [a n]) (fun n => by grw [b n]) d
      (by simpa only [Ideal.span_singleton_pow] using I) ax eα eβ es ew).swap
  | directions e α α' _ _ l z c v aux =>
    rw [mul_one]
    exact big fun o => (Γ.alike_directions F ℓ m e α α' rfl rfl l z o c v aux).weaken (by gcongr; exact le_add_of_nonneg_of_le zero_le_one (by gcongr; norm_num))
  | @symm _ _ _ u _ h => simpa using (h (ℓ * u⁻¹)).swap
  | trans _ _ h k => rw [← mul_assoc]; exact ((h _).join (k ℓ)).weaken (mul_add ..).ge
  | mono _ l h => exact (h ℓ).weaken (by gcongr)

end Grid
end RankTwoForms.Planes.Codes
