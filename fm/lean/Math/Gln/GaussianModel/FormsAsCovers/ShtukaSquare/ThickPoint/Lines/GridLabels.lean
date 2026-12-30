import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Grid
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.GenericFibre

noncomputable section

namespace FormsAsCovers.Blur.Thick.Lines
open Grand Grand.Mirror GaussianFoundations Maass Filter Topology Finset 𝔸 Matrix NumberField Lifting FormsAsCovers.Blur.Gauss
open Far hiding res
open FormsAsCovers.Blur.Zero (rows wedge IsSimple)
open FormsAsCovers.Blur.True (special)

variable {n : ℕ} [HasField n] {p : Nat.Primes} {σ : Type} [Fintype σ] [DecidableEq σ] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {𝕜 : Residue W p}

theorem special_of_conj {t d : GL (Fin n) 𝔸} (a : t ∈ linearGL n) (b : d ∈ linearGL n) (e : t * t * d = d * t) : t ∈ special n := by
  obtain ⟨t, rfl⟩ := exists_restrictScalarsGL_eq a
  obtain ⟨d, rfl⟩ := exists_restrictScalarsGL_eq b
  simp only [← map_mul] at e
  have e := congrArg GeneralLinearGroup.det (restrictScalarsGL_injective n e)
  rw [map_mul, map_mul, map_mul, mul_assoc, mul_comm (GeneralLinearGroup.det d)] at e
  exact ⟨t, mul_eq_right.1 e, rfl⟩

theorem special_of_det (E : Coords n σ) (φ : GL (Fin n) ℚ →* GL (Fin n) 𝔸) (lin : ∀ B : GL (Fin n) ℚ, (∀ c, Commute B.1 (mult n c)) → φ B ∈ linearGL n) {B : GL (Fin n) ℚ} {A}
    (e : B.1 = E.mat A) (det : A.det = 1) : φ B ∈ special n := by
  obtain ⟨k, f, A', det, comm, e⟩ : ∃ (k : ℕ) (f : Matrix (Fin k) (Fin k) (Fld n) →* Matrix (Fin n) (Fin n) ℚ) (A' : Matrix _ _ _), A'.det = 1 ∧ (∀ A c, Commute (f A) (mult n c)) ∧ B.1 = f A' :=
    ⟨_, E.mat.toMonoidHom.comp (reindexAlgEquiv ℚ _ (Fintype.equivFin σ).symm).toRingEquiv.toRingHom.toMonoidHom, reindex (Fintype.equivFin σ) (Fintype.equivFin σ) A, by simpa,
      fun _ => E.commute_mat _, by simpa using e⟩
  let ψ := φ.comp (Units.map f)
  have m (g) : ψ g ∈ linearGL n := lin _ (comm _)
  rw [show B = Units.map f (SpecialLinearGroup.toGL ⟨A', det⟩) from Units.ext e]
  refine Column.mem_of_transvection (H := (special n).comap (ψ.comp SpecialLinearGroup.toGL)) (fun {i j} ne c => ?_) ⟨A', det⟩
  let d := GeneralLinearGroup.mkOfDetNeZero (.diagonal fun k => if k = i then (2 : Fld n) else 1) (by simp)
  let t := (SpecialLinearGroup.transvection ne c).toGL
  have : t * t * d = d * t := Units.ext <| show Matrix.transvection i j c * .transvection i j c * .diagonal _ = .diagonal _ * .transvection i j c by
    rw [transvection_mul_transvection_same _ _ ne]; ext x y
    simp only [mul_diagonal, diagonal_mul, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]; grind
  exact special_of_conj (t := ψ t) (m t) (m d) (by simp only [← map_mul, this])

theorem re_special (E : Coords n σ) {B : GL (Fin n) ℚ} {A} (e : B.1 = E.mat A) (det : A.det = 1) : re B ∈ special n :=
  special_of_det E (.mk' re fun a b => by ext <;> simp [re, joinGL, Matrix.mul_apply, Prod.fst_sum, Prod.snd_sum, Matrix.one_apply]) (fun _ => re_mem) e det

theorem unip_special (E : Coords n (σ ⊕ Unit)) {S x} (z : S * S = 0) (e : inRing ℚ S = E.mat (column x)) (y : 𝔸) : unip z y ∈ special n := by
  let d := Units.map E.mat.toMonoidHom (GeneralLinearGroup.mkOfDetNeZero (.diagonal (Sum.elim (fun _ => (2 : Fld n)) 1)) (by simp))
  refine special_of_conj (d := ratGL d) (unip_mem z (e ▸ E.commute_mat _) _) (map_mem_linearIn _ (linear_of_commute (E.commute_mat _))) (Units.ext ?_)
  have h : d.1 * inRing ℚ S = inRing ℚ S * d.1 + inRing ℚ S * d.1 := by
    rw [e, show d.1 = E.mat (.diagonal _) from rfl, ← map_mul, ← map_mul, ← map_add]
    congr 1; ext (_ | _) (_ | _) <;> simp [column, vecMulVec_apply, two_mul]
  have h : (ratGL d).1 * inRing 𝔸 S = inRing 𝔸 S * (ratGL d).1 + inRing 𝔸 S * (ratGL d).1 := by
    simpa only [map_mul, map_add, map_over] using! congrArg (algebraMap ℚ 𝔸).mapMatrix h
  have z : inRing 𝔸 S * inRing 𝔸 S = 0 := by rw [← map_mul, z, map_zero]
  simp only [Units.val_mul, unip, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, z, h, smul_zero, add_zero, smul_add, add_assoc]

set_option maxHeartbeats 800000 in
variable (W) in
theorem exists_special_grid (card : Fintype.card σ + 1 = frank n) {β : Set (GL (Fin n) 𝔸)} (cell : β ∈ 𝓝 1) :
    ∃ B ∈ linearGL n, absDet B = 1 ∧ ∃ C > (0 : ℝ), ∃ A > (0 : ℝ), ∀ᶠ q : _ × ℕ in largeSplit n ×ˢ atTop, ∀ (𝕜 : Residue W q.1) {X : ℝ} {U : ℕ}, 0 < X → 0 < U →
      C * U ^ fdeg n * q.2 ^ n ≤ q.1 → ∃ (Y Z : Cycle n 𝕜 σ) (c : Crossing n q.1) (G : Gauss.Grid Y Z (β ∩ special n) (q.2 ^ n) (U ^ fdeg n)),
        Y.g = B * shrink n X ∧ Y.scale = 1 ∧ Z.scale = X ^ n ∧ density c.g = X ^ n ∧ Agree q.1 (twist n * c.h) Z.g ∧ (∃ x, 𝕜.Lifts (twist n * c.h) c.π x) ∧
        (∀ j k, (G.cross j k).h = c.h) ∧ (q.2 ^ n) ^ Fintype.card σ ≤ C * Fintype.card G.P ∧
        ∀ b : ℝ, b ≤ q.1 → A * (b * X) < q.2 → (q.2 ^ Fintype.card σ * (A * (b * X))) ^ fdeg n < q.1 → c.Apart b := by
  obtain ⟨E⟩ := nonempty_coords (n := n) (κ := σ ⊕ Unit) (by simpa)
  obtain ⟨N, N0, index⟩ := E.exists_index
  obtain ⟨r, r0, N', N0', small⟩ := exists_label_mem cell
  obtain ⟨K, K0, bound⟩ := E.exists_mat_le
  obtain ⟨A, A0, apart⟩ := E.exists_apart
  have ball : ∀ᶠ A : Matrix (σ ⊕ Unit) (σ ⊕ Unit) ℂ in 𝓝 1, ∀ a b, ‖A a b - if a = b then 1 else 0‖ ≤ r / K := eventually_all.2 fun a => eventually_all.2 fun b =>
    (((continuous_id.matrix_elem a b).sub continuous_const).norm.tendsto 1).eventually_le_const (by simp [one_apply, r0, K0])
  obtain ⟨C, C0, boxes⟩ := ((eventually_gt_atTop 0).and (exists_boxes (Fld n) ball (Nat.mul_pos N0' N0))).exists
  simp only [show (Fintype.card σ + 1) * Module.finrank ℚ (Fld n) = n by rw [card]; exact fieldRank_mul_finrank n] at boxes
  obtain ⟨B₀, hB, det⟩ : ∃ B : Matrix (σ ⊕ Unit) _ (𝓞 (Fld n)), rows Zero.base (Pi.single (.inr ()) 1) = Bᵀ ∧ B.det = 1 :=
    ⟨_, (transpose_transpose _).symm, by rw [det_transpose, ← Zero.wedge_apply, Zero.wedge_base]; rfl⟩
  obtain ⟨B, eB, dB, lB⟩ := E.exists_unit (A := (algebraMap _ (Fld n)).mapMatrix B₀) (by rw [← RingHom.map_det, det, map_one])
  refine ⟨_, lB, absDet_of_det (det_re dB), C, C0, A, A0, ((eventually_splits.and ((eventually_lifts W).and (((eventually_unit (Nat.cast_ne_zero.2 N0.ne')).and
    (eventually_unit (Nat.cast_ne_zero.2 N0'.ne'))).filter_mono largeSplit_le))).prod_mk (boxes.and (eventually_ne_atTop (0 : ℝ))).natCast_atTop).mono ?_⟩
  rintro ⟨p, T⟩ ⟨⟨split, lifts, unit, unit'⟩, ⟨P, _, t, w, many, basis, boxes⟩, T0⟩ 𝕜 X U X0 U0 big
  simp only [Int.cast_natCast, Nat.cast_ne_zero] at unit unit' T0
  dsimp only at *
  obtain ⟨ρ, has⟩ := split.exists_res (𝕜.num.comp (embeddingInAlgebraicClosure₂ n))
  replace has (a : 𝓞 (Fld n)) : 𝕜.Has (embeddingInAlgebraicClosure₂ n a) (ρ a) := by rw [Residue.Has, map_sub, map_natCast]; exact (has _).2
  obtain ⟨simple, π, mem, near, disj⟩ := boxes (RingHom.ker ρ) U0 (by rwa [(eq_zero_of_residue ρ).1])
  obtain ⟨simple, open'⟩ := simple le_rfl
  obtain ⟨u, mu, ⟨a, b, za, nb, hu⟩, digits⟩ := exists_pole ρ
  have whole {y} (z : ρ y = 0) : ∃ o : 𝓞 (Fld n), o = u * y := (FractionalIdeal.mem_one_iff _).1 ((FractionalIdeal.mem_inv_iff ((FractionalIdeal.coeIdeal_ne_zero (I := RingHom.ker ρ) (K := Fld n)).2
    ((Submodule.ne_bot_iff _).2 ⟨((p : ℕ) : 𝓞 (Fld n)), by simp, Nat.cast_ne_zero.2 p.2.ne_zero⟩))).1 mu _ (FractionalIdeal.mem_coeIdeal_of_mem _ z))
  obtain ⟨v, hv⟩ := whole (y := (p : ℕ)) (by simp)
  replace hv : (v : Fld n) = u * (p : ℕ) := by simpa using hv
  obtain ⟨D, eD, dD, lD⟩ := E.exists_unit (A := Coords.shape n σ T) (by simp [Coords.shape, T0])
  have fin : finiteGL (shrink n X) = 1 := by unfold shrink; split <;> ext <;> simp [finiteGL, one_apply, diagonal_apply, apply_ite]
  obtain ⟨c, k, r', hg, k0, dir, indep, slides⟩ := E.exists_slides ρ index unit unit' (g := (re D)⁻¹ * shrink n X) (by simp [fin, re]) (u := v) za nb
    (RingOfIntegers.ext (by push_cast; linear_combination a * hv + (p : ℕ) * hu))
  replace slides := slides fun y z => (whole z).imp fun o e => RingOfIntegers.ext (by push_cast; linear_combination y * hv - (p : ℕ) * e)
  have lg : c.g ∈ linearGL n := hg ▸ mul_mem (inv_mem lD) (shrink_mem X)
  have lα : (c.α · : _ → ZMod p) ∈ linearResidues 𝕜 1 := (Submodule.smul_mem_iff _ k0).1 (dir ▸ E.form_mem ρ has _)
  obtain ⟨y, ly⟩ := (exists_lifts (γ := 1) lg lα (by simp) (by simpa using Agree.refl c.integral_g)).elim (lifts 𝕜 c)
  have all (x : σ → ZMod p) : chart r' x ∈ linearResidues 𝕜 y.g := by
    obtain ⟨S, -, -, e, z, left, ker, val⟩ := slides x 0
    obtain ⟨c', γ, eh, eα, eπ, fix, agree⟩ := exists_shear c z left ker
    obtain ⟨y', l⟩ := (exists_lifts (mul_mem lg (unip_mem z (e ▸ E.commute_mat _) _)) lα fix agree).elim (eα ▸ lifts 𝕜 c')
    rw [eh, eπ] at l
    rw [← val, linearResidues_eq ly.linear.stable l.linear.stable (ly.agree.symm.trans l.agree)]; exact ⟨_, l.linear.mem, l.has⟩
  have zero : r' none ∈ linearResidues 𝕜 y.g := by simpa [chart] using all 0
  obtain ⟨Z, Zg, rfl, Zs⟩ := exists_cycle ly.linear.stable ly.agree.2
    (Option.rec zero fun j => by simpa [chart, Pi.single_apply] using sub_mem (all (Pi.single j 1)) zero) indep (pow_pos X0 n)
  obtain ⟨r'', lin, indep, val⟩ := E.exists_forms ρ index unit has det
  have lY := mul_mem lB (shrink_mem X)
  obtain ⟨Y, Yg, rfl, Ys⟩ := exists_cycle (𝕜 := 𝕜) (isStable_of_mem lY) (by simp [fin, re]) (fun j => (lin j).imp fun _ => .imp_left (linearAt_of_mem lY ▸ ·)) indep one_pos
  choose x o eq using fun j i c => digits _ (neg_mem (s := FractionalIdeal.coeToSubmodule _) (mem j i c))
  replace eq j i c : π j i c = -(N' * N * ((x j i c).val * u + o j i c)) := by rw [← eq]; have := N0.ne'; have := N0'.ne'; push_cast; field_simp
  have link j (d : σ → _) : ∃ l ∈ β ∩ special n, ∃ c' : Crossing n p, c'.h = c.h ∧ Link Y.g Z.g (chart Y.red (Zero.dir ρ (t j))) (chart Z.red fun i => x j i (d i)) l c' := by
    obtain ⟨S, S', hS, e, z, left, ker, val'⟩ := slides (fun i => x j i (d i)) fun i => o j i (d i)
    obtain ⟨c', γ, eh, eα, eπ, fix, agree⟩ := exists_shear c z left ker
    obtain ⟨A, hA⟩ : ∃ A, B₀ * (1 + N' • N • A) = (rows (t j) (w j))ᵀ := by
      choose A h using (basis j).2
      refine ⟨B₀⁻¹ * (Matrix.of A)ᵀ, ?_⟩
      rw [mul_add, smul_smul, mul_smul_comm, B₀.mul_nonsing_inv_cancel_left _ (by simp [det]), mul_one]
      exact ext fun a b => by simpa [hB, -nsmul_eq_mul] using (sub_eq_iff_eq_add'.1 ((h b a).trans (nsmul_eq_mul ..).symm)).symm
    obtain ⟨A', eA⟩ := E.exists_int_mat index A
    have eG : inRing ℚ (1 + N' • A') = E.mat ((algebraMap _ (Fld n)).mapMatrix (1 + N' • N • A)) := by
      simp only [map_add, map_one, map_nsmul, show inRing ℚ A' = _ from eA]; rfl
    have dG : (1 + N' • A').det = 1 := Int.cast_injective (α := ℚ) (((Int.castRingHom ℚ).map_det _).trans ((congrArg _ eG).trans (E.det_mat (by
      rw [← RingHom.map_det, ← one_mul (Matrix.det _), ← det, ← det_mul, hA, det_transpose, (basis j).1, map_one]))))
    obtain ⟨G, hG⟩ : ∃ G : GL (Fin n) ℤ, G.1 = 1 + N' • A' := ⟨SpecialLinearGroup.toGL ⟨_, dG⟩, rfl⟩
    rw [← hG] at eG dG
    obtain ⟨m, one⟩ := small p z dB dD dG hG hS fun a b => by
      have : 1 - (p.1 : ℚ)⁻¹ • inRing ℚ S = E.mat (1 + column fun i => π j i (d i)) := by
        rw [map_add, map_one, sub_eq_add_neg, add_right_inj, neg_eq_iff_eq_neg, inv_smul_eq_iff₀ (Nat.cast_ne_zero.2 p.2.ne_zero), Nat.cast_smul_eq_nsmul, ← map_neg, ← map_nsmul, e]
        congr 1; ext (i | _) (_ | _) <;> simp [column, vecMulVec_apply, -nsmul_eq_mul, -ZMod.natCast_val, eq, hv]; ring
      rw [eB, eG, eD, this, ← map_mul, ← map_mul, ← map_mul, ← map_mul, hA, ← E.mat.map_one, ← map_sub]
      refine (bound _ (r / K) (by positivity) (fun s a b => le_of_eq_of_le (congrArg norm ?_) (near j d s b a)) a b).trans_eq (by field_simp)
      rw [Matrix.sub_apply, map_sub, Coords.shape, mul_diagonal, mul_add, mul_one]
      congr 1
      · cases b <;> simp [Zero.label, rows, column, Matrix.mul_apply, vecMulVec_apply, div_eq_mul_inv, mul_comm]
      · simp [one_apply, eq_comm]
    have one' {A : Matrix (σ ⊕ Unit) _ (𝓞 (Fld n))} (h : A.det = 1) : ((algebraMap _ (Fld n)).mapMatrix A).det = 1 := by rw [← RingHom.map_det, h, map_one]
    have sp := special_of_det E ratGL (fun _ h => map_mem_linearIn _ (linear_of_commute h)) (B := intGL G) eG (one' (by
      rw [← one_mul (Matrix.det _), ← det, ← det_mul, hA, det_transpose, (basis j).1, det]))
    refine ⟨_, ⟨m, mul_mem (mul_mem (mul_mem (re_special E eB (one' det)) sp) (inv_mem (unip_special E z e _))) (re_special E eD (by simp [Coords.shape, T0]))⟩, c', eh,
      mul_mem (mul_mem (mul_mem lB (map_mem_linearIn _ (linear_of_commute (show ∀ c, Commute (inRing ℚ G.1) _ from eG ▸ E.commute_mat _))))
      (inv_mem (unip_mem z (e ▸ E.commute_mat _) _))) lD, one, ⟨G * γ, ?_, _, div_ne_zero k0 (open' j), fun v => ?_⟩, eh ▸ Zg ▸ ly.agree, eπ ▸ val'⟩
    · convert agree using 1
      simp only [Yg, hg, map_mul, mul_assoc, Gauss.shrink_comm]; group
    have : E.int (G.1 *ᵥ γ.1 *ᵥ v) = (1 + N' • N • A) *ᵥ E.int (γ.1 *ᵥ v) := funext fun i => RingOfIntegers.ext ((E.int_mulVec eG ..).trans (RingHom.map_mulVec ..).symm)
    rw [val _ _ (open' j), Units.val_mul, ← mulVec_mulVec, this, mulVec_mulVec, hA, mulVec_transpose, vecMul_eq_sum, map_sum, div_mul_eq_mul_div, eα, ← fix,
      ← dotProduct_mulVec, ← cast_dot, ← smul_eq_mul, ← smul_dotProduct, ← dir, E.form_dot]
    simp [show ∀ i, rows (t j) (w j) (.inl i) = t j i from fun _ => rfl, show rows (t j) (w j) (.inr ()) = w j from rfl, Zero.wedge_apply (t j) (w j), (basis j).1]
  choose label mem cross same link using link
  let q : Fin (U ^ fdeg n) ≃ (Zero.Digit (Fld n) → Fin U) := Fintype.equivOfCardEq (by simp)
  have inj : Function.Injective fun d : P × (σ → _) => fun i => x d.1 i (q (d.2 i)) := fun d d' e =>
    Prod.ext_iff.2 ((disj d.1 d'.1 (q ∘ d.2) (q ∘ d'.2) fun i => ⟨N' * N * (o d.1 i (q (d.2 i)) - o d'.1 i (q (d'.2 i))), by
      simp only [eq, Function.comp_apply, show x _ _ _ = _ from congrFun e i]; push_cast; ring⟩).imp_right (q.injective.comp_left ·))
  refine ⟨Y, Z, c, ⟨P, (Zero.dir ρ <| t ·), fun j d i => x j i (q (d i)), by simpa only [← Nat.cast_pow, Nat.floor_natCast] using simple,
    fun j => Zero.isSimple_box (inj.comp (Prod.mk_right_injective j)) fun i => ?_, inj, fun j d => label j (q ∘ d), fun _ _ => mem .., _, fun j d => link j (q ∘ d)⟩, Yg, Ys, Zs,
    ?_, Zg ▸ ly.agree, ⟨y, ly⟩, fun _ _ => same .., many, fun _ => apart ρ eD hg dir X0⟩
  · exact (Set.ncard_le_ncard (Set.range_comp_subset_range (fun d : σ → _ => d i) fun k => x j i (q k))).trans (by simpa using Set.ncard_image_le (f := fun k => x j i (q k)) (s := .univ))
  · rw [hg, density_mul, density_shrink X0]; simp [density, absDet_of_det (det_re dD)]

end FormsAsCovers.Blur.Thick.Lines
