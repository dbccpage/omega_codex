import Gln.GaussianModel.SteinbergForms.Definite.Forms.TestFunctionAction

noncomputable section
namespace SteinbergForms.Definite.Forms
open GaussianFoundations.Ideles Finset Crossing Matrix
open RamanujanBound.Statement (maximalCompact heckeMatrix)
open scoped MatrixGroups
variable [Datum] {p : ℕ} [Fact p.Prime] (P : SplitPrime D p) {ι κ : Type} [Fintype ι] [Fintype κ] {k : GL (Fin n) ℚ_[p]} {t : ι → GL (Fin n) ℚ_[p]}

def dual : GL (Fin n) ℚ_[p] →* GL (Fin n) ℚ_[p] :=
  .mk' (fun g => ⟨g⁻¹.1ᵀ, g.1ᵀ, by rw [← transpose_mul]; simp, by rw [← transpose_mul]; simp⟩) fun _ _ => Units.ext (transpose_mul ..)

@[simp] theorem dual_dual : dual (dual k) = k := rfl
theorem dual_mem (m : k ∈ integralGL ℚ_[p]) : dual k ∈ integralGL ℚ_[p] := ⟨fun i j => m.2 j i, fun i j => m.1 j i⟩
theorem det_dual : (dual k).det = k.det⁻¹ := by rw [← map_inv]; exact Units.ext (det_transpose _)

def IsEven (t : ι → GL (Fin n) ℚ_[p]) : Prop :=
  ∀ φ : _ → ℂ, (∀ x, ∀ k ∈ integralGL ℚ_[p], φ (x * k) = φ x) → ∀ k ∈ integralGL ℚ_[p], ∑ i, φ (k * t i) = ∑ i, φ (t i)

theorem IsEven.dual (e : IsEven t) : IsEven fun i => dual (t i) := fun φ u k m => by
  simpa using e (φ ∘ Forms.dual) (fun x k m => by simpa using u _ _ (dual_mem m)) _ (dual_mem m)

theorem IsEven.mul {s : κ → _} (e : IsEven t) (e' : IsEven s) : IsEven fun i : ι × κ => t i.1 * s i.2 := fun φ u k m => by
  simpa only [Fintype.sum_prod_type, mul_assoc] using e (fun x => ∑ j, φ (x * s j)) (fun x k m => by
    simpa only [mul_assoc] using e' (φ <| x * ·) (fun y k m => by rw [← mul_assoc, u _ _ m]) k m) k m

variable (p) in
def valency : ℕ := ∑ i ∈ range n, p ^ i

def unit : GL (Fin n) ℚ_[p] → ℂ := Set.indicator (integralGL ℚ_[p]) 1

theorem unit_inv : unit k⁻¹ = unit k := by classical simp [unit, Set.indicator_apply]
theorem unit_mul (x) (m : k ∈ integralGL ℚ_[p]) : unit (x * k) = unit x := by classical simp [unit, Set.indicator_apply, mul_mem_cancel_right m]
theorem mul_unit (x) (m : k ∈ integralGL ℚ_[p]) : unit (k * x) = unit x := by classical simp [unit, Set.indicator_apply, mul_mem_cancel_left m]

def cosetMultiplicity (t : ι → GL (Fin n) ℚ_[p]) (x : GL (Fin n) ℚ_[p]) : ℂ := ∑ i, unit (x⁻¹ * t i)

theorem IsEven.cosetMultiplicity_mul (e : IsEven t) {a b} (l : a ∈ integralGL ℚ_[p]) (r : b ∈ integralGL ℚ_[p]) (x) : cosetMultiplicity t (a * x * b) = cosetMultiplicity t x := by
  simpa only [cosetMultiplicity, _root_.mul_inv_rev, mul_assoc, mul_unit _ (inv_mem r)] using e (unit <| x⁻¹ * ·) (fun _ _ m => by rw [← mul_assoc, unit_mul _ m]) _ (inv_mem l)

section
include P

theorem exists_dual_eq (g) : ∃ a ∈ integralGL ℚ_[p], ∃ b ∈ integralGL ℚ_[p], dual g = a * g⁻¹ * b := by
  obtain ⟨a, μ, l, r⟩ := RamanujanBound.Lat.exists_adapted (.std (P.place.adicCompletionIntegers F) (P.place.adicCompletion F) n) (toPlace P g • .std ..)
  rw [RamanujanBound.Lat.diag, ← mul_smul, RamanujanBound.Cusp.smul_std_eq_iff, QuotientGroup.eq] at r
  replace l := QuotientGroup.eq.1 (RamanujanBound.Cusp.smul_std_eq_iff.1 ((one_smul ..).trans l.symm))
  obtain ⟨a, rfl⟩ := (toPlace P).surjective a
  have key (s) : ∃ d, dual d = d⁻¹ ∧ RamanujanBound.Lat.torus s = toPlace P d := ⟨(toPlace P).symm (RamanujanBound.Lat.torus s), inv_injective <| Units.ext <| by
    show ((diagonal _).map P.equiv)ᵀ = (diagonal _).map P.equiv
    rw [← transpose_map, diagonal_transpose], by simp⟩
  obtain ⟨d, e, o⟩ := key _
  rw [o, ← map_mul, ← map_inv, ← map_mul, toPlace_mem] at r
  rw [inv_one, one_mul, toPlace_mem] at l
  exact ⟨_, mul_mem (dual_mem l) r, _, mul_mem l (dual_mem r), by simp only [map_mul, map_inv, e]; group⟩

theorem exists_neighbours : ∃ k : Fin (valency p) → SL(n, ℚ_[p]), (∀ i, (k i).toGL ∈ integralGL ℚ_[p]) ∧ IsEven fun i => (k i).toGL * step p := by
  have iso := SteinbergRankThree.norm_completionEquiv_symm P.emb P.norm_emb
  let ϖ : (P.place.adicCompletion F)ˣ := .mk0 p (NeZero.ne _)
  obtain ⟨ι, _, k, card, sum⟩ := exists_cosets (ϖ := ϖ) (SteinbergRankThree.Forms.valuation_prime iso)
  rw [SteinbergRankThree.Forms.pnorm_eq iso] at card
  have s : heckeMatrix ϖ 1 = toPlace P (step p) := Units.ext <| by
    show _ = (step p).1.map P.equiv.symm
    simp [step, val_heckeMatrix, ϖ, apply_ite]
  choose a b l r e using fun i => exists_special (k := (toPlace P).symm (k i)) ((toPlace_mem (P := P)).1 (by simp)) (.mk0 (p : ℚ_[p]) (NeZero.ne _))
  let σ : Fin (valency p) ≃ ι := (Fintype.equivFinOfCardEq card).symm
  refine ⟨fun i => a (σ i), fun _ => l _, fun φ u c m => ?_⟩
  have u' (c x) (k) (m : k ∈ maximalCompact n P.place) : φ (c * (toPlace P).symm (x * k)) = φ (c * (toPlace P).symm x) := by
    rw [map_mul, ← mul_assoc, u _ _ ((toPlace_mem (P := P)).1 (by simpa))]
  have eq (c) := (sum (φ <| c * (toPlace P).symm ·) (u' c)).trans (Fintype.sum_equiv σ (fun i => φ (c * (a (σ i) * step p))) _ fun i => by
    rw [s, map_mul, MulEquiv.symm_apply_apply, step, e, ← mul_assoc c _ (b _), u _ _ (r _)]).symm
  refine (eq c).symm.trans (.trans ?_ ((eq 1).trans (by simp)))
  let c' : maximalCompact n P.place := ⟨_, toPlace_mem.2 m⟩
  refine finsum_mem_eq_of_bijOn (c' • ·) (by simpa [Set.image_smul] using (MulAction.injective c').bijOn_image (s := MulAction.orbit (maximalCompact n P.place) (QuotientGroup.mk (heckeMatrix ϖ 1) : _ ⧸ maximalCompact n P.place))) fun x _ => ?_
  obtain ⟨w, o⟩ := QuotientGroup.mk_out_eq_mul (maximalCompact n P.place) (c'.1 * x.out)
  rw [show c' • x = QuotientGroup.mk (c'.1 * x.out) from (MulAction.Quotient.mk_smul_out _ c'.1 x).symm, o]
  exact .trans (by simp [c']) (u' _ _ _ w.2).symm

def neighbour (i : Fin (valency p)) : GL (Fin n) ℚ_[p] := ((exists_neighbours P).choose i).toGL * step p

theorem isEven_neighbour : IsEven (neighbour P) := (exists_neighbours P).choose_spec.2

def square (i : Fin (valency p) × Fin (valency p)) : SL(n, ℚ_[p]) :=
  ⟨(dual (neighbour P i.1) * neighbour P i.2).1, congrArg Units.val (show (dual (neighbour P i.1) * neighbour P i.2).det = 1 by simp [det_dual, neighbour])⟩

theorem toGL_square (i) : (square P i).toGL = dual (neighbour P i.1) * neighbour P i.2 := Units.ext rfl

theorem isEven_square : IsEven fun i => (square P i).toGL := by simpa only [toGL_square] using (isEven_neighbour P).dual.mul (isEven_neighbour P)

theorem cosetMultiplicity_square_inv (x) : cosetMultiplicity (fun i => (square P i).toGL) x⁻¹ = cosetMultiplicity (fun i => (square P i).toGL) x := by
  have eq (x) : cosetMultiplicity (fun i => (square P i).toGL) x = ∑ i, ∑ j, unit ((neighbour P i)⁻¹ * dual x * neighbour P j) := by
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun i _ => ?_)
    obtain ⟨a, l, b, r, e⟩ := exists_dual_eq P (x⁻¹ * dual (neighbour P i))
    have := (isEven_neighbour P).cosetMultiplicity_mul l r (x⁻¹ * dual (neighbour P i))⁻¹
    rw [← e] at this
    simpa only [cosetMultiplicity, toGL_square, mul_assoc, map_mul, map_inv, _root_.mul_inv_rev, inv_inv, dual_dual] using this.symm
  rw [eq, eq, sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← unit_inv]; simp [mul_assoc]

end
variable {P}

theorem exists_conj_gl {Q : SplitPrime D p} (e : P.place = Q.place) (a : P.full.Integral) (b : Q.full.Integral) :
    ∃ c ∈ integralGL ℚ_[p], ∀ k, Q.full.gl k = P.full.gl (c * k * c⁻¹) := by
  have idem : Q.full.idem = P.full.idem := by rw [(P.isAt_split _).idem_eq, (e ▸ Q.isAt_split _ : Q.full.IsAt P.place).idem_eq]
  obtain ⟨c, m, h : ∀ x, P.full.mat (Q.full.single x) = _⟩ := Crossing.exists_conj_integral (P.isAt_split _) a (P.full.mat.toNonUnitalRingHom.comp Q.full.single)
    (congrFun <| (Padic.denseRange_ratCast p).equalizer (P.full.continuous_mat.comp (Q.full.continuous_single.comp (continuous_algebraMap ℚ_[p] _)))
      (continuous_algebraMap ℚ_[p] _) <| funext fun q => by
        simp only [Function.comp_apply, show scalar (Fin n) (q : ℚ_[p]) = q • 1 from (Algebra.algebraMap_eq_smul_one (R := ℚ_[p]) _).trans (Rat.cast_smul_eq_qsmul ..)]
        exact (map_rat_smul (P.full.mat.toNonUnitalRingHom.comp Q.full.single) q 1).trans (congrArg _ (show P.full.mat (Q.full.single 1) = 1 by
          simp [Split.single_one, idem])))
    fun d => ⟨Q.full.mat (Alg.of _ (basisD D d)), fun i j => (b.norm_mat_le (N := 1) (Addr.mem_multiples_iff_fin.2 fun v o => Alg.norm_coords_le.2 fun i => by
      rw [Addr.fin_addr, Alg.coord_of, Module.Basis.repr_self, Finsupp.single_apply]; split <;> simp) i j).trans (by simp),
      show P.full.mat (Q.full.single _) = _ by rw [Split.single_mat, idem]; simp⟩
  refine ⟨c, m, fun k => Units.ext ?_⟩
  rw [Split.val_gl, ← Split.idem_smul_single, idem, ← Split.single_mat, h, Split.val_gl]
  simp [mul_sub, sub_mul, -coe_units_inv, -map_mul]

theorem pnorm_place (P : SplitPrime D p) : pnorm P.place = p := SteinbergRankThree.Forms.pnorm_eq (SteinbergRankThree.norm_completionEquiv_symm P.emb P.norm_emb)

theorem hasTrace_of_place {q} [Fact q.Prime] {Q : SplitPrime D q} (e : P.place = Q.place) (a : P.full.Integral) (b : Q.full.Integral) {t φ} (h : HasTrace Q t φ) :
    HasTrace P t φ := by
  obtain rfl : p = q := by rw [← pnorm_place Q, ← e, pnorm_place]
  obtain ⟨c, m, eq⟩ := exists_conj_gl e.symm b a
  obtain ⟨u, ι, _, k, card, sum⟩ := h
  refine ⟨fun g k i => by rw [eq, u _ (mul_mem (mul_mem m i) (inv_mem m))], ι, _, fun i => ⟨_, mul_mem (inv_mem m) (k i).2⟩, card, fun g => .trans ?_ (sum g)⟩
  refine sum_congr rfl fun i _ => ?_
  rw [eq, map_mul, ← mul_assoc, u _ (inv_mem m), mul_assoc, mul_inv_cancel_left]

end SteinbergForms.Definite.Forms
