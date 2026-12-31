import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.ScalarsToMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.IdealLengths

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Slow
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.Diagonal FormsAsCovers.Blur.Image Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late norm_hom)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal NNReal
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground IsScalar Tower termwise_const)
open scoped FormsAsCovers.Blur.True

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M}
  [NeZero (2 * frank n - 2)] {γ : ℕ → V} {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
set_option quotPrecheck false in
local notation "𝕂" => Op (ground 𝓖).k.lin
local notation "𝔽" => Op (Sht (matrices L) n)
set_option maxHeartbeats 800000

variable {ι P P' : Type} [Fintype ι] [Fintype P] {A : Set (Label n)} {θ η ε δ : ℝ} {D w e : ℚ} {j : Site ↪ Site} {Δ : ℝ≥0∞}
local notation "Sec" => Graded.sec (sections M.X.Lim)
local notation "Θ'" => HodgeSquare.theta M γ

scoped instance : Algebra ℚ 𝕂 :=
  letI := Variety.algebraAlong ℚ (Variety.emb (Sht.Ground L n) 𝔽)
  have : CharZero 𝔽 := Algebra.charZero_of_charZero ℚ 𝔽
  have := ((Variety.emb 𝕂 𝔽).toRingHom.comp (algebraMap (Scalar 𝕂) 𝕂)).charZero
  .compHom 𝕂 (Rat.castHom (Scalar 𝕂))

variable (γ) in
def IsBare {ι : Type} (η : ℝ) (D : ℚ) (q : ι → M.X.Lim) : Prop := ∃ w : ℚ, 0 ≤ w ∧ w ≤ η ∧ ∃ σ ∈ Sec w, IsUnit σ ∧ ∀ i, ∃ a ∈ bare M, ‖Θ' (D - w) * ev a * od σ - q i‖ ≤ η

variable (M γ) in
structure Origin (D e : ℚ) where
  o : V
  level : level V o = D • 1
  (t t' : M.X.Lim)
  mem : t ∈ Sec e ∧ IsScalar t
  mem' : t' ∈ Sec e ∧ IsScalar t'
  eq : Diagonal.mono M o * t = Θ' D * t'

theorem nonempty_origin (le : 𝔾 ≤ Label n) (settles : NearlyContainsFixedTheta γ) (pD : 0 < D) (pe : 0 < e) : Nonempty (Origin M γ D e) := by
  obtain ⟨v, m, h⟩ := Layer.exists_settled (M := M) le settles 1 (div_pos pe pD) pD.le
  rw [div_mul_cancel₀ _ pD.ne', Layer.shift_id] at h
  refine ⟨_, level_theta m D, _, _, ⟨h, (Layer.scalar_theta _).mul (isScalar_mono _)⟩, ⟨Layer.mono_sec pe.le m, isScalar_mono _⟩, ?_⟩
  rw [((isScalar_mono _).commute _).left_comm, ← AddChar.map_add_eq_mul, ← add_smul, add_sub_cancel]

namespace Shifts
variable {v : P' → V} (B : Shifts M v ε) (j) (i : P → P')

abbrev const (p : P) : M.X.Lim := moveHom j (cst M (B.shift B.E (i p)))

theorem sum_mem {q : P → M.X.Lim} (m : ∀ p, q p ∈ Sec D) : ∑ p, ev (B.const j i p) * q p ∈ Sec D :=
  _root_.sum_mem fun p _ => const_mul_mem (Layer.moveConsts even (Layer.moveConsts j ⟨_, cst_const _⟩)).2 (m p)

theorem isBare {ι : Type} {X Y : UnitApproximation M e η} (h : ∀ p, X.W * (cst M (B.shift B.E p) * Diagonal.mono M (v p)) * Y.W ∈ bare M) (O : Origin M γ D e) {σ u} {z : ι → _} {b q : ι → P → _}
    (m : σ ∈ Sec w) (unit : IsUnit σ) (small : ‖u‖ ≤ η) (split : ∀ l, Split M O.o (D + w) (v <| i ·) σ u (z l) (b l) (q l)) (off : Lies (.range j)ᶜ b)
    (off' : Lies (.range (j.trans even))ᶜ u) (low : ((e + w + (e + e) : ℚ) : ℝ) ∈ Set.Icc 0 δ) (fine : η + η + η ≤ δ) :
    IsBare γ δ (e + (D + w) + (e + e)) fun l => X.sec j * (∑ p, ev (B.const j i p) * q l p) * (Y.sec j * O.t) := by
  refine ⟨_, Rat.cast_nonneg.1 low.1, low.2, _, Graded.mul_mem _ (Graded.mul_mem _ X.den.1 m) (Graded.mul_mem _ Y.den.1 O.mem'.1), (X.den.2.mul unit).mul (Y.den.2.mul O.mem'.2.1),
    fun l => ⟨_, X.bare j Y (h <| i ·) (split l).1 (off.apply l), le_of_eq_of_le (congrArg _ ?_) ((Laurent.rank_mul_le_left _ O.t).trans
      ((ratio_mul (ratio_mul (X.ratio j) (((split l).shift off' fun p => cst M (B.shift B.E (i p))).trans small)) (Y.ratio j)).trans fine))⟩⟩
  have key {R : Type} [OpField R] {m t t' Θ : R} (a : IsScalar m) (b : IsScalar t) (c : IsScalar t') (e : m * t = Θ * t') (x s y σ τ q r) :
      Θ * ev (x * s * y) * od (σ * (τ * t')) - q * (r * t) = (ev (x * (m * s) * y) * od (σ * τ) - q * r) * t := by
    rw [sub_mul, ← mul_assoc σ, map_mul od _ t', c.odd_eq_self, ← mul_assoc _ _ t', ← (c.commute _).eq, ← (b.commute (_ * od _)).eq, ← (a.commute x).left_comm]
    simp only [map_mul, a.ev_eq, ← mul_assoc, (c.commute Θ).eq, (b.commute m).eq, e]
  rw [← Rat.cast_sub, show e + (D + w) + (e + e) - (e + w + (e + e)) = D by ring]; exact key (isScalar_mono _) O.mem.2 O.mem'.2 O.eq ..

theorem nearly (gen : Q.IsGenerated) {o} {z c : ι → M.X.Lim} {P : ι → Type} [∀ l, Fintype (P l)] (i : ∀ l, P l → P') {b : ∀ l, P l → M.X.Lim} (mb : ∀ l p, b l p ∈ bare M ∧ Lies (.range j)ᶜ (b l p))
    (sum : ∀ l, Diagonal.mono M o * ∑ p, Diagonal.mono M (v (i l p)) * b l p = z l) (off : Lies (.range j)ᶜ c) (pη : 0 ≤ η) (h : (𝕊).Nearly A θ η (∑ l, (𝕊).fst (z l) * (𝕊).snd (c l))) :
    (𝕊).Nearly A θ η (∑ l, (𝕊).fst (Diagonal.mono M o * ∑ p, B.const j (i l) p * (Diagonal.mono M (v (i l p)) * b l p) : M.X.Lim) * (𝕊).snd (c l)) := by
  have key {R R₂ : Type} [OpField R] [OpField R₂] (y : R →ₒ R₂) (m) (a : ∀ l, P l → R) (c : ι → R₂) :
    ∑ l, y (m * ∑ p, a l p) * c l = y m * ∑ p : Σ l, P l, y (a p.1 p.2) * c p.1 := by simp only [map_mul, map_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum, Fintype.sum_sigma]
  have e (p) : B.shift (cst M <| B.E · ·) p = cst M (B.shift B.E p) := (map_sum ..).symm
  simp only [← sum] at h
  have one := ((congrArg _ (key (R := M.X.Lim) (𝕊).fst ..)).mp h).mul_left (Pair.fst_mem (P := (𝕊).toPair) (Diagonal.mono M (-o)))
  have inv : (𝕊).fst (Diagonal.mono M (-o)) * (𝕊).fst (Diagonal.mono M o) = 1 := map_mul_eq_one (𝕊).fst (((Diagonal.mono M).map_add_eq_mul ..).symm.trans (by simp; rfl))
  replace one := (congrArg _ ((mul_assoc ..).symm.trans ((congrArg (· * _) inv).trans (one_mul _)))).mp one
  have two := (nearly_shift (P := Σ l, P l) gen B.toBox (E := (cst M <| B.E · ·)) (map_units B.units (cst M).toRingHom) (fun p => i p.1 p.2) (b := fun p => b p.1 p.2)
    (c := fun p => c p.1) (fun _ => (mb ..).1) (fun p => ⟨(mb ..).2, off.apply _⟩) pη one).mul_left (Pair.fst_mem (P := (𝕊).toPair) (Diagonal.mono M o))
  simp only [e] at two
  exact (congrArg _ (key (R := M.X.Lim) (𝕊).fst ..)).mpr two

end Shifts

section
variable {R : Type} [OpField R] {S : Square L n} (y x : R →ₒ S.R)

def row (q c : ι → R) : S.R := ∑ l, y (od (q l)) * x (od (ev (c l)))

variable {y x}

theorem nearly_back {f : S.R} (J) (h : S.Nearly A θ η (moveHom J f)) : S.Nearly A θ η f := by obtain ⟨g, e⟩ := exists_move_eq J f; simpa [e] using h.copy g⁻¹

theorem nearly_row (poly : ∀ s, y s ∈ S.poly) {a q : ι → R} {σ} (unit : IsUnit σ) (h : ∀ l, ‖ev (a l) * od σ - q l‖ ≤ η) (c) :
    (S.Nearly A θ ε (row y x q c) → S.Nearly A θ (ε + Fintype.card ι * η) (∑ l, y (a l) * x (c l))) ∧
      (S.Nearly A θ ε (∑ l, y (a l) * x (c l)) → S.Nearly A θ (ε + Fintype.card ι * η) (row y x q c)) := by
  have near : ‖od (ev (∑ l, y (a l) * x (c l))) * y (od (od σ)) - row y x q c‖ ≤ Fintype.card ι * η := by
    rw [map_sum, map_sum, Finset.sum_mul, row, ← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le _ (n := fun _ => η) fun l _ => le_of_eq_of_le (congrArg _ ?_) ((Laurent.rank_mul_le_left _ (x (od (ev (c l))))).trans
      (((y.rank_map _).trans (norm_hom od _)).trans_le (h l)))).trans (by simp)
    simp only [map_mul, map_sub, Variety.map_oddEmbedding, Variety.map_ev, sub_mul, ((Variety.commute_evenEmbedding_oddEmbedding (x (c l)) (y σ)).map od).right_comm]
  obtain ⟨σ, rfl⟩ := unit
  refine ⟨fun k => nearly_back even (nearly_back odd ?_), fun k => by simpa only [moveHom_apply, ev, od, sub_sub_cancel] using (((k.move even).move odd).mul_right (poly (od (od σ)))).sub (.of_norm near)⟩
  have := (k.add (.of_norm near)).mul_right (poly (od (od σ⁻¹.1)))
  rwa [add_sub_cancel, mul_assoc, map_mul_eq_one y (map_mul_eq_one od (map_mul_eq_one od σ.mul_inv)), mul_one] at this

theorem row_wings {c : ι → R} {s t} (h : ∀ l, t ⫫ ev (c l)) (q) : row y x (fun l => s * q l * t) c = y (od s) * row y x q c * y (od t) := by
  simp only [row, Finset.mul_sum, Finset.sum_mul, map_mul, mul_assoc]
  refine Finset.sum_congr rfl fun l _ => ?_
  obtain ⟨Z, a, b⟩ := h l
  simp only [Variety.map_oddEmbedding, ((Apart.commute ⟨Z, y.lies_iff.2 a, x.lies_iff.2 b⟩).map od).eq]

theorem row_sum (s : P → R) (q : ι → P → R) (c) : row y x (fun l => ∑ p, s p * q l p) c = ∑ p, y (od (s p)) * row y x (q · p) c := by
  simp only [row, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm

theorem row_total (q : ι → P → R) (c) : row y x (fun l => ∑ p, q l p) c = ∑ p, row y x (q · p) c := by simpa using row_sum (y := y) (x := x) 1 q c

theorem row_comm {q c : ι → R} (a : Lies (.range (j.trans even))ᶜ q) (b : Lies (.range j)ᶜ c) (z) : Commute (row y x q c) (y (od (ev (moveHom j z)))) := by
  simp only [row, Variety.map_oddEmbedding, Variety.map_ev, moveHom_apply j, map_move j y (map_smul y)]
  exact .sum_left _ _ _ fun l _ => ((fresh_comm (y.lies_iff.2 (a.apply l)) _).map od).mul_left (((fresh_apart (x.lies_iff.2 (b.apply l)) _).commute.map ev).map od)

end

variable (Q mem) in
abbrev eqn (q c : ι → M.X.Lim) : (𝕊).R := row (R := M.X.Lim) (𝕊).fst (𝕊).snd q c

theorem eqn_mem {q c : ι → M.X.Lim} (a : ∀ l, q l ∈ Sec D) (b : ∀ l, c l ∈ Sec w) : eqn Q mem q c ∈ (𝕊).graded.sec (D, w) := sum_mem fun l _ => by
  simpa only [Prod.mk_add_mk, add_zero, zero_add] using! (𝕊).graded.mul_mem (Layer.fst_mem (Image.move_mem odd (a l))) (Layer.snd_mem (Image.move_mem odd (Image.move_mem even (b l))))

theorem fst_sec {s : M.X.Lim} (m : s ∈ Sec D) : (𝕊).fst s ∈ (𝕊).sec (D, 0) := (Q.mem_sec₁ mem m).1

theorem exists_bare (gen : Q.IsGenerated) {k : ℕ} {D D' : ι → ℚ} {q c : ι → Fin k → M.X.Lim} (T) (pe : 0 < e) (pη : 0 < η) (pε : 0 ≤ ε) (pΔ : 0 < Δ)
    (low : ((e + w + (e + e) : ℚ) : ℝ) ∈ Set.Icc 0 δ) (fine : η + η + η ≤ δ) (near : ∀ i, (𝕊).Nearly A θ ε (eqn Q mem (q i) (c i)))
    (split : ∀ i, ∃ (O : Origin M γ (D i) e) (P : Type) (_ : Fintype P) (v : P → V) (σ u : _) (z : Fin k → _) (b s : Fin k → P → _), σ ∈ Sec w ∧ IsUnit σ ∧ ‖u‖ ≤ η ∧
      (∀ p, level V (v p) = 0) ∧ (∀ l, Split M O.o (D i + w) v σ u (z l) (b l) (s l)) ∧ (fun l => ∑ p, s l p) = q i)
    (narrow : ∀ i, ∀ u ∈ (𝕊).sec ((e + e + e : ℚ), 0), IsUnit u → ∀ f,
      (𝕊).space₂.excess {((((D i + w : ℚ) : ℝ), (D' i : ℝ)), f)} {((((e + (D i + w) + (e + e) : ℚ) : ℝ), (D' i : ℝ)), f * u)} T ≤ Δ / Fintype.card ι) :
    ∃ q' : ι → Fin k → M.X.Lim, (∀ i, (∀ l, q' i l ∈ Sec (e + (D i + w) + (e + e))) ∧ IsBare γ δ (e + (D i + w) + (e + e)) (q' i) ∧
      (𝕊).Nearly A θ (ε + k * η + k * η) (eqn Q mem (q' i) (c i))) ∧ (𝕊).G ((𝕊).space₂.ideal (𝕊).Γ (.range fun i => (((D i + w : ℚ), D' i), eqn Q mem (q i) (c i))) T) ⊥ ≤
        Δ + (𝕊).G ((𝕊).space₂.ideal (𝕊).Γ (.range fun i => (((e + (D i + w) + (e + e) : ℚ), D' i), eqn Q mem (q' i) (c i))) T) ⊥ + Δ := by
  choose O P _ v σ u z b s mσ uσ small flat split eq using split
  obtain rfl := funext eq
  obtain ⟨ζ, pζ, tiny⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := ∑ i, (𝕊).G ((𝕊).Γ (T - (((D i + w : ℚ) : ℝ), (D' i : ℝ)))) ⊥) (ENNReal.sum_ne_top.2 fun _ _ => (𝕊).finite _) pΔ.ne'
  obtain ⟨B⟩ := nonempty_shifts M (v := fun p : Σ i, P i => v p.1 p.2) (fun _ => flat ..) (NNReal.coe_pos.2 pζ)
  obtain ⟨X, Y, bare⟩ := B.wings e pe η pη
  obtain ⟨j, -, off, off'⟩ := exists_fresh (c, u, (fun (p : Σ i, P i) l => b p.1 l p.2), fun (p : Σ i, P i) l => s p.1 l p.2)
  simp only [lies_prod] at off off'
  have ob (i l p) : Lies (.range j)ᶜ (b i l p) := (off.2.2.1.apply ⟨i, p⟩).apply l
  let mid (i l) := ∑ p, ev (B.const j (Sigma.mk i) p) * s i l p
  have wings (i) : eqn Q mem (fun l => X.sec j * mid i l * (Y.sec j * (O i).t)) (c i) = _ :=
    row_wings (R := M.X.Lim) (fun l => (Y.apart j ((off.1.apply i).apply l)).mul (.of_fixed (O i).mem.2.2)) _
  refine ⟨fun i l => X.sec j * mid i l * (Y.sec j * (O i).t), fun i => ⟨fun l => Graded.mul_mem _ (Graded.mul_mem _ (X.sec_mem j) (B.sum_mem j _ (split i l).2))
    (Graded.mul_mem _ (Y.sec_mem j) (O i).mem.1), B.isBare j (Sigma.mk i) bare (O i) (mσ i) (uσ i) (small i) (split i) (lies_pi.2 fun l => lies_pi.2 (ob i l)) (off'.2.1.apply i) low fine, ?_⟩, ?_⟩
  · have poly (s : M.X.Lim) := Pair.fst_mem (P := (𝕊).toPair) s
    have one := (nearly_row (R := M.X.Lim) (S := 𝕊) (y := (𝕊).fst) (x := (𝕊).snd) (η := η) poly (uσ i)
      (fun l => (split i l).total.elim fun _ e => (congrArg _ e).trans_le ((Laurent.rank_mul_le_left ..).trans (small i))) (c i) (a := z i) (q := fun l => ∑ p, s i l p)).1 (near i)
    have two := B.nearly j gen (fun _ => Sigma.mk i) (fun l p => ⟨(split i l).1 p, ob i l p⟩) (split i · |>.4) (off.1.apply i) (by positivity) one
    have three := (nearly_row (R := M.X.Lim) (S := 𝕊) (y := (𝕊).fst) (x := (𝕊).snd) poly (uσ i)
      (fun l => ((split i l).shift (off'.2.1.apply i) fun p => cst M (B.shift B.E ⟨i, p⟩)).trans (small i)) (c i)).2 two
    rw [Fintype.card_fin] at three; rw [wings]; exact (three.mul_left (poly _)).mul_right (poly _)
  have one := B.len_ideal (S := 𝕊) B.units ((show M.X.Lim →+* (𝕊).R from (𝕊).fst.toRingHom).comp (od.comp (ev.comp ((moveHom j).comp (cst M).toRingHom))))
    (fun a => (Q.mem_sec₁ mem (Blur.const_mem (Layer.moveConsts odd (Layer.moveConsts even (Layer.moveConsts j ⟨_, cst_const a⟩))).2)).1) (fun i p => eqn Q mem (s i · p) (c i))
    (fun i p a => row_comm (R := M.X.Lim) (off'.2.2.2.apply ⟨i, p⟩) (off.1.apply i) (cst M a)) (fun i => ((D i + w : ℚ), D' i)) T
  have sum (i) : eqn Q mem (fun l => ∑ p, s i l p) (c i) = ∑ p, eqn Q mem (s i · p) (c i) := row_total (R := M.X.Lim) ..
  simp only [sum, wings]
  refine one.trans (add_le_add (le_trans (le_of_eq ?_) ((len_wings (S := 𝕊) (t := (𝕊).fst (Θ' e)) (((X.unit j).map od).map (show M.X.Lim →ₒ (𝕊).R from (𝕊).fst))
    ((Layer.scalar_theta _).map (𝕊).fst).commute (fun i => eqn Q mem (mid i) (c i)) _ (fun i => ((D i + w : ℚ), D' i)) _ T).trans (add_le_add_left
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ => narrow i _ ?_ ?_ _).trans (by simpa using ENNReal.mul_div_le)) _))) (by simpa using tiny.le))
  · have eq (i) : eqn Q mem (mid i) (c i) = _ := row_sum (R := M.X.Lim) ..
    simp only [eq]; rfl
  · exact Set.mem_of_eq_of_mem (map_mul (𝕊).fst ..).symm (fst_sec ((sections M.X.Lim).mul_mem (Image.move_mem odd (Graded.mul_mem _ (Y.sec_mem j) (O i).mem.1))
      (Layer.theta_mem mem (Rat.cast_nonneg.2 pe.le))))
  exact ((((Y.unit j).mul (O i).mem.2.1).map od).map (show M.X.Lim →ₒ (𝕊).R from (𝕊).fst)).mul ((Layer.scalar_theta _).map (𝕊).fst).1

variable (Q mem A θ) in
theorem exists_stencil (gen : Q.IsGenerated) (le : 𝔾 ≤ Label n) (settles : NearlyContainsFixedTheta γ) {B b : ℚ} (pB : 0 ≤ B) (lt : B < b) (B' T T' : ℚ) (pΔ : 0 < Δ) :
    ∃ k, ∀ η > 0, ∃ P : Stencil M.X.Lim k, (∀ r, (P.deg r ∈ Set.Icc 0 b ∧ 0 ≤ P.deg' r) ∧ IsBare γ η (P.deg r) (P.q r)) ∧
      letI 𝔰 : Gens (𝕊).R := .range fun r => ((P.deg r, P.deg' r), eqn Q mem (P.q r) (P.c r))
      (𝕊).G ((𝕊).space₂.ideal (𝕊).Γ (deep 𝕊 A θ) (B, B')) ⊥ ≤ (𝕊).G ((𝕊).space₂.ideal (𝕊).Γ 𝔰 (B, B')) ⊥ + 3 * Δ ∧ (𝕊).space₂.excess 𝔰 (deep 𝕊 A θ) (T, T') ≤ Δ := by
  have tight := isTight Q mem A θ B; have rules := isNear (mem := mem) Q A θ
  obtain ⟨S, gap, ne⟩ := ((tight.eventually_finset ![B, B'] pΔ).and (eventually_ge_atTop {⟨(0, 0), ⟨AddSubgroup.zero_mem _, nearly_zero⟩, le_rfl, pB⟩})).exists
  have : Nonempty S := ⟨_, Finset.singleton_subset_iff.1 ne⟩
  have p := ENNReal.div_pos pΔ.ne' (ENNReal.natCast_ne_top (Fintype.card S))
  obtain ⟨δ, pδ, narrow, precise, room⟩ := ((eventually_all.2 fun i : S => eventually_unit Q mem (i.1.1.1 0, i.1.1.1 1) (B, B') p).and <|
    (eventually_all.2 fun i : S => eventually_precise Q mem A θ i.1.1.1 T T' p).and (eventually_le_nhds (sub_pos.2 (Rat.cast_lt.2 lt)))).exists_gt
  obtain ⟨e₀, pe₀, le₀⟩ := exists_pos_rat_lt (show 0 < δ / 8 by positivity)
  obtain ⟨w₀, mw₀, g, gap, all⟩ := polynomials rules tight (fun p : S => p.1.2) (·.1.2.2.1) (fun p => p.1.2.1.2.mono (sub_zero θ).le le_rfl) gap (show 0 < δ / 4 by positivity) pe₀
  obtain ⟨k, poly, card⟩ := ((eventually_all.2 (all · |>.2)).and (eventually_ge_atTop (Fintype.card S))).exists
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (card.trans (Fintype.card_fin k).ge)
  obtain ⟨j, onto⟩ : ∃ j : Fin k → S, j.Surjective := ⟨_, Function.invFun_surjective j.injective⟩
  choose q c mq mc eq using poly
  refine ⟨k, fun η pη => ?_⟩
  obtain ⟨e, pe, low⟩ := exists_pos_rat_lt (show 0 < min (δ / 8) (η / 4) by positivity)
  obtain ⟨ζ, pζ, small, fine⟩ := (((tendsto_id.const_mul (k : ℝ)).eventually_le_const (u := δ / 4) (by simpa)).and (eventually_le_nhds (div_pos pη three_pos))).exists_gt (a := (0 : ℝ))
  obtain ⟨w, mw, v, mv, q, c, gap, good⟩ := resample rules tight (f := fun i : S => (i.1.1.1 + fun _ => w₀, g i)) (q := q) (c := c)
    (fun i j => by simpa only [Pi.add_apply] using! add_nonneg (i.1.2.2.1 j) mw₀.1) (by simpa only [Pi.add_apply] using mq) (by simpa only [Pi.add_apply] using mc)
    eq (all · |>.1) (show δ / 4 < δ / 2 by linarith) gap pe
    (P := fun D w q => ∃ (O : Origin M γ D e) (P : Type) (_ : Fintype P) (v : P → V) (σ u : _) (z : Fin k → _) (b s : Fin k → P → _), σ ∈ Sec w ∧ IsUnit σ ∧ ‖u‖ ≤ ζ ∧
      (∀ p, level V (v p) = 0) ∧ (∀ l, Split M O.o (D + w) v σ u (z l) (b l) (s l)) ∧ (fun l => ∑ p, s l p) = q) fun D pD w pw η pη =>
    (exists_split M (mem 0) pD pw (lt_min pη pζ)).mono fun i ⟨σ, m, unit, h⟩ g z mz => by
      obtain ⟨O⟩ := nonempty_origin (M := M) le settles pD pe
      obtain ⟨P, _, v, u, nu, flat, h⟩ := h g _ O.level
      choose b s split using fun l => h _ (Submodule.span_mono (Set.image_mono Set.subset_union_left) (mz l))
      replace split (l) := (split l).move even; rw [← norm_hom (moveHom (Layer.lift even)), le_min_iff] at nu
      exact ⟨σ, m, unit, _, _, nu.1, ⟨O, P, inferInstance, v, σ, _, _, _, _, m, unit, nu.2, flat, split, rfl⟩, fun l => ⟨sum_mem fun p _ => (split l).2 p, by
        rw [Variety.map_ev]; exact (split l).total⟩⟩
  replace gap := (excess_le_gap (mem := mem) ..).trans gap.le
  simp only [graded, Pi.add_apply] at good gap
  have cast {x y : ℚ} := (Rat.cast_le (K := ℝ) (p := x) (q := y)).2
  have l₁ := cast mw₀.1; have l₂ := cast mw₀.2; have l₃ := cast mw.1.le; have l₄ := cast mw.2; have l₅ := cast mv.1.le; have l₆ := cast mv.2
  push_cast at l₁ l₂ l₃ l₅; obtain ⟨l₇, l₈⟩ := lt_min_iff.1 low; dsimp only [id] at small
  obtain ⟨q', good', len⟩ := exists_bare (mem := mem) (A := A) (θ := θ - δ / 2) (ε := δ / 2) (δ := η) (w := v) gen (D := fun i : S => i.1.1.1 0 + w₀ + w) (D' := fun i => i.1.1.1 1 + w₀ + w + v)
    (q := q) (c := c) (B, B') pe pζ (by positivity) pΔ (by push_cast; constructor <;> linarith) (by linarith) (good · |>.1) (good · |>.2.1) fun i u m unit f => by
      convert narrow i (w₀ + w + v, w₀ + w + v) (by simp only [Set.mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, and_self]; constructor <;> linarith) _
        (by simp [Prod.le_def, pδ.le]; constructor <;> linarith) u m unit f using 3 <;> (ext <;> simp <;> ring)
  let f (i : S) : (ℝ × ℝ) × (𝕊).R := (((e + (i.1.1.1 0 + w₀ + w + v) + (e + e) : ℚ), (i.1.1.1 1 + w₀ + w + v : ℚ)), eqn Q mem (q' i) (c i))
  refine ⟨⟨_, _, (q' <| j ·), (c <| j ·), fun r => (good' (j r)).1, fun r => (good (j r)).2.2⟩, fun r => ⟨?_, (good' _).2.1⟩, ?_⟩
  · have a : 0 ≤ (j r).1.1.1 0 := (j r).1.2.2.1 0; have a' : 0 ≤ (j r).1.1.1 1 := (j r).1.2.2.1 1; have b := cast (j r).1.2.2.2
    exact ⟨⟨by linarith [mw₀.1, mw.1, mv.1], Rat.cast_le (K := ℝ) |>.1 (by push_cast; linarith)⟩, show 0 ≤ _ + w₀ + w + v by linarith [mw₀.1, mw.1, mv.1]⟩
  refine (congrArg (fun 𝔰 => _ ≤ (𝕊).G ((𝕊).space₂.ideal (𝕊).Γ 𝔰 (B, B')) ⊥ + 3 * Δ ∧ (𝕊).space₂.excess 𝔰 (deep 𝕊 A θ) (T, T') ≤ Δ) (onto.range_comp f)).mpr ⟨?_, ?_⟩
  · exact ((𝕊).G.triangle ..).trans ((add_le_add gap len).trans_eq (by ring))
  refine (excess_range ..).trans ((Finset.sum_le_card_nsmul _ _ (Δ / Fintype.card S) fun i _ => ?_).trans (by simpa using ENNReal.mul_div_le))
  have eq : ((i.1.1.1 0 : ℝ), (i.1.1.1 1 : ℝ)) + ((w₀ + w + v + 3 * e : ℝ), (w₀ + w + v : ℝ)) = (f i).1 := by ext <;> simp [f] <;> ring
  have := precise i (w₀ + w + v + 3 * e, w₀ + w + v) (by refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp <;> linarith) (f i).2
  rw [eq] at this; exact this (eqn_mem (good' i).1 (good i).2.2) ((good' i).2.2.mono (by linarith) (by linarith))

end FormsAsCovers.Summit.Robustness.Slow
