import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.LatticeComparison
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.IsogenyDegree
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.TameTorsion
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.Main
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.Main

noncomputable section
namespace SteinbergForms.Local.LocalThetaSections
open MvPowerSeries Abelian Filter SteinbergRankThree.Half
open SteinbergRankThree.Datum (ℓ)
open Fintype (card)
open scoped Matrix
set_option linter.unusedSectionVars false

variable [SteinbergRankThree.Datum] {V ι κ J : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ] (A : Torus V ι) (num : Qbar →+* Cl) (E : Curve) (Λ : Submodule ℤ V)

def toP : Qbar →+* ℂ_[ℓ] := (algebraMap Cl ℂ_[ℓ]).comp num
abbrev placeOf (K : Finset Qbar) : QPlace :=
  ⟨ℓ, Fact.out, NormedField.valuation.comap (toP num), show ‖toP num ℓ‖ < 1 by rw [map_natCast, norm_p]; exact inv_lt_one_of_one_lt₀ one_lt_p, K⟩

structure Whole (H : Matrix ι ι ℂ) (F : V → MvPowerSeries ι Qbar) : Prop where
  ample : A.Ample Λ H
  mem : F ∈ A.Θ Λ H
  le (a) : Λ.mkQ a ∈ tame Λ ℓ → ‖toP num (constantCoeff (F a))‖ ≤ 1

structure Atlas (Q : Matrix ι κ ℂ_[ℓ]) where
  K : Finset Qbar
  X : Model A Λ (placeOf num K)
  ξ : Germ κ ι ℂ_[ℓ]
  ξ' : Germ ι κ ℂ_[ℓ]
  left : ξ'.comp ξ = .id
  right : ξ.comp ξ' = .id
  int (j) : ξ j ∈ integral κ
  int' (j) : ξ' j ∈ integral ι
  rat (j) : ξ j ∈ rational κ E.coef
  log : (X.log.map (toP num)).comp ξ = (Germ.ofMatrix Q).comp (diag κ E.log)

theorem eventually_rational {F : MvPowerSeries ι Qbar} (h : OverNumberField F) : ∀ᶠ 𝕜 in atTop, F.map (toP num) ∈ rational ι 𝕜 :=
  let ⟨s, h⟩ := h
  (s.eventually_all.2 fun x _ => Coef.eventually_mem (num x)).mono fun 𝕜 m d =>
    Subfield.closure_le (t := (inC 𝕜).comap (toP num)) |>.2 (fun x o => ⟨_, m x o, rfl⟩) (h d)

variable {A num E Λ} [A.Algebraic] [Λ.IsLattice ℚ] {Λ' : Submodule ℤ V} [Λ'.IsLattice ℚ] {Q Q' : Matrix ι κ ℂ_[ℓ]} {H H' : Matrix ι ι ℂ}
  {F G : V → MvPowerSeries ι Qbar} {a a' : V} {φ : A.Hom A}

theorem Whole.mul (f : Whole A num Λ H F) (g : Whole A num Λ H' G) : Whole A num Λ (H + H') (F * G) :=
  ⟨f.ample.add g.ample, Torus.mul_mem_Θ f.mem g.mem, fun a t => by simpa using norm_mul_le_of_le (f.le a t) (g.le a t)⟩

theorem tame_map (l : ∀ a ∈ Λ', φ.map a ∈ Λ) (t : Λ'.mkQ a ∈ tame Λ' ℓ) : Λ.mkQ (φ.map a) ∈ tame Λ ℓ :=
  Tame.mem_iff.2 ((Tame.mem_iff.1 t).imp fun k => .imp_right fun m => map_nsmul φ.map k a ▸ l _ m)

theorem Whole.pull (f : Whole A num Λ H F) (l : ∀ a ∈ Λ', φ.map a ∈ Λ) (h : A.Ample Λ' (φ.cls H)) : Whole A num Λ' (φ.cls H) (φ.pull F) :=
  ⟨h, φ.pull_mem_Θ l f.mem, fun a t => by simpa [φ.pull_apply] using f.le _ (tame_map l t)⟩

namespace Atlas
variable (Z : Atlas A num E Λ Q)

abbrev emb : (placeOf num Z.K).ring →+* ℂ_[ℓ] := (toP num).comp (Subring.subtype _)
theorem map_int (f : MvPowerSeries ι (placeOf num Z.K).ring) : f.map Z.emb ∈ integral ι := fun _ => (placeOf num Z.K).v_le _

def ser (H : Matrix ι ι ℂ) (a : V) (F : V → MvPowerSeries ι Qbar) : MvPowerSeries κ ℂ_[ℓ] := Z.ξ.pull ((Z.X.triv H a * Z.X.log.pull (F a)).map (toP num))
abbrev fn (H : Matrix ι ι ℂ) (a : V) (F : V → MvPowerSeries ι Qbar) : Pt κ → ℂ_[ℓ] := E.fn (Z.ser H a F)

theorem ser_eq (H a F) : Z.ser H a F = Z.ser H a 1 * ((Germ.ofMatrix Q).comp (diag κ E.log)).pull ((F a).map (toP num)) := by
  simp [ser, ← Z.log, Germ.comp_pull, Germ.map_pull]
theorem ser_mul (h : A.Ample Λ H) (h' : A.Ample Λ H') : Z.ser (H + H') a (F * G) = Z.ser H a F * Z.ser H' a G := by
  simp only [ser, Z.X.triv_add h h', Pi.mul_apply, map_mul]; ring
theorem ser_sum [Fintype J] (c : J → Qbar) (F : J → V → MvPowerSeries ι Qbar) : Z.ser H a (∑ j, c j • F j) = ∑ j, toP num (c j) • Z.ser H a (F j) := by
  simp [ser, Finset.mul_sum, smul_eq_C_mul, mul_left_comm]
theorem ser_int (f : Whole A num Λ H F) (t : Λ.mkQ a ∈ tame Λ ℓ) : Z.ser H a F ∈ integral κ := pull_within Z.int (Z.X.v_coeff_le (c := 1) f.ample f.mem f.le t)
theorem fn_mem (f : Whole A num Λ H F) (t : Λ.mkQ a ∈ tame Λ ℓ) : Z.fn H a F ∈ characterClosureSubring (lev κ 0) := E.fn_mem (Z.ser_int f t)
theorem fn_mul (f : Whole A num Λ H F) (g : Whole A num Λ H' G) (t : Λ.mkQ a ∈ tame Λ ℓ) : Z.fn (H + H') a (F * G) = Z.fn H a F * Z.fn H' a G := by
  rw [fn, Z.ser_mul f.ample g.ample, E.fn_mul (Z.ser_int f t) (Z.ser_int g t)]
theorem norm_fn : ‖Z.fn H a F 0‖ = ‖toP num (constantCoeff (F a))‖ := by
  obtain ⟨u, e⟩ := Z.X.triv_unit H a
  have : ‖toP num u.1.1‖ = 1 := congrArg NNReal.toReal ((placeOf num Z.K).isUnit_iff.1 u.isUnit)
  simp [ser, e, this]
theorem ser_rat (h : A.Ample Λ H) (m : F ∈ A.Θ Λ H) (a) : ∀ᶠ 𝕜 in atTop, Z.ser H a F ∈ rational κ 𝕜 := by
  filter_upwards [eventually_ge_atTop E.coef, eventually_rational num (Z.X.triv_field H a), eventually_rational num (Torus.overNumberField h m a),
    eventually_all.2 fun j => eventually_rational num (Z.X.log_field j)] with 𝕜 l t f g
  rw [ser, map_mul (MvPowerSeries.map (toP num)), Germ.map_pull]
  exact pull_within (fun j => rational_mono l (Z.rat j)) (mul_mem t (pull_within g f))
theorem ser_rel {f} (r : Z.X.Rel H f F) (t) : Z.ser H a F = Z.ξ.pull ((f ⟨Λ.mkQ a, t⟩).map Z.emb) := by rw [ser, ← r a t]; rfl

theorem norm_rel {f} (r : Z.X.Rel H f F) (t) : ‖toP num (constantCoeff (F a))‖ = ‖Z.emb (constantCoeff (f ⟨Λ.mkQ a, t⟩))‖ := by
  rw [← Z.norm_fn (H := H), fn, Z.ser_rel r t]; simp

theorem exists_whole (h : A.Ample Λ H) {f} (m : f ∈ Z.X.Θ H) : ∃ F, Whole A num Λ H F ∧ Z.X.Rel H f F :=
  (Z.X.exists_generic h f m).imp fun _ ⟨m, r⟩ => ⟨⟨h, m, fun _ t => (Z.norm_rel r t).trans_le ((placeOf num Z.K).v_le _)⟩, r⟩

include Z in
theorem exists_unit [Finite J] (h : A.Ample Λ H) {a : J → V} (t : ∀ j, Λ.mkQ (a j) ∈ tame Λ ℓ) : ∃ F, Whole A num Λ H F ∧ ∀ j, ‖toP num (constantCoeff (F (a j)))‖ = 1 := by
  obtain ⟨f, m, u⟩ := Z.X.exists_unit h (Set.finite_range fun j => (⟨_, t j⟩ : tame Λ ℓ)).toFinset
  exact (Z.exists_whole h m).imp fun _ => .imp_right fun r j => (Z.norm_rel r (t j)).trans
    (congrArg NNReal.toReal ((placeOf num Z.K).isUnit_iff.1 ((u _ (by simp)).map constantCoeff)))

theorem orth [Fintype J] (h : A.Ample Λ H) (b : Module.Basis J (placeOf num Z.K).ring (Z.X.Θ H)) {F : J → _} (r : ∀ j, Z.X.Rel H (b j) (F j)) : Orth fun j => Z.fn H 0 (F j) := by
  classical
  intro v ε l u
  obtain ⟨c, z⟩ := NormedField.exists_lt_norm ℂ_[ℓ] ‖v‖
  have c₀ := norm_pos_iff.1 ((norm_nonneg _).trans_lt z)
  let w (j) : unitBallSubring₈ := ⟨v j / c, by rw [mem_unitBallSubring, norm_div, PadicComplex.norm_extends]; exact div_le_one_of_le₀ ((norm_le_pi_norm v j).trans z.le) (norm_nonneg _)⟩
  let I : Ideal unitBallSubring₈ := ⟨⟨⟨{x | ‖x.1 * c‖ ≤ ε}, fun a b => by simpa only [Set.mem_ofPred_eq, Subring.coe_add, add_mul] using add_le a b⟩,
    by simpa using (norm_nonneg _).trans (l 0)⟩, fun x y a => by simpa [mul_assoc] using norm_mul_le_of_le x.2 a⟩
  let q := (Ideal.Quotient.mk I).comp (Z.emb.codRestrict unitBallSubring₈ (placeOf num Z.K).v_le)
  have zero := (Z.X.map q).eq_zero_of_jet h (a := 0) (sum_mem (t := .univ) fun j _ => Submodule.smul_mem _ (Ideal.Quotient.mk I (w j)) (mem_mapSys q (b j).2)) <|
    MvPowerSeries.ext fun d => by
      have i (j) := (bounded ι).smul_mem (bdd (Z.map_int ((b j).1 0))) (v j : ℂ_[ℓ])
      have := coeff_le_sup (B := ε) (sum_mem (t := .univ) fun j _ => i j) (fun t o => by
        obtain ⟨x, e⟩ := E.exists_τ ((ev_germ_le Z.int' o).trans_lt o)
        refine le_trans (le_of_eq (congrArg _ ((ev_sum i o).trans (Fintype.sum_congr _ _ fun j => ?_)))) (l x)
        simp only [ev_smul, Curve.fn, e, Z.ser_rel (r j) (a := 0) (zero_mem _), ← ev_pull Z.int' (pull_within Z.int (Z.map_int _)) o, ← Germ.comp_pull, Z.right, Germ.id_pull]
        rfl) d
      refine .trans (by simp; rfl) (Ideal.Quotient.eq_zero_iff_mem.2 (show ∑ j, w j * Z.emb.codRestrict unitBallSubring₈ (placeOf num Z.K).v_le (coeff d ((b j).1 0)) ∈ I from ?_))
      refine le_trans (le_of_eq (congrArg _ ?_)) this
      simp [Finset.sum_mul, w, mul_right_comm _ _ c, c₀]; rfl
  obtain ⟨n, e, a, -, dual⟩ := Z.X.exists_basis h
  have k (f : Z.X.Θ H) : b.repr f u = ∑ i, constantCoeff (f.1 (a i)) * b.repr (e i) u := by
    obtain ⟨c, rfl⟩ := e.equivFun.symm.surjective f; simp [dual]
  have : ∑ j, Ideal.Quotient.mk I (w j) * q (b.repr (b j) u) = 0 := by
    simp only [k (b _), map_sum, map_mul, Finset.mul_sum, ← mul_assoc]
    exact Finset.sum_comm.trans (Finset.sum_eq_zero fun i _ => by simpa [Finset.sum_mul] using congr(constantCoeff ($zero (a i)) * q (b.repr (e i) u)))
  have : ‖(w u).1 * c‖ ≤ ε := Ideal.Quotient.eq_zero_iff_mem (I := I) |>.1 (by simpa [Finsupp.single_apply] using this)
  rwa [div_mul_cancel₀ _ c₀, PadicComplex.norm_extends] at this

theorem fn_pull (Z' : Atlas A num E Λ' Q') {B : Matrix κ κ ℚ_[ℓ]} (i : ∀ i j, ‖B i j‖ ≤ 1) (e : φ.mat.map (toP num) * Q' = Q * B.map (algebraMap ℚ_[ℓ] ℂ_[ℓ]))
    (l : ∀ a ∈ Λ', φ.map a ∈ Λ) (h : A.Ample Λ H) (h' : A.Ample Λ' (φ.cls H)) (t : Λ'.mkQ a' ∈ tame Λ' ℓ) (s : φ.map a' - a ∈ Λ) :
    ∃ u ∈ characterClosureSubring (lev κ 0), ‖u 0‖ = 1 ∧ ∀ F, Whole A num Λ H F → ∀ x, Z'.fn (φ.cls H) a' (φ.pull F) x = u x * Z.fn H a F (lin B x) := by
  have t₁ := tame_map l t
  have t₂ : Λ.mkQ a ∈ tame Λ ℓ := (show Λ.mkQ _ = Λ.mkQ a from (Submodule.Quotient.eq Λ).2 s) ▸ t₁
  obtain ⟨G, g, u⟩ := Z.exists_unit h (a := ![φ.map a', a]) (Fin.forall_fin_two.2 ⟨t₁, t₂⟩)
  have m := characterClosureSubring.level (k := 0) (Z.fn_mem g t₂) i
  have n : ‖Z.fn H a G (lin B 0)‖ = 1 := by rw [map_zero, norm_fn]; exact u 1
  refine ⟨_, mul_mem (Z'.fn_mem (g.pull l h') t) (characterClosureSubring.inv m n), ?_, fun F f x => ?_⟩
  · rw [Pi.mul_apply, norm_mul, norm_inv, n, norm_fn]; simpa [φ.pull_apply] using u 0
  have c : (Germ.ofMatrix (φ.mat.map (toP num))).comp ((Germ.ofMatrix Q').comp (diag κ E.log)) = ((Germ.ofMatrix Q).comp (diag κ E.log)).comp (E.mat B) := by
    rw [Germ.comp_assoc, E.log_mat, ← Germ.comp_assoc, ← Germ.comp_assoc, Germ.ofMatrix_comp, Germ.ofMatrix_comp, e]
  have k {F} (m : F ∈ A.Θ Λ H) : F (φ.map a') = C (phase (A.form H (a - φ.map a') (φ.map a'))) * F a := by
    simpa [smul_eq_C_mul] using congrFun (Torus.translate_eq h.rational m (Λ.neg_mem s)).symm (φ.map a')
  have : Z'.ser (φ.cls H) a' (φ.pull F) * (E.mat B).pull (Z.ser H a G) = Z'.ser (φ.cls H) a' (φ.pull G) * (E.mat B).pull (Z.ser H a F) := by
    rw [Z'.ser_eq _ _ (φ.pull F), Z'.ser_eq _ _ (φ.pull G), Z.ser_eq _ _ F, Z.ser_eq _ _ G]
    simp only [φ.pull_apply, Germ.map_pull, Germ.map_ofMatrix, ← Germ.comp_pull, c, map_mul (E.mat B).pull]
    simp only [k f.mem, k g.mem, map_mul]; ring
  have := congr(E.fn $this x)
  rw [E.fn_mul (Z'.ser_int (f.pull l h') t) (pull_within (E.mat_int i) (Z.ser_int g t₂)), E.fn_mul (Z'.ser_int (g.pull l h') t) (pull_within (E.mat_int i) (Z.ser_int f t₂)),
    E.fn_mat i (Z.ser_int f t₂), E.fn_mat i (Z.ser_int g t₂)] at this
  rw [Pi.mul_apply, mul_right_comm]
  exact (eq_mul_inv_iff_mul_eq₀ (norm_ne_zero_iff.1 ((characterClosureSubring.norm_eq m n x).trans_ne one_ne_zero))).2 this

theorem exists_dual [Finite J] [DecidableEq κ] {B : GL κ ℚ_[ℓ]} {m : ℕ} (i : ∀ i j, ‖B.1 i j‖ ≤ 1) (l : ∀ i j, ‖B⁻¹.1 i j‖ ≤ (ℓ : ℝ) ^ m) {a : J → V} (t : ∀ j, Λ.mkQ (a j) ∈ tame Λ ℓ) :
    ∃ (δ : Type) (_ : Fintype δ) (_ : DecidableEq δ) (_ : Nonempty δ) (H : Matrix ι ι ℂ) (e : δ → V → MvPowerSeries ι Qbar), (∀ d, Whole A num Λ H (e d)) ∧
      (∀ j, HasDual m fun d x => Z.fn H (a j) (e d) (lin B⁻¹.1 x)) ∧
      ∀ {G : Type} [AddCommGroup G] (π : G →+ κ → ℚ_[ℓ]), (∀ g, B.1 *ᵥ π g ∈ lev κ 0) → ((lev κ 0).comap π).index ≤ card δ := by
  classical
  obtain ⟨δ, _, _, n, d, du, -, ind⟩ := exists_basis_of i l (t := fun x j => E.fn (Z.ξ j) x) (fun j => E.fn_mem (Z.int j)) (by ext; simp) fun f o => by
    obtain ⟨F, i, rfl⟩ := E.exists_fn o
    exact ⟨_, pull_within Z.int' i, fun x => by rw [← E.fn_pull Z.int (pull_within Z.int' i), ← Germ.comp_pull, Z.left, Germ.id_pull]⟩
  obtain ⟨N, near⟩ := du.near (t := fun x j => E.fn (Z.ξ j) (lin B⁻¹.1 x)) (fun j => characterClosureSubring.level (E.fn_mem (Z.int j)) l) (by ext; simp)
  obtain ⟨H, h⟩ := A.exists_ample Λ
  let s := (Set.finite_range fun j => (⟨_, t j⟩ : tame Λ ℓ)).toFinset
  obtain ⟨k, p, jets⟩ := Z.X.fibre.exists_jets h N s.card
  have (c : δ) : ∃ f ∈ Z.X.Θ (k • H), ∀ a ∈ s, (f a - monomial (d c) 1).map (placeOf num Z.K).res ∈ deep ι _ N := by
    obtain ⟨f, m, e⟩ := jets s le_rfl fun _ => monomial (d c) 1
    suffices ∃ g ∈ Z.X.Θ (k • H), mapJets (placeOf num Z.K).res g = f by obtain ⟨g, o, rfl⟩ := this; exact ⟨g, o, by simpa using e⟩
    clear e
    induction m using Submodule.span_induction with
    | mem _ h => exact h
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add _ _ _ _ a b => obtain ⟨f, a, rfl⟩ := a; obtain ⟨g, b, rfl⟩ := b; exact ⟨_, add_mem a b, map_add ..⟩
    | smul r _ _ a => obtain ⟨f, a, rfl⟩ := a; obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r; exact ⟨_, Submodule.smul_mem _ r a, mapJets_smul ..⟩
  choose f o low using this
  choose F w r using fun c => Z.exists_whole (h.nsmul p) (o c)
  refine ⟨δ, ‹_›, ‹_›, n, _, F, w, fun j => ?_, ind⟩
  simp only [fn, Z.ser_rel (r _) (t j), E.fn_pull Z.int (Z.map_int _)]
  refine near _ (fun _ => Z.map_int _) fun c e l => ?_
  have : ‖coeff e ((f c ⟨_, t j⟩ - monomial (d c) 1).map Z.emb)‖ < 1 := (placeOf num Z.K).res_eq_zero.1 (mem_deep.1 (low c _ (by simp [s])) e l)
  rwa [map_sub (MvPowerSeries.map Z.emb), map_monomial, map_one] at this

end Atlas
end SteinbergForms.Local.LocalThetaSections
