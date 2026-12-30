import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.SystemRelations
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Torus
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Main
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Factors

noncomputable section
namespace SteinbergForms.Local.LocalThetaSections
open MvPowerSeries Abelian Filter SteinbergRankThree.Half NumberField
open SteinbergRankThree.Datum (ℓ)
open Fintype (card)
open scoped Matrix
set_option linter.unusedSectionVars false

variable [SteinbergRankThree.Datum]

theorem exists_inverse {S : Subring ℂ_[ℓ]} {g : Abelian.Germ Unit Unit ℂ_[ℓ]} (m : g () ∈ within Unit S) (z : PowerSeries.coeff 1 (g ()) ≠ 0) (i : (PowerSeries.coeff 1 (g ()))⁻¹ ∈ S) :
    ∃ h : Abelian.Germ Unit Unit ℂ_[ℓ], h () ∈ within Unit S ∧ g.comp h = .id ∧ h.comp g = .id := by
  obtain ⟨g, rfl⟩ := g.exists_lift fun _ => m
  obtain ⟨h, a, b⟩ := Germ.exists_inverse (z := g) ((Matrix.isUnit_iff_isUnit_det _).2 (by
    rw [Matrix.det_unique]; exact .of_mul_eq_one ⟨_, i⟩ (Subtype.ext (mul_inv_cancel₀ z))))
  exact ⟨h.map S.subtype, fun _ => Subtype.prop _, by simpa using congr(($a).map S.subtype), by simpa using congr(($b).map S.subtype)⟩

theorem exists_curve {g : Abelian.Germ Unit Unit ℂ_[ℓ]} {𝕜} (m : g () ∈ rational Unit 𝕜) {Ω : ℂ_[ℓ]} (z : Ω ≠ 0) (n : ‖PowerSeries.coeff 1 (g ())‖ = ‖Ω‖)
    (i : (PowerSeries.exp ℂ_[ℓ]).subst (Ω⁻¹ • g ()) ∈ integral Unit) : ∃ E : Curve, E.log = g := by
  obtain ⟨e, r, a, b⟩ := exists_inverse m (norm_ne_zero_iff.1 (by simpa [n])) ((inC 𝕜).inv_mem (m _))
  let x : Abelian.Germ Unit Unit ℂ_[ℓ] := ⟨fun _ => PowerSeries.exp _ - 1, fun _ => sub_eq_zero.2 PowerSeries.constantCoeff_exp⟩
  let y : Abelian.Germ Unit Unit ℂ_[ℓ] := ⟨fun _ => Ω⁻¹ • g (), by simp⟩
  have k : logOne.comp (x.comp y) = y := by
    rw [← Germ.comp_assoc, show logOne.comp x = .id from Germ.ext fun _ => (x.pull_eq _).trans (PowerSeries.subst_log_exp_sub_one _), Germ.id_comp]
  have int : x.comp y () ∈ integral Unit := by
    rw [Germ.comp_apply, show x () = _ - 1 from rfl, map_sub, map_one, y.pull_eq]; exact sub_mem i (one_mem _)
  have one : ‖PowerSeries.coeff 1 (x.comp y ())‖ = 1 := by
    have := congrArg (fun g : Abelian.Germ Unit Unit ℂ_[ℓ] => jacobian g) k
    rw [Germ.jacobian_comp, show jacobian logOne = 1 from Matrix.ext fun _ _ => PowerSeries.coeff_one_log, one_mul] at this
    rw [show PowerSeries.coeff 1 (x.comp y ()) = Ω⁻¹ * PowerSeries.coeff 1 (g ()) from congr($this () ())]; simp [n, z]
  obtain ⟨η, o, c, d⟩ := exists_inverse int (norm_ne_zero_iff.1 (one ▸ one_ne_zero)) (by rw [mem_unitBallSubring, norm_inv, one, inv_one])
  refine ⟨⟨g, e, η, _, a, b, d, c, o, int, ⟨Ω, ?_⟩, 𝕜, m, r⟩, rfl⟩
  have := congr(($k).comp η)
  rw [Germ.comp_assoc, c, Germ.comp_id] at this
  rw [this]; simp [y, z]

variable {V ι κ μ K : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ] [Fintype μ] {A : Torus V ι} [A.Algebraic] [Field K] [NumberField K] [IsCMField K]

variable (A K) in
structure Setup extends A.Power ι K where
  num : Qbar →+* Cl
  emb : K →+* ℚ_[ℓ]
  num_type (i x) : num (type i x) = algebraMap _ _ (emb x)
  col_eq (i) : col i = i
  separates (s) : (placeOf num s).Separates K

namespace Setup
variable (α : Setup K A) {Λ Λ' : Submodule ℤ V} {π : V →+ κ → ℚ_[ℓ]} {π' : V →+ μ → ℚ_[ℓ]}

def Linear {W : Type} [SMul ℚ_[ℓ] W] (f : V → W) : Prop := ∀ x d, f (α.act x d) = α.emb x • f d

variable (Λ π) in
structure Framed : Prop where
  stable (x) : IsIntegral ℤ x → ∀ a ∈ Λ, α.act x a ∈ Λ
  linear : α.Linear π
  span (f : V →+ ℚ_[ℓ]) : α.Linear f → ∃ c, ∀ d, c ⬝ᵥ π d = f d
  int : ∀ d ∈ Λ, π d ∈ lev κ 0
  dual (c) : (∀ d ∈ Λ, ‖c ⬝ᵥ π d‖ ≤ 1) → c ∈ lev κ 0

variable (π) in
def Coord (Q : Matrix ι κ ℂ_[ℓ]) : Prop := ∀ d, Q *ᵥ (algebraMap _ _ ∘ π d) = toP α.num ∘ α.coord d

theorem type_eq (i j) : α.type i = α.type j := RingHom.ext fun x => α.num.injective (by simp only [num_type])

theorem coord_map (φ : A.Hom A) (d) : α.coord (φ.map d) = φ.mat *ᵥ α.coord d := funext fun i => toC.injective <| mul_left_cancel₀ (α.period_ne_zero i) <| by
  rw [← α.emb_eq, φ.emb_map]; simp [Matrix.mulVec, dotProduct, α.emb_eq, α.type_eq _ i, Finset.mul_sum, mul_left_comm]

theorem _root_.SteinbergForms.Local.LocalThetaSections.map_mulVec {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix μ κ R) (v) : M.map f *ᵥ (f ∘ v) = f ∘ (M *ᵥ v) :=
  (funext (f.map_mulVec M v)).symm

namespace Framed
variable {α} (h : α.Framed Λ π)
include h

theorem eq_zero {c} (z : ∀ d, c ⬝ᵥ π d = 0) : c = 0 := funext fun j => by_contra fun n => by
  obtain ⟨t, l⟩ := NormedField.exists_one_lt_norm ℚ_[ℓ]
  exact l.not_ge (by simpa [show c j ≠ 0 from n] using mem_lev.1 (h.dual ((t / c j) • c) (by simp [z])) j)

theorem ext {L : Type} [CommRing L] [Algebra ℚ_[ℓ] L] {M N : Matrix μ κ L} (e : ∀ d, M *ᵥ (algebraMap _ _ ∘ π d) = N *ᵥ (algebraMap _ _ ∘ π d)) : M = N := by
  ext i j
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ_[ℓ] _).1 fun f => congrFun (h.eq_zero (c := fun j => f (M i j - N i j)) fun d => ?_) j)
  simpa [Matrix.mulVec, dotProduct, mul_comm _ (algebraMap _ L _), ← Algebra.smul_def, mul_comm _ (π d _), mul_sub, sub_eq_zero] using congr(f ($(e d) i))

theorem exists_mat (l : α.Linear π') : ∃ N : Matrix μ κ _, ∀ d, N *ᵥ π d = π' d := by
  choose N e using fun i => h.span ((Pi.evalAddMonoidHom _ i).comp π') fun x d => congrFun (l x d) i
  exact ⟨N, fun d => funext (e · d)⟩

theorem exists_int (l : α.Linear π') (i : ∀ d ∈ Λ, π' d ∈ lev μ 0) : ∃ N : Matrix μ κ _, (∀ i j, ‖N i j‖ ≤ 1) ∧ ∀ d, N *ᵥ π d = π' d :=
  (h.exists_mat l).imp fun _ e => ⟨fun j => mem_lev.1 (h.dual _ fun d m => mem_lev.1 (e d ▸ i d m) j), e⟩

theorem mul_eq_one [DecidableEq κ] {N : Matrix μ κ _} {M : Matrix κ μ _} (a : ∀ d, N *ᵥ π d = π' d) (b : ∀ d, M *ᵥ π' d = π d) : M * N = 1 :=
  h.ext fun d => show _ *ᵥ π d = _ *ᵥ π d by rw [← Matrix.mulVec_mulVec, a, b, Matrix.one_mulVec]

theorem card_eq (h' : α.Framed Λ' π') : card κ = card μ := by
  classical
  obtain ⟨N, a⟩ := h.exists_mat h'.linear; obtain ⟨M, b⟩ := h'.exists_mat h.linear
  exact Matrix.square_of_invertible M N (h.mul_eq_one a b) (h'.mul_eq_one b a)

end Framed

theorem exists_stable : ∃ Λ : Submodule ℤ V, Λ.IsLattice ℚ ∧ ∀ x, IsIntegral ℤ x → ∀ a ∈ Λ, α.act x a ∈ Λ := by
  obtain ⟨b, on⟩ := α.exists_basis
  let f := ((α.combine b).comp ((algebraMap (𝓞 K) K).toAddMonoidHom.compLeft ι)).toIntLinearMap
  refine ⟨f.range, lattice_of_nsmul (Module.Finite.iff_fg.1 inferInstance) fun a => ?_, ?_⟩
  · classical
    obtain ⟨x, rfl⟩ := on a
    choose k p i using fun j => exists_nat_mul_isIntegral (Algebra.IsAlgebraic.isAlgebraic (x j))
    refine ⟨∏ j, k j, Finset.prod_pos fun j _ => p j, fun j => ⟨(∏ j, k j) • x j, ?_⟩, map_nsmul (α.combine b) _ x⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_smul, nsmul_eq_mul (k j)]; exact (i j).nsmul _
  · rintro x i _ ⟨y, rfl⟩; exact ⟨fun j => ⟨x, i⟩ * y j, α.combine_smul x _⟩

theorem exists_normal : ∃ (E : Curve) (s : _), ∀ (Λ : Submodule ℤ V) [Λ.IsLattice ℚ], (∀ x, IsIntegral ℤ x → ∀ a ∈ Λ, α.act x a ∈ Λ) →
    ∃ (b : _) (X : Model A Λ (placeOf α.num s)), α.Frame Λ ℓ b ∧ X.log.map (toP α.num) = (Germ.ofMatrix ((α.base b).map (toP α.num))).comp (diag ι E.log) := by
  classical
  obtain ⟨i⟩ := α.nonempty
  obtain ⟨s, good⟩ := α.toAction.exists_model fun i j => by_contra fun e => (α.conj_mem (α.type j)).1 ⟨i, RingHom.ext fun x => toC.injective <|
    (not_exists_not.1 e x).trans (IsCMField.complexEmbedding_complexConj K (toC.comp (α.type j)) x).symm⟩ ⟨j, rfl⟩
  let P := placeOf α.num s
  obtain ⟨φ, f⟩ := P.exists_frobenius
  have fix : φ.comp (α.type i) = α.type i := α.separates s _ _ fun x o => by
    have l := P.v_emb_le (α.type i) o
    have n (x) : ‖toP α.num (α.type i x)‖ = ‖α.emb x‖ := by rw [toP, RingHom.comp_apply, α.num_type, ← IsScalarTower.algebraMap_apply, norm_algebraMap']
    have : P.v (α.type i (x ^ ℓ - x)) < 1 := (n _).trans_lt <| by
      let z : ℤ_[ℓ] := ⟨_, (n x).ge.trans l⟩
      rw [map_sub, map_pow]
      exact PadicInt.mem_nonunits.1 (PadicInt.ker_toZMod.le (show PadicInt.toZMod (z ^ ℓ - z) = 0 by simp))
    simpa [P] using P.v.map_add_lt (f _ l) this
  obtain ⟨c, cu⟩ := α.exists_curves (α.separates s) f
  have map {ι : Type} (c) (j : ι) : (typical ℓ c j).map (toP α.num) = typical ℓ (toP α.num <| c ·) j :=
    eq_typical (fun _ => by rw [coeff_map, coeff_typical]) fun _ h => by rw [coeff_map, coeff_typical_eq_zero h, map_zero]
  let g : Abelian.Germ Unit Unit ℂ_[ℓ] := ⟨fun _ => typical ℓ (toP α.num <| c (α.type i) ·) (), fun _ => (coeff_zero_eq_constantCoeff_apply _).symm.trans <| coeff_typical_eq_zero (by simp [NeZero.ne ℓ])⟩
  have log {Λ b} {X : Model A Λ P} (n : α.Normal φ X b c) : X.log.map (toP α.num) = (Germ.ofMatrix ((α.base b).map (toP α.num))).comp (diag ι g) := Germ.ext fun j => by
    have (k : ι) : α.series φ ℓ c (α.type j) k = typical ℓ (c (α.type i)) k := (Fintype.sum_eq_single k fun l z => by simp [α.col_eq, z, typical_zero]).trans <| by
      simp [α.col_eq, α.type_eq _ i, show ∀ j, turn φ j (α.type i) = α.type i from Function.iterate_fixed fix]
    rw [Germ.ofMatrix_comp_apply]
    simp [n j, P, this, smul_eq_C_mul, map, diag_apply, g, Germ.axis_typical, Torus.Power.base, α.type_eq _ j, α.col_eq]
  have all (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] (h : ∀ x, IsIntegral ℤ x → ∀ a ∈ Λ, α.act x a ∈ Λ) : ∃ b, α.Frame Λ ℓ b ∧ ∃ X : Model A Λ P, α.Normal φ X b c :=
    have h (x i a m) : Λ.mkQ (α.act x a) ∈ tame Λ ℓ := Tame.mem_iff.2 ⟨1, by simp, (one_smul ..).symm.subst (motive := (· ∈ Λ)) (h x i a m)⟩
    (α.exists_frame Fact.out h).imp fun _ fr => ⟨fr, cu.exists_model fr (good P le_rfl Λ h)⟩
  suffices ∃ E : Curve, E.log = g by obtain ⟨E, e⟩ := this; exact ⟨E, s, fun Λ _ h => let ⟨b, fr, X, n⟩ := all Λ h; ⟨b, X, fr, e ▸ log n⟩⟩
  obtain ⟨Λ, _, h⟩ := α.exists_stable
  obtain ⟨b, fr, X, n⟩ := all Λ h
  obtain ⟨Ω, o, int⟩ := α.exists_torus (α.separates s) f fr n fix (toP α.num) fun _ => rfl
  obtain ⟨𝕜, r, r'⟩ := ((eventually_all.2 fun j => eventually_rational α.num (X.log_field j)).and
    (eventually_all.2 fun k : ι × ι => Coef.eventually_mem (α.num ((α.base b)⁻¹ k.1 k.2)))).exists
  refine exists_curve (𝕜 := 𝕜) (Ω := Ω) ?_ (norm_ne_zero_iff.1 (by simpa [o] using cu.ne_zero i)) (by rw [o]; exact congrArg _ (coeff_typical (p := ℓ) (i := ()) (c := (toP α.num <| c (α.type i) ·)) 0)) ?_
  · have := pull_within (ψ := .proj fun _ : ι => ()) (fun _ => X_within _) (pull_within (ψ := X.log.map (toP α.num)) r
      (ofMatrix_within (S := (inC 𝕜).toSubring) (B := (α.base b)⁻¹.map (toP α.num)) (fun i j => ⟨_, r' (i, j), rfl⟩) i))
    rwa [← Germ.comp_apply (.ofMatrix _), log n, ← Germ.comp_assoc, Germ.ofMatrix_comp, ← Matrix.map_mul,
      Matrix.nonsing_inv_mul _ ((α.isUnit_base fr.exists_eq).map Matrix.detMonoidHom), Matrix.map_one _ (map_zero _) (map_one _), Germ.ofMatrix_one, Germ.id_comp,
      diag_apply, ← Germ.comp_pull, show (Germ.proj fun _ => i).comp (.proj fun _ => ()) = (.id : Abelian.Germ Unit Unit ℂ_[ℓ]) from Germ.ext (by simp), Germ.id_pull] at this
  · rw [show Ω⁻¹ • g () = typical ℓ (fun j => toP α.num (c (α.type i) j) / Ω) () from
      eq_typical (fun _ => by simp [g, coeff_typical, inv_mul_eq_div]) fun _ h => by simp [g, coeff_typical_eq_zero h]]
    exact forall_unit.2 int

def curve : Curve := α.exists_normal.choose

theorem Framed.exists_atlas {α : Setup K A} [Λ.IsLattice ℚ] (h : α.Framed Λ π) : ∃ Q, α.Coord π Q ∧ Nonempty (Atlas A α.num α.curve Λ Q) := by
  classical
  obtain ⟨s, n⟩ := α.exists_normal.choose_spec
  obtain ⟨b, X, fr, log⟩ := n Λ h.stable
  let u := AddEquiv.ofBijective (α.combine b) ⟨α.combine_injective fr.exists_eq, fr.exists_eq⟩
  let ρ : V →+ ι → ℚ_[ℓ] := (α.emb.toAddMonoidHom.compLeft ι).comp u.symm
  have r (x) : ρ (α.combine b x) = α.emb ∘ x := congrArg (α.emb ∘ ·) (u.symm_apply_apply x)
  have on : Function.Surjective (α.combine b) := fr.exists_eq
  have one {k : ℕ} (c : k.Coprime ℓ) : ‖(k : ℚ_[ℓ])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 c.symm
  obtain ⟨N, i, e⟩ := h.exists_int (π' := ρ) (fun x => on.forall.2 fun y => by rw [← α.combine_smul, r, r]; ext; simp) <| on.forall.2 fun x m => mem_lev.2 fun j => by
    obtain ⟨k, c, i⟩ := (fr.mem_iff x).1 (Tame.mem_iff.2 ⟨1, by simp, by rwa [one_smul]⟩) j
    have : ‖toP α.num _‖ ≤ 1 := (placeOf α.num s).v_emb_le (α.type j) i
    rw [toP, RingHom.comp_apply, α.num_type, ← IsScalarTower.algebraMap_apply, norm_algebraMap'] at this
    rw [r]; simpa [one c] using this
  let M : Matrix κ ι ℚ_[ℓ] := .of fun j k => π (b k) j
  have f : ∀ d, M *ᵥ ρ d = π d := on.forall.2 fun x => by rw [r]; ext; simp [h.linear _ _, M, Matrix.mulVec, dotProduct, mul_comm]
  have m (j k) : ‖M j k‖ ≤ 1 := by
    obtain ⟨t, c, o⟩ := Tame.mem_iff.1 (fr.act_mem (.of_isIntegral isIntegral_one) k)
    simpa [one c, M] using mem_lev.1 (h.int _ o) j
  have nm : N * M = 1 := Matrix.ext fun j k => (congrFun (e (b k)) j).trans <| by
    have := r (Pi.single k 1); rw [α.combine_single, map_one] at this
    exact (congrFun this j).trans (by simp [Pi.single_apply, Matrix.one_apply])
  refine ⟨(α.base b).map (toP α.num) * N.map (algebraMap ℚ_[ℓ] ℂ_[ℓ]), on.forall.2 fun x => ?_, ⟨s, X, α.curve.mat N, α.curve.mat M, by simp [← Curve.mat_mul, h.mul_eq_one e f],
    by simp [← Curve.mat_mul, nm], α.curve.mat_int i, α.curve.mat_int m, α.curve.mat_over _ le_rfl, ?_⟩⟩
  · rw [← Matrix.mulVec_mulVec, map_mulVec, e, r, α.coord_combine, ← map_mulVec]
    congr 1; ext j; simp [toP, α.num_type, α.col_eq, ← IsScalarTower.algebraMap_apply]
  · rw [log, Germ.comp_assoc, ← Germ.ofMatrix_comp, Germ.comp_assoc]; exact congrArg _ (α.curve.log_mat N)

end Setup
end SteinbergForms.Local.LocalThetaSections
