import Gln.GaussianModel.SteinbergForms.Deformation.Sections.CoefficientField

noncomputable section
namespace SteinbergForms.Deform
open Abelian Sections SteinbergRankThree.Half MvPowerSeries IsLocalRing Function NumberField Topology
open Filter hiding Germ
open Fintype (card)
open scoped ComplexOrder Classical

variable [Datum] {α : Type} {𝕜 : Coef} {c : Col} (S : Setup c) {H : Matrix Ix Ix ℂ}

structure Member (c : Col) (α : Type) extends Lat where
  stable {x : F} : IsIntegral ℤ x → ∀ a ∈ Λ, x • a ∈ Λ
  site : α → D
  ray : Ray (point {c}) Λ
  columns (i) : Columns (ray.gen i)

namespace Setup

theorem one_lt_q : (1 : ℝ) < S.q := mod_cast Nat.one_lt_pow S.isFrobenius.pos.ne' (Fact.out : ℓ.Prime).one_lt

theorem q_pos : (0 : ℝ) < S.q := one_pos.trans S.one_lt_q

theorem integral : IsIntegral ℤ S.π := (isIntegral_algebraMap_iff (B := M)).1 S.isFrobenius.integral

theorem π_ne : S.π ≠ 0 := fun e => by simpa [e, NeZero.ne] using S.isFrobenius.mul_conj.symm

theorem cls_eq (h : Columns H) (j : ℕ) : (rightHom {c} (algebraMap F M S.π ^ j)).cls H = S.q ^ j • H := by
  ext k l
  by_cases e : k.1 = l.1
  · have := congr(toC (type {c} l.1 $(S.isFrobenius.mul_conj)) ^ j)
    simp [Torus.Hom.cls, e, toComplex_complexConj, -nsmul_eq_mul] at this ⊢; rw [nsmul_eq_mul]; push_cast; linear_combination H k l * this
  · simp [Torus.Hom.cls, h k l e, -nsmul_eq_mul]

theorem quad_smul (h : Columns H) (j : ℕ) (a δ) : quad {c} H (a * realMat (S.rep (S.π ^ j • δ))) = S.q ^ j * quad {c} H (a * realMat (S.rep δ)) := by
  have (b) (x : M) : coords {c} (b * mats (ofM x : D)) = ((rightHom {c} x).mat.map toC).mulVec (coords {c} b) := by
    ext k; simp [coords_apply, mats_ofM, toComplex_type, Matrix.mulVec_diagonal]; ring
  rw [Algebra.smul_def, Algebra.commutes, map_mul, map_mul, ← mul_assoc, ← (ofM (B := D')).commutes, rep_ofM, realMat_of_eq, quad, this, ← herm_conj_mul,
    map_pow, ← Torus.Hom.cls, S.cls_eq h, nsmul_herm, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Nat.cast_pow]; rfl

abbrev Quot := Whole ⧸ Ideal.span {S.toInt S.ϖ}

def toQuot : S.P.Res →+* S.Quot := Ideal.quotientMap _ S.toInt (by simp [span_ϖ])

def red (𝕜 : Coef) : 𝕜.int →+* S.Quot := (Ideal.Quotient.mk _).comp (algebraMap _ Whole)

theorem norm_le_of_eq {x y : Whole} (h : (x : S.Quot) = y) : ‖x.1 - y.1‖₊ ≤ ‖S.toCl S.ϖ‖₊ := by
  obtain ⟨z, e⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h)
  exact (congr(‖$(e).1‖₊).trans (nnnorm_mul (S.toCl S.ϖ) z.1)).trans_le (mul_le_of_le_one_right' z.2)

theorem residue_eq {ψ χ : Germ Ix Ix 𝕜.int} (h : ψ.map (S.red 𝕜) = χ.map (S.red 𝕜)) : ψ.map (residue _) = χ.map (residue _) := by
  ext i d
  exact Ideal.Quotient.eq.2 (not_isUnit_iff.2 ((S.norm_le_of_eq congr(coeff d ($h i))).trans_lt (S.P.res_eq_zero.1 (res_ϖ S))))

theorem eventually_red : ∀ᶠ 𝕜 : Coef in atTop, ∀ δ χ, S.Acts δ χ → ∃ ψ : Germ Ix Ix 𝕜.int, ψ.map (S.red 𝕜) = χ.map S.toQuot := by
  have (x : S.P.Res) : ∀ᶠ 𝕜 : Coef in atTop, ∃ y, S.red 𝕜 y = S.toQuot x ∧ (x = 0 → y = 0) := by
    obtain rfl | n := eq_or_ne x 0
    · exact .of_forall fun _ => ⟨0, by simp⟩
    obtain ⟨x, rfl⟩ := residue_surjective x
    exact (eventually_range (S.toInt x)).mono fun _ ⟨y, e⟩ => ⟨y, congrArg (Ideal.Quotient.mk _) e, n.elim⟩
  filter_upwards [(Polynomial.X ^ S.q - .X : Polynomial S.P.Res).roots.toFinset.eventually_all.2 fun x _ => this x] with 𝕜 h δ χ a
  choose y e z using fun i d => h (coeff d (χ i)) (Multiset.mem_toFinset.2 <|
    (Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ (mod_cast S.one_lt_q))).2 (by simp [a.coeff_pow]))
  exact ⟨⟨y, fun i => z i 0 (χ.const i)⟩, by ext i d; exact e i d⟩

theorem exists_germ (χ) : ∃ ψ : Germ Ix Ix S.P.ring, ψ.map S.P.res = χ := by
  obtain ⟨w, q⟩ : ∃ w, mapJets S.P.res w = ⇑χ := ((residue_surjective (R := S.P.ring)).comp_left (α := Ix →₀ ℕ)).comp_left χ
  exact ⟨⟨fun i => w i - C (constantCoeff (w i)), by simp⟩, Germ.ext fun i => by
    simp [show S.P.res (constantCoeff (w i)) = 0 from congr(constantCoeff ($q i)).trans (χ.const i), show (w i).map S.P.res = _ from congrFun q i]⟩

theorem acts_pow : ∀ j : ℕ, S.Acts (S.π ^ j • 1) (.pow (S.q ^ j))
  | 0 => by convert S.acts_one; simp; ext1; simp
  | j + 1 => by convert (acts_pow j).mul S.acts_π; simp [Algebra.smul_def, pow_succ]; rw [Germ.pow_comp_pow]; rfl

end Setup

theorem Sections.map_iterate {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (φ : Germ Ix Ix R) (j) : (φ.iterate j).map f = (φ.map f).iterate j := by
  unfold Germ.iterate; induction j <;> simp [*, -iterate_succ, iterate_succ']

namespace Member
variable (x x' : Member c α)

def vol : ℝ := (point {c}).vol x.Λ x.ray.pol

theorem vol_pos : 0 < x.vol := Torus.vol_pos x.ray.posDef

theorem columns_cls (t) : Columns (x.ray.cls t) := fun k l n => by simp [Ray.cls, Matrix.sum_apply, x.columns _ k l n, -nsmul_eq_mul]

def sites (k : ℕ) (a : α) : tame x.Λ ℓ := toTame _ _ (S.π⁻¹ ^ k • x.site a)

theorem toTame_smul (k : ℕ) {a} (h : toTame x.Λ ℓ a = 0) : toTame x.Λ ℓ (S.π⁻¹ ^ k • a) = 0 := by
  obtain ⟨j, m⟩ := toTame_eq_zero.1 h
  have : IsIntegral ℤ (S.π⁻¹ * ℓ ^ S.exp) := (isIntegral_algebraMap_iff (B := M)).1 <| by
    rw [map_mul, map_pow, map_natCast, ← S.isFrobenius.mul_conj, map_inv₀, inv_mul_cancel_left₀ (by simp [S.π_ne])]
    exact map_isIntegral_int _ S.isFrobenius.integral
  exact toTame_eq_zero.2 ⟨S.exp * k + j, by convert x.stable (this.pow k) _ m using 1; module⟩

theorem finite_sites [Finite α] : (Set.range (x.sites S)).Finite := by
  choose N o e using fun a => Tame.exists_order (toTame x.Λ ℓ (x.site a))
  refine (Set.Finite.pi' (t := fun a => (nsmulAddMonoidHom (α := tame x.Λ ℓ) (N a)).ker) fun a => Nat.finite_of_card_ne_zero
    ((Tame.card_ker (o a)).trans_ne (pow_pos (Tame.pos_of_coprime (o a)) _).ne')).subset ?_
  rintro _ ⟨k, rfl⟩ a
  have := x.toTame_smul S k ((map_nsmul ..).trans (e a))
  rwa [smul_comm, map_nsmul] at this

abbrev Θ (k : ℕ) (t : ℝ) := sec (S.scheme x.toLat) (x.sites S k) (x.ray.cls t)

structure Close (u : Alg D Scal) (κ : ℝ) : Prop where
  carries : Carries x'.Λ x.Λ ℓ u
  site (a : α) : toPoint x.Λ (Alg.of Scal (x'.site a) * u) = toTame x.Λ ℓ (x.site a)
  le (a : Mats) : quad {c} x.ray.pol (a * realMat u) ≤ κ * quad {c} x'.ray.pol a

section
variable {S x x'} {δ : D'} {κ : ℝ} {j : ℕ} (h : Close x x' (S.rep δ) κ) {f : (S.model x'.toLat).fibre.Hom (S.model x.toLat).fibre}
  (m : Multiplies (S.rep (S.π ^ j • δ)) f.addr)
include h m

theorem Close.sites (k) : f.addr ∘ x'.sites S (k + j) = x.sites S k := funext fun a => by
  have e (b : D) (z : F) : Alg.of Scal b * Alg.of Scal (algebraMap F D z) = Alg.of Scal (z • b) := by rw [Algebra.smul_def, Algebra.commutes, map_mul]
  obtain ⟨g, n⟩ := exists_multiplies (Λ := x.Λ) (Λ' := x.Λ) (x := Alg.of Scal (algebraMap F D (S.π⁻¹ ^ k))) <| carries_iff.2 fun b m => by
    rw [e, toPoint_of]; exact x.toTame_smul S k (toTame_of_mem m)
  have := congrArg g (h.site a)
  rw [← toPoint_of, apply_toPoint n, apply_toPoint n, e, toPoint_of] at this
  refine .trans ?_ this
  rw [Function.comp_apply, Member.sites, ← toPoint_of, apply_toPoint m, S.rep_smul, ← mul_assoc, e, smul_smul,
    show S.π ^ j * S.π⁻¹ ^ (k + j) = S.π⁻¹ ^ k by simp [add_comm k, pow_add, S.π_ne], ← e, mul_assoc, mul_assoc, Alg.of_algebraMap, Algebra.commutes]

theorem Close.ray_le : x.ray.RayPullbackLe x'.ray f (S.q ^ j * κ) := fun t u v a o b d => by
  have k {H K : Matrix Ix Ix ℂ} (p : (K - H).PosDef) (z) : quad {c} H z ≤ quad {c} K z := by simpa [quad] using re_herm_nonneg p (coords {c} z)
  have s (r : ℝ) (H z) : quad {c} (r • H) z = r * quad {c} H z := by simp [quad]
  have := S.special.positive (X := S.model x'.toLat) (Y := fun i : Bool => S.model (i.rec x'.toLat x.toLat)) (Bool.rec (.id _) f) (Bool.rec 1 (S.π ^ j • δ))
    (Bool.rec (x'.ray.cls v) (x.ray.cls u)) (Bool.rec 1 (-1))
    (Bool.rec (by simpa using (Multiplies.of_iff (f := .id (tame x'.Λ ℓ)) (d := 1) omits_lams_prime).2 (by simp)) m)
    (Bool.rec (x'.ray.ample v) (x.ray.ample u)) (Bool.rec (x'.columns_cls v) (x.columns_cls u)) (fun z => by
      suffices quad {c} (x.ray.cls u) (z * realMat (S.rep (S.π ^ j • δ))) ≤ quad {c} (x'.ray.cls v) z by simpa
      grw [S.quad_smul (x.columns_cls u), k a, ← k b, s, s, h.le]; exact le_of_eq (by ring)) d
  simpa [Scheme.Hom.id_sys] using this

end

variable [Finite α]

theorem eventually_good : ∀ᶠ 𝕜 : Coef in atTop, ∃ π : 𝕜.int, algebraMap _ Whole π = S.toInt S.ϖ ∧ ∀ k, Good π (S.scheme x.toLat) (x.sites S k) x.ray := by
  filter_upwards [eventually_range (S.toInt S.ϖ), (x.finite_sites S).eventually_all.2 fun s _ => Sections.eventually_good S x.toLat s x.ray]
    with 𝕜 ⟨π, e⟩ h using ⟨π, e, fun k => h _ ⟨k, rfl⟩ π e⟩

def series : Series Ix α where
  field := (x.eventually_good S).exists.choose
  set k t := jets (x.eventually_good S).exists.choose (x.Θ S k (S.q ^ k * t))
  mem k t := by rintro _ ⟨f, -, rfl⟩ a; exact mem_integralSeries_iff_map.2 ⟨_, rfl⟩

theorem defined (k) : ∀ᶠ t in atTop, Defined (x.series S).field.int (x.Θ S k t) := (x.eventually_good S).exists.choose_spec.elim fun _ h => (h.2 k).defined

variable {S x x'} in
theorem copies (l : (x.series S).field ≤ 𝕜) (l' : (x'.series S).field ≤ 𝕜) (d : Descends α 𝕜.int Whole) {ψ : α → Germ Ix Ix 𝕜.int} {r k j m} {z : ℝ → _}
    (h : ∀ᶠ t in atTop, Near ψ r (z t) (m * t ^ card Ix) (down 𝕜.int (x.Θ S k t)) (down 𝕜.int (x'.Θ S (k + j) (S.q ^ j * t)))) {N : ℝ → ℕ}
    (o : ∀ t > 0, (ℓ : 𝕜.int) ^ N t ∣ z (S.q ^ k * t)) : ∀ᶠ t in atTop,
    Copies 𝕜 (fun a => (ψ a).map (algebraMap _ Cl)) r (N t) (m * (S.q ^ k * t) ^ card Ix) ((x.series S).set k t) ((x'.series S).set (k + j) t) := by
  have q (k : ℕ) := tendsto_id.const_mul_atTop (pow_pos S.q_pos k)
  filter_upwards [(q k).eventually (h.and (x.defined S k)), (q (k + j)).eventually (x'.defined S (k + j)), eventually_gt_atTop 0] with t h e p
  rw [← mul_assoc, ← pow_add, add_comm j] at h
  exact h.1.copies (o t p) (span_jets l h.2 d) (span_jets l' e d)

variable [Nonempty α]

theorem level : ∀ᶠ 𝕜 : Coef in atTop, ∀ (k j : ℕ) (b : ℝ), ∀ ε > 0, ∀ᶠ t : ℝ in atTop,
    Copies 𝕜 (fun _ => (S.φ.map S.toCl).iterate j) ((S.q ^ j) ^ card Ix) ⌊b * t⌋₊ (ε * t ^ card Ix) ((x.series S).set k t) ((x.series S).set (k + j) t) := by
  have e (j : ℕ) (a : D) : (rightHom {c} (algebraMap F M S.π ^ j)).map a = S.π ^ j • a := by rw [Algebra.smul_def, Algebra.commutes]; simp
  choose f ex using fun j => (S.model x.toLat).exists_extends (S.model x.toLat) _ fun a m => e j a ▸ x.stable (S.integral.pow j) a m
  have germ (j : ℕ) : (f j).germ = S.φ.iterate j := (S.lifts_iff.1 (ex j).log).unique <| by
    induction j with
    | zero => simp [Model.Lifts, Germ.iterate]
    | succ j i => convert S.lifts.comp i; simp [pow_succ']; exact iterate_succ_apply' ..
  filter_upwards [x.eventually_good S, eventually_ge_atTop (x.series S).field, eventually_up S (ex 1).overNumberField] with 𝕜 ⟨π, _, g⟩ l ⟨w, q⟩ k j b ε o
  rw [germ, Germ.iterate, iterate_one, Germ.comp_id] at q
  obtain ⟨φ, q⟩ : ∃ φ : Germ Ix Ix 𝕜.int, φ.map (algebraMap _ Whole) = S.φ.map S.toInt :=
    ⟨⟨w, fun i => (g 0).injective (congr(constantCoeff ($q i)).trans (by simp))⟩, Germ.ext (congrFun q)⟩
  have red : (φ.iterate j).map (residue _) = .pow (S.q ^ j) := by
    rw [map_iterate, S.residue_eq (χ := .pow S.q) (congr($(q).map (Ideal.Quotient.mk _)).trans (congr($(S.φ_res).map S.toQuot).trans (by simp))), Germ.iterate]
    induction j with
    | zero => ext1; simp
    | succ j i => rw [iterate_succ_apply', i, Germ.map_pow, Germ.pow_comp_pow]; rfl
  obtain ⟨ϖ, u⟩ := exists_uniformiser 𝕜
  have p := S.q_pos
  obtain ⟨κ, y, z⟩ := ((by fun_prop : ContinuousAt (fun κ : ℝ => (2 * κ ^ card Ix - (S.q ^ j) ^ card Ix) * x.vol - ((S.q ^ j) ^ card Ix : ℕ) * x.vol)
    (S.q ^ j)).eventually_lt_const (u := ε / (S.q ^ k) ^ card Ix) (lt_of_eq_of_lt (b := 0) (by push_cast; ring) (by positivity))).exists_gt
  have n := ((g k).near (g (k + j)) u (Germ.isFinite_pow _) (fun _ => red) (c := fun t => ϖ * ℓ ^ ⌊b * (t / S.q ^ k)⌋₊) (by simp) ((pow_pos p j).trans y) <| by
    refine (Grows.under (G := (S.q ^ j • x.ray.cls ·)) ⟨fun t => nsmul_mem (x.ray.grows.1 t) _, (x.ray.grows.2.const_smul ((S.q : ℝ) ^ j)).congr fun _ => by module⟩
      (x.ray.grows.scale ((pow_pos p j).trans y)) (fun t => (x.ray.ample t).nsmul (NeZero.pos _)) (x.ray.posDef_sub y) _ _).mono fun t w => .weaken (.trans ?_ w)
    obtain ⟨v, i, h, -⟩ := (S.cls_eq (x.columns_cls t) j ▸ (ex j).pulls (x.ray.ample t)).map S.toInt
    refine .trans (.of_le ?_) (under_of_below (.of_smul_le i (h ((x.ray.ample t).nsmul (NeZero.pos _)))) _)
    rintro _ ⟨_, ⟨G, m, rfl⟩, rfl⟩
    refine ⟨_, ⟨G, m, rfl⟩, funext fun a => ?_⟩
    change ((f j).germ.map _).pull (G ((f j).addr (toTame _ _ _))) = Germ.pull _ (G (toTame _ _ _))
    rw [addr_toTame (ex j), e, germ, map_iterate, ← q, ← map_iterate]; simp [smul_smul, add_comm k, pow_add, S.π_ne]).2
  rw [Germ.length_pow] at n
  refine (copies l l (g k).1 (n _ ⟨pow_pos p j, y.le⟩ _ z) (N := (⌊b * ·⌋₊)) fun t _ => ?_).mono fun t h => ?_
  · rw [mul_div_cancel_left₀ _ (by positivity)]; exact dvd_mul_left ..
  convert h using 1
  · ext1; rw [map_iterate]; exact congr(($(q.symm).map Whole.subtype).iterate j)
  · rw [mul_pow]; field_simp

end Member
end SteinbergForms.Deform
