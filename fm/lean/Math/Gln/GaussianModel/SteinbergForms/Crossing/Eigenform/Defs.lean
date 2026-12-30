import Gln.GaussianModel.SteinbergForms.Crossing.Eigenform.HeckeOperator
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Defs
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.GrunwaldWang.SignCondition
import Gln.GaussianModel.SteinbergForms.Statement.Algebra
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Eigenforms.Chambers

noncomputable section
namespace SteinbergForms.Crossing
open NumberField GaussianFoundations.Ideles Matrix Finset Filter Topology
open RamanujanBound.Statement (maximalCompact heckeMatrix)
open SteinbergRankThree.Statement (Adeles)
open Statement (Splitting Eigenform)

variable [Datum] {p : ℕ} [Fact p.Prime] {P : SplitPrime D p} {a : ℂ} {φ : (Full D)ˣ → ℂ} {v : Place F}

variable (p) in
def step : GL (Fin n) ℚ_[p] := heckeMatrix (.mk0 (p : ℚ_[p]) (NeZero.ne _)) 1

variable (P a φ) in
structure HasTrace : Prop where
  unramified (g) {k} : k ∈ integralGL ℚ_[p] → φ (g * P.full.gl k) = φ g
  sum : ∃ (ι : Type) (_ : Fintype ι) (k : ι → integralGL ℚ_[p]), Fintype.card ι = ∑ i ∈ range n, p ^ i ∧
    ∀ g, ∑ i, φ (g * P.full.gl (k i * step p)) = (√p : ℝ) ^ m * a * φ g

theorem gl_mul_eq (P : SplitPrime D p) (k h) : P.full.gl k * h = h * P.full.gl ((P.full.glAt h)⁻¹ * k * P.full.glAt h) := by
  have := P.full.conj_gl h⁻¹ k
  simp only [inv_inv, map_inv P.full.glAt] at this
  rw [← this]; group

theorem HasTrace.mul_right (t : HasTrace P a φ) {h} (i : P.full.glAt h ∈ integralGL ℚ_[p]) : HasTrace P a fun g => φ (g * h) := by
  obtain ⟨ι, f, k, c, e⟩ := t.sum
  refine ⟨fun g k mem => ?_, ι, f, fun j => (⟨_, i⟩ : integralGL _) * k j, c, fun g => (sum_congr rfl fun j _ => ?_).trans (e _)⟩
  · rw [mul_assoc, gl_mul_eq, ← mul_assoc, t.unramified _ (mul_mem (mul_mem (inv_mem i) mem) i)]
  · rw [mul_assoc, gl_mul_eq, ← mul_assoc, map_mul, ← mul_assoc, t.unramified _ i]; simp [mul_assoc]

theorem eventually_integral (h : (Full D)ˣ) : ∀ᶠ v in cofinite, ∀ (p) [Fact p.Prime] (P : SplitPrime D p), P.place = v → P.full.Integral →
    P.full.glAt h ∈ integralGL ℚ_[p] := by
  have k (x : Full D) : ∀ᶠ v in cofinite, ∀ (p) [Fact p.Prime] (P : SplitPrime D p), P.place = v → P.full.Integral → P.full.mat x ∈ integralMat _ := by
    filter_upwards [Addr.eventually_integral x]
    rintro _ h p _ P rfl int
    rw [← ((P.isAt_split _).mat_eq_iff (x := Addr.single _ (notMem_empty _) (Addr.fin P.place (notMem_empty _) x))).2 (Addr.fin_single ..)]
    intro i j
    simpa using int.norm_mat_le (N := 1) ((Addr.single_mem_lattice (notMem_empty _)).2 (by simpa using h (notMem_empty _))).2 i j
  filter_upwards [k h.1, k h⁻¹.1] with v a b p _ P e int using ⟨a p P e int, b p P e int⟩

structure IsForm (a : Place F → ℂ) (φ : (Full D)ˣ → ℂ) : Prop where
  continuous : Continuous φ
  left (δ g) : φ (Alg.unitOf FullAdeleRing δ * g) = φ g
  fixed : Fixed φ
  unsigned : Unsigned φ
  level : ∃ N ≠ 0, ∀ g, ∀ k ∈ Adelic.level D ∅ N, φ (g * k) = φ g
  trace : ∀ᶠ v in cofinite, ∀ (p) [Fact p.Prime] (P : SplitPrime D p), P.place = v → P.full.Integral → HasTrace P (a v) φ

def scalars : Adele F ≃ₐ[F] FullAdeleRing := .ofBijective (Away.projₐ ∅)
  ⟨Function.LeftInverse.injective (g := Away.adele) fun z => by simp [Away.adele_proj, Away.adele_one, Away.idem], Away.proj_surjective⟩

def adeles : Adeles F D ≃+* Full D :=
  show Alg D (Adele F) ≃+* Full D from .ofRingHom (Alg.map scalars.toAlgHom) (Alg.map scalars.symm.toAlgHom)
    (RingHom.ext fun _ => Alg.ext_coord (by simp [Alg.coord_map])) (RingHom.ext fun _ => Alg.ext_coord (by simp [Alg.coord_map]))

theorem adeles_of (d) : adeles (Adeles.of F D d) = Alg.of FullAdeleRing d := Alg.map_of scalars.toAlgHom d
theorem adeles_algebraMap (r : Adele F) : adeles (algebraMap _ _ r) = algebraMap FullAdeleRing _ (Away.proj ∅ r) := Alg.map_algebraMap scalars.toAlgHom r

theorem continuous_adeles : Continuous adeles.symm := Alg.continuous_map (B := D) (φ := scalars.symm.toAlgHom) <|
  Away.continuous_adele.congr fun _ => scalars.eq_symm_apply.2 (Away.proj_adele _)

def ideles : (Full D)ˣ ≃* (Adeles F D)ˣ := Units.mapEquiv adeles.symm.toMulEquiv

theorem val_ideles (h) : adeles (ideles h).1 = h.1 := adeles.apply_symm_apply _
theorem eq_ideles {g : (Adeles F D)ˣ} {h} (e : adeles g.1 = Units.val h) : g = ideles h := Units.ext (adeles.injective (by rw [e, val_ideles]))
theorem ideles_central (z) : ideles (central z) = Units.map (algebraMap (Adele F) (Adeles F D)).toMonoidHom (Units.map scalars.symm.toMonoidHom z) := by
  refine (eq_ideles ?_).symm
  rw [Units.coe_map, Units.coe_map, val_central, ← scalars.apply_symm_apply z.1]
  conv_lhs => rw [scalars.apply_symm_apply]
  exact adeles_algebraMap _

theorem ideles_unitOf (δ) : ideles (Alg.unitOf FullAdeleRing δ) = Units.map (Adeles.of F D).toMonoidHom δ := (eq_ideles (adeles_of δ.1)).symm
theorem continuous_ideles : Continuous ideles := Units.continuous_map continuous_adeles

variable (P) in
def toPlace : GL (Fin n) ℚ_[p] ≃* GL (Fin n) (P.place.adicCompletion F) := Units.mapEquiv P.equiv.symm.mapMatrix.toMulEquiv

theorem toPlace_mem {k} : toPlace P k ∈ maximalCompact n P.place ↔ k ∈ integralGL ℚ_[p] := by
  have e (k i j) : (toPlace P k).1 i j ∈ P.place.adicCompletionIntegers F ↔ ‖k.1 i j‖ ≤ 1 := by
    rw [← SteinbergRankThree.norm_completionEquiv_symm P.emb P.norm_emb]; exact (Valued.toNormedField.norm_le_one_iff (x := P.equiv.symm (k.1 i j))).symm
  have l {k} (h : toPlace P k ∈ maximalCompact n P.place) : k.1 ∈ integralMat _ := fun i j => let ⟨x, h⟩ := h; (e ..).1 (h ▸ (x.1 i j).2)
  refine ⟨fun h => ⟨l h, l (k := k⁻¹) (map_inv (toPlace P) k ▸ inv_mem h)⟩, fun h => ?_⟩
  let f := (algebraMap (P.place.adicCompletionIntegers F) (P.place.adicCompletion F)).mapMatrix (m := Fin n)
  have inj : Function.Injective f := Matrix.map_injective Subtype.val_injective
  exact ⟨⟨.of fun i j => ⟨_, (e k i j).2 (h.1 i j)⟩, .of fun i j => ⟨_, (e k⁻¹ i j).2 (h.2 i j)⟩,
    inj ((map_mul f ..).trans ((toPlace P k).mul_inv.trans (map_one f).symm)), inj ((map_mul f ..).trans ((toPlace P k).inv_mul.trans (map_one f).symm))⟩, Units.ext rfl⟩

theorem exists_conj_splitting (ι : Splitting n P.place D) (b : P.full.Integral)
    (int : ∀ d, ∃ m, (∀ i j, Valued.v (m i j) ≤ 1) ∧ ι.emb m = SteinbergRankThree.Statement.adeleAt P.place 1 • Adeles.of F D (basisD D d)) :
    ∃ c ∈ integralGL ℚ_[p], ∀ k, ι.unit (toPlace P k) = ideles (P.full.gl (c * k * c⁻¹)) := by
  have a : P.full.IsAt P.place := P.isAt_split _
  let ψ := P.equiv.symm.mapMatrix (m := Fin n)
  have sc x : adeles (ι.emb (.scalar _ x)) = algebraMap _ _ (Scal.single ∅ P.place x) := by rw [ι.scalar]; exact adeles_algebraMap _
  obtain ⟨c, i, h : ∀ x, P.full.mat (adeles (ι.emb (ψ x))) = _⟩ := exists_conj_integral a b
    (P.full.mat.toNonUnitalRingHom.comp (adeles.toNonUnitalRingHom.comp (ι.emb.comp ψ.toNonUnitalRingHom))) (fun x => by
      show P.full.mat (adeles (ι.emb (ψ (.scalar _ x)))) = algebraMap _ _ x
      simpa [ψ, P.split_val] using congrArg P.full.mat (sc (P.equiv.symm x))) fun d => by
      obtain ⟨x, i, h⟩ := int d
      obtain ⟨x, rfl⟩ := ψ.surjective x
      refine ⟨x, fun x y => (SteinbergRankThree.norm_completionEquiv_symm P.emb P.norm_emb _).symm.trans_le (Valued.toNormedField.norm_le_one_iff.2 (i x y)),
        show P.full.mat (adeles (ι.emb (ψ x))) = _ from ?_⟩
      rw [h, Algebra.smul_def, ← ι.scalar, map_mul, sc, adeles_of]; simp [P.split_val]
  have z x : adeles (ι.emb x) = P.full.single (P.full.mat (adeles (ι.emb x))) := by
    rw [Split.single_mat, a.idem_eq, Algebra.smul_def, ← sc, ← map_mul, ← map_mul, map_one, one_mul]
  refine ⟨c, i, fun k => eq_ideles ?_⟩
  rw [show (ι.unit (toPlace P k)).1 = 1 + ι.emb (ψ (k.1 - 1)) by rw [map_sub ψ, map_one]; rfl, map_add, z, h, Split.val_gl]
  simp [mul_sub, sub_mul, -coe_units_inv, -map_mul]

theorem exists_form (f : Eigenform n F D) (st : f.IsSteinberg) : ∃ φ, IsForm (∑ i, f.α · i) φ ∧ φ 1 ≠ 0 := by
  obtain ⟨h, ne : f.φ _ ≠ 0⟩ := ideles.surjective.exists.1 (Function.ne_iff.1 f.ne_zero)
  have cont := f.continuous.comp continuous_ideles
  refine ⟨fun g => f.φ (ideles (g * h)), ⟨cont.comp (continuous_mul_const _), fun δ g => ?_, ⟨fun z g => ?_, fun {v} g k ram one => ?_⟩,
    (st.unsigned adeles adeles_algebraMap).mul_right h, ?_, ?_⟩, by simpa using ne⟩
  · rw [mul_assoc, map_mul, ideles_unitOf, f.left]
  · rw [mul_assoc, map_mul, ideles_central, f.central, st.central]; exact one_mul _
  · let j := (MulAut.conj h⁻¹).toMonoidHom.comp (Addr.unitAt (B := D) v (notMem_empty _))
    choose c e using fun k => st.character v (isEmpty_splitting ram) (ideles (j k)) <| adeles.injective <| by
      have : (j k).1 - 1 = h⁻¹.1 * Addr.single v (notMem_empty _) (k.1 - 1) * h.1 := by simp [j, Addr.val_unitAt, mul_add, add_mul, -map_sub]
      rw [Algebra.smul_def, map_mul, map_sub, map_one, val_ideles, adeles_algebraMap, this, Addr.mul_single, Addr.single_mul, ← Algebra.smul_def]
      exact (Addr.single_fin (notMem_empty v) _).symm.trans (by rw [Addr.fin_single])
    let χ : _ →* ℂ := ⟨⟨c, mul_right_cancel₀ ne (by simp [← e])⟩, fun a b => mul_right_cancel₀ ne <| show c _ * _ = c a * c b * _ by
      rw [← e, map_mul, map_mul, ← mul_assoc, e, e]; ring⟩
    have := closure_minimal (t := {k | f.φ (ideles (g * Addr.unitAt v (notMem_empty _) k * h)) = f.φ (ideles (g * h))}) (fun k mem => by
      have o : c k = 1 := congrArg Units.val (Abelianization.commutator_subset_ker χ.toHomUnits mem)
      simpa [o, j, mul_assoc] using e k (ideles (g * h))) (isClosed_eq (cont.comp (by fun_prop)) continuous_const) (Alg.mem_closure_commutator one)
    exact this
  · obtain ⟨N, pos, l⟩ := exists_level_subset (((continuous_ideles.comp (show Continuous (h⁻¹ * · * h) by fun_prop)).tendsto' 1 1 (by simp)).eventually f.level)
    refine ⟨N, pos, fun g k mem => ?_⟩
    have := l mem (adeles.injective ?_) (ideles (g * h))
    · simpa [mul_assoc] using this
    have e : withArch (K := F) 1 0 = (1, 0) := Prod.ext (map_one _) rfl
    rw [← e, map_mul, map_sub, adeles_algebraMap, Function.comp_apply, val_ideles, map_one, map_zero, ← Algebra.smul_def,
      show (h⁻¹ * k * h).1 - 1 = h⁻¹.1 * (k.1 - 1) * h.1 by simp [mul_sub, sub_mul], ← smul_mul_assoc, ← mul_smul_comm]
    erw [Addr.mem_finite.1 mem.1.1]; simp
  · filter_upwards [f.S.eventually_cofinite_notMem, eventually_all.2 fun d => f.integral (basisD D d), eventually_integral h]
    rintro _ o int hi p _ P rfl b
    refine HasTrace.mul_right (φ := fun g => f.φ (ideles g)) ?_ (hi p P rfl b)
    obtain ⟨c, i, e⟩ := exists_conj_splitting (f.ι _ o) b (int · o)
    have iso := SteinbergRankThree.norm_completionEquiv_symm P.emb P.norm_emb
    let ϖ : (P.place.adicCompletion F)ˣ := .mk0 p (NeZero.ne _)
    obtain ⟨ι, fin, k, card, sum⟩ := exists_cosets (ϖ := ϖ) (SteinbergRankThree.Forms.valuation_prime iso)
    have un (g) {k} (mem : k ∈ integralGL ℚ_[p]) : f.φ (ideles (g * P.full.gl k)) = f.φ (ideles g) := by
      rw [← f.unramified _ o (ideles g) _ (toPlace_mem.2 (mul_mem (mul_mem (inv_mem i) mem) i)), e, map_mul]; congr 4; group
    have s : heckeMatrix ϖ 1 = toPlace P (step p) := Units.ext <| by
      show _ = (step p).1.map P.equiv.symm
      simp [step, val_heckeMatrix, ϖ, apply_ite]
    refine ⟨un, ι, fin, fun j => ⟨c * (toPlace P).symm (k j), mul_mem i ((toPlace_mem (P := P)).1 (by simp))⟩, by rw [card, SteinbergRankThree.Forms.pnorm_eq iso], fun g => ?_⟩
    have := f.eigen _ o ϖ (SteinbergRankThree.Forms.valuation_prime iso) 1 le_rfl (Nat.le_add_left ..) (ideles g)
    rw [sum _ fun x k mem => by rw [map_mul, ← mul_assoc, f.unramified _ o _ k mem], show P.place.asIdeal.absNorm = p from SteinbergRankThree.Forms.pnorm_eq iso] at this
    refine (sum_congr rfl fun j _ => ?_).trans (this.trans (by simp [powersetCard_one]))
    conv_rhs => rw [← (toPlace P).apply_symm_apply (k j), s, ← map_mul, e, ← map_mul, map_mul P.full.gl, ← mul_assoc, un _ (inv_mem i), ← mul_assoc]

end SteinbergForms.Crossing
