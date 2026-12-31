import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.PolydiscGrid
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.Generation
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Main
import Gln.GaussianModel.AllRanks.VarietyProperties.PolytopeFibres
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.Defs
import Gln.GaussianModel.Ramanujan.Automorphic.FundamentalDomain

noncomputable section
namespace FormsAsCovers.Blur.Periods
open Grand Grand.Toric 𝔸 Set Filter Topology NumberField Hodge Matrix
open Homog (IsStable integralSublattice)
open Chain (origin integral_origin)
open GaussianFoundations.Ideles (Place)
open RamanujanBound.Cusp (GA comp compArch)

variable {n : ℕ} [HasField n] [NeZero n] {c c' : Chain n} {v v' : Place (Fld n)} {g : GL (Fin n) 𝔸}

theorem zFin_smul (f : c.IsFixed) (m : g ∈ linearGL n) : (g • c).zFin v = c.zFin v := by
  have le {c : Chain n} {g} (f : c.IsFixed) (m : g ∈ linearGL n) : c.zFin v ≤ (g • c).zFin v := by
    obtain z | p := (c.zFin_nonneg v).eq_or_lt
    · exact z ▸ Chain.zFin_nonneg ..
    obtain ⟨z, e⟩ := of_zFin_pos p
    have same (a) : (g • c).fieldAnomaly a = c.fieldAnomaly a := by
      have one := f a⁻¹ ⟨g⁻¹ • origin n - origin n, by simp, by
        rw [← Test.mirror_apply_zero, map_sub, Test.sub_apply, Test.mirror_apply_zero, Test.mirror_apply_zero, Test.integral_act, integral_origin (NeZero.ne n)]; simp⟩
      have two : g⁻¹ * (multGL n a)⁻¹ = (multGL n a)⁻¹ * g⁻¹ := (Commute.inv_inv (mem_linearGL.1 m a)).eq
      simp only [Chain.val_apply, Exponent.val_act, smul_sub, map_sub, map_inv, Chain.G_origin, smul_smul] at one
      rw [Chain.fieldAnomaly, Chain.smul_G, Test.integral_act, integral_origin (NeZero.ne n), smul_smul, two, Chain.fieldAnomaly]; simp; linarith
    obtain ⟨a, m, ne, out⟩ : ∃ a ∈ v.asIdeal, a ≠ 0 ∧ ((g • c).prime ≠ v → a ∉ (g • c).prime.asIdeal) := by
      obtain e | ne := eq_or_ne (g • c).prime v
      · simpa [e] using (Submodule.ne_bot_iff _).1 v.ne_bot
      obtain ⟨a, m, o⟩ := SetLike.not_le_iff_exists.1 fun l => ne (IsDedekindDomain.HeightOneSpectrum.ext (v.isMaximal.eq_of_le (g • c).prime.isPrime.ne_top l).symm)
      exact ⟨a, m, fun z => o (z ▸ zero_mem _), fun _ => o⟩
    have := same (.mk0 a (by simpa))
    have neg : Real.log (FinitePlace.mk v (a : Fld n)) < 0 := Real.log_neg (FinitePlace.pos_iff.2 (by simpa)) ((FinitePlace.norm_lt_one_iff_mem (Fld n) v a).2 m)
    rw [f.fieldAnomaly_of_sharp z, (f.smul ‹g ∈ linearGL n›).fieldAnomaly_of_sharp (by simpa), e, Units.val_mk0, neg_inj] at this
    obtain e | ne := eq_or_ne (g • c).prime v
    · rw [e] at this; exact (mul_right_cancel₀ neg.ne this).ge
    · rw [show FinitePlace.mk (g • c).prime (a : Fld n) = 1 from (FinitePlace.norm_eq_one_iff_notMem (Fld n) _ a).2 (out ne), Real.log_one, mul_zero] at this
      exact absurd this (mul_neg_of_pos_of_neg p neg).ne'
  exact le_antisymm (by simpa using le (f.smul m) (inv_mem m)) (le f m)

variable (v) in
structure Parameter where
  a : (Fld n)ˣ
  small : ‖FinitePlace.embedding v a.1‖ < 1
  ϖ : Exponent n
  eq {c : Chain n} : c.IsFixed → c.val ϖ = -Real.log ‖FinitePlace.embedding v a.1‖ * (c.zFin v - c.z / fdeg n)

instance : Nonempty (Parameter v) := by
  obtain ⟨a, m, z⟩ := (Submodule.ne_bot_iff _).1 v.ne_bot
  have small := (FinitePlace.norm_lt_one_iff_mem (Fld n) v a).2 m
  obtain ⟨φ, h⟩ := Export.exists_fibre (n := n) {v} (a := fun _ => _) fun _ _ => neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) small.le)
  exact ⟨.mk0 a (by simpa), small, φ, fun f => by rw [← (h _ f).1, Finset.sum_singleton, Finset.sum_singleton, mul_sub]; rfl⟩

theorem Parameter.val_smul (p : Parameter v) (f : c.IsFixed) (m : g ∈ linearGL n) : c.val (g • p.ϖ) = c.val p.ϖ := by
  rw [← inv_inv g, ← Chain.smul_val, p.eq f, p.eq (f.smul (inv_mem m)), zFin_smul f (inv_mem m), Chain.smul_z]

theorem Parameter.of_pos (p : Parameter v) (f : c.IsFixed) (l : 0 < c.val p.ϖ) : 0 < c.zFin v ∧ c.fieldAnomaly p.a = c.val p.ϖ := by
  rw [p.eq f] at l ⊢
  have pos : 0 < c.zFin v := (div_nonneg c.z_nonneg (Nat.cast_nonneg _)).trans_lt
    (sub_pos.1 (pos_of_mul_pos_right l (neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) p.small.le))))
  obtain ⟨z, e⟩ := of_zFin_pos pos
  exact ⟨pos, by rw [f.fieldAnomaly_of_sharp z, e, z, FinitePlace.mk_apply]; ring⟩

variable (v v') in
def group : Subgroup (GL (Fin n) 𝔸) := (GeneralLinearGroup.det.ker ⊓ MonoidHom.ker compArch ⊓ ⨅ (w) (_ : w ≠ v ∧ w ≠ v'), (comp w).ker).map (resGL n)

theorem mem_group : g ∈ group v v' ↔ ∃ h : GA (frank n) (Fld n), (h.det = 1 ∧ compArch h = 1 ∧ ∀ w, w ≠ v → w ≠ v' → comp w h = 1) ∧ resGL n h = g := by
  simp [group, and_assoc, Subgroup.mem_iInf]

theorem of_mem_group (m : g ∈ group v v') : g ∈ linearGL n ∧ absDet g = 1 := by
  obtain ⟨h, ⟨e, -⟩, rfl⟩ := mem_group.1 m; exact ⟨restrictScalarsGL_mem .., by simp [e]⟩

theorem fmirror_dual (e : absDet g = 1) (φ : Test (Fin n) ℝ) : Test.realPartFourierTransform (inverseTransposeOverField g • φ) = g • Test.realPartFourierTransform φ := by simp [Test.fmirror_act, e]

variable (v g) in
def ActsAs (m : Matrix (Fin (frank n)) (Fin (frank n)) (v.adicCompletion (Fld n))) : Prop := ∀ ⦃Λ φ⦄, HasFactor v Λ φ → HasFactor v ((m *ᵥ ·) ⁻¹' Λ) (g⁻¹ • φ)

theorem exists_actsAs (ne : v ≠ v') {m m'} (d : det m = 1) (d' : det m' = 1) : ∃ g : group v v', ActsAs v g m ∧ ActsAs v' (inverseTransposeOverField g.1) m' := by
  have acts (v) (h : GA (frank n) (Fld n)) : ActsAs v (resGL n h) (comp v h).1 := fun Λ φ f => by simpa only [map_inv, image_inv] using f.act h⁻¹
  obtain ⟨A, rfl⟩ : ∃ A : Matrix.SpecialLinearGroup _ _, A.1 = m := ⟨⟨m, d⟩, rfl⟩
  obtain ⟨A', rfl⟩ : ∃ A : Matrix.SpecialLinearGroup _ _, A.1ᵀ = m' := ⟨⟨m'ᵀ, by simpa⟩, rfl⟩
  let s := RamanujanBound.Cusp.slAt v A * (RamanujanBound.Cusp.slAt v' A')⁻¹
  let h := s.toGL
  let k : GA (frank n) (Fld n) := ((isUnit_transpose _).2 h⁻¹.isUnit).unit
  refine ⟨⟨resGL n h, mem_group.2 ⟨h, ⟨by simp [h], by simp [h, s], fun w a b => by simp [h, s, a, b]⟩, rfl⟩⟩, by simpa [h, s, ne] using acts v h, ?_⟩
  have e : (comp v' k).1 = A'.1ᵀ := (show _ = (comp v' h⁻¹).1ᵀ from rfl).trans (by simp [h, s, ne.symm])
  exact restrictScalarsGL_dual (h := k) (g := h) rfl ▸ e ▸ acts v' k

theorem ActsAs.lam {m Λ} (A : ActsAs v g m) (h : HasLeg c v) (k : HasLeg (g • c) v) (l : IsLattice Λ) :
    lam v (g • c) Λ = lam v c ((m *ᵥ ·) ⁻¹' Λ) - c.G (g⁻¹ • origin n) := by
  obtain ⟨φ, z, f⟩ := l.exists_factor
  simpa [k.period_eq f, h.period_eq (A f), z] using period_act c g φ

theorem ActsAs.lam' {m Λ} (A : ActsAs v (inverseTransposeOverField g) m) (e : absDet g = 1) (h : HasLeg c.fieldMirror v) (k : HasLeg (g • c).fieldMirror v) (l : IsLattice Λ) :
    Hodge.lam v (g • c).fieldMirror Λ = Hodge.lam v c.fieldMirror ((m *ᵥ ·) ⁻¹' Λ) - c.G (g⁻¹ • Test.mirror (origin n)) := by
  obtain ⟨φ, z, f⟩ := l.exists_factor
  have eq {c : Chain n} (h : IsProper c) (φ) : c.G φ = period c φ + period c.fieldMirror (Test.realPartFourierTransform φ) + divisor c φ := by
    rw [h.G_eq, Chain.fmirror_eq, period_act]; simp [Test.twist_fmirror]
  have eq {c : Chain n} (h : IsProper c.fieldMirror) (φ) : period c.fieldMirror φ = c.G (Test.realPartFourierTransform φ) - period c (Test.realPartFourierTransform φ) - divisor c (Test.realPartFourierTransform φ) := by
    rw [← c.fieldMirror_G, eq h, c.fmirror_fmirror, IsProper.divisor_fmirror (c := c) (by simpa using h.isProper_fmirror)]; ring
  have one := eq k.1 φ
  have two := eq h.1 ((inverseTransposeOverField g)⁻¹ • φ)
  rw [k.period_eq f, period_act, Chain.smul_G, ← divisor_act _ g⁻¹, inv_smul_smul, Test.integral_realPartFourierTransform, z] at one
  rw [h.period_eq (A f), ← map_inv, fmirror_dual (by simp [e]), Test.act_apply, mulVec_zero, z] at two
  linarith

theorem preimage_smul {a : (Fld n)ˣ} (j : ℕ) (m : Matrix _ _ _) (B : Set (Vectors v)) :
    ((FinitePlace.embedding v a.1 ^ j • m) *ᵥ ·) ⁻¹' B = up a j ((m *ᵥ ·) ⁻¹' B) := by ext; simp [up, smul_mulVec, mulVec_smul]

theorem IsLeast.of_lam {a m o j s} (l : IsLeast (v := v) c' a 1 o) (h : HasLeg c v) (z : det m ≠ 0) (same : c'.fieldAnomaly a = c.fieldAnomaly a)
    (e : ∀ ⦃Λ⦄, IsLattice Λ → lam v c' Λ = lam v c (((FinitePlace.embedding v a.1 ^ j • m) *ᵥ ·) ⁻¹' Λ) - s) : IsLeast c a m o := by
  have std := isStable_cut (v := v) (m := 1) (by simp)
  have : (m *ᵥ ·) ⁻¹' integralSublattice (up a (frank n + 2) (cut 1)) ((1 : Matrix _ _ _) o) = integralSublattice (up a (frank n + 2) (cut m)) (m o) := by
    have (y : Vectors v) : (1 : Matrix _ _ _) o ⬝ᵥ y = y o := congrFun (one_mulVec y) o
    ext; simp only [integralSublattice, up, cut_eq (m := m), mem_preimage, mem_inter_iff, mem_ofPred_eq, mulVec_smul, this]; rfl
  rw [IsLeast, same, e std.1, e ((isStable_up std _).isStable_integralSublattice _).1, preimage_smul, preimage_smul, this, ← cut_eq, lam_up h (isStable_cut z),
    lam_up h ((isStable_up (isStable_cut z) _).isStable_integralSublattice _)] at l
  rw [IsLeast]; linarith

variable (n) in
def places : Set (Val (Exponent n)) := {G | ∃ c : Chain n, c.IsFixed ∧ -c.val = G}

variable (p : Parameter v) (p' : Parameter v')

def point : Point (places n) where
  ϖ := p.ϖ
  ϖ' := p'.ϖ.exponentFieldMirror
  C := {c : Chain n // c.IsFixed ∧ 0 < c.val p.ϖ ∧ 0 < c.val p'.ϖ.exponentFieldMirror}
  val c := -c.1.val
  neg c := ⟨neg_nonpos.2 c.2.2.1.le, neg_nonpos.2 c.2.2.2.le⟩
  all := by rintro _ ⟨c, f, rfl⟩ a b; exact ⟨⟨c, f, neg_neg_iff_pos.1 a, neg_neg_iff_pos.1 b⟩, rfl⟩

theorem point_val (c φ) : point p p' c φ = -c.1.val φ := rfl

theorem val_base (f : c.IsFixed) (m : g ∈ group v v') : c.val (g • p.ϖ) = c.val p.ϖ ∧ c.val (g • p'.ϖ.exponentFieldMirror) = c.val p'.ϖ.exponentFieldMirror :=
  have ⟨l, e⟩ := of_mem_group m
  ⟨p.val_smul f l, by simpa only [c.fieldMirror_val, Exponent.fmirror_act, absDet_inverseTransposeOverField, e, inv_one, one_smul, inverseTransposeOverField_inverseTransposeOverField] using p'.val_smul f.isFixed_fieldMirror (inverseTransposeOverField_mem l)⟩

instance : MulAction (group v v') (point p p').C where
  smul g c := ⟨g.1 • c.1, c.2.1.smul (of_mem_group g.2).1, by simpa only [Chain.smul_val, val_base p p' c.2.1 (inv_mem g.2)] using c.2.2⟩
  one_smul c := Subtype.ext (one_smul _ c.1)
  mul_smul g h c := Subtype.ext (mul_smul g.1 h.1 c.1)

theorem point_fixed : (point p p').Fixed (group v v') where
  val g c φ := congrArg Neg.neg ((c.1.smul_val g.1 (g.1 • φ)).trans (by rw [inv_smul_smul]))
  base g := by rintro _ ⟨c, f, rfl⟩; exact (val_base p p' f g.2).imp (congrArg Neg.neg) (congrArg Neg.neg)
  mem c := ⟨c.1, c.2.1, rfl⟩

variable {p p'}

theorem point_base (c : (point p p').C) : point p p' c (point p p').ϖ = -c.1.fieldAnomaly p.a ∧ point p p' c (point p p').ϖ' = -c.1.fieldMirror.fieldAnomaly p'.a :=
  ⟨congrArg Neg.neg (p.of_pos c.2.1 c.2.2.1).2.symm, congrArg Neg.neg ((p'.of_pos c.2.1.isFixed_fieldMirror (c.1.fieldMirror_val _ ▸ c.2.2.2)).2.trans (c.1.fieldMirror_val _)).symm⟩

theorem point_over (ne : v ≠ v') (c : (point p p').C) : Over c.1 v p.a ∧ Over c.1.fieldMirror v' p'.a := by
  obtain ⟨c, f, a, b⟩ := c
  rw [← c.fieldMirror_val] at b
  have ⟨h, k⟩ := hasLeg_of_ne f ne (p.of_pos f a).1 (p'.of_pos f.isFixed_fieldMirror b).1
  exact ⟨⟨h, a.trans_eq (p.of_pos f a).2.symm⟩, k, b.trans_eq (p'.of_pos f.isFixed_fieldMirror b).2.symm⟩

theorem point_anomaly (g : group v v') (c : (point p p').C) :
    (g • c).1.fieldAnomaly p.a = c.1.fieldAnomaly p.a ∧ (g • c).1.fieldMirror.fieldAnomaly p'.a = c.1.fieldMirror.fieldAnomaly p'.a := by
  have f := point_fixed p p'
  simpa only [f.val, point_base, neg_inj, eq_comm] using f.base g _ (f.mem (g • c))

theorem hull_pair {ι E : Type} [AddCommGroup E] [Finite ι] [Nonempty ι] (y y' : ι → E) (β : E) (G : Val E) :
    hull (fun i : ι × ι => y i.1 + y' i.2 - β) G = hull y G + hull y' G - G β := by
  obtain ⟨⟨i, e⟩, j, e'⟩ := And.intro (exists_hull y G) (exists_hull y' G)
  refine le_antisymm (ciSup_le fun i => ?_) (le_trans (by simp [e, e']) (le_hull _ (i, j) G))
  rw [map_sub, map_add]; gcongr <;> apply le_hull

theorem Leg.grid {o o' K N ε ε' z z'} (l : Leg v p.a o K N ε z) (l' : Leg v' p'.a o' K N ε' z') (ne : v ≠ v') (β : Exponent n) :
    Grid (Fin (frank n) × Fin (frank n)) (point p p') (2 * (frank n - 1)) (fun c => c.1.val β - lam v c.1 (cut 1) - lam v' c.1.fieldMirror (cut 1))
      (fun c => ε c.1 + ε' c.1.fieldMirror) (frank n * (K + 1)) N
      (fun (i : points o K × points o' K) c => c.1.val β - lam v c.1 (cut (disc v p.a o i.1 N)) - lam v' c.1.fieldMirror (cut (disc v' p'.a o' i.2 N))) (z + z'.exponentFieldMirror - β) := by
  have : Nonempty (Fin (frank n)) := ⟨o⟩
  have h (c) := (point_over (p := p) (p' := p') ne c).1
  have h' (c) := (point_over (p := p) (p' := p') ne c).2
  have val (c φ) (φ' : Exponent n) (χ) : point p p' c (φ + φ'.exponentFieldMirror - χ) = c.1.val χ - c.1.val φ - c.1.fieldMirror.val φ' := by
    rw [point_val, map_sub, map_add, c.1.fieldMirror_val]; ring
  have hv (y y' : Fin (frank n) → Exponent n) (c) : hull (fun i : _ × _ => y i.1 + (y' i.2).exponentFieldMirror - β) (point p p' c) =
      hull y (-c.1.val) + hull y' (-c.1.fieldMirror.val) + c.1.val β := by
    rw [hull_pair y fun i => (y' i).exponentFieldMirror]; simp only [hull, point_val, AddMonoidHom.neg_apply, c.1.fieldMirror_val, sub_neg_eq_add]
  have flat (y y' : Fin (frank n) → Exponent n) : IsFlat (2 * (frank n - 1)) (hull fun i : _ × _ => y i.1 + (y' i.2).exponentFieldMirror - β) := by
    convert (isFlat_hull (d := 2 * (frank n - 1)) y (fun i => (y' i).exponentFieldMirror) (by simp; omega)).affine zero_le_one (-β) using 1
    ext G; rw [hull_pair y fun i => (y' i).exponentFieldMirror]; simp [sub_eq_add_neg]
  have hB (c) : N * -c.1.fieldAnomaly p.a ≤ N * (point p p').B (point p p' c) ∧ N * -c.1.fieldMirror.fieldAnomaly p'.a ≤ N * (point p p').B (point p p' c) := by
    simp only [Point.B, point_base]; constructor <;> gcongr <;> simp
  refine ⟨fun i c => ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have := lam_disc p.small (h c) (of_mem_points i.1.2).1 N
    have := lam_disc p'.small (h' c) (of_mem_points i.2.2).1 N
    simp only [Point.e, point_base]; constructor <;> linarith
  · obtain ⟨⟨y, rfl, a⟩, y', rfl, b⟩ := And.intro (l.zoom 0 zero_mem_points) (l'.zoom 0 zero_mem_points)
    exact ⟨_, flat y y', le_hull (fun i : _ × _ => y i.1 + (y' i.2).exponentFieldMirror - β) (o, o'),
      fun c => le_trans (by rw [hv]; exact (congrArg _ (by ring)).trans_le (abs_add_le ..)) (add_le_add (a _ (h c)).1 (b _ (h' c)).1)⟩
  · obtain ⟨⟨y, rfl, a⟩, y', rfl, b⟩ := And.intro (l.frame _ i.1.2) (l'.frame _ i.2.2)
    exact ⟨_, flat y y', le_hull (fun i : _ × _ => y i.1 + (y' i.2).exponentFieldMirror - β) (o, o'),
      fun c => le_trans (by rw [hv]; exact (congrArg _ (by ring)).trans_le (abs_add_le ..)) (add_le_add (a _ (h c)) (b _ (h' c)))⟩
  · obtain ⟨⟨ℓ, a⟩, ℓ', b⟩ := And.intro (l.peak _ i.1.2) (l'.peak _ i.2.2)
    refine ⟨ℓ + ℓ'.exponentFieldMirror - (frank n * (K + 1)) • β, fun c => ?_⟩
    obtain ⟨⟨a₁, a₂, a₃⟩, b₁, b₂, b₃⟩ := And.intro (a _ (h c)) (b _ (h' c))
    simp only [val, map_nsmul, nsmul_eq_mul]
    refine ⟨by linarith only [a₁, b₁], fun j ne => ?_, ?_⟩
    · have pos := (frank n * (K + 1)).cast_nonneg (α := ℝ)
      obtain ne | ne := not_and_or.1 (mt Prod.ext_iff.2 ne)
      · linarith only [a₂ _ j.1.2 (mt Subtype.ext ne), b₁, hB c, mul_le_mul_of_nonneg_left (lam_disc p'.small (h' c) (of_mem_points j.2.2).1 N).1 pos]
      · linarith only [b₂ _ j.2.2 (mt Subtype.ext ne), a₁, hB c, mul_le_mul_of_nonneg_left (lam_disc p.small (h c) (of_mem_points j.1.2).1 N).1 pos]
    obtain a | a := a₃
    · exact b₃.imp (fun b => by linarith only [a, b]) fun b => by linarith only [b, l.le _ i.1.2 _ (h c), hB c]
    · exact .inr (by linarith only [a, l'.le _ i.2.2 _ (h' c), hB c])
  · obtain ⟨⟨y, rfl, a⟩, y', rfl, b⟩ := And.intro (l.zoom _ i.1.2) (l'.zoom _ i.2.2)
    refine ⟨fun i => y i.1 + (y' i.2).exponentFieldMirror - β, (o, o'), rfl, fun c => ?_⟩
    obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := And.intro (a _ (h c)) (b _ (h' c))
    refine ⟨le_trans (by rw [hv]; exact (congrArg _ (by ring)).trans_le (abs_add_le ..)) (add_le_add a₁ b₁), fun j ne => ?_⟩
    have := And.intro (le_hull y j.1 (-c.1.val)) (le_hull y' j.2 (-c.1.fieldMirror.val))
    simp only [val, AddMonoidHom.neg_apply] at this ⊢
    obtain ne | ne := not_and_or.1 (mt Prod.ext_iff.2 ne)
    · linarith only [a₂ _ ne, abs_le.1 b₁, this, hB c, lam_disc p'.small (h' c) (of_mem_points i.2.2).1 N]
    · linarith only [b₂ _ ne, abs_le.1 a₁, this, hB c, lam_disc p.small (h c) (of_mem_points i.1.2).1 N]

theorem fmirror_bell : Test.realPartFourierTransform (bell n) = bell n := by simpa using fmirror_widen_bell (n := n) one_pos

theorem eventually_error_le (ne : v ≠ v') (g : group v v') {C : ℕ} (pos : 0 < C) {δ : ℝ} (pδ : 0 < δ) : ∀ᶠ ρ in 𝓝[>] 0, ∀ c : (point p p').C,
    C * (c.1.fieldAnomaly p.a + gaussianMass (whole c.1) ρ) + C * (c.1.fieldMirror.fieldAnomaly p'.a + gaussianMass (whole c.1.fieldMirror) ρ) ≤
      δ * divisor (g • c).1 (bell n) + C * (point p p').e (g • c) := by
  have q : 0 < δ / 2 / C := by positivity
  filter_upwards [eventually_heat_le_mul_divisor g.1⁻¹ q, eventually_heat_le_mul_divisor (inverseTransposeOverField g.1⁻¹) q] with ρ a b c
  have h := (point_over ne c).1.toIsProper
  have f := point_fixed p p'
  have e : (point p p').e (g • c) = (point p p').e c := by simp only [Point.e, ← f.val g c, f.base g _ (f.mem _)]
  grw [a _ h, b _ h.isProper_fmirror, h.divisor_fmirror, fmirror_dual (of_mem_group (inv_mem g.2)).2, fmirror_bell, ← divisor_act c.1 g.1, smul_inv_smul, e]
  simp only [Point.e, point_base, show (g • c).1 = g.1 • c.1 from rfl]
  exact le_of_eq (by field_simp; ring)

variable (p p')

def models (two : 2 ≤ frank n) (ne : v ≠ v') (good : (latticeDenominator n : 𝓞 (Fld n)) ∉ v.asIdeal) (good' : (latticeDenominator n : 𝓞 (Fld n)) ∉ v'.asIdeal) :
    Models (Fin (frank n) × Fin (frank n)) (group v v') (point p p') (2 * (frank n - 1)) where
  lam c := divisor c.1 (bell n)
  h c := divisor c.1 (bell n)
  nonneg _ := isTheta_bell.divisor_nonneg _
  θ := 0
  eq := by simp
  chart c := ((exists_isLeast (m := 1) p.small (point_over ne c).1 (by simp)).choose, (exists_isLeast (m := 1) p'.small (point_over ne c).2 (by simp)).choose)
  twist g := {τ | ∃ j : ℕ, (τ + j • (p.ϖ + p'.ϖ.exponentFieldMirror)).val = g.1⁻¹ • bell n - bell n}
  grid L := by
    obtain ⟨K, big⟩ := exists_nat_ge (|L| * (frank n + 1) ^ (2 * (frank n - 1) - 1))
    obtain ⟨C, pC, leg, leg'⟩ := ((eventually_gt_atTop 0).and ((exists_leg good p.small K).and (exists_leg good' p'.small K))).exists
    refine ⟨frank n * (K + 1), C, frank n, by omega, fun ⟨o, o'⟩ => ⟨points o K × points o' K, inferInstance, ⟨⟨0, zero_mem_points⟩, 0, zero_mem_points⟩, ?_, ?_⟩⟩
    · rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_points, card_points, ← pow_add,
        show frank n - 1 + (frank n - 1) = 2 * (frank n - 1) - 1 + 1 by omega, pow_succ']
      calc _ ≤ |L| * ((frank n + 1) * (K + 1)) ^ (2 * (frank n - 1) - 1) := by gcongr; exacts [le_abs_self L, by push_cast; linarith [K.cast_nonneg (α := ℝ)]]
        _ ≤ _ := by rw [mul_pow, ← mul_assoc]; push_cast; gcongr; linarith
    rintro _ ⟨N, rfl⟩ δ pδ
    have det {v : Place (Fld n)} {o} (a : (Fld n)ˣ) (e : points o K) : (FinitePlace.embedding v a.1 ^ ((frank n - 1) * N) • disc v a o e (frank n * N)).det = 1 := by
      rw [det_smul, det_disc (of_mem_points e.2).1, Fintype.card_fin, ← pow_mul, mul_assoc, mul_comm N, mul_inv_cancel₀ (pow_ne_zero _ (embedding_ne v a))]
    choose g acts acts' using fun i : points o K × points o' K => exists_actsAs ne (det p.a i.1) (det p'.a i.2)
    obtain ⟨ρ, pρ, err, errs⟩ := (eventually_mem_nhdsWithin.and ((eventually_error_le (p := p) (p' := p') ne 1 pC pδ).and
      (eventually_all.2 fun i => eventually_error_le (p := p) (p' := p') ne (g i) pC pδ))).exists
    obtain ⟨⟨z, l⟩, z', l'⟩ := And.intro (leg o (frank n * N) ρ pρ) (leg' o' (frank n * N) ρ pρ)
    obtain ⟨β, eβ⟩ := exists_val (bell n)
    have one (i) := (of_mem_group (inv_mem (g i).2)).2
    let τ (i) : Exponent n := ⟨(g i).1⁻¹ • bell n - bell n, by simp, by
      rw [← Test.mirror_apply_zero, map_sub, Test.mirror_act, one]; simp⟩ - ((frank n - 1) * N) • (p.ϖ + p'.ϖ.exponentFieldMirror)
    have f : HasFactor v (cut 1) (bell n) := by simpa [cut_one] using hasFactor_bell good one_ne_zero
    have f' : HasFactor v' (cut 1) (bell n) := by simpa [cut_one] using hasFactor_bell good' one_ne_zero
    have h (c) := (point_over (p := p) (p' := p') ne c).1
    have h' (c) := (point_over (p := p) (p' := p') ne c).2
    have eq (i) (c : (point p p').C) : divisor (g i • c).1 (bell n) + point p p' c (τ i) =
        c.1.val β - lam v c.1 (cut (disc v p.a o i.1 (frank n * N))) - lam v' c.1.fieldMirror (cut (disc v' p'.a o' i.2 (frank n * N))) := by
      have := (h c).order_eq (h' c).1 (acts i f) (by simpa only [Test.fmirror_act, one, one_smul, fmirror_bell, map_inv inverseTransposeOverField] using acts' i f')
      rw [preimage_smul, preimage_smul, ← cut_eq, ← cut_eq, lam_up (h c).1 (isStable_cut (det_disc_ne (of_mem_points i.1.2).1)),
        lam_up (h' c).1 (isStable_cut (det_disc_ne (of_mem_points i.2.2).1)), ← divisor_act c.1 (g i).1, smul_inv_smul, Test.integral_act, one] at this
      have b := point_base c
      change point p p' c p.ϖ = _ ∧ point p p' c p'.ϖ.exponentFieldMirror = _ at b
      rw [map_sub, map_nsmul, map_add, b.1, b.2, point_val, eβ, Chain.val_apply, map_sub, this, show (g i • c).1 = (g i).1 • c.1 from rfl]
      simp; ring
    refine ⟨g, τ, z + z'.exponentFieldMirror - β, _, fun i => ⟨(frank n - 1) * N, by simp only [τ, sub_add_cancel]⟩, ?_, by simpa only [one_smul] using err, errs, fun i c e => ?_⟩
    · simp only [eq]
      convert l.grid l' ne β using 2 with c
      rw [eβ, (h c).order_eq (h' c).1 f (Λ' := cut 1) (by rwa [fmirror_bell])]; simp; ring
    obtain ⟨e, e'⟩ := Prod.mk.inj e
    have a := l.chart _ i.1.2 _ (h c) <| IsLeast.of_lam (e ▸ Exists.choose_spec _) (h c).1 (det_disc_ne (of_mem_points i.1.2).1)
      (point_anomaly (g i) c).1 fun _ => (acts i).lam (h c).1 (h (g i • c)).1
    have b := l'.chart _ i.2.2 _ (h' c) <| IsLeast.of_lam (e' ▸ Exists.choose_spec _) (h' c).1 (det_disc_ne (of_mem_points i.2.2).1)
      (point_anomaly (g i) c).2 fun _ => (acts' i).lam' (of_mem_group (g i).2).2 (h' c).1 (h' (g i • c)).1
    rw [eq, point_val, map_sub, map_add, ← c.1.fieldMirror_val]; linarith only [a, b]

end FormsAsCovers.Blur.Periods
