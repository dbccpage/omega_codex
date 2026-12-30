import Gln.GaussianModel.Ramanujan.Variety.Points.LargeDegrees
import Gln.GaussianModel.Ramanujan.Variety.Points.IntegralOverForms

noncomputable section
namespace RamanujanBound.Variety
open Filter Function
variable {k : Type} [CommRing k] {X Y : Variety k} {h : X.G} {ι : Type}

structure Ordinary (X : Variety k) (h : X.G) (t : ι → X.A) : Prop where
  bijective : Bijective fun n : ℤ => n • h
  mem (i : ι) : t i ∈ X.deg h
  finite : (MvPolynomial.aeval (R := k) t).Finite
  irr : X.irr.radical = (Ideal.span (.range t)).radical

theorem Ordinary.generated {t : ι → X.A} (H : X.Ordinary h t) : X.Generated h := .of_forms H.mem (Ideal.le_radical.trans H.irr.le)

theorem Ordinary.polarises {t : ι → X.A} (H : X.Ordinary h t) : X.Polarises h := by
  refine ⟨H.generated.ample fun x => H.bijective.2.forall.2 fun n => ⟨(-n).toNat, ?_⟩, fun {n a} pos ha => ?_⟩
  · convert H.generated.nsmul n.toNat x using 1
    match_scalars; omega
  have : SumsOf (MvPolynomial.aeval (R := k) t).toRingHom (Subtype.val (p := fun s => s.deg = 0 ∨ s.val ∈ Ideal.span (.range t))) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c => exact AddSubmonoid.subset_closure ⟨⟨⟨0, algebraMap k X.A c, SetLike.algebraMap_mem_graded ..⟩, .inl rfl⟩, by simp⟩
    | add p q a b => rw [map_add]; exact add_mem a b
    | mul_X p i _ =>
      rw [map_mul, ← X.O.sum_proj ((MvPolynomial.aeval t).toRingHom p), Finset.sum_mul]
      exact sum_mem fun g _ => AddSubmonoid.subset_closure ⟨⟨⟨g, _, X.O.proj_mem g (p.aeval t)⟩ * ⟨h, t i, H.mem i⟩,
        .inr (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))⟩, by simp⟩
  rw [H.irr]
  refine this.mem_radical (RingHom.Finite.to_isIntegral H.finite) (fun s m p e => Ideal.le_radical (s.2.resolve_left fun z => ?_)) ha
  exact absurd (H.bijective.1 (a₁ := m * n) (a₂ := 0) (by simpa [mul_smul] using e.symm.trans z)) (by positivity)

private theorem finite_sum_eq (ι : Type) [Fintype ι] (n : ℤ) : Finite {v : ι → ℕ // ∑ i, (v i : ℤ) = n} := by
  classical
  refine ((Set.finite_Iic fun _ => n.toNat).subset fun v (e : _ = n) i => ?_).to_subtype
  have := Finset.single_le_sum (f := fun i => (v i : ℤ)) (by simp) (Finset.mem_univ i)
  dsimp only
  omega

theorem Ordinary.projective [IsNoetherianRing k] [Finite ι] {t : ι → X.A} (H : X.Ordinary h t) : X.Projective := by
  have := Fintype.ofFinite ι
  refine ⟨‹_›, ?_, ?_, AddGroup.fg_of_surjective (f := zmultiplesHom _ h) H.bijective.2, h, H.polarises⟩
  · rw [← RingHom.finiteType_algebraMap, ← (MvPolynomial.aeval (R := k) t).comp_algebraMap]
    exact (RingHom.Finite.to_finiteType H.finite).comp (RingHom.finiteType_algebraMap.2 inferInstance)
  refine (sumsOf_algebraMap.eval₂ fun i => ⟨h, t i, H.mem i⟩).fg_deg H.finite (H.bijective.2.forall.2 fun n => ?_) 0
  have := finite_sum_eq ι n
  refine ⟨.span k (.range fun v : {v : ι → ℕ // ∑ i, (v i : ℤ) = n} => ∏ i, t i ^ v.1 i), Submodule.fg_span (Set.finite_range _), fun p e => ?_⟩
  simp only [Form.val_mul, Form.val_prod, Form.val_pow, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨p.2, H.bijective.1 (by simpa [Finset.sum_smul] using e)⟩, rfl⟩)

theorem Polarises.comap {k' : Type} [CommRing k'] {Y : Variety k'} (hh : X.Polarises h) (f : Map Y X) (int : f.ring.IsIntegral) (inj : Injective f.deg)
    (irr : X.irr.map f.ring ≤ Y.irr.radical) (ample : Y.Ample (f.deg h)) : Y.Polarises (f.deg h) := by
  refine ⟨ample, fun {n _} pos => f.sumsOf.mem_radical int fun s m p e => ?_⟩
  have e : s.deg = (m * n) • h := inj (by simpa [mul_smul] using e)
  exact Ideal.radical_le_radical_iff.2 irr (Ideal.map_radical_le _ (Ideal.mem_map_of_mem _ (hh.irrelevant (n := m * n) (by positivity) (e ▸ s.mem))))

theorem Map.finiteType_of [Algebra.FiniteType k X.A] (f : Map Y X) [f.Linear] (h : f.ring.FiniteType) : Algebra.FiniteType k Y.A := by
  rw [← RingHom.finiteType_algebraMap]
  convert h.comp (RingHom.finiteType_algebraMap.2 ‹_›)
  exact RingHom.ext fun c => (Map.Linear.commutes (f := f) c).symm

private theorem exists_fg [X.Projective] (f : Map Y X) [f.Linear] (inj : Injective f.deg) (g : Y.G) :
    ∃ V : Submodule k Y.A, V.FG ∧ ∀ s, (f.form s).deg = g → (f.form s).val ∈ V :=
  ⟨_, (X.fg_deg (invFun f.deg g)).map (AlgHom.toLinearMap ⟨f.ring, Map.Linear.commutes (f := f)⟩),
    fun s e => ⟨s.val, by simpa [← e, leftInverse_invFun inj _] using s.mem, rfl⟩⟩

theorem Projective.of_finite' [X.Projective] [AddGroup.FG Y.G] (f : Map Y X) [f.Linear] (fin : f.ring.Finite) (inj : Injective f.deg)
    (irr : X.irr.map f.ring ≤ Y.irr.radical) (ample : ∀ h, X.Polarises h → Y.Ample (f.deg h)) : Y.Projective :=
  have := Projective.noetherian X
  ⟨this, f.finiteType_of fin.to_finiteType, f.sumsOf.fg_deg fin (exists_fg f inj) 0, ‹_›,
    (exists_polarises (X := X)).elim fun h hh => ⟨_, hh.comap f fin.to_isIntegral inj irr (ample h hh)⟩⟩

theorem Projective.of_finite [X.Projective] (f : Map Y X) [f.Linear] (fin : f.ring.Finite) (bij : Bijective f.deg)
    (irr : X.irr.map f.ring ≤ Y.irr.radical) : Y.Projective :=
  have := AddGroup.fg_of_surjective bij.2
  .of_finite' f fin bij.1 irr fun _ hh => hh.ample.comap f bij.2

structure Map.RelProj (f : Map Y X) (w : Y.G →+ ℤ) (t : ι → Y.Form) : Prop where
  injective : Injective f.deg
  exact : Exact f.deg w
  surjective : Surjective w
  weight (i : ι) : w (t i).deg = 1
  finite : (MvPolynomial.eval₂Hom f.ring fun i => (t i).val).Finite
  irr : Y.irr.radical = (X.irr.map f.ring * Ideal.span (.range fun i => (t i).val)).radical

namespace Map.RelProj
variable {f : Map Y X} {w : Y.G →+ ℤ} {t : ι → Y.Form} (H : f.RelProj w t) {g : Y.G}
include H

theorem exists_notMem (y : Y.Point) : ∃ i, (t i).val ∉ y.ideal :=
  (irr_le_radical_span t).1 (Ideal.le_radical.trans (H.irr.le.trans (Ideal.radical_mono (Ideal.mul_le_inf.trans inf_le_right)))) y

theorem generated (hg : ∀ i, ∃ (n : ℕ) (h : X.G), X.Generated h ∧ g = n • (t i).deg + f.deg h) : Y.Generated g := fun y => by
  obtain ⟨i, hi⟩ := H.exists_notMem y
  obtain ⟨n, h, hh, rfl⟩ := hg i
  exact add_mem (y.cone.nsmul_mem ⟨_, (t i).mem, hi⟩ n) (hh.comap f y)

theorem ample (hg : ∀ i, ∃ (n : ℕ) (h : X.G), n ≠ 0 ∧ X.Ample h ∧ g = n • (t i).deg + f.deg h) : Y.Ample g := fun y l => by
  obtain ⟨i, hi⟩ := H.exists_notMem y
  obtain ⟨n, h, pos, hh, rfl⟩ := hg i
  obtain ⟨d, e⟩ := (H.exact (l - w l • (t i).deg)).1 (by simp [H.weight])
  filter_upwards [hh (f.pt y) d, eventually_ge_atTop (w l).natAbs] with m c le
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (a := w l + (m * n : ℕ)) (by have := Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero pos); omega)
  convert add_mem (y.cone.nsmul_mem ⟨_, (t i).mem, hi⟩ r) (f.mem_cone c) using 1
  rw [map_add, map_nsmul, e, ← natCast_zsmul _ r, ← hr]
  module

theorem eventually_ample [Finite ι] (hh : X.Ample h) (hg : 0 < w g) : ∀ᶠ n : ℕ in atTop, Y.Ample (g + n • f.deg h) := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hg.le
  choose d e using fun i => (H.exact (g - m • (t i).deg)).1 (by simp [H.weight, hm])
  filter_upwards [eventually_all.2 fun i => hh.eventually (d i)] with n a
  exact H.ample fun i => ⟨m, _, by omega, a i, by rw [map_add, map_nsmul, e]; abel⟩

theorem eventually_polarises [Finite ι] [X.Projective] (hh : X.Polarises h) (hg : 0 < w g) :
    ∀ᶠ n : ℕ in atTop, Y.Polarises (g + n • f.deg h) := by
  have := Fintype.ofFinite ι
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hg.le
  have : 0 < m := by omega
  choose d hd using fun i => (H.exact (g - m • (t i).deg)).1 (by simp [H.weight, hm])
  obtain ⟨c, hc⟩ := hh.cone_irrelevant d
  filter_upwards [H.eventually_ample hh.ample hg, eventually_gt_atTop c] with n ample l
  refine ⟨ample, fun {p _} _ => (f.sumsOf.eval₂ t).mem_radical H.finite.to_isIntegral fun ⟨s, v⟩ q _ e => ?_⟩
  simp only [Form.deg_mul, Form.deg_prod, Form.deg_pow, Map.form_deg] at e
  have sum : ∑ i, v i = q * (p * m) := by
    zify; simpa [H.exact.apply_apply_eq_zero, H.weight, hm] using congrArg w e
  have pos : 0 < ∑ i, v i := by rw [sum]; positivity
  have deg : m • s.deg = ∑ i, v i • d i + (n * ∑ i, v i) • h := H.injective <| by
    simp only [map_add, map_nsmul, map_sum, hd, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, smul_comm (v _) m, ← Finset.smul_sum, sum]
    linear_combination (norm := module) m • e
  have hs := Ideal.mem_radical_of_pow_mem (hc v _ (Nat.mul_lt_mul_of_pos_right l pos) _ (deg ▸ X.pow_mem s.mem m))
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero pos.ne'
  rw [H.irr, Ideal.radical_mul, Form.val_mul, Form.val_prod]
  exact ⟨Ideal.mul_mem_right _ _ (Ideal.map_radical_le _ (Ideal.mem_map_of_mem _ hs)), Ideal.le_radical <| Ideal.mul_mem_left _ _ <|
    Ideal.prod_mem _ (Finset.mem_univ i) (Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self i)) _ (Nat.pos_of_ne_zero hi))⟩

theorem projective [Finite ι] [X.Projective] [f.Linear] : Y.Projective := by
  have := Fintype.ofFinite ι
  have := Projective.noetherian X
  refine ⟨this, f.finiteType_of ?_, (f.sumsOf.eval₂ t).fg_deg H.finite (fun g => ?_) 0, ?_, ?_⟩
  · simpa using H.finite.to_finiteType.comp (RingHom.finiteType_algebraMap (A := X.A).2 inferInstance)
  · choose V fg hV using exists_fg f H.injective
    have := finite_sum_eq ι (w g)
    refine ⟨_, Submodule.fg_iSup _ fun v : {v : ι → ℕ // ∑ i, (v i : ℤ) = w g} =>
      (fg (g - (∏ i, t i ^ v.1 i).deg)).map (LinearMap.mulRight k (∏ i, t i ^ v.1 i).val), fun p e => ?_⟩
    exact Submodule.mem_iSup_of_mem ⟨p.2, by simpa [H.exact.apply_apply_eq_zero, H.weight] using congrArg w e⟩
      ⟨_, hV _ p.1 (eq_sub_of_add_eq e), rfl⟩
  · have := Module.Finite.iff_addGroup_fg.2 (inferInstance : AddGroup.FG X.G)
    exact Module.Finite.iff_addGroup_fg.1 (.of_exact (f := f.deg.toIntLinearMap) (g := w.toIntLinearMap) H.exact H.surjective)
  · obtain ⟨h, hh⟩ := Projective.exists_polarises (X := X)
    obtain ⟨g, e⟩ := H.surjective 1
    exact (H.eventually_polarises (g := g) hh (by omega)).exists.elim fun _ h => ⟨_, h⟩

end Map.RelProj
end RamanujanBound.Variety
