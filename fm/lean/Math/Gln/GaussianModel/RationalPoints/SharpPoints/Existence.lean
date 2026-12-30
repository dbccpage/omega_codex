import Gln.GaussianModel.RationalPoints.SharpPoints.DiagonalLimits
import Gln.GaussianModel.RationalPoints.SharpPoints.Averaging

noncomputable section
namespace GaussianFoundations.Points.Flat
open Filter Topology Point
open scoped InnerProductSpace
variable {k : Type} [Field k] [Ground k] {L L' : Lin} [World L] [World L'] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L']
  [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} (Λ : Flat c L') [c.C.toClass.HasScalars k] [Λ.emb.KeepsScalars k]

theorem continuous_of_cls {P : Point k L'} {v : Λ.H k} (p : P.Over Λ.K) (e : P.cls = v) : Λ.Continuous P ∧ Λ.cls P = v :=
  have h := Λ.continuous_iff.2 ⟨p, e ▸ v.2⟩; ⟨h, Subtype.ext (h.coe_cls.trans e)⟩

variable (k) in
theorem spans : Spans Λ.K (Λ.rep k) (Λ.H k).subtypeₗᵢ where
  perm g _ := Λ.K_perm g
  move z P v p e := by
    obtain ⟨h, rfl⟩ := Λ.continuous_of_cls p e
    exact ⟨_, Λ.over_move (.const z) p, (h.move _).coe_cls.symm.trans (congrArg Subtype.val (Λ.cls_move _ p)), (Λ.dilates _).blur p.bdl (p.mem _)⟩
  dense := Λ.dense_cls.mono (Submodule.span_mono (Set.image_subset_iff.2 fun P p => ⟨P, p.1, p.coe_cls.symm⟩))

theorem exists_imitation {σ : Type} [Finite σ] {P : σ → Point k L'} (h : ∀ j, Λ.Continuous (P j)) : ∃ Q : σ → Point k L',
    (∀ j, (Q j).Sharp ∧ Λ.Continuous (Q j)) ∧ ∀ z j l, (Λ.move z (Q j)).pairing (Q l) = (Λ.move z (P j)).pairing (P l) := by
  choose r S o e b using fun n : ℕ => (eventually_all.2 fun j => (Λ.spans k).eventually (ε := 1 / (n + 1)) (h j).1 (h j).coe_cls.symm (by positivity)).exists
  have c n j := Λ.continuous_of_cls (o n j) (e n j)
  have norm n j : ‖(S n j).cls‖ = ‖(P j).cls‖ := by rw [← Λ.norm_cls (c n j).1, (c n j).2, LinearIsometryEquiv.norm_map, Λ.norm_cls (h j)]
  have s j := squeeze_zero (fun n => blur_nonneg (o n j).bdl) (b · j) tendsto_one_div_add_atTop_nhds_zero_nat
  have t j : Tendsto (fun n => (S n j).naive) atTop (𝓝 (‖(P j).cls‖ ^ 2)) := tendsto_sub_nhds_zero_iff.1 (by simpa only [blur, norm] using s j)
  obtain ⟨Q, q, -, le, f⟩ := Λ.exists_limits (fun j => (SharpSeq.of_norm (fun n => (o n j).bdl) (tendsto_const_nhds.congr fun n => (norm n j).symm) (s j)).regular (t j))
    fun j n => (o n j).mem _
  replace f z j l : (Λ.move z (Q j)).pairing (Q l) = (Λ.move z (P j)).pairing (P l) := f j l z _ <| by
    rw [← Point.inner_cls ((h j).move z).bdl (h l).bdl]
    refine ((((h j).tendsto_at z).comp tendsto_snd).inner tendsto_const_nhds).congr fun ⟨n, u⟩ => (Point.inner_cls ((h j).move u).bdl (h l).bdl).trans ?_
    have central : Commute Z.quarter u.lim := Z.real_comm ..
    rw [Λ.pairing_move u (h j).1 (h l), Λ.pairing_move u (o n j) (c n l).1, (c n j).2, (c n l).2, ← UnitaryFlowRepresentation.U_mul, central.pow_left, UnitaryFlowRepresentation.U_mul,
      LinearIsometryEquiv.inner_map_map]
  have self j : (Q j).pairing (Q j) = (P j).pairing (P j) := by simpa only [Λ.move_one (q j), Λ.move_one (h j).1] using f 1 j j
  refine ⟨Q, fun j => ⟨⟨(q j).bdl, (sub_nonpos.2 ?_).antisymm (blur_nonneg (q j).bdl)⟩, q j,
    tendsto_cls_of_pairing Λ.dilates ((Z.continuous_exp.tendsto' 1 1 Z.exp_one).comp tendsto_comap) ((q j).mem _) (q j).bdl ?_⟩, f⟩
  · rw [norm_cls_sq (q j).bdl, self, ← norm_cls_sq (h j).bdl]; exact le j _ (t j)
  · simpa only [f, self, Point.inner_cls, (h j).bdl, ((h j).move _).bdl] using (h j).tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := (P j).cls))

variable (k) in
theorem imitates : (Λ.rep k).Imitates fun P : {P : Point k L' // P.Sharp ∧ Λ.Continuous P} => Λ.cls P.1 := ⟨_, Λ.dense_cls, fun n u m => by
  choose P p e using m
  obtain ⟨Q, q, h⟩ := Λ.exists_imitation p
  refine ⟨fun j => ⟨Q j, q j⟩, fun z j l => ?_⟩
  have := h (.const z) j l
  rw [Λ.pairing_move _ (q j).2.1 (q l).2, Λ.pairing_move _ (p j).1 (p l), e, e] at this
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (sqrt_exp_pos z).ne') this⟩

theorem exists_sharp (d : (Λ.rep k).Discrete) (u : Λ.H k) : ∃ P : Point k L', P.Sharp ∧ Λ.Continuous P ∧ Λ.cls P = u := by
  obtain ⟨P, v, p, t, s, n⟩ := (Λ.spans k).exists_seq d.hasRecurrence_of_discrete u
  have c m := Λ.continuous_of_cls (p m).1 (p m).2
  obtain ⟨Q, q, old, le, h⟩ := Λ.exists_limits (l := atTop) (P := fun (j : Option ℕ) m => P (j.getD m)) (a := fun j => j.elim _ fun m => (P m).canonical)
    (Option.rec (s.regular n) fun m => regular_const (p m).1.bdl _) fun _ _ => (p _).1.mem _
  obtain ⟨a, b⟩ := sharp_of_inner (q none).bdl (tendsto_subtype_rng.1 t) (fun m => by
    have z : Tendsto (fun p : ℕ × Z.Seq => p.2.lim) (atTop ×ˢ comap Flow.Seq.lim (𝓝 1)) (𝓝 1) := tendsto_comap.comp tendsto_snd
    have := h none (some m) 1 _ ((((Z.continuous_exp.tendsto _).comp z).sqrt.ofReal.mul ((((Λ.rep k).continuous_uncurry.tendsto _).comp
      ((t.comp tendsto_fst).prodMk_nhds z)).inner (tendsto_const_nhds (x := v m)))).congr fun x => by
        rw [Λ.pairing_move _ (p _).1 (c _).1, (c _).2, (c _).2]; rfl)
    have one : (Λ.rep k).U 1 u = u := ((Λ.rep k).U 1).injective (by rw [← UnitaryFlowRepresentation.U_mul, mul_one])
    rw [Λ.move_one (q _), old (some m) (P m) fun _ => rfl, ← Point.inner_cls (q _).bdl (p m).1.bdl, (p m).2] at this
    simpa [one] using this) (le none _ n)
  exact ⟨_, a, Λ.continuous_of_cls (q none) b⟩

end GaussianFoundations.Points.Flat
