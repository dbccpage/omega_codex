import Gln.GaussianModel.SteinbergForms.Legs.FarPoints.TranslateCoordinates
import Gln.GaussianModel.SteinbergForms.Legs.Values.CMCoordinateLimits

noncomputable section
namespace SteinbergForms.TrueCover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Filter Topology CM SteinbergForms.Legs

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] (C : TrueCover O) (x : CM.Special) (p : NeutralPattern O)

theorem along_ratio (g) : ∀ᶠ y in C.along x.emb, 1 ≤ modulus (x.idele y.2 * g) :=
  ((((tendsto_ends _ 1).congr one_mul).comp (tendsto_along x.emb)).snd.eventually (eventually_ratio_idele x g)).mono fun y h => by
    simpa only [map_inv x.idele, inv_inv] using h y.2⁻¹ (by simp)

variable [Claims O.W] [C.Large]

theorem act_val {s g B} (h : s = ∅ ∨ s = {column} ∧ B = 1) (f : g ∈ fits s) (γ t) : C.N.field (p.val (family O.W s g B γ t)) ∧
    ∀ z, C.N.act z (p.val (family O.W s g B γ t)) = p.val (family O.W s g B ((C.W.gal z)⁻¹ * γ) (t + C.Z.pos z)) :=
  let ⟨_, _, r⟩ := exists_regular_point O.W h f
  have a : AllPoints O (family O.W s g B) := fun a w => Claims.isPoint a w h f
  ⟨a.mem (r _) C γ t, a.act (r _) C γ t⟩

theorem tends_cmValue (l) : Tends (C.along x.emb) Prod.fst (fun y => p.val (far O.W (x.idele y.2) x.frame l)) (C.cmValue x p l) := by
  obtain ⟨R, r, on⟩ := (p.map (constants O.L).incl).exists_on
  obtain ⟨B, t⟩ := (isBox x p l C).exists_tends (C := C) (fun _ _ => (C.act_val p (.inl rfl) (by simp) _ _).1) (fun _ => Theta.Pattern.on_value _ on) r
    (fun _ _ => ((C.act_val p (.inl rfl) (by simp) _ _).2 _).trans (by simp [Legs.box])) (exists_tendsto_rk x p l C).choose_spec (exists_tendsto_list x p l C)
  refine Classical.epsilon_spec ⟨B, (t.comp (tendsto_along _)).congr_dist (tendsto_const_nhds.congr fun y => ?_)⟩
  rw [Function.comp, box_eq x p l y.2⁻¹ (by rfl)]; simp [CM.far]

theorem continuous_cmValue : Continuous (C.cmValue x p) := continuous_iff_continuousAt.2 fun l => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => by
  filter_upwards [((by fun_prop : Continuous fun k : CM.Label => (l.1⁻¹ * k.1, k.2 - l.2)).tendsto' l (1, 0) (by simp)).eventually (val_near p e)] with k h
  refine le_of_tendsto ((C.tends_cmValue x p k).tendsto_dist (C.tends_cmValue x p l) (C.along_le _)) ?_
  filter_upwards [C.along_ratio x l.1, C.along_ratio x k.1] with y a b
  simpa [mul_assoc, CM.far] using h _ x.frame l.2 a (by rwa [mul_assoc, mul_inv_cancel_left])

theorem act_cmValue {z} {u : Ideles.Idele x.K} (h : (z, (u : Ideles.Class x.K)) ∈ (C.W.artin x.emb).rel) (s g t) :
    (legs C.N).act (C.Z.real s, z * C.Z.real s) (C.cmValue x p (g, t)) = C.cmValue x p ((x.idele u)⁻¹ * g, t + s) := by
  have move : Tendsto (fun y => (z * y.1, y.2 * u⁻¹)) (C.along x.emb) (C.along x.emb) := .inf
    (tendsto_comap_iff.2 (((tendsto_mul_remote z 1).comp tendsto_comap).congr (by simp))) (tendsto_principal_principal.2 fun y m => by simpa using mul_mem h m)
  have := ((C.tends_cmValue x p (g, t)).comp move).act (C.Z.real s, z * C.Z.real s) (.of_forall fun _ => (C.act_val p (.inl rfl) (by simp) _ _).1)
  refine Tends.unique (C.along_le _) ?_ (C.tends_cmValue x p _)
  convert this using 2 with y y
  · simp [mul_assoc, ← C.Z.real_comm s y.1]
  · exact Eq.symm (((C.act_val p (.inl rfl) (by simp) _ _).2 _).trans (by simp [CM.far, mul_assoc]))

theorem exists_mixed : ∃ γ, C.Z.pos γ = 0 ∧ (∀ g ∈ fits {column}, ∀ T : C.Test, (∀ b, (T.label b).1 ∈ fits {column}) →
      Tendsto (fun t => T.countAt (mixed O.W (dilate t * g)) (γ * C.Z.real t)) atTop (𝓝 (C.cmCount .std g T))) ∧
    ∀ (p : NeutralPattern O) l, l.1 ∈ fits {column} → Tends atTop (γ * C.Z.real ·) (fun t => p.val (mixed O.W (dilate t) l)) (C.cmValue .std p l) := by
  refine C.exists_mixed_count.imp fun γ ⟨zero, h⟩ => ⟨zero, h, fun p l f =>
    .tends_of_ultralimit (((tendsto_mul_remote γ 1).comp (tendsto_real_remote _)).congr (by simp)) fun 𝒰 k le => ?_⟩
  obtain ⟨d, _, -, reg⟩ := CM.exists_regular O.W
  obtain ⟨𝒱, v⟩ := Ultrafilter.exists_le (C.along Special.std.emb)
  have eq t : dilate t = Special.std.idele (Ideles.realIdele M (-t)) := by rw [Special.idele_real, neg_neg]
  have ratio : ∀ᶠ t in atTop, 1 ≤ modulus (dilate t * l.1) :=
    ((Real.tendsto_exp_atTop.atTop_mul_const (modulus_pos l.1)).eventually_ge_atTop 1).mono fun t h => by
      rw [eq, map_mul, Special.modulus_idele]; simpa using h
  have far := (C.along_le _).mono_left v
  let X (y : C.Z × Ideles.Idele M) := CM.far O.W (Special.std.idele y.2) 1
  have a (T : C.Test) : Tendsto (fun y => T.countAt (X y) y.1) 𝒱 (𝓝 (C.cmCount .std 1 T)) := by simpa only [mul_one] using (C.tendsto_cmCount .std 1 T).mono_left v
  replace h := h 1 (one_mem _)
  simp only [mul_one] at h
  have s := sameType_ultralimit₂ (N := C.N) far k (x := fun y (_ : Unit) => X y l) (y := fun t _ => mixed O.W (dilate t) l)
    (fun T => ⟨_, a (T.relabel fun _ => l), (h (T.relabel fun _ => l) fun _ => f).mono_left le⟩) (fun _ => p)
    (fun _ => ((C.along_ratio .std l.1).filter_mono v).mono fun _ h => reg (.inl rfl) (by simp) h _ _ _)
    fun _ => (ratio.filter_mono le).mono fun t h => reg (.inr ⟨rfl, rfl⟩) (mul_mem (by rw [eq]; exact Special.idele_mem_fits ..) f) h _ _ _
  have e := Tends.ultralimit_eq_emb (A := fun y => p.val (X y l)) ((C.tends_cmValue .std p l).comp (e := id) v) far
  rw [e] at s
  exact (s.eq_of_mem () (SitedFieldEmbedding.range_self ..)).trans (SitedFieldEmbedding.transfer_apply ..)

end SteinbergForms.TrueCover
