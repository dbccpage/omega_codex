import Gln.GaussianModel.RationalPoints.SharpPoints.Sections
import Gln.GaussianModel.RationalPoints.SharpPoints.SpannedRepresentation
import Gln.GaussianModel.RationalPoints.Height.HilbertSpace

noncomputable section
namespace GaussianFoundations.Points
open Filter Topology Point
open scoped InnerProductSpace
variable {k : Type} [Field k] [Ground k] {L L' : Lin} [World L] [World L'] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L']

section
variable {K : Class L} {φ : PHom K L'} [φ.KeepsScalars k] {r : ℝ} {P Q : Point k L}

theorem ScalesHeights.inner (d : ScalesHeights φ r) (p : P.Over K) (q : Q.Over K) : ⟪(P.push φ).cls, (Q.push φ).cls⟫_ℂ = r * ⟪P.cls, Q.cls⟫_ℂ := by
  rw [inner_cls (d.bundle_push_line (p.mem _) p.bdl) (d.bundle_push_line (q.mem _) q.bdl), d.pairing (p.mem _) p.bdl (q.mem _) q.bdl, inner_cls p.bdl q.bdl]

theorem ScalesHeights.norm_sq (d : ScalesHeights φ r) (p : P.Over K) : ‖(P.push φ).cls‖ ^ 2 = r * ‖P.cls‖ ^ 2 := by
  simp only [← inner_self_eq_norm_sq (𝕜 := ℂ), d.inner p p]; exact Complex.re_ofReal_mul ..

theorem ScalesHeights.norm (d : ScalesHeights φ r) (p : P.Over K) : ‖(P.push φ).cls‖ = √r * ‖P.cls‖ := by simpa using congr(√$(d.norm_sq p))

theorem ScalesHeights.norm_sub (d : ScalesHeights φ r) (p : P.Over K) (q : Q.Over K) : ‖(P.push φ).cls - (Q.push φ).cls‖ = √r * ‖P.cls - Q.cls‖ := by
  have : ‖(P.push φ).cls - (Q.push φ).cls‖ ^ 2 = r * ‖P.cls - Q.cls‖ ^ 2 := by
    simp [norm_sub_sq (𝕜 := ℂ), d.norm_sq p, d.norm_sq q, d.inner p q]; ring
  simpa using congr(√$this)

end

namespace Flat
variable [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} (Λ : Flat c L') {P Q : Point k L'} {z u : Z.Seq}

abbrev move (z : Z.Seq) (P : Point k L') : Point k L' := P.push (Λ.tr z).toPHom

theorem dilates (z : Z.Seq) : ScalesHeights (Λ.tr z).toPHom (Z.exp z.lim) := ⟨fun g _ => Λ.K_perm g, fun g _ => Λ.tr_perm z g, Λ.bundle_translate₂ z, Λ.ht_tr z⟩

protected structure Continuous (P : Point k L') : Prop extends P.Over Λ.K where
  tendsto : Tendsto (fun z => (Λ.move z P).cls) (comap Flow.Seq.lim (𝓝 1)) (𝓝 P.cls)

variable (k) in
def H : Submodule ℂ (Height.Space k L') := spanned fun P : {P : Point k L' // Λ.Continuous P} => P.1.cls

instance : CompleteSpace (Λ.H k) := by unfold H; infer_instance

def cls (P : Point k L') : Λ.H k := (Λ.H k).orthogonalProjectionOnto P.cls

variable {Λ} in
theorem Continuous.cls_eq (h : Λ.Continuous P) : Λ.cls P = toSpanned (fun P : {P : Point k L' // Λ.Continuous P} => P.1.cls) ⟨P, h⟩ :=
  starProjection_spanned _ (Subtype.mk P h)

variable {Λ} in
theorem Continuous.coe_cls (h : Λ.Continuous P) : Λ.cls P = P.cls := congrArg Subtype.val h.cls_eq

theorem dense_range : Dense (Submodule.span ℂ (Set.range fun P : {P : Point k L' // Λ.Continuous P} => Λ.cls P.1) : Set (Λ.H k)) := by
  simp only [fun P : {P : Point k L' // Λ.Continuous P} => P.2.cls_eq]; exact dense_toSpanned _

theorem dense_cls : Dense (Submodule.span ℂ (Λ.cls '' {P : Point k L' | Λ.Continuous P}) : Set (Λ.H k)) := Set.image_eq_range .. ▸ Λ.dense_range

theorem inner_cls_coe (P : Point k L') (v : Λ.H k) : ⟪Λ.cls P, v⟫_ℂ = ⟪P.cls, v⟫_ℂ := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right ..

theorem inner_cls (p : Bdl (P line)) (q : Λ.Continuous Q) : ⟪Λ.cls P, Λ.cls Q⟫_ℂ = P.pairing Q := by
  rw [inner_cls_coe, q.coe_cls, Point.inner_cls p q.bdl]

theorem norm_cls (p : Λ.Continuous P) : ‖Λ.cls P‖ = ‖P.cls‖ := congrArg norm p.coe_cls
theorem cls_copy (p : Bdl (P line)) (g) : Λ.cls (P.copy g) = Λ.cls P := by rw [cls, Point.cls_copy p, cls]
theorem cls_smul (p : Bdl (P line)) (a : GaussianInt) : Λ.cls (a • P) = (a : ℂ) • Λ.cls P := by rw [cls, Point.cls_smul p, map_smul, cls]

theorem cls_add (p : Bdl (P line)) (q : Bdl (Q line)) (i : Indep (P line) (Q line)) : Λ.cls (P + Q) = Λ.cls P + Λ.cls Q := by
  rw [cls, Point.cls_add p q i, map_add]; rfl

variable [c.C.toClass.HasScalars k] [Λ.emb.KeepsScalars k]

theorem move_apply (p : P.Over Λ.K) (E : M k → Submodule k (ι → k)) : Λ.move z P E = Λ.tr z (P E) := push_apply _ (p.mem _)

theorem over_move (z) (p : P.Over Λ.K) : (Λ.move z P).Over Λ.K := by
  rw [over_iff, Λ.move_apply p]; exact ⟨Λ.K_tr z (p.mem _), Λ.bundle_translate₂ z (p.mem _) p.bdl⟩

theorem move_one (p : P.Over Λ.K) : Λ.move 1 P = P := Point.ext (by rw [Λ.move_apply p, Λ.tr_one (p.mem _)])

theorem move_move (z u) (p : P.Over Λ.K) : Λ.move u (Λ.move z P) = Λ.move (z * u) P :=
  Point.ext (by rw [Λ.move_apply (Λ.over_move z p), Λ.move_apply p, Λ.move_apply p, Λ.tr_tr _ _ (p.mem _)])

variable {Λ}

theorem Continuous.tendsto_at (h : Λ.Continuous P) (u : Z.Seq) :
    Tendsto (fun z => (Λ.move z P).cls) (comap Flow.Seq.lim (𝓝 u.lim)) (𝓝 (Λ.move u P).cls) := by
  have t : Tendsto (· * u⁻¹) (comap Flow.Seq.lim (𝓝 u.lim)) (comap Flow.Seq.lim (𝓝 1)) :=
    tendsto_comap_iff.2 (((continuous_mul_const u.lim⁻¹).tendsto' u.lim 1 (by simp)).comp tendsto_comap)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [← (Λ.dilates u).norm_sub (Λ.over_move _ h.1) h.1, Λ.move_move _ _ h.1] using
    (tendsto_iff_norm_sub_tendsto_zero.1 (h.tendsto.comp t)).const_mul √(Z.exp u.lim)

theorem Continuous.cls_congr (h : Λ.Continuous P) (e : z.lim = u.lim) : (Λ.move z P).cls = (Λ.move u P).cls :=
  tendsto_nhds_unique (tendsto_pure_nhds (fun z => (Λ.move z P).cls) z) ((h.tendsto_at u).mono_left (e ▸ (tendsto_pure_nhds Flow.Seq.lim z).le_comap))

theorem Continuous.move (h : Λ.Continuous P) (u) : Λ.Continuous (Λ.move u P) := ⟨Λ.over_move u h.1, by
  simp only [Λ.move_move _ _ h.1]
  exact (h.tendsto_at u).comp (tendsto_comap_iff.2 (((continuous_const_mul u.lim).tendsto' 1 _ (mul_one _)).comp tendsto_comap))⟩

variable (Λ)

variable (k) in
theorem exists_rep : ∃ R : UnitaryFlowRepresentation Z (Λ.H k), ∀ z {P}, Λ.Continuous P → Λ.cls (Λ.move z P) = √(Z.exp z.lim) • R.U z.lim (Λ.cls P) := by
  refine (exists_rep_of_spanning_family (Λ.dense_range (k := k)) (fun z P => ⟨_, P.2.move (.const z)⟩) (fun z P Q => ?_) (fun P => Subtype.ext (Λ.move_one P.2.1))
    (fun z u P => Subtype.ext (Λ.move_move _ _ P.2.1)) fun P => ?_).imp fun R h z P p => ?_
  · rw [Λ.inner_cls (P.2.move _).bdl (Q.2.move _), Λ.inner_cls P.2.bdl Q.2]; exact (Λ.dilates _).pairing (P.2.mem _) P.2.bdl (Q.2.mem _) Q.2.bdl
  · exact ((Λ.H k).orthogonalProjectionOnto.continuous.tendsto _).comp (P.2.tendsto.comp (tendsto_comap_iff (f := Flow.Seq.const).2 tendsto_id))
  · exact .trans (congrArg (Λ.H k).orthogonalProjectionOnto (p.cls_congr (u := .const z.lim) rfl)) (h z.lim ⟨P, p⟩)

variable (k) in
def rep : UnitaryFlowRepresentation Z (Λ.H k) := (Λ.exists_rep k).choose

theorem cls_move (z) (p : P.Over Λ.K) : Λ.cls (Λ.move z P) = √(Z.exp z.lim) • (Λ.rep k).U z.lim (Λ.cls P) := inner_ext Λ.dense_range fun ⟨Q, h⟩ => by
  obtain ⟨Q, q, rfl⟩ : ∃ R, Λ.Continuous R ∧ Λ.move z R = Q := ⟨_, h.move z⁻¹, by simp [Λ.move_move _ _ h.1, Λ.move_one h.1]⟩
  conv_rhs => rw [show Λ.cls (Λ.move z Q) = _ • (Λ.rep k).U _ _ from (Λ.exists_rep k).choose_spec z q]
  rw [inner_real_real, LinearIsometryEquiv.inner_map_map, Real.mul_self_sqrt (Z.exp_pos _).le, Λ.inner_cls p.bdl q, Λ.inner_cls (Λ.over_move z p).bdl (q.move z)]
  exact (Λ.dilates z).pairing (p.mem _) p.bdl (q.mem _) q.bdl

theorem pairing_move (z) (p : P.Over Λ.K) (q : Λ.Continuous Q) :
    (Λ.move z P).pairing Q = √(Z.exp z.lim) * ⟪(Λ.rep k).U z.lim (Λ.cls P), Λ.cls Q⟫_ℂ := by
  rw [← Λ.inner_cls (Λ.over_move z p).bdl q, Λ.cls_move z p, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]

theorem continuous_iff : Λ.Continuous P ↔ P.Over Λ.K ∧ P.cls ∈ Λ.H k := by
  refine ⟨fun h => ⟨h.1, h.coe_cls ▸ (Λ.cls P).2⟩, fun ⟨p, m⟩ => ⟨p, ?_⟩⟩
  have e : Λ.cls P = P.cls := Submodule.starProjection_eq_self_iff.2 m
  have h z : Λ.cls (Λ.move z P) = (Λ.move z P).cls := Submodule.starProjection_eq_self_iff.2 <| (Submodule.mem_iff_norm_starProjection ..).2 <| by
    change ‖Λ.cls _‖ = _
    rw [Λ.cls_move z p, (Λ.dilates z).norm p, ← e, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; rfl
  have t := ((continuous_subtype_val.comp (Z.continuous_exp.sqrt.smul ((Λ.rep k).continuous (Λ.cls P)))).tendsto (1 : Z.Seq).lim).comp
    (tendsto_comap (f := Flow.Seq.lim))
  simp only [Function.comp_def, Pi.smul_apply', ← Λ.cls_move _ p, h, Λ.move_one p, e] at t
  exact t

namespace Continuous
variable {Λ}

theorem copy (h : Λ.Continuous P) (g) : Λ.Continuous (P.copy g) := Λ.continuous_iff.2
  ⟨over_iff.2 (by simpa using ⟨Λ.K_perm g (h.mem _), h.bdl⟩), Point.cls_copy h.bdl g ▸ (Λ.continuous_iff.1 h).2⟩

theorem smul (h : Λ.Continuous P) (a : GaussianInt) : Λ.Continuous (a • P) :=
  Λ.continuous_iff.2 ⟨h.1.smul a, Point.cls_smul h.bdl a ▸ Submodule.smul_mem _ _ (Λ.continuous_iff.1 h).2⟩

theorem add (p : Λ.Continuous P) (q : Λ.Continuous Q) (i : Indep (P line) (Q line)) : Λ.Continuous (P + Q) :=
  Λ.continuous_iff.2 ⟨p.1.add q.1 (joint_of_indep i), Point.cls_add p.bdl q.bdl i ▸ add_mem (Λ.continuous_iff.1 p).2 (Λ.continuous_iff.1 q).2⟩

theorem comb {σ : Type} [Fintype σ] {P : σ → Point k L'} (h : ∀ j, Λ.Continuous (P j)) (d : OnDistinctSites P) (a) : Λ.Continuous (comb a P) :=
  Λ.continuous_iff.2 ⟨d.joint.comb_over (fun j => (h j).1) a,
    cls_comb (fun j => (h j).bdl) d a ▸ sum_mem fun j _ => Submodule.smul_mem _ _ (Λ.continuous_iff.1 (h j)).2⟩

end Continuous

theorem continuous_of_neutral (m : Λ.K (P line)) (n : Neutral (P line)) : Λ.Continuous P :=
  Λ.continuous_iff.2 ⟨over_iff.2 ⟨m, n.1⟩, cls_of_neutral n ▸ zero_mem _⟩

end Flat
end GaussianFoundations.Points
