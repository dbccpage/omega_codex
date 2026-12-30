import Gln.Reciprocity.FontaineMazur.Ground.Limit.DegreesAndSlopes
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Degree
import Gln.Reciprocity.FontaineMazur.Ground.Product.Defs

noncomputable section

open Filter Topology MetricLattice

namespace FontaineMazurTheory.Scales

open Bundle

variable {ι : Type} {c : Scales ι} {Λ Λ' : DepthSpace} {D : c.DepthLimit (fun _ => Λ) Λ'}
  {E F P : Bundle Λ} {E' F' P' : Bundle Λ'}

namespace BundleLimit

variable (A : c.BundleLimit D (fun _ => E) E') (S T : E.Sub) {δ : Λ'} {a : ℝ}

include A in
theorem dim_const : E'.dim = E.dim := A.dim_eq (.of_forall fun _ => rfl)

section

variable [c.IsBddBelow]

theorem hasLim_const : A.HasLim fun _ => S := .of_approx_degGE fun ε pos => by
  obtain ⟨m, m_pos, hm⟩ := IsBddBelow.exists_le (c := c)
  obtain ⟨T, fin, near⟩ := E.dense_finDeg.exists_dist_lt S pos
  refine ⟨-(|T.deg| / m), hm.mono fun i le => ⟨T, ⟨fin, ?_⟩, near.le⟩⟩
  have : |T.deg| / m * m ≤ |T.deg| / m * c.factor i := by gcongr
  linarith [div_mul_cancel₀ |T.deg| m_pos.ne', neg_abs_le T.deg]

def old : BoundedLatticeHom E.Sub E'.Sub where
  toFun S := A.limSub fun _ => S
  map_sup' S T := limSub_sup (A.hasLim_const S) (A.hasLim_const T)
  map_inf' S T := limSub_inf (A.hasLim_const S) (A.hasLim_const T)
  map_top' := limSub_top
  map_bot' := limSub_bot

theorem subLim_constLimit : A.SubLim (fun _ => S) (A.old S) := (A.hasLim_const S).subLim

@[simp] theorem val_constLimit : val (A.old S) = val S := (A.subLim_constLimit S).val_eq (.of_forall fun _ => rfl)

@[simp] theorem relVal_constLimit : relVal (A.old S) (A.old T) = relVal S T := by
  simp only [relVal, ← InfHomClass.map_inf, val_constLimit]

@[simp] theorem dist_constLimit : dist (A.old S) (A.old T) = dist S T := by simp [dist_eq_relVal_add_relVal]

theorem isometry_constLimit : Isometry A.old := .of_dist_eq fun S T => A.dist_constLimit S T

@[fun_prop] theorem continuous_constLimit : Continuous A.old := A.isometry_constLimit.continuous

@[simp] theorem constLimit_le_constLimit {S T : E.Sub} : A.old S ≤ A.old T ↔ S ≤ T := by
  simp only [← relVal_eq_zero_iff, relVal_constLimit]

@[simp] theorem constLimit_inj {S T : E.Sub} : A.old S = A.old T ↔ S = T := A.isometry_constLimit.injective.eq_iff

theorem subLim_constLimit_of_tendsto {S : ι → E.Sub} {T : E.Sub} (h : Tendsto S c.filter (𝓝 T)) :
    A.SubLim S (A.old T) :=
  (A.subLim_constLimit T).of_near (by simpa only [dist_comm] using tendsto_iff_dist_tendsto_zero.1 h)

instance : IsDimensionScalingReading A.old 1 := by constructor <;> simp

theorem constLimit_iSup {κ : Sort*} (S : κ → E.Sub) : A.old (⨆ k, S k) = ⨆ k, A.old (S k) := IsDimensionScalingReading.map_iSup A.old S

theorem constLimit_iInf {κ : Sort*} (S : κ → E.Sub) : A.old (⨅ k, S k) = ⨅ k, A.old (S k) := IsDimensionScalingReading.map_iInf A.old S

theorem best_constLimit {S : E.Sub} (h : S.FinDeg) : A.Best (fun _ => S) (A.old S) := by
  obtain ⟨m, m_pos, hm⟩ := IsBddBelow.exists_le (c := c)
  refine (A.subLim_constLimit S).best_of_forall_le (.of_forall fun _ => h) fun ε pos => ?_
  obtain ⟨t, nonneg, bound⟩ := exists_deg_le_add_dist S (mul_pos pos m_pos)
  refine ⟨t / m, hm.mono fun i le X hX => (bound X hX).trans ?_⟩
  calc _ = S.deg + (t / m * dist X S + ε) * m := by field_simp; ring
    _ ≤ _ := by gcongr

theorem degGE_constantLimit_of_one_le {S : E.Sub} (h : S.DegGE a) (le : a ≤ 0) (one : ∀ i, 1 ≤ c.factor i) :
    (A.old S).DegGE a :=
  (A.subLim_constLimit S).degGE (.of_forall fun i => ⟨h.1, by nlinarith [h.2, one i]⟩)

end

variable [c.IsFar]

include A in
theorem isNeutral_of_isFar : E'.IsNeutral := A.isNeutral_of_slopesVanish fun ε pos => by
  obtain ⟨C, le⟩ := E.exists_deg_le
  filter_upwards [eventually_le_of_tendsto_div (c.tendsto_const_div C) pos,
    eventually_ge_of_tendsto_div (c.tendsto_const_div (⊤ : E.Sub).deg) (neg_neg_of_pos pos)] with i h₁ h₂
  exact ⟨h₂, fun S h => (le S h).trans h₁⟩

theorem degGE_zero_copy : (A.old S).DegGE 0 :=
  E.dense_finDeg.induction (P := fun S => (A.old S).DegGE 0)
    (fun T h => (A.subLim_constLimit T).degGE_of_tendsto (.of_forall fun _ => ⟨h, le_rfl⟩) (c.tendsto_const_div _))
    ((E'.isClosed_degGE 0).preimage A.continuous_constLimit) S

@[simp] theorem finDeg_constLimit : (A.old S).FinDeg := (A.degGE_zero_copy S).finDeg

@[simp] theorem deg_constLimit : (A.old S).deg = 0 :=
  (A.isNeutral_of_isFar.deg_nonpos (A.finDeg_constLimit S)).antisymm (A.degGE_zero_copy S).le

theorem slopesLE_constLimit {S T : E.Sub} (le : T ≤ S) : SlopesLE Sub.deg (A.old T) (A.old S) 0 :=
  ⟨by simpa, by simp, by simp, fun h _ _ => by simpa using A.isNeutral_of_isFar.deg_nonpos h⟩

theorem slopesGE_constLimit {S T : E.Sub} (le : T ≤ S) : SlopesGE Sub.deg (A.old T) (A.old S) 0 :=
  ⟨by simpa, by simp, by simp, fun h _ _ => by simpa using A.isNeutral_of_isFar.deg_nonpos h⟩

theorem contact_constLimit (h : 0 ≤ δ) : contact δ (A.old S) (A.old T) = 0 :=
  have := A.isNeutral_of_isFar; contact_eq_zero_of_degGE h (A.degGE_zero_copy S) (A.degGE_zero_copy T)

theorem lengthMod_constLimit (h : 0 ≤ δ) : lengthMod δ (A.old S) (A.old T) = size δ * relVal S T := by
  rw [← A.relVal_constLimit]; exact (sub_eq_zero.1 (A.contact_constLimit S T h)).symm

theorem red_eq_red_const_sup (h : 0 ≤ δ) : (A.old S ⊔ A.old T).red δ = (A.old S).red δ ⊔ (A.old T).red δ :=
  (contact_eq_zero_iff_sup h).1 (A.contact_constLimit S T h)

theorem red_eq_red_const_inf (h : 0 ≤ δ) : (A.old S ⊓ A.old T).red δ = (A.old S).red δ ⊓ (A.old T).red δ :=
  (contact_eq_zero_iff_inf h).1 (A.contact_constLimit S T h)

theorem le_of_red_eq_red_const_le {S T : E.Sub} (h : 0 < δ) (le : (A.old S).red δ ≤ (A.old T).red δ) : S ≤ T := by
  have := A.lengthMod_constLimit S T h.le
  rw [lengthMod, relVal_eq_zero_iff.2 le] at this
  exact relVal_eq_zero_iff.1 ((mul_eq_zero.1 this.symm).resolve_left (size_pos h).ne')

end BundleLimit

variable [c.IsBddBelow] {A : c.BundleLimit D (fun _ => E) E'} {B : c.BundleLimit D (fun _ => F) F'}
  {C : c.BundleLimit D (fun _ => P) P'}

theorem EmbeddingLimit.constLimit_embedding_sub {e : Embedding E F} {e'} (h : c.EmbeddingLimit A B (fun _ => e) e')
    (S : E.Sub) : B.old (e.sub S) = e'.sub (A.old S) := (B.subLim_constLimit _).unique (h.sub (A.subLim_constLimit S))

theorem TensorLimit.constLimit_left_of_tensorLimit {t : Tensor E F P} {t'} (h : c.TensorLimit A B C (fun _ => t) t')
    (S : E.Sub) : C.old (t.left S) = t'.left (A.old S) := (C.subLim_constLimit _).unique (h.left (A.subLim_constLimit S))

theorem TensorLimit.constLimit_right_of_tensorLimit {t : Tensor E F P} {t'} (h : c.TensorLimit A B C (fun _ => t) t')
    (T : F.Sub) : C.old (t.right T) = t'.right (B.old T) :=
  (C.subLim_constLimit _).unique (h.right (B.subLim_constLimit T))

end FontaineMazurTheory.Scales
