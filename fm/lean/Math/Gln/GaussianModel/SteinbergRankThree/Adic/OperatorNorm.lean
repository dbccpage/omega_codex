import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.SmithForm
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.ArtinReesKrull
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Saturation
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CoefficientFields

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {s t : ℝ}

def Divisible (t : ℝ) (a : K.Map Unit Unit) : Prop := a.act (ball 0) ≤ ball t

namespace Divisible
variable {a b : K.Map Unit Unit}

theorem mono (h : Divisible t a) (l : s ≤ t) : Divisible s a := le_trans h (by gcongr)

theorem act_le (h : Divisible t a) (s) : a.act (ball s) ≤ ball (s + t) := by
  rw [act_ball, ← twist_ball]; exact (twist s).mono h

theorem zero : Divisible t (0 : K.Map Unit Unit) := fun _ h => by obtain ⟨x, -, rfl⟩ := (mem_act _).1 h; simp

theorem one : Divisible 0 (1 : K.Map Unit Unit) := by simp [Divisible]

theorem add (h : Divisible t a) (k : Divisible t b) : Divisible t (a + b) := (act_add_le ..).trans (sup_le h k)

theorem sub (h : Divisible t a) (k : Divisible t b) : Divisible t (a - b) := (act_sub_le ..).trans (sup_le h k)

theorem neg (h : Divisible t a) : Divisible t (-a) := by simpa using zero.sub h

theorem mul (h : Divisible s a) (k : Divisible t b) : Divisible (s + t) (a * b) := by
  rw [Divisible, show a * b = a.comp b from rfl, act_comp, add_comm]; exact (act_mono a k).trans (h.act_le t)

theorem perm (h : Divisible t a) (g) : Divisible t ((perm g).onMap a) := by
  simpa [move_act, Divisible] using (move g).mono h

theorem of_forall_lt (h : ∀ s < t, Divisible s a) : Divisible t a := le_ball_iff_lead.2 fun _ l =>
  let ⟨_, l, l'⟩ := exists_between l
  lead_eq_bot (h _ l') l

theorem eq_zero (h : ∀ t, Divisible t a) : a = 0 := by
  have : span (a.act (ball 0)) = ⊥ := span_eq_bot.2 (le_bot_iff.1 (le_of_forall_le_sup_ball (fun s => le_sup_of_le_right (h s)) (Within.of_le (h 0))))
  exact Lin.Map.ext fun x => mem_bot.1 (this.le (by simp))

end Divisible

variable (K) in
def boundedMaps : Subring (K.Map Unit Unit) where
  carrier := {a | ∃ t, Divisible t a}
  zero_mem' := ⟨0, .zero⟩
  one_mem' := ⟨0, .one⟩
  neg_mem' h := h.imp fun _ => .neg
  add_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, (h.mono inf_le_left).add (k.mono inf_le_right)⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.mul k⟩

variable (K) in
def Bop : Type := boundedMaps K

namespace Bop

instance instRing : Ring (Bop K) := inferInstanceAs (Ring (boundedMaps K))

def val : Bop K →+* K.Map Unit Unit := (boundedMaps K).subtype

def mk (a : K.Map Unit Unit) (h : ∃ t, Divisible t a) : Bop K := ⟨a, h⟩

variable {a b : Bop K}

@[simp] theorem val_mk (a : K.Map Unit Unit) (h) : val (mk a h) = a := rfl

@[ext] theorem ext (h : val a = val b) : a = b := Subtype.ext h

theorem exists_divisible (a : Bop K) : ∃ t, Divisible t (val a) := a.2

instance : SMul (Equiv.Perm Site) (Bop K) := ⟨fun g a => mk _ (a.exists_divisible.imp fun _ h => h.perm g)⟩

@[simp] theorem val_perm (g : Equiv.Perm Site) (a : Bop K) : val (g • a) = (perm g).onMap (val a) := rfl

instance : MulSemiringAction (Equiv.Perm Site) (Bop K) where
  one_smul := fun _ => ext (Lin.Map.graph_injective (by rw [val_perm, ← Hom.map_graph, perm_one]))
  mul_smul := fun _ _ _ => ext (Lin.Map.graph_injective (by simp only [val_perm, ← Hom.map_graph, perm_mul]))
  smul_zero _ := ext (by simp)
  smul_one _ := ext (by simp)
  smul_add _ _ _ := ext (by simp)
  smul_mul _ _ _ := ext (by simp)

protected def On (S : Set Site) (a : Bop K) : Prop := On S (val a).graph

def rank (a : Bop K) : ℝ := rk (val a).range

def lattice (a : Bop K) : K.Mod Unit := (val a).act (ball 0)

instance instNontrivial : Nontrivial (Bop K) := ⟨0, 1, fun e => by simpa using congr(rk (val $e).range)⟩

variable [Datum]

theorem one_lt : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt

theorem exists_rpow {r : ℝ} (p : 0 < r) : ∃ t : ℝ, (ℓ : ℝ) ^ (-t) = r :=
  ⟨-Real.logb ℓ r, by rw [neg_neg, Real.rpow_logb (one_pos.trans one_lt) one_lt.ne' p]⟩

instance : Norm (Bop K) := ⟨fun a => ⨅ t : {t // Divisible t (val a)}, (ℓ : ℝ) ^ (-t.1)⟩

theorem norm_le_iff : ‖a‖ ≤ (ℓ : ℝ) ^ (-t) ↔ Divisible t (val a) := by
  refine ⟨fun h => .of_forall_lt fun s l => ?_, fun h => ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; positivity⟩ (⟨t, h⟩ : {t // Divisible t (val a)})⟩
  have := nonempty_subtype.2 a.exists_divisible
  obtain ⟨u, k⟩ := exists_lt_of_ciInf_lt (h.trans_lt ((Real.rpow_lt_rpow_left_iff one_lt).2 (neg_lt_neg l)))
  exact u.2.mono (neg_lt_neg_iff.1 ((Real.rpow_lt_rpow_left_iff one_lt).1 k)).le

theorem norm_le_of_forall {r : ℝ} (p : 0 ≤ r) (h : ∀ t : ℝ, r < (ℓ : ℝ) ^ (-t) → Divisible t (val a)) : ‖a‖ ≤ r :=
  le_of_forall_gt_imp_ge_of_dense fun _ l => by obtain ⟨t, rfl⟩ := exists_rpow (p.trans_lt l); exact norm_le_iff.2 (h t l)

private theorem nonneg (a : Bop K) : 0 ≤ ‖a‖ := Real.iInf_nonneg fun _ => by positivity

private theorem add_le (a b : Bop K) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := norm_le_of_forall (le_max_of_le_left (nonneg a)) fun _ l =>
  (norm_le_iff.1 (max_le_iff.1 l.le).1).add (norm_le_iff.1 (max_le_iff.1 l.le).2)

private theorem neg_le (a : Bop K) : ‖-a‖ ≤ ‖a‖ := norm_le_of_forall (nonneg a) fun _ l => (norm_le_iff.1 l.le).neg

def groupNorm : AddGroupNorm (Bop K) where
  toFun := norm
  map_zero' := (norm_le_of_forall (a := (0 : Bop K)) le_rfl fun _ _ => .zero).antisymm (nonneg _)
  add_le' := fun a b => (add_le a b).trans (max_le_add_of_nonneg (nonneg a) (nonneg b))
  neg' := fun a => (neg_le a).antisymm (by simpa using neg_le (-a))
  eq_zero_of_map_eq_zero' := fun _ h => ext (Divisible.eq_zero fun _ => norm_le_iff.1 (h.trans_le (by positivity)))

instance : NormedRing (Bop K) where
  toRing := inferInstance
  toNorm := inferInstance
  toMetricSpace := groupNorm.toNormedAddCommGroup.toMetricSpace
  dist_eq := groupNorm.toNormedAddCommGroup.dist_eq
  norm_mul_le := fun a b => le_mul_of_forall_lt₀ fun _ l _ l' => by
    obtain ⟨⟨s, rfl⟩, t, rfl⟩ := And.intro (exists_rpow ((nonneg a).trans_lt l)) (exists_rpow ((nonneg b).trans_lt l'))
    rw [← Real.rpow_add (one_pos.trans one_lt), ← neg_add]
    exact norm_le_iff.2 ((norm_le_iff.1 l.le).mul (norm_le_iff.1 l'.le))

instance : NormOneClass (Bop K) := ⟨le_antisymm (by simpa using (norm_le_iff (a := (1 : Bop K))).2 .one) (one_le_norm_one _)⟩

instance : IsUltrametricDist (Bop K) := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm add_le

@[simp] theorem norm_perm (g : Equiv.Perm Site) (a : Bop K) : ‖g • a‖ = ‖a‖ := by
  have h (g : Equiv.Perm Site) (a : Bop K) : ‖g • a‖ ≤ ‖a‖ := norm_le_of_forall (nonneg a) fun _ l => (norm_le_iff.1 l.le).perm g
  exact (h g a).antisymm (by simpa using h g⁻¹ (g • a))

end Bop
end SteinbergRankThree
