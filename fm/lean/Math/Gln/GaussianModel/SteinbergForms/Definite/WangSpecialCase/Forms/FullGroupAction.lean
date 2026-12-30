import Gln.GaussianModel.SteinbergForms.Definite.Forms.Main
noncomputable section
namespace SteinbergForms.Definite.Wang.Signs
open GaussianFoundations.Ideles Filter Topology MeasureTheory Crossing IsLattice ComplexConjugate Forms Module
variable [Datum] {U : Wide} {e f : LeafGroup → ℝ} {φ ψ : auto} {h k : (Full D)ˣ} {V : Subgroup (Full D)ˣ} {a : Place F → ℂ}

theorem shift_mul (g h φ) : shift (g * h) φ = shift g (shift h φ) := by rw [map_mul]; rfl
@[simp] theorem shift_central (z φ) : shift (central z) φ = φ := Subtype.ext (funext fun g => by rw [shift_apply, ← (commute_central z g).eq, φ.2.3])

theorem continuous_flat (φ : auto) : Continuous fun x : Flat => φ.1 x := φ.2.1.comp continuous_subtype_val
theorem periodic_flat (φ : auto) : Periodic Flat.of (φ.1 ·) := fun _ _ => φ.2.2 ..

def dot : auto →ₗ⋆[ℂ] auto →ₗ[ℂ] ℂ :=
  have i (φ ψ : auto) : Integrable (fun x : Flat => conj (φ.1 x) * ψ.1 x) (prob Flat.of) := integrable_prob ((continuous_flat φ).star.mul (continuous_flat ψ))
  .mk₂'ₛₗ _ _ (fun φ ψ => ∫ x, conj (φ.1 x.1) * ψ.1 x.1 ∂prob Flat.of) (by simp [add_mul, integral_add, i]) (by simp [mul_assoc, integral_const_mul])
    (by simp [mul_add, integral_add, i]) fun c => by simp [mul_left_comm _ c, integral_const_mul]

theorem dot_apply (φ ψ) : dot φ ψ = ∫ x, conj (φ.1 x.1) * ψ.1 x.1 ∂prob Flat.of := rfl
theorem conj_dot (φ ψ) : conj (dot φ ψ) = dot ψ φ := by simp only [dot_apply, ← integral_conj, map_mul, Complex.conj_conj, mul_comm]

theorem dot_shift (h φ ψ) : dot (shift h φ) ψ = dot φ (shift h⁻¹ ψ) := by
  suffices ∀ ψ, dot (shift h φ) (shift h ψ) = dot φ ψ by simpa [← shift_mul] using this (shift h⁻¹ ψ)
  obtain ⟨x, e⟩ := Flat.exists_eq h
  exact fun ψ => e ▸ Periodic.integral_mul_right (f := fun x : Flat => conj (φ.1 x) * ψ.1 x) (fun γ x => congrArg₂ (conj · * ·) (periodic_flat φ γ x) (periodic_flat ψ γ x)) x

theorem shift_dot (h φ ψ) : dot φ (shift h ψ) = dot (shift h⁻¹ φ) ψ := by rw [dot_shift, inv_inv]

theorem eq_zero_of_dot (z : dot φ φ = 0) : φ = 0 := Subtype.ext <| funext fun h =>
  let ⟨x, e⟩ := Flat.exists_eq h
  .trans (by simpa using congr(($e φ).1 1)) (eq_zero_of_mean (continuous_flat φ) (periodic_flat φ) z x)

open Classical in
def op (e : LeafGroup → ℝ) : End ℂ auto := if i : Integrable e then
  ⟨⟨fun φ => ⟨act e φ, φ.2.act i⟩, fun φ ψ => Subtype.ext <| funext fun x => by simpa [act, mul_add] using integral_add (φ.2.integrable i x) (ψ.2.integrable i x)⟩,
    fun c _ => Subtype.ext (funext fun _ => by simp [act, mul_left_comm _ c, integral_const_mul])⟩ else 0

theorem val_op (i : Integrable e) (φ) : (op e φ).1 = act e φ := by rw [op, dite_eq_left i]; rfl

theorem integrable_both (i : Integrable e) (φ ψ : auto) :
    Integrable (fun x : Flat × NormOneGroup D FullAdeleRing => e (Full.toGc x.2) * (conj (φ.1 x.1) * ψ.1 (x.1.1 * x.2.1))) ((prob Flat.of).prod volume) :=
  let ⟨_, a⟩ := φ.2.bounded; let ⟨_, b⟩ := ψ.2.bounded
  (((integrable_toGc i).ofReal (𝕜 := ℂ)).comp_snd (prob Flat.of)).mul_bdd (((continuous_flat φ).comp continuous_fst).star.mul
    (ψ.2.1.comp (continuous_subtype_val.fst'.mul continuous_subtype_val.snd'))).aestronglyMeasurable (.of_forall fun _ => norm_mul_le_of_le ((norm_star _).trans_le (a _)) (b _))

theorem dot_op (i : Integrable e) (φ ψ) : dot φ (op e ψ) = ∫ g : NormOneGroup D FullAdeleRing, e (Full.toGc g) * dot φ (shift g.1 ψ) := by
  simp only [dot_apply, val_op i, act, ← integral_const_mul, mul_left_comm (conj _), shift_apply]
  exact integral_integral_swap (integrable_both i φ ψ)

theorem dot_flip (i : Integrable e) (φ ψ) : dot φ (op (e ·⁻¹) ψ) = dot (op e φ) ψ := by
  rw [← conj_dot ψ, dot_op i, dot_op i.comp_inv, ← integral_conj, ← integral_inv_eq_self]
  simp only [map_inv Full.toGc, inv_inv, map_mul, Complex.conj_ofReal, conj_dot, dot_shift, Subgroup.coe_inv]

theorem op_dot (t : IsTest U e) (φ ψ) : dot (op e φ) ψ = dot φ (op e ψ) := by rw [← dot_flip t.isFinite.integrable, funext t.symm]

theorem op_add (i : Integrable e) (j : Integrable f) : op (e + f) = op e + op f := by
  ext φ x
  simpa [val_op i, val_op j, val_op (i.add j), act, add_mul] using integral_add (φ.2.integrable i x) (φ.2.integrable j x)

theorem op_smul (i : Integrable e) (c : ℝ) : op (c • e) = (c : ℂ) • op e := by
  ext φ x
  simp [-Complex.coe_smul, val_op i, val_op (i.smul c), act, mul_assoc, integral_const_mul]

theorem op_sum {ι : Type} [Fintype ι] {e : ι → LeafGroup → ℝ} (i : ∀ j, Integrable (e j)) : op (∑ j, e j) = ∑ j, op (e j) := by
  ext φ x
  simpa [val_op (i _), val_op (integrable_finsetSum' _ fun j _ => i j), act, Finset.sum_mul] using integral_finsetSum _ fun j _ => φ.2.integrable (i j) x

theorem op_left (i : Integrable e) (g φ) : op (fun u => e ((Full.toGc g)⁻¹ * u)) φ = shift g.1 (op e φ) := by
  ext x
  rw [shift_apply, val_op i, val_op (i.comp_mul_left _), act, ← integral_mul_left_eq_self _ g]
  simp only [act, map_mul, inv_mul_cancel_left, Subgroup.coe_mul, mul_assoc]

theorem op_right (i : Integrable e) (g φ) : op (fun u => e (u * Full.toGc g)) φ = op e (shift g.1⁻¹ φ) := by
  ext x
  rw [val_op i, val_op (i.comp_mul_right _), act, ← integral_mul_right_eq_self _ g⁻¹]
  simp only [act, map_mul Full.toGc, map_inv Full.toGc, inv_mul_cancel, mul_one, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, shift_apply]

theorem op_conj (i : Integrable e) (h φ) : shift h (op (fun u => e (LeafGroup.conj (Full.toAddr h) u)) φ) = op e (shift h φ) := by
  ext x
  rw [shift_apply, val_op i, val_op (e := fun u => e _) ((LeafGroup.measurePreserving_conj _).integrable_comp_of_integrable i), eq_comm, act, ← (G.measurePreserving_conj h).integral_comp
    (equivOfBijective (G.conj h).toMonoidHom (G.continuous_conj continuous_const continuous_id) (G.conj h).bijective).toHomeomorph.measurableEmbedding]
  simp only [act, toGc_conj, shift_apply, G.val_conj, mul_assoc, inv_mul_cancel, mul_one]

theorem shift_op (t : IsTest U e) (m : h ∈ U.group) (φ) : shift h (op e φ) = op e (shift h φ) := by rw [← op_conj t.isFinite.integrable, funext (t.keeps · m)]

theorem shift_period (t : IsTest U e) {g} (p : ∀ u, e (u * Full.toGc g) = e u) (φ) : shift g.1 (op e φ) = op e φ := by
  rw [← op_left t.isFinite.integrable]; congr; ext u; rw [← t.symm, mul_inv_rev, inv_inv, p, t.symm]

variable (V) in
def fixedBy : Submodule ℂ auto := .ofLinearComb {φ | ∀ h ∈ V, shift h φ = φ} ⟨0, by simp⟩ fun _ a _ b _ _ h m => by rw [map_add, map_smul, map_smul, a h m, b h m]

theorem op_mem (t : IsTest U e) (le : V ≤ U.group) (f : φ ∈ fixedBy V) : op e φ ∈ fixedBy V := fun h m => by rw [shift_op t (le m), f h m]

theorem op_eq (t : IsTest U e) : op e = action t := by ext φ : 2; exact val_op t.isFinite.integrable φ

def scalarAt {A : Type} [Ring A] (ρ : Full D →+* A) : Subgroup (Full D)ˣ where
  carrier := {h | ∀ x, Commute x (ρ h)}
  one_mem' := by simp
  mul_mem' a b x := by simpa using (a x).mul_right (b x)
  inv_mem' {h} a x := Commute.units_inv_right (u := h.map ρ.toMonoidHom) (a x)

instance {A : Type} [Ring A] (ρ : Full D →+* A) : (scalarAt ρ).Normal := ⟨fun h a g x => by
  rw [Units.val_mul, Units.val_mul, map_mul, map_mul, (a _).eq, ← map_mul, ← map_mul, Units.mul_inv_cancel_right]; exact a x⟩

def flat : Subgroup (Full D)ˣ := ⨅ w, scalarAt (realSplit D ∅ w).mat

theorem mem_flat : h ∈ flat ↔ ∀ w x, Commute x ((realSplit D ∅ w).mat h) := Subgroup.mem_iInf
instance : flat.Normal := Subgroup.normal_iInf_normal fun _ => inferInstance

def quiet : Subgroup (Full D)ˣ := flat ⊓ ⨅ (v : Place F) (_ : (ℓ : NumberField.RingOfIntegers F) ∉ v.asIdeal), scalarAt (Addr.fin v (Finset.notMem_empty v))

theorem mem_trivialPart_iff : h ∈ quiet ↔ Full.Scalar h := by simp only [quiet, Subgroup.mem_inf, mem_flat, Subgroup.mem_iInf]; rfl

instance : quiet.Normal := Subgroup.normal_inf_normal _ _ (hK := Subgroup.normal_iInf_normal fun _ => Subgroup.normal_iInf_normal fun _ => inferInstance)

theorem exists_commutator (s : k ∈ quiet) (h) : ∃ g : NormOneGroup D FullAdeleRing, Full.Scalar g.1 ∧ h * g.1 * k = k * h :=
  ⟨⟨h⁻¹ * k * h * k⁻¹, by simp [NormOneGroup]⟩, mem_trivialPart_iff.1 (mul_mem (Subgroup.Normal.conj_mem' inferInstance k s h) (inv_mem s)), by simp [mul_assoc]⟩

theorem shift_comm (f : Fixed φ.1) (s : k ∈ quiet) (h) : shift k (shift h φ) = shift h (shift k φ) := by
  have := f.of_pow (h := k⁻¹ * (h⁻¹ * k * h)) (mem_trivialPart_iff.1 (mul_mem (inv_mem s) (Subgroup.Normal.conj_mem' inferInstance k s h))) fun _ _ => ⟨1, by
    rw [← val_unitNrd]; simp only [map_mul unitReducedNorm, map_inv, inv_mul_cancel_comm, inv_mul_cancel]; simp⟩
  ext g
  simpa [mul_assoc] using this (g * h * k)

theorem shift_op_comm (t : IsTest U e) (s : k ∈ quiet) (φ) : shift k (op e φ) = op e (shift k φ) := by
  rw [← op_conj t.isFinite.integrable]; congr 3
  refine funext (Full.isOpenQuotientMap_toGc.surjective.forall.2 fun h => ?_)
  obtain ⟨g, s, e⟩ := exists_commutator s h.1
  rw [← toGc_conj, show G.conj k h = h * g from Subtype.ext (mul_inv_eq_of_eq_mul e.symm), map_mul, t.central _ s]

theorem fixed_op (t : IsTest U e) (φ) : Fixed (op e φ).1 := val_op t.isFinite.integrable φ ▸ t.fixed_act φ.2

def eigen (a : Place F → ℂ) : Submodule ℂ auto := .ofLinearComb {φ | Fixed φ.1 ∧ (∃ N ≠ 0, ∀ g, ∀ k ∈ Adelic.level D ∅ N, φ.1 (g * k) = φ.1 g) ∧
    ∀ᶠ v in cofinite, ∀ (p : ℕ) [Fact p.Prime] (P : SplitPrime D p), P.place = v → P.full.Integral → HasTrace P (a v) φ.1}
  ⟨0, ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩, ⟨1, one_ne_zero, fun _ _ _ => rfl⟩, .of_forall fun _ _ _ _ _ _ => hasTrace_iff.2 ⟨fun _ _ _ => rfl, by simp⟩⟩
  <| by
  rintro φ ⟨f, ⟨M, pos, l⟩, t⟩ ψ ⟨g, ⟨N, pos', l'⟩, t'⟩ c d
  refine ⟨⟨(c • φ + d • ψ).2.3, fun _ _ m e => by simp [f.ramified _ m e, g.ramified _ m e]⟩,
    ⟨_, mul_ne_zero pos pos', fun _ k m => by simp [l _ k (level_le (dvd_mul_right ..) m), l' _ k (level_le (dvd_mul_left ..) m)]⟩, ?_⟩
  filter_upwards [t, t'] with v f g p _ P e i
  obtain ⟨u, a⟩ := hasTrace_iff.1 (f p P e i)
  obtain ⟨v, b⟩ := hasTrace_iff.1 (g p P e i)
  exact hasTrace_iff.2 ⟨fun g _ m => by simp [u g m, v g m], by rw [map_add, map_smul, map_smul, a, b]; module⟩

variable (φ) in
def translates : Submodule ℂ auto := .span ℂ (.range (shift · φ))

theorem shift_mem (h) : shift h φ ∈ translates φ := Submodule.subset_span ⟨h, rfl⟩

theorem unsigned_of_mem (f : Fixed φ.1) (u : Unsigned φ.1) (m : ψ ∈ translates φ) : Unsigned ψ.1 := fun a b => (u a b).imp fun k ⟨e, s⟩ =>
  have : ψ ∈ (shift k).eqLocus 1 := Submodule.span_le.2 (Set.range_subset_iff.2 fun h => (shift_comm f (mem_trivialPart_iff.2 s.1) h).trans (congrArg (shift h) (Subtype.ext (funext e)))) m
  ⟨fun g => congrArg (·.1 g) this, s⟩

theorem isForm_of_mem (f : IsForm a φ.1) (m : ψ ∈ translates φ) : IsForm a ψ.1 := by
  obtain ⟨x, l, t⟩ : ψ ∈ eigen a := (Submodule.span_le (p := eigen a)).2 (Set.range_subset_iff.2 fun h => let g := f.mul_right h; ⟨g.fixed, g.level, g.trace⟩) m
  exact ⟨ψ.2.1, ψ.2.2, x, unsigned_of_mem f.fixed f.unsigned m, l, t⟩

theorem _root_.SteinbergForms.Definite.Wang.isForm_act {φ} (t : IsTest U e) (f : IsForm a φ) : IsForm a (act e φ) := by
  have i := t.isFinite.integrable
  obtain ⟨M, pos, l⟩ := f.level
  obtain ⟨N, pos, le, sub⟩ := exists_level U pos
  refine ⟨((isAuto f).act i).continuous, ((isAuto f).act i).left, t.fixed_act (isAuto f), fun a b => (f.unsigned a b).imp fun k ⟨eq, s⟩ => ⟨fun g => by
    simpa only [shift_apply, val_op i, act, eq] using congr(($(shift_op_comm t (mem_trivialPart_iff.2 s.1) ⟨φ, isAuto f⟩)).1 g), s⟩,
    ⟨N, pos, fun g k m => by simp only [t.act_mul (sub m), l _ k (le m)]⟩, ?_⟩
  filter_upwards [f.trace, t.support] with v tr s p _ P eq int
  obtain ⟨u, ι, _, k, card, sum⟩ := tr p P eq int
  replace s : Supported P e := s p P eq int
  refine ⟨fun g k m => ?_, ι, _, k, card, fun g => (s.sum_act i (isAuto f) u (fun g _ m => by rw [u g m]) sum g).trans ?_⟩
  · simpa using s.sum_act i (isAuto f) u u (t := fun _ : Unit => k) (by simp [u _ m]) g
  · simp only [act, ← integral_const_mul, mul_left_comm]

end SteinbergForms.Definite.Wang.Signs
