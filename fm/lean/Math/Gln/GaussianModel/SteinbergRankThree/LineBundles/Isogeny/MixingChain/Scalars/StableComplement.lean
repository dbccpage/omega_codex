import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Basic
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.Unramified.Field
noncomputable section
namespace SteinbergRankThree.Isogeny.Scalars
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub
variable {L : Lin} {ι F : Type} [Finite ι] [Field F] (ρ : F →+* Op L)

def Keeps (x : Op L) : Prop := ∀ (ι : Type) [Finite ι] (X : L.Sub ι), ∀ v ∈ X, (fun i => x (v i)) ∈ X

theorem app_op {ι κ : Type} (f : Mat ι κ) (x : Op L) (v : ι → L.M) : f.app (fun i => x (v i)) = fun k => x (f.app v k) :=
  funext (f.app_natural (x : L.M →+ L.M) v)

def stable : Class L where
  Mem X := ∀ c, ∀ v ∈ X, (fun i => ρ c (v i)) ∈ X
  top _ _ _ := trivial
  inf h k c v m := ⟨h c v m.1, k c v m.2⟩
  map h c := by rintro _ ⟨v, m, rfl⟩; exact ⟨_, h c v m, app_op ..⟩
  comap h c v m := by rw [mem_comap, app_op]; exact h c _ m

theorem exists_action : ∃ σ : F →+* Op (stable ρ).lin, ∀ c, Keeps (σ c) := by
  have s (c) : stable ρ (ρ c).graph := fun d v m => by
    rw [mem_iff_rel, Op.rel_graph] at m ⊢
    simp only [← m, ← Op.mul_apply, ← map_mul, mul_comm]
  exact ⟨RingHom.codRestrict (R := F) (S := AddMonoid.End (stable ρ).lin.M) ((operators L).subtype.comp ρ) (operators (stable ρ).lin)
    fun c => ⟨(stable ρ).toLin _ (s c), (ρ c).2.choose_spec⟩, fun c ι _ X => (stable ρ).incl_mem X c⟩

def HasGraph (f : (ι → L.M) → ι → L.M) : Prop := ∃ Γ : L.Sub (ι ⊕ ι), ∀ v w, Γ.Rel v w ↔ f v = w

theorem HasGraph.comp {f g : (ι → L.M) → ι → L.M} : HasGraph f → HasGraph g → HasGraph fun v => f (g v) :=
  fun ⟨Γ, h⟩ ⟨Δ, k⟩ => ⟨Γ.relComp Δ, by simp [h, k]⟩

theorem HasGraph.op (x : Op L) : HasGraph fun v (i : ι) => x (v i) :=
  ⟨inter fun i : ι => x.graph.comap (.prod (.pull fun _ => i) (.pull fun _ => i)), fun v w => by
    rw [Lin.Sub.Rel, mem_inter, funext_iff]; exact forall_congr' fun i => rel_comap_prod.trans (by simp)⟩

theorem HasGraph.sum {α : Type} (s : Finset α) {f : α → (ι → L.M) → ι → L.M} (h : ∀ a, HasGraph (f a)) : HasGraph fun v => ∑ a ∈ s, f a v := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨relOfMat 0, by simp⟩
  | cons a s n k =>
    obtain ⟨Γ, h⟩ := h a; obtain ⟨Δ, k⟩ := k
    refine ⟨(relOfMat (.fst + .snd)).relComp ((Γ.relProd Δ).relComp (relOfMat (.pair 1 1))), fun v w => ?_⟩
    simp only [rel_relComp, rel_relOfMat, exists_eq_left', rel_relProd, h, k, Finset.sum_cons]
    exact ⟨by rintro ⟨y, ⟨p, q⟩, rfl⟩; simp [← p, ← q], fun e => ⟨Sum.elim (f a v) (∑ a ∈ s, f a v), by simpa [-Finset.sum_apply] using e⟩⟩

theorem exists_proj {X Y : L.Sub ι} (c : IsCompl X Y) : ∃ π : (ι → L.M) →+ ι → L.M, HasGraph π ∧ (∀ v, π v ∈ X) ∧ ∀ v ∈ X, π v = v := by
  have (v : ι → L.M) : ∃ w ∈ X, v - w ∈ Y := let ⟨a, p, b, q, e⟩ := mem_sup.1 (c.sup_eq_top.ge (mem_top (x := v))); ⟨a, p, by simpa [← e]⟩
  choose π p q using this
  have u (v w) (m : w ∈ X) (n : v - w ∈ Y) : π v = w :=
    sub_eq_zero.1 (c.inf_eq_bot.le (mem_inf.2 ⟨sub_mem (p v) m, by simpa using sub_mem n (q v)⟩))
  refine ⟨.mk' π fun v w => u _ _ (add_mem (p v) (p w)) (by rw [add_sub_add_comm]; exact add_mem (q v) (q w)),
    ⟨X.comap .snd ⊓ Y.comap (.fst - .snd), fun v w => ?_⟩, p, fun v m => u v v m (by simp)⟩
  simpa [Lin.Sub.Rel] using show w ∈ X ∧ v - w ∈ Y ↔ π v = w from ⟨fun h => u v w h.1 h.2, fun e => e ▸ ⟨p v, q v⟩⟩

variable [CharZero F] [FiniteDimensional ℚ F]

open TensorProduct in
variable (F) in
theorem exists_average {V : Type} [AddCommGroup V] [Module F V] (π : V →+ V) :
    ∃ s : Finset (F × F), ∑ p ∈ s, p.1 * p.2 = 1 ∧ ∀ (c : F) v, ∑ p ∈ s, p.1 • π (p.2 • c • v) = c • ∑ p ∈ s, p.1 • π (p.2 • v) := by
  obtain ⟨t, h, k⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.1 (.of_isSeparable ℚ F)
  obtain ⟨s, rfl⟩ := exists_finset t
  refine ⟨s, by simpa using k, fun c v => ?_⟩
  let B : F →+ F →+ V := .mk' (fun a => .mk' (fun b => a • π (b • v)) (by simp [add_smul])) fun _ _ => by ext; simp [add_smul]
  have := congrArg (liftAddHom (R := ℚ) B fun r a b => by
    simp only [B, AddMonoidHom.mk'_apply, Rat.smul_def, mul_smul, map_ratCast_smul π F F]; exact smul_comm ..) (h c)
  rw [sub_mul, map_sub, map_zero, sub_eq_zero] at this
  simpa [Finset.mul_sum, B, mul_smul, Finset.smul_sum, smul_comm c] using this

theorem exists_stable_compl {X Y : L.Sub ι} (h : stable ρ X) (c : IsCompl X Y) : ∃ Z, stable ρ Z ∧ IsCompl X Z := by
  let _ : Module F L.M := .compHom _ ((operators L).subtype.comp ρ)
  have sm (c : F) {v} (m : v ∈ X) : c • v ∈ X := h c v m
  obtain ⟨π, g, p, q⟩ := exists_proj c
  obtain ⟨s, o, l⟩ := exists_average F π
  let f (v : ι → L.M) := ∑ p ∈ s, p.1 • π (p.2 • v)
  obtain ⟨Γ, e⟩ : HasGraph f := .sum s fun p => (HasGraph.op (ρ p.1)).comp (g.comp (.op (ρ p.2)))
  obtain ⟨Z, z⟩ : ∃ Z : L.Sub ι, ∀ v, v ∈ Z ↔ f v = 0 := ⟨Γ.relPreimage ⊥, by simp [e]⟩
  have mem (v) : f v ∈ X := sum_mem fun _ _ => sm _ (p _)
  have fix (v) (m : v ∈ X) : f v = v := by simp only [f, q _ (sm _ m), ← mul_smul, ← Finset.sum_smul, o, one_smul]
  have sub (v w) : f (v - w) = f v - f w := by simp [f, smul_sub]
  exact ⟨Z, fun c v m => (z _).2 ((l c v).trans (smul_eq_zero_of_right c ((z v).1 m))), .of_le
    (fun v m => (fix v m.1).symm.trans ((z v).1 m.2)) fun v _ => mem_sup.2 ⟨f v, mem v, v - f v, by simp [z, sub, fix _ (mem v)], by simp⟩⟩
