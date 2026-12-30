import Gln.GaussianModel.SteinbergForms.Definite.Forms.HeckeNormality
import Gln.GaussianModel.SteinbergForms.Definite.Forms.NormOneExtension
import Mathlib.LinearAlgebra.Eigenspace.Pi

noncomputable section
namespace SteinbergForms.Definite.Forms
open GaussianFoundations.Ideles Filter MeasureTheory Crossing Module
variable [Datum] {p N : ℕ} [Fact p.Prime] {P : SplitPrime D p} {U : Wide} {e : LeafGroup → ℝ} {φ : auto} (t : IsTest U e)

def action : End ℂ auto where
  toFun φ := ⟨act e φ, φ.2.act t.isFinite.integrable⟩
  map_add' φ ψ := Subtype.ext <| funext fun x => by
    simpa [act, mul_add] using integral_add (φ.2.integrable t.isFinite.integrable x) (ψ.2.integrable t.isFinite.integrable x)
  map_smul' c _ := Subtype.ext (funext fun _ => by simp [act, mul_left_comm _ c, integral_const_mul])

def res : auto →ₗ[ℂ] NormOneGroup D FullAdeleRing → ℂ := ⟨⟨fun φ x => φ.1 x, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem IsAuto.isPeriodic {φ} (f : IsAuto φ) : IsPeriodic (φ ·) := ⟨f.1.comp continuous_subtype_val, fun _ _ => f.2 ..⟩

theorem res_mem (φ) : res (action t φ) ∈ image e := (mem_image t.isFinite.integrable).2 ⟨_, φ.2.isPeriodic, rfl⟩

theorem shift_action {h} (m : h ∈ U.group) : shift h (action t φ) = action t (shift h φ) := Subtype.ext (funext (t.act_mul m _))

variable (N) in
def ofLevel : Submodule ℂ auto := ⨅ k ∈ Adelic.level D ∅ N, (shift k).eqLocus 1

theorem mem_ofLevel : φ ∈ ofLevel N ↔ ∀ k ∈ Adelic.level D ∅ N, shift k φ = φ := by simp [ofLevel]

theorem finite_forms (pos : N ≠ 0) : FiniteDimensional ℂ ↥((action t).range ⊓ ofLevel N) := by
  have := t.finite; have := U.finite pos
  let S := (steady N).subgroupOf U.group
  refine .of_injective (.pi fun q : U.group ⧸ S => (res ∘ₗ shift q.out.1).restrict (p := (action t).range ⊓ ofLevel N) (q := image e) (by
    rintro _ ⟨⟨φ, rfl⟩, -⟩; rw [LinearMap.comp_apply, shift_action t q.out.2]; exact res_mem t _)) ((injective_iff_map_eq_zero _).2 fun ⟨φ, _, l⟩ zero => ?_)
  ext g
  obtain ⟨h, m, e⟩ := U.onto (CM.det g)
  obtain ⟨δ, x, rfl⟩ := exists_of_det e
  obtain ⟨⟨s, _, z, k, m, e : _ = s.1⟩, o⟩ := QuotientGroup.mk_out_eq_mul S ⟨h, m⟩
  refine (φ.2.2 ..).trans (.trans ?_ (show φ.1 (x * (QuotientGroup.mk (s := S) ⟨h, ‹_›⟩).out.1) = 0 from congr(($zero _).1 x)))
  rw [o, Subgroup.coe_mul, ← e, ← (commute_central ..).left_comm, ← (commute_central ..).left_comm, φ.2.3, ← mul_assoc, ← shift_apply k, mem_ofLevel.1 l k m]

theorem hecke_mem (int : P.full.Integral) (u : Unramified P φ.1) (l : φ ∈ ofLevel N) : hecke P (neighbour P) φ ∈ ofLevel N := mem_ofLevel.2 fun k m => by
  rw [u.shift_hecke (isEven_neighbour P) (h := k) ⟨int.norm_le_one m, int.norm_le_one (inv_mem m)⟩, mem_ofLevel.1 l k m]

theorem hecke_action (s : Supported P e) (u : Unramified P φ.1) : hecke P (neighbour P) (action t φ) = action t (hecke P (neighbour P) φ) :=
  Subtype.ext <| funext fun g => (hecke_apply g).trans (s.sum_act t.isFinite.integrable φ.2 u (u.hecke (isEven_neighbour P)) (fun g => (hecke_apply g).symm) g)

omit [Datum] in
theorem le_span_eigen {V ι : Type} [AddCommGroup V] [Module ℂ V] (W : Submodule ℂ V) [FiniteDimensional ℂ W] (T : ι → End ℂ V) (comm : Pairwise fun i j => Commute (T i) (T j))
    (mem : ∀ i, ∀ x ∈ W, T i x ∈ W) (simple : ∀ i (c : ℂ), ∀ x ∈ W, ∀ y ∈ W, T i x = c • x → T i y - c • y = x → x = 0) :
    W ≤ .span ℂ {x | x ∈ W ∧ ∀ i, ∃ c : ℂ, T i x = c • x} := by
  let S (i) : End ℂ W := (T i).restrict (mem i)
  have top := End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute S
    (fun i j ne => LinearMap.restrict_commute (comm ne) (mem i) (mem j)) fun i => (S i).iSup_maxGenEigenspace_eq_top
  refine Submodule.comap_subtype_eq_top.1 <| top_unique <| top.ge.trans <| iSup_le fun χ x k => Submodule.subset_span ⟨x.2, fun i => ⟨χ i, sub_eq_zero.1 ?_⟩⟩
  obtain ⟨j, z⟩ := (End.mem_maxGenEigenspace ..).1 ((Submodule.mem_iInf _).1 k i)
  clear k
  induction j generalizing x with
  | zero => simp [show x = 0 from z]
  | succ j ih => exact simple i (χ i) _ ((S i - χ i • 1) x).2 x x.2 (sub_eq_zero.1 (ih _ z)) rfl

theorem le_span (W : Submodule ℂ auto) [FiniteDimensional ℂ W] {ι : Type} {p : ι → ℕ} [∀ i, Fact (p i).Prime] (P : ∀ i, SplitPrime D (p i))
    (inj : Function.Injective fun i => (P i).place) (u : ∀ i, ∀ φ ∈ W, Unramified (P i) φ.1) (mem : ∀ i, ∀ φ ∈ W, hecke (P i) (neighbour (P i)) φ ∈ W) :
    W ≤ .span ℂ {φ | φ ∈ W ∧ ∀ i, ∃ b, HasTrace (P i) b φ.1} := by
  refine (le_span_eigen (V := auto) W (fun i => hecke (P i) (neighbour (P i))) (fun i j ne => ?_) mem
    fun i _ _ a _ b => eq_zero_of_jordan (u i _ a) (u i _ b)).trans (Submodule.span_mono fun φ ⟨k, e⟩ => ⟨k, fun i => ?_⟩)
  · simp only [hecke]
    exact .sum_left _ _ _ fun a _ => .sum_right _ _ _ fun b _ =>
      ((((P i).isAt_split _).apart ((P j).isAt_split _) (inj.ne ne)).commute_gl (neighbour (P i) a) (neighbour (P j) b)).map shift
  · obtain ⟨c, e⟩ := e i
    exact ⟨c / (√(p i) : ℝ) ^ m, hasTrace_iff.2 ⟨u i _ k, by rwa [mul_div_cancel₀ _ (by simp [NeZero.ne (p i)])]⟩⟩

include t in
theorem image_le (hasse : HassePrinciple) : image e ≤ .span ℂ {f | ∃ b φ, IsForm b φ ∧ (fun x : NormOneGroup D FullAdeleRing => act e φ x) = f} := by
  obtain ⟨M, pos, extend⟩ := exists_extend hasse t
  obtain ⟨N, pos, le, sub⟩ := exists_level U pos
  let W := (ofLevel N).map (action t)
  have lev : W ≤ ofLevel N := Submodule.map_le_iff_le_comap.2 fun φ l => mem_ofLevel.2 fun k m => by rw [shift_action t (sub m), mem_ofLevel.1 l k m]
  have := finite_forms t pos
  have := Submodule.finiteDimensional_of_le (le_inf LinearMap.map_le_range lev)
  let ι := {v // ∃ (p : ℕ) (_ : Fact p.Prime) (P : SplitPrime D p), P.place = v ∧ P.full.Integral ∧ Supported P e ∧ ∀ φ ∈ ofLevel N, Unramified P φ.1}
  choose p prime P place int s u using fun i : ι => i.2
  have span := le_span W P (by simpa only [place] using Subtype.val_injective) (fun i _ m => u i _ (lev m)) fun i _ ⟨φ, l, e⟩ =>
    ⟨_, hecke_mem (int i) (u i _ l) l, e ▸ (hecke_action t (s i) (u i _ l)).symm⟩
  intro f mem
  obtain ⟨_, once, rfl⟩ := exists_conv t mem
  obtain ⟨_, twice, rfl⟩ := exists_conv t once
  obtain ⟨φ, f, l, rfl⟩ := extend _ twice
  show action t ⟨φ, f⟩ ∈ Submodule.comap (res ∘ₗ action t) (.span ℂ {f | ∃ b φ, IsForm b φ ∧ (fun x : NormOneGroup D FullAdeleRing => act e φ x) = f})
  refine Submodule.span_le.2 ?_ (span ⟨⟨φ, f⟩, mem_ofLevel.2 fun k m => Subtype.ext (funext (l · k (le m))), rfl⟩)
  rintro ψ ⟨mem, tr⟩
  choose! b tr using fun v h => tr ⟨v, h⟩
  refine Submodule.subset_span ⟨b, ψ, ⟨ψ.2.1, ψ.2.2, mem.elim fun φ e => e.2 ▸ t.fixed_act φ.2, fun a b => (hasse.two a b).elim,
    ⟨N, pos, fun g k m => congr(($(mem_ofLevel.1 (lev mem) k m)).1 g)⟩, ?_⟩, rfl⟩
  filter_upwards [t.support, eventually_level pos] with v s l q _ Q eq i
  exact hasTrace_of_place (eq.trans (place ⟨v, _⟩).symm) i (int _)
    (tr v ⟨q, _, Q, eq, i, s q Q eq i, fun _ a g k m => congr(($(mem_ofLevel.1 a _ (l q Q eq i k m))).1 g)⟩)

end SteinbergForms.Definite.Forms
