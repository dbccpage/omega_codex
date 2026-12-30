import Gln.GaussianModel.RankTwo.Planes.Matrices.Frame
import Gln.GaussianModel.RankTwo.Leaf.Tube.ValueLengths
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators

noncomputable section
namespace RankTwoForms.Integers.Jensen.Far
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
open GaussianFoundations.Reduction (Reduces)

variable {L L' : Lin} {ι κ : Type} [Finite ι] [Fintype κ] {S : Set Site}

def column (e : κ → L.Map Unit Unit) : L.Map Unit κ := .comp (.ofMat (.pull (·, ()))) (.tuple e)

@[simp] theorem column_apply (e : κ → L.Map Unit Unit) (y) : column e y = fun k => e k y () := by simp [column]

theorem reduces_of [Ranked L] [Ranked L'] {φ : Spec L L'} {f : L.Map ι κ} {g : L'.Map ι κ} (h : φ f.graph = g.graph) : Reduces φ f g :=
  ⟨f.graph, by simp, by simp [h]⟩

theorem spec_column [Ranked L] [Ranked L'] {φ : Spec L L'} {e : κ → L.Map Unit Unit} {e' : κ → L'.Map Unit Unit} (h : ∀ k, φ (e k).graph = (e' k).graph) :
    φ (column e).graph = (column e').graph := by
  have iff {L : Lin} (e : κ → L.Map Unit Unit) (X) : X ≤ (column e).graph ↔ ∀ k, X ≤ (e k).graph.comap (.pull (Sum.map id fun _ => k)) := by
    simp [SetLike.le_def, Lin.Map.mem_graph, funext_iff, Unique.forall_iff]; tauto
  exact eq_of_le_of_rk_le ((iff ..).2 fun k => h k ▸ φ.le_comap ((iff ..).1 le_rfl k)) (by simp)

theorem preimage_eq {L : Lin} (u : (L.Map κ κ)ˣ) {X} (h : u.1.image X ≤ X) (h' : u⁻¹.1.image X ≤ X) : u.1.preimage X = X :=
  le_antisymm (fun x m => h' (Lin.Map.mem_image.2 ⟨_, Lin.Map.mem_preimage.1 m, congr($u.inv_mul x)⟩)) (Lin.Map.image_le_iff.1 h)

theorem bijective_unit {L : Lin} (u : (L.Map κ κ)ˣ) : Function.Bijective u.1 :=
  Function.bijective_iff_has_inverse.2 ⟨u⁻¹.1, fun x => congr($u.inv_mul x), fun x => congr($u.mul_inv x)⟩

variable [Tensor L] [Tensor L']

theorem commute_of_on {f g : L.Map Unit Unit} {T} (h : On S f.graph) (k : On T g.graph) (d : Disjoint S T) : f * g = g * f := DFunLike.ext _ _ fun x =>
  (Lin.Map.mem_graph.1 (Planes.mem_of_rk_tens (x := Sum.elim x (g x)) (Tensor.rk_tens h (On.compl k d)) (Lin.Map.mem_graph.2 rfl))).symm

structure Splits (S : Set Site) (t : L.Map Unit κ) : Prop where
  lies : (On S).HasMap t
  injective : Function.Injective t
  range : ∃ Q, On S Q ∧ t.range = Q.pow κ
  image_le {Y} : On Sᶜ Y → Y ≤ t.preimage (Y.pow κ)

structure Units [DecidableEq κ] (S : Set Site) (e : κ → κ → L.Map Unit Unit) : Prop where
  lies (k l) : (On S).HasMap (e k l)
  mul (k l k' l') : e k l * e k' l' = if l = k' then e k l' else 0
  sum : ∑ k, e k k = 1

namespace Units
variable [DecidableEq κ] {e : κ → κ → L.Map Unit Unit} (h : Units S e)
include h

theorem splits (o) : Splits S (column (e o)) := by
  have mul (k l k' l' y) : e k l (e k' l' y) = if l = k' then e k l' y else 0 := by rw [← Lin.Map.mul_apply, h.mul]; split <;> simp
  refine ⟨.comp (by simp) (.tuple (h.lies o)), Function.LeftInverse.injective (g := fun x => ∑ k, e k o fun _ => x k) fun y => ?_,
    ⟨(e o o).range, Class.relImage _ (h.lies o o) (Class.top _), le_antisymm ?_ fun x m => ?_⟩, fun off y m => ?_⟩
  · simpa [show ∀ k, (fun _ => e o k y ()) = e o k y from fun _ => rfl, mul] using congr($h.sum y)
  · exact Lin.Map.image_le_iff.2 fun y _ => Lin.Map.mem_preimage.2 (mem_pow.2 fun k => Lin.Map.mem_image.2 ⟨e o k y, trivial, by simp [mul]⟩)
  · choose y _ eq using fun k => Lin.Map.mem_image.1 (mem_pow.1 m k)
    exact Lin.Map.mem_image.2 ⟨∑ k : κ, e k o (y k), trivial, by rw [column_apply]; simp [mul, eq, ite_apply]⟩
  · rw [Lin.Map.mem_preimage, column_apply]; exact (mem_pow.2 fun k => Planes.mem_of_rk_tens (Tensor.rk_tens (h.lies o k) off) m)

theorem map (φ : Galois.Point L L') {e' : κ → κ → L'.Map Unit Unit} (eq : ∀ k l, φ (e k l).graph = (e' k l).graph) : Units S e' := by
  have r (k l) := reduces_of (φ := φ.toSpec) (eq k l)
  refine ⟨fun k l => show On S _ from eq k l ▸ φ.on (h.lies k l), fun k l k' l' => DFunLike.coe_injective ?_, DFunLike.coe_injective ?_⟩
  · have : Reduces φ.toSpec ⇑(e k l * e k' l') ⇑(e' k l * e' k' l') := (r k l).comp (r k' l')
    refine this.unique ?_
    rw [h.mul]; split; exacts [r .., by convert Reduces.mat (0 : Mat Unit Unit) <;> ext <;> simp]
  have sum {L : Lin} (e : κ → L.Map Unit Unit) : (fun y => (Mat.of fun x (_ : Unit) => ∑ k, x k).app (column e y)) = ⇑(∑ k, e k) := by ext; simp
  have := (Reduces.mat (.of fun x (_ : Unit) => ∑ k, x k)).comp (reduces_of (spec_column (φ := φ.toSpec) fun k => eq k k))
  rw [sum, sum, h.sum] at this
  exact this.unique .id

end Units

namespace Splits
variable {t : L.Map Unit κ} (h : Splits S t) {A B : L.Sub κ} {Y : L.Sub Unit}
include h

theorem exists_base : ∃ Q, On S Q ∧ t.range = Q.pow κ ∧ rk Q = (Fintype.card κ : ℝ)⁻¹ :=
  let ⟨Q, o, e⟩ := h.range; ⟨Q, o, e, eq_inv_of_mul_eq_one_right (by simpa [e] using t.rk_image_eq ⊤ h.injective)⟩

theorem rk_preimage (a : On Sᶜ A) : rk (t.preimage A) = rk A / Fintype.card κ := by
  obtain ⟨Q, o, e, r⟩ := h.exists_base
  rw [← t.rk_image_eq _ h.injective, t.image_preimage, e, inf_comm, rk_inf_pow (On.indep_compl o a).symm, r, div_eq_mul_inv]

theorem excess_preimage_div_card (a : On Sᶜ A) (b : On Sᶜ B) : exc (t.preimage A) (t.preimage B) = exc A B / Fintype.card κ := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← t.preimage_inf, h.rk_preimage a, h.rk_preimage (Class.inf _ a b), sub_div]

theorem preimage_pow [Nonempty κ] (y : On Sᶜ Y) : t.preimage (Y.pow κ) = Y :=
  (eq_of_le_of_rk_le (h.image_le y) (by simp [h.rk_preimage (Class.pow _ y)])).symm

end Splits

variable {K : Lin} [Tensor K] [ValuedField K] {M M' : K.Mod Unit}

theorem preact_smul {f : K.Map ι κ} {C : K.Mod κ} (inj : Function.Injective f) (o : On S f.graph) (c : Lies S C) (m : Lies Sᶜ M) :
    f.submodulePreimage (M • C) = M • f.submodulePreimage C := by
  have e (Y : K.Mod κ) : f.submodulePreimage Y = (sub (f.graph.comap (.pull Sum.swap))).relImage Y := by ext; simp [Lin.Map.submodulePreimage, Lin.Sub.Rel, Lin.Map.mem_graph]
  have k : f.submodulePreimage (M • C) ≤ (sub (span M)).pow ι := by
    suffices f.preimage ((span M).pow κ) ≤ (span M).pow ι by grw [smul_le_span_pow]; simpa [Lin.Map.submodulePreimage] using sub.mono this
    have i : Indep f.graph (span M) := by sites
    have a := map_inf_pow i .snd
    intro x h
    obtain ⟨z, ⟨g, p⟩, e⟩ := a.ge (x := f x) ⟨⟨Sum.elim x (f x), Lin.Map.mem_graph.2 rfl, by simp⟩, Lin.Map.mem_preimage.1 h⟩
    obtain rfl : (fun i => z (.inl i)) = x := inj (by rw [← e]; simpa [Lin.Map.mem_graph] using g)
    exact mem_pow.2 fun _ => mem_pow.1 p _
  rw [← inf_eq_left.2 k, e, e, smul_relImage]

theorem len_preact {f : K.Map ι κ} {X Y : K.Mod κ} (w : X ≲ Y) : len (f.submodulePreimage X) (f.submodulePreimage Y) = len (sub f.range ⊓ X) Y := by
  have e (X : K.Mod κ) : f.act (f.submodulePreimage X) = sub f.range ⊓ X := by simp [Lin.Map.act, Lin.Map.submodulePreimage, Lin.Map.image_preimage]
  have := len_act_act f (f.submodulePreimage X) (f.submodulePreimage Y) ((w.submodulePreimage_mono f).trans_le le_sup_left)
  rwa [e, e, inf_comm _ Y, len_inf_of_le inf_le_left, ← preact_sub, sup_eq_left.2 (preact_mono f (by simp)), eq_comm] at this

theorem len_sup_preimage {f : K.Map κ κ} {C : K.Mod κ} (bij : Function.Bijective f) (o : On S f.graph) (c : Lies S C) (e : f.submodulePreimage C = C)
    (m : Lies Sᶜ M) (m' : Lies Sᶜ M') (w : M ≲ M') (J) : len (M • C) (M' • C ⊔ sub (f.preimage J)) = len (M • C) (M' • C ⊔ sub J) := by
  have := len_preact (f := f) (X := M • C) (Y := M' • C ⊔ sub J) ((w.smul .rfl).trans_le le_sup_left)
  have sup (X Y : K.Mod κ) : f.submodulePreimage (X ⊔ Y) = f.submodulePreimage X ⊔ f.submodulePreimage Y := by
    simp only [Lin.Map.submodulePreimage, ← Lin.Map.image_inv _ _ (sub.onMap_bijective bij), Lin.Map.image_sup]
  rwa [sup, preact_smul bij.1 o c m, preact_smul bij.1 o c m', e, preact_sub,
    show f.range = ⊤ from top_unique fun y _ => by simpa using bij.2 y, Lax.map_top, top_inf_eq] at this

theorem Units.preact_ball [DecidableEq κ] {e : κ → κ → K.Map Unit Unit} (h : Units S e) (int : ∀ k l, (e k l).act (ball 0) ≤ ball 0) (o) :
    (column (e o)).submodulePreimage (ball 0) = ball 0 := by
  have mem (k l y) (m : y ∈ (ball 0 : K.Mod Unit)) : sub.onMap (e k l) y ∈ (ball 0 : K.Mod Unit) := int k l (Lin.Map.mem_image.2 ⟨y, m, rfl⟩)
  ext y
  rw [Lin.Map.submodulePreimage, Lin.Map.mem_preimage, show sub.onMap (column (e o)) = column fun k => sub.onMap (e o k) by simp [column], column_apply]
  refine ⟨fun m => ?_, fun m => mem_ball_iff.2 (mem o · y m)⟩
  have := sum_mem (t := .univ) fun k _ => mem k o (sub.onMap (e o k) y) (mem_ball_iff.1 m k)
  simpa only [← Lin.Map.mul_apply, ← Hom.onMap_mul, h.mul, ite_true, ← Lin.Map.sum_apply, ← Hom.onMap_sum, h.sum, Hom.onMap_one, Lin.Map.one_apply] using this

theorem Splits.preact_sup {t : K.Map Unit κ} (h : Splits S t) {X Y : K.Mod κ} (x : Lies Sᶜ X) (y : Lies Sᶜ Y) : t.submodulePreimage (X ⊔ Y) = t.submodulePreimage X ⊔ t.submodulePreimage Y := by
  obtain ⟨Q, o, e⟩ := h.range
  have img {X : K.Mod κ} (x : Lies Sᶜ X) : t.act (t.submodulePreimage X) = lat Q • X := by
    rw [lat_smul, ← Lax.map_pow, ← e]; simp [Lin.Map.act, Lin.Map.submodulePreimage, Lin.Map.image_preimage, inf_comm]
  have inv (X) : t.submodulePreimage (t.act X) = X := by simp [preact_act, t.injective_iff.1 h.injective]
  exact Function.LeftInverse.injective inv (by rw [act_sup, img x, img y, img (Class.sup _ x y), smul_sup_eq])

theorem Splits.len_eq {t : K.Map Unit κ} {T} (h : Splits T t) (le : T ⊆ S) {C : K.Mod κ} {J} (c : Lies S C) (c' : Lies Tᶜ C) (j : On Tᶜ J)
    (m : Lies Sᶜ M) (m' : Lies Sᶜ M') (w : M ≲ M') :
    len (M • t.submodulePreimage C) (M' • t.submodulePreimage C ⊔ sub (t.preimage J)) = len (M • C) (M' • C ⊔ sub J) / Fintype.card κ := by
  obtain ⟨Q, o, e, r⟩ := h.exists_base
  have cut {X : K.Mod κ} (x : Lies Tᶜ X) : sub t.range ⊓ X = lat Q • X := by rw [lat_smul, e, Lax.map_pow, inf_comm]
  have w : M • C ≲ M' • C ⊔ sub J := (w.smul .rfl).trans_le le_sup_left
  rw [← preact_smul h.injective (On.mono h.lies le) c m, ← preact_smul h.injective (On.mono h.lies le) c m', ← preact_sub,
    ← h.preact_sup (by sites) (by sites), len_preact w, ← len_inf_of_le inf_le_left, inf_comm (_ ⊔ _), cut (by sites), cut (by sites), len_smul_right _ _ _ w]
  simp [r, div_eq_inv_mul]

end RankTwoForms.Integers.Jensen.Far
