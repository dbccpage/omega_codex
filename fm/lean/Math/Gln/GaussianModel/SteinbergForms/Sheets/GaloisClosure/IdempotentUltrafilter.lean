import Gln.GaussianModel.SteinbergForms.Sheets.Valuations.ExtensionToCovers
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.GroundFields.GenericTranslates
import Gln.GaussianModel.SteinbergForms.Legs.Germs
import Gln.GaussianModel.SteinbergForms.Theta.Limit
import Mathlib.Combinatorics.Hindman

noncomputable section

namespace SteinbergForms.Sheets.Closure
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology Lin.Sub
open SteinbergRankThree.Constants (Enlargement)

structure Idem (𝒥 : Ultrafilter ℕ) : Prop where
  free : (𝒥 : Filter ℕ) ≤ atTop
  add {p : ℕ → Prop} : (∀ᶠ n in 𝒥, p n) → ∀ᶠ n in 𝒥, ∀ᶠ m in 𝒥, p (n + m)

theorem exists_idempotent : ∃ 𝒥, Idem 𝒥 := by
  obtain ⟨𝒥, e, h⟩ := Hindman.exists_idempotent_ultrafilter_le_FS (Stream'.const 1)
  have add {p : ℕ → Prop} (h : ∀ᶠ n in 𝒥, p n) := (Ultrafilter.eventually_add 𝒥 𝒥 p).1 (e.symm ▸ h)
  refine ⟨𝒥, Nat.cofinite_eq_atTop ▸ 𝒥.le_cofinite_or_eq_pure.resolve_right ?_, add⟩
  rintro ⟨n, rfl⟩
  have pos {a : Stream' ℕ} {n} (m : Hindman.FS a n) (e : a = .const 1) : n ≠ 0 := by
    induction m with
    | of_tail a n _ ih => exact ih (by simp [e])
    | _ => simp [e, Stream'.head]
  exact pos h rfl (Nat.add_eq_left.1 (add (p := (· = n)) rfl))

namespace Idem
variable {𝒥 : Ultrafilter ℕ} (i : Idem 𝒥)
include i

theorem tendsto {T : Type*} [TopologicalSpace T] [RegularSpace T] {a b : ℕ → T} {c} (h : Tendsto a 𝒥 (𝓝 c)) (k : ∀ n, Tendsto (fun m => a (n + m)) 𝒥 (𝓝 (b n))) :
    Tendsto b 𝒥 (𝓝 c) := (closed_nhds_basis c).tendsto_right_iff.2 fun _ m => (i.add (h.eventually m.1)).mono fun n => m.2.mem_of_tendsto (k n)

theorem tendsto_pow {Z : GaussianFoundations.Flow} {g : Z} (z : Z.pos g = 0) : Tendsto (g ^ ·) (𝒥 : Filter ℕ) (𝓝 1) := by
  obtain ⟨c, h⟩ : ∃ c : Z, Tendsto (g ^ ·) (𝒥 : Filter ℕ) (𝓝 c) :=
    ⟨_, (continuous_subtype_val.tendsto _).comp (𝒥.map fun n => (⟨g, z⟩ : Z.ker) ^ n).le_nhds_lim⟩
  rwa [← mul_eq_left.1 (tendsto_nhds_unique (h.mul_const c) (i.tendsto h fun n => by simpa [pow_add] using h.const_mul (g ^ n)))]

theorem apply_eq {Z : GaussianFoundations.Flow} {g : Z} {f : Z → ℝ} (z : Z.pos g = 0) (c : Continuous f) (step : ∀ u, f u ≤ f (u * g⁻¹)) : f g = f 1 := by
  have mono := monotone_nat_of_le_succ (f := fun n => f (g * g⁻¹ ^ n)) fun n => by simpa only [pow_succ, mul_assoc] using step (g * g⁻¹ ^ n)
  have back := ge_of_tendsto ((c.tendsto _).comp ((i.tendsto_pow (g := g⁻¹) (by simpa)).const_mul g)) (i.free ((eventually_ge_atTop 1).mono fun _ l => mono l))
  simpa using (step g).antisymm (by simpa using back)

theorem remote {Z : GaussianFoundations.Flow} {z : Z} (p : 0 < Z.pos z) : Tendsto (z ^ ·) (𝒥 : Filter ℕ) (remote Z) :=
  tendsto_comap_iff.2 (by simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop.atTop_mul_const p).mono_left i.free)

end Idem

variable {L k E K Ω : Lin} [World L] [Tensor k] [Complete k] [Tensor E] [Tensor K] [Tensor Ω] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow}
  {M : GaussianFoundations.Integers.Cover Θ Z} {ι : Type} [Finite ι] {ε : ℝ}

theorem exists_mixed {i : SitedFieldEmbedding k E} {x : PartialFieldEmb M.field E} {A : E.Sub ι} (a : (i.range ⊔ x.range) A) (p : 0 < ε) :
    ∃ (κ : Type) (_ : Finite κ) (m : Mat κ ι) (Y X : _), M.field X ∧ dist A ((i Y ⊓ x X).map m) < ε := by
  rw [← x.range.gen_members] at a
  obtain ⟨α, _, q, g, _, ⟨R, -, rfl⟩, d⟩ := SubField.exists_expr a p
  obtain ⟨X, m, h⟩ := blockOf_mem (F := x.range) (A := fun X : x.range.Members => X.2.1) (fun X => X.2.2) q g
  exact ⟨_, inferInstance, .snd, R, X.comap .fst, M.field.comap m, by rwa [x.map_comap _ m, inf_comm, h]⟩

theorem mem_of_mixed {J : Type} [Fintype J] {i : SitedFieldEmbedding k E} {x : PartialFieldEmb M.field E} {s : Set (J → E.Sub Unit)} {A : J → E.Sub Unit} (c : IsClosed s)
    (a : ∀ a, (i.range ⊔ x.range) (A a)) (h : ∀ (κ : J → Type) [∀ a, Finite (κ a)] (m : ∀ a, Mat (κ a) Unit) (Y : ∀ a, k.Sub (κ a)) (X : ∀ a, L.Sub (κ a)),
      (∀ a, M.field (X a)) → (fun a => (i (Y a) ⊓ x (X a)).map (m a)) ∈ s) : A ∈ s := c.closure_subset <| Metric.mem_closure_iff.2 fun ε p => by
  choose κ _ m Y X mem near using fun j => exists_mixed (a j) p
  exact ⟨_, h κ m Y X mem, (dist_pi_lt_iff p).2 near⟩

def agreement (x : Galois.Point E Ω) (σ : SitedFieldEmbedding E Ω) : SubField E where
  Mem X := x X = σ X
  top := by simp
  inf {_ _ X Y} a b := eq_of_le_of_rk_le (by rw [σ.map_inf, ← a, ← b]; exact le_inf (x.mono inf_le_left) (x.mono inf_le_right)) (by rw [x.rk_eq, σ.rk_eq])
  map {_ _ _ _ f X} a := (eq_of_le_of_rk_le (by rw [σ.map_map, ← a]; exact x.map_le ..) (by rw [x.rk_eq, σ.rk_eq])).symm
  comap {_ _ _ _ f X} a := eq_of_le_of_rk_le (by rw [σ.map_comap, ← a]; exact x.comap_le ..) (by rw [x.rk_eq, σ.rk_eq])
  closed _ _ := isClosed_eq x.toSpec.continuous σ.continuous
  perm_mem g X (a : x X = σ X) := show x _ = _ by rw [x.map_perm, σ.map_perm, a]

variable (𝓔 : Enlargement M k E)

theorem point_eq {x : Galois.Point E Ω} {σ : SitedFieldEmbedding E Ω} (c : ∀ {ι : Type} [Finite ι] (Y : k.Sub ι), x (𝓔.const Y) = σ (𝓔.const Y))
    (o : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, M.field X → x (𝓔.old X) = σ (𝓔.old X)) (A : E.Sub ι) : x A = σ A :=
  (𝓔.generate ▸ sup_le (𝓔.const.range_le.2 fun _ _ => c) ((PartialFieldEmb.range_le _).2 fun _ _ _ => o) : ⊤ ≤ agreement x σ) trivial

variable (j : SitedFieldEmbedding k K) (ξ : PartialFieldEmb M.field k) (𝒥 : Ultrafilter ℕ) (t : ℝ)

structure IsFarLeg (v : SitedFieldEmbedding E (FieldUltrapower 𝒥 K)) : Prop extends Idem 𝒥 where
  pos : 0 < t
  const {ι : Type} [Finite ι] (Y : k.Sub ι) : v (𝓔.const Y) = ulim 𝒥 fun _ => j Y
  old {ι : Type} [Finite ι] {X : L.Sub ι} {z : Z} : Z.pos z = t → M.field X → v (𝓔.old X) = ulim 𝒥 fun n => j (ξ (M.act (z ^ n) X))

variable {𝒥 t ξ}

theorem Idem.tendsto_ratio (i : Idem 𝒥) (z : Z) : Tendsto (fun n : ℕ => z ^ n * (Z.real (Z.pos z) ^ n)⁻¹) 𝒥 (𝓝 1) :=
  (i.tendsto_pow (g := z * (Z.real (Z.pos z))⁻¹) (by simp)).congr fun n => by rw [(Commute.inv_right (Z.real_comm _ z).symm).mul_pow, inv_pow]

theorem Idem.exists_farLeg [GaussianFoundations.Integers.Large L] [IsRich k] [Complete E] [Complete K] (i : Idem 𝒥) (p : 0 < t) (point : 𝓔.Over ξ) : ∃ v, IsFarLeg 𝓔 j ξ 𝒥 t v := by
  have : Unbounded (𝒥 : Filter ℕ) := .of_le_atTop i.free
  let e (n : ℕ) := (j.compPartialFieldEmb ξ).comp (M.act (Z.real t ^ n)) fun _ _ _ => M.act.mem _
  obtain ⟨v, c, o⟩ := exists_emb_of_theta 𝓔 (PartialFieldEmb.ulim 𝒥 e).toPPoint ((udiag 𝒥 K).comp j)
    (fun _ _ X Y a b => (((PartialFieldEmb.ulim 𝒥 e).rk_eq (M.le (Θ.field.sup a b))).symm.trans (congrArg rk ((PartialFieldEmb.ulim 𝒥 e).map_sup (M.le a) (M.le b)))).le) fun _ _ A a Y => by
      rw [PartialFieldEmb.toPPoint_apply, PartialFieldEmb.ultralimit_apply, SitedFieldEmbedding.comp_apply, ← ulim_const_eq_ultrapowerDiagonal, ← ultralimit_inf]
      exact rk_ultralimit_eq ((tendsto_far 𝓔 (j := j) (ξ := (j.compPartialFieldEmb ξ).toPPoint) (fun T m => have m := field_of_mem_farTests M T m
        (((j.compPartialFieldEmb ξ).rk_eq (M.field.map m)).symm.trans (congrArg rk ((j.compPartialFieldEmb ξ).map_map _ m))).le) (fun _ _ _ n => congrArg (j ·) (point n)) (M.le a) Y).comp
        ((i.remote (z := Z.real t) (by simpa)).mono_right ((Filter.comap_mono atTop_le_cocompact).trans (comap_cocompact_le (by fun_prop)))))
  refine ⟨v, i, p, fun Y => congr($c Y), fun {ι} _ X z e m => (o _ _ m).trans (dist_eq_zero.1 (tendsto_nhds_unique (tendsto_dist_ultralimit ..) ?_))⟩
  refine (tendsto_iff_dist_tendsto_zero.1 ((M.act.tendsto_one m).comp (i.tendsto_ratio z))).congr fun n => ?_
  show dist (M.act _ X) X = dist (j (ξ _)) (j (ξ _))
  rw [j.dist_eq, ξ.dist_eq (M.act.mem _ m) (M.act.mem _ m), ← (M.act (Z.real t ^ n)).dist_eq (M.act.mem _ m) m, M.act.apply_apply _ _ m, dist_comm]
  simp only [e, inv_mul_cancel_right]

namespace IsFarLeg
variable {𝓔 j} {v} (h : IsFarLeg 𝓔 j ξ 𝒥 t v) {z : Z} (e : Z.pos z = t)
include h e

theorem tendsto_shift {A : E.Sub ι} {Y : ℕ → K.Sub ι} (y : v A = ulim 𝒥 Y) :
    Tendsto (fun n : ℕ => dist (v (𝓔.act (z ^ n) A)) (ulim 𝒥 fun m => Y (n + m))) 𝒥 (𝓝 0) := Metric.tendsto_nhds.2 fun ε p => by
  obtain ⟨κ, _, f, B, X, m, near⟩ := exists_mixed (A := A) (i := 𝓔.const) (x := 𝓔.old) (𝓔.generate ▸ trivial) (half_pos p)
  have k (n : ℕ) : v (𝓔.act (z ^ n) ((𝓔.const B ⊓ 𝓔.old X).map f)) = ulim 𝒥 fun m => (j B ⊓ j (ξ (M.act (z ^ (n + m)) X))).map f := by
    simp only [Hom.map_map, Hom.map_inf, 𝓔.act_const, 𝓔.act_original _ m, h.const, h.old e (M.act.mem _ m), M.act.apply_apply _ _ m, pow_add, ultralimit_map₂, ultralimit_inf]
  have lt := near
  rw [← (𝓔.act (z ^ 0)).dist_eq, ← v.dist_eq, k, pow_zero, 𝓔.act.one_apply, y] at lt
  filter_upwards [h.add ((tendsto_dist_ultralimit ..).eventually_lt_const lt)] with n l
  simp only [zero_add] at l
  rw [← (𝓔.act (z ^ n)).dist_eq, ← v.dist_eq, k] at near
  rw [Real.dist_0_eq_abs, abs_dist, ← add_halves ε]
  exact (dist_triangle_right ..).trans_lt (add_lt_add_of_lt_of_le near (le_of_tendsto (tendsto_dist_ultralimit ..) (l.mono fun _ => le_of_lt)))

theorem tendsto_point {y : Galois.Point E Ω} {d : SitedFieldEmbedding K Ω} {g : Z} (comm : Commute z g) (c : ∀ {ι : Type} [Finite ι] (Y : k.Sub ι), y (𝓔.const Y) = d (j Y))
    (o : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, M.field X → y (𝓔.old X) = d (j (ξ (M.act g X)))) {A : E.Sub ι} {Y : ℕ → K.Sub ι} (a : v (𝓔.act g A) = ulim 𝒥 Y) :
    Tendsto (fun n => dist (y (𝓔.act (z ^ n) A)) (d (Y n))) 𝒥 (𝓝 0) := by
  have := point_eq 𝓔 (x := .ulim 𝒥 fun n => y.comp (𝓔.act (z ^ n)).toPoint) (σ := (SitedFieldEmbedding.uprod 𝒥 fun _ => d).comp (v.comp (𝓔.act g)))
    (fun Y => by simp [𝓔.act_const, h.const, c, -ulim_const_eq_ultrapowerDiagonal])
    (fun m => by simp [𝓔.act_original _ m, h.old e (M.act.mem _ m), o (M.act.mem _ m), m, (comm.pow_left _).eq]) A
  exact (tendsto_dist_ultralimit ..).trans (by rw [dist_eq_zero.2]; simpa [a] using this)

theorem emb_eq [HasCopies L] [Complete E] [Complete K] {l : Legs M E} (first : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, M.field X → l.fst X = 𝓔.const (ξ X))
    (second : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, M.field X → l.snd X = 𝓔.old X) {A : ℕ → L.Sub ι} {B} (a : Tends 𝒥 (z ^ ·) A B) (m : ∀ᶠ n in 𝒥, M.field (A n)) :
    v (l.emb B) = ulim 𝒥 fun n => j (ξ (A n)) := eq_of_forall_dist_le fun ε p => by
  obtain ⟨κ, _, X, Y, x, y, near, ev⟩ := a _ (half_pos p)
  rw [← l.emb.dist_eq, ← v.dist_eq] at near
  simp only [Hom.map_relImage, l.emb_fst x, l.emb_snd y, first x, second y, h.const, h.old e y, ← ultralimit_relImage] at near
  refine (dist_triangle_right ..).trans ((add_le_add near.le (le_of_tendsto (tendsto_dist_ultralimit ..) ?_)).trans (add_halves ε).le)
  filter_upwards [ev, m] with n l m
  have := M.act.mem (z ^ n) y
  rw [← Hom.map_relImage, ← ξ.map_relImage x this, j.dist_eq, ξ.dist_eq m (M.field.toClass.relImage x this)]; exact l.le

end IsFarLeg
end SteinbergForms.Sheets.Closure
