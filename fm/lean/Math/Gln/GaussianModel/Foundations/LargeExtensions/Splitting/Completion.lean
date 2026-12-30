import Gln.GaussianModel.Foundations.LargeExtensions.Splitting.LimitStability
import Gln.GaussianModel.Foundations.LargeExtensions.Splitting.Compositum
import Gln.GaussianModel.Foundations.Limit.Main

noncomputable section
namespace GaussianFoundations.Splitting
open Lin.Sub Galois Topology
open Filter hiding map comap
variable {L K : Lin} [Tensor L] [Degrees L] {ι : Type} [Finite ι]

section
variable [Tensor K] [Degrees K]

structure IsCompletion (φ : Ext L K) : Prop where
  dense (ι : Type) [Finite ι] : DenseRange fun X : L.Sub ι => φ X
  div : Function.Surjective φ.div
  best {ι : Type} [Finite ι] {Y : K.Sub ι} : Bdl Y → ∀ ε > 0, ∃ X, Bdl X ∧ dist (φ X) Y ≤ ε ∧ ht X ≤ ht Y + ε

theorem Tilt.deg_ext (φ : Ext L K) (t : Tilt (L.Sub ι)) (D) {X} (x : Bdl X) : (t.map (φ ·)).deg (fun i => φ.div (D i)) (φ X) = t.deg D X := by
  simp [Tilt.deg, φ.deg_eq D x, ← Hom.map_inf]

namespace IsCompletion
variable {φ : Ext L K} (h : IsCompletion φ)
include h

theorem keepsSlopes : KeepsSlopes φ := fun ι _ t D w => by
  refine le_antisymm (Tilt.h0_le _ _ fun Y y => le_of_forall_pos_le_add fun ε e => ?_)
    (t.h0_le D fun X x => by simpa [t.deg_ext φ D x] using (t.map (φ ·)).le_h0 (fun i => φ.div (D i)) (φ.bdl_iff.2 x) w)
  have c := (((continuous_vol fun i => φ.div (D i)).fun_add (t.map (φ ·)).continuous_sum).fun_add (continuous_rk.const_mul w))
  obtain ⟨δ, p, c⟩ := Metric.continuous_iff.1 c Y _ (half_pos e)
  obtain ⟨X, x, d, l⟩ := h.best y _ (lt_min (half_pos p) (half_pos e))
  have a := t.le_h0 D x w
  rw [← t.deg_ext φ D x, ← φ.rk_eq] at a; generalize t.h0 D w = m at a
  unfold Tilt.deg deg at a ⊢
  linarith [neg_lt_of_abs_lt (c _ (d.trans_lt (min_lt_of_left_lt (half_lt_self p)))), min_le_right (δ / 2) (ε / 2), φ.ht_eq x]

variable [Complete K]

theorem tendsto_step (t : Tilt (K.Sub ι)) (D : ι → L.Div) : ∀ᵐ s, ∀ (f : ℕ → K.Sub ι → L.Sub ι) (X : ℕ → L.Sub ι),
    (t.All fun Z => Tendsto (fun n => φ (f n Z)) atTop (𝓝 Z)) → (∀ n, Bdl (X n)) →
    (∀ ε > 0, ∀ᶠ n in atTop, (t.map (f n)).h0 D (-s) ≤ (t.map (f n)).deg D (X n) - s * rk (X n) + ε) →
      Tendsto (fun n => φ (X n)) atTop (𝓝 (t.step (fun i => φ.div (D i)) s)) :=
  (t.ae_continuousAt _).mono fun s c f X lim b m => t.tendsto_of_nearly _ lim c (fun n => φ.bdl_iff.2 (b n)) fun ε e => (m ε e).mono fun n m => by
    rwa [← h.keepsSlopes, ← Tilt.deg_ext φ _ D (b n), ← φ.rk_eq, Tilt.map_map] at m

theorem c4 (c : FreeC4 L) : C4 K := by
  refine c4_of_dense (P := Class.image φ.toHom ⊤) (fun ι _ => (h.dense ι).mono (by exact fun _ ⟨X, e⟩ => ⟨X, trivial, e⟩))
    (fun g _ ⟨X, _, e⟩ => ⟨perm g X, trivial, e ▸ φ.map_perm g X⟩) fun ι κ _ _ D E S t t' o o' => ?_
  have old {ι : Type} [Finite ι] {S} {t : Tilt (K.Sub ι)} (o : t.All fun X => Class.image φ.toHom ⊤ X ∧ On S X) :
      ∃ s : Tilt (L.Sub ι), s.All (On S).Mem ∧ s.map (φ ·) = t := by
    induction t with
    | nil => exact ⟨.nil, ⟨⟩, rfl⟩
    | cons a Z t ih => obtain ⟨⟨⟨X, -, rfl⟩, x⟩, o⟩ := o; obtain ⟨s, k, rfl⟩ := ih o; exact ⟨.cons a X s, ⟨φ.on_iff.1 x, k⟩, rfl⟩
  have same {ι : Type} [Finite ι] {t : Tilt (L.Sub ι)} {D μ} (k : t.HasSlopes D μ) : (t.map (φ ·)).law (fun i => φ.div (D i)) = μ :=
    Tilt.hasSlopes_iff.1 ⟨k.1, k.2, fun w => (h.keepsSlopes t D w).trans (k.3 w)⟩
  obtain ⟨D, rfl⟩ := h.div.comp_left D; obtain ⟨E, rfl⟩ := h.div.comp_left E
  obtain ⟨t, x, rfl⟩ := old o; obtain ⟨t', y, rfl⟩ := old o'
  obtain ⟨μ, ν, p, q, r⟩ := c D E x y
  refine adds_of_law whole whole whole (Eq.trans (b := μ.conv ν) ?_ (congrArg₂ _ (same p) (same q)).symm)
  rw [← same r]; exact congrArg₂ (fun (t : Tilt (K.Sub (ι × κ))) F => t.law F) (by simp [Tilt.tens]) (by simp)

end IsCompletion

theorem mem_closure_on [Invariant K] [Complete K] {S} {Y : K.Sub ι} (o : On S Y) : Y ∈ closure {X | Bdl X ∧ On S X} :=
  Metric.mem_closure_iff.2 fun _ e => let ⟨_, _, d⟩ := Tilt.exists_step_near Y e
    ⟨_, ⟨Tilt.bundle_tilt_step .., Tilt.All.on_step _ (by simpa) _⟩, (dist_comm ..).trans_lt d⟩

end

variable (L) [Invariant L] [PreModel₂ L]

theorem exists_completion : ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (_ : Degrees K) (_ : Invariant K) (φ : Ext L K), IsCompletion φ := by
  obtain ⟨M, _, ⟨Λ⟩⟩ := Limit.exists_power L
  let F : SubField M := ⟨(Class.image Λ.emb.toHom ⊤).closure, Class.closed_closure _, fun g X x =>
    map_mem_closure (f := (perm g ·)) (perm g).continuous x fun _ ⟨X, _, e⟩ => ⟨perm g X, trivial, e ▸ Λ.emb.map_perm g X⟩⟩
  obtain ⟨i, e⟩ : ∃ i : SitedFieldEmbedding L F.lin, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), F.incl (i X) = Λ.emb X :=
    F.incl.exists_lift ⟨Λ.emb.toEmb, Λ.emb.map_perm⟩ fun _ _ X => F.range_incl.ge (Class.le_closure _ ⟨X, trivial, rfl⟩)
  have dense (ι : Type) [Finite ι] : DenseRange fun X : L.Sub ι => i X := Metric.denseRange_iff.2 fun Y ε p => by
    obtain ⟨_, ⟨X, -, rfl⟩, d⟩ := Metric.mem_closure_iff.1 (F.incl_mem Y) ε p
    exact ⟨X, by rwa [← F.incl.dist_eq, e]⟩
  let d := Roots.induced F.incl.toEmb fun ι _ => (dense ι).dense_of_mapsTo i.continuous Degrees.dense fun X x => by simpa [e, Λ.emb.bdl_iff] using x
  let _ : Degrees F.lin := { d with
    divisors := Degrees.divisors L
    vol D X := vol (fun i => Λ.emb.div (D i)) (F.incl X)
    continuous_vol _ := d.continuous_vol _
    vol_zero := by simp
    vol_bot := by simp
    vol_add _ V _ := by simp only [map_add, vol_add_const, Emb.rk_eq, Λ.emb.divisorDegree_div]; rfl
    vol_prod _ _ _ _ := by rw [Lax.map_prod, ← vol_prod]; congr; simp [funext_iff]
    vol_diagonal D E := by rw [← Degrees.vol_diagonal (L := L), ← Λ.emb.vol_eq]; simp
    exact h := d.exact fun k x z => h k x fun i l => z i (Λ.emb.div_mono l) }
  have inv : Invariant F.lin := ⟨fun g X (x : Bdl (F.incl X)) => show Bdl (F.incl (perm g X)) by simpa,
    fun g X x => (congrArg ht (F.incl.map_perm g X)).trans (ht_perm (L := M) g x), fun g D X => (congrArg (vol _) (F.incl.map_perm g X)).trans (vol_perm ..)⟩
  refine ⟨F.lin, inferInstance, inferInstance, _, inv,
    ⟨i.toEmb, show Bdl (F.incl _) ↔ _ by rw [e, Λ.emb.bdl_iff], fun x => (congrArg ht (e _)).trans (Λ.emb.ht_eq x), .id, fun _ _ => rfl, fun _ => rfl,
      fun D X => (congrArg _ (e X)).trans (Λ.emb.vol_eq D X), i.map_perm⟩, dense, Function.surjective_id, fun {ι _ Y} y ε p => ?_⟩
  obtain ⟨A, a⟩ := Metric.denseRange_iff.1 (dense ι) Y _ (div_pos p three_pos)
  obtain ⟨X, t⟩ := Λ.exists_to (F.incl Y)
  obtain ⟨n, ⟨Z, z, d, l⟩, k⟩ := (((Λ.ht_le_iff t).1 ⟨y, le_rfl⟩ _ (div_pos p three_pos)).and
    ((t.tendsto_dist (Λ.to_emb A)).eventually_lt_const (u := ε / 3) (by rwa [← e, Emb.dist_eq]))).exists
  refine ⟨Z, z, (dist_triangle_right (i Z) Y (i A)).trans ?_, (div_one _).ge.trans (l.trans (add_le_add le_rfl (by linarith : ε / 3 ≤ ε)))⟩
  rw [Emb.dist_eq]; linarith [dist_triangle Z (X n) A]

theorem FreeC4.exists_completion_keepsSlopes (c : FreeC4 L) : ∃ (K : Lin) (_ : World K) (φ : Ext L K), IsCompletion φ ∧ KeepsSlopes φ ∧ C4 K :=
  let ⟨K, _, _, _, _, φ, h⟩ := exists_completion L
  ⟨K, (h.c4 c).world fun ι _ _ => let ⟨Φ, p, k⟩ := PreModel₂.exists_packing (L := L) ι; ⟨φ Φ, p.hom φ.toHom, φ.neutral_iff.2 k⟩, φ, h, h.keepsSlopes, h.c4 c⟩

end GaussianFoundations.Splitting
