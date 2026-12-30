import Gln.GaussianModel.SteinbergForms.Descent.Shadows.MinimalGrowthKey
import Gln.GaussianModel.SteinbergForms.Descent.Shadows.CoinSubspaceClasses

noncomputable section
namespace SteinbergForms.Descent.Shadow
open GaussianFoundations Filter Topology

variable {Ω : ℕ → Lin} [∀ i, Tensor (Ω i)] {I Λ : Type} [DecidableEq I] [DecidableEq Λ] {X : Scene Ω I} {p : Probe Λ X} {l : Λ} {n : ℤ}
  {E G : Obj X} {a v : ℕ → ℕ} {ε μ δ : ℝ} {A : ℕ → Set Site}

def Obj.Off (E : Obj X) (A : ℕ → Set Site) : Prop := ∀ i n S, On (A i)ᶜ ((E.cx i).sub n S)

namespace Probe

theorem Along.saturate (h : p.Along l v) (large : Tendsto (fun i => (v i : ℝ)) X.𝒰 atTop) (le : ∀ i, a i ≤ v i)
    (t : Tendsto (fun i => (a i / v i : ℝ)) X.𝒰 (𝓝 ε)) (U : p.Rays l n E) : ∃ V ≥ U, ∀ C : p.Rays l n E, ∃ D ≤ C, size 0 D = size 0 C ∧
      ε * size v D + (1 - ε) * size 0 C - size a C ≤ ε * size v U + (1 - ε) * size 0 V - size a V := by
  have (i : ℕ) : ∃ V ≥ U i, ∀ C : Ray (value (p.K i) (E.cx i)) l (p.j i) n p.S, ∃ D ≤ C, D.rank 0 = C.rank 0 ∧
      (Window (value (p.K i) (E.cx i)) l (p.j i) (1 * v i) → a i * D.rank (v i) + (v i - a i) * C.rank 0 - v i * C.rank (a i) ≤
        a i * (U i).rank (v i) + (v i - a i) * V.rank 0 - v i * V.rank (a i)) := by
    by_cases w : Window (value (p.K i) (E.cx i)) l (p.j i) (1 * v i)
    · obtain ⟨β, k⟩ := Ray.exists_correction w n p.S (le i) (one_mul _).ge
      obtain ⟨V, x, y⟩ := (k (U i)).2
      exact ⟨V, x, fun C => let ⟨D, d, e, z⟩ := (k C).1; ⟨D, d, e, fun _ => z.trans y⟩⟩
    · exact ⟨_, le_rfl, fun C => ⟨C, le_rfl, rfl, fun k => (w k).elim⟩⟩
  choose V x D d e b using this
  have r := h.zero.tendsto (n := n) (E := E); have s := (h.mono (a := a) 1 (by simp [le])).tendsto (n := n) (E := E)
  have k (D C) := ((t.mul (h.tendsto (n := n) (E := E) D)).add ((t.const_sub 1).mul (r C))).sub (s C)
  refine ⟨V, x, fun C => ⟨fun i => D i (C i), fun i => d i (C i), by simp only [size, limRank, Pi.zero_apply, e], le_of_tendsto_of_tendsto (k ..) (k ..) ?_⟩⟩
  filter_upwards [h.window 1, large.eventually_gt_atTop 0] with i w z
  simp only [Pi.zero_apply]; field_simp
  linear_combination (p.c i : ℝ) * b i (C i) fun m b => exact_value (w m b) _

variable [Finite I] (c : ∀ i, (A i).Countable) (off : ∀ i, On (A i)ᶜ (p.K i).sub) (mov : ∀ i S, Movable (A i) (X.P i S))
include c off mov

theorem IsImage.moved {U V : p.Rays l n E} (h : IsImage U) (e : E.Off A) (o : ∀ i, On (A i)ᶜ ((V i).sub 0)) : ∃ (B : Obj X) (b : B.Hom E), B.Off A ∧
    size 0 (V ⊓ Probe.push b ⊤) = size 0 (V ⊓ U) ∧ ∀ a, size a (Probe.push b (⊤ : p.Rays l n B)) = size a U := by
  obtain ⟨B, b, rfl⟩ := h
  have ne i := moves_neBot (c i)
  have (i : ℕ) : ∀ᶠ g in moves (A i), perm g (p.K i).sub = (p.K i).sub ∧ perm g ((V i).sub 0) = (V i).sub 0 ∧
      ∀ n S, perm g ((E.cx i).sub n S) = (E.cx i).sub n S ∧ On (A i)ᶜ (perm g ((B.cx i).sub n S)) ∧ X.P i S (perm g ((B.cx i).sub n S)) :=
    (moves_fix (off i)).and <| (moves_fix (o i)).and <| eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun S =>
      (moves_fix (e i n S)).and (((moves_off (c i) _).and (mov i S)).mono fun _ h => ⟨h.1, h.2 (B.isIn i n S) h.1⟩)
  choose g k w e m x using fun i => (this i).exists
  let B' : Obj X := ⟨fun i => (B.cx i).map (perm (g i)).toHom, x, by simpa only [Cx.h_map] using B.bounded⟩
  let b' : B'.Hom E := fun i => Shadow.moved (b i) _ (e i)
  have same (i m) : (Probe.push b' (⊤ : p.Rays l n B') i).sub m = perm (g i) ((Probe.push b (⊤ : p.Rays l n B) i).sub m) :=
    image_moved _ (b i) _ _ _ _ (e i) (k i)
  refine ⟨B', b', m, congrArg (limUnder _) (funext fun i => ?_), fun a => by simp only [size, limRank, Ray.rank, same, Emb.rk_eq]⟩
  refine congrArg (fun x => p.c i * (x - _) : ℝ → ℝ) (Eq.trans ?_ ((perm (g i)).rk_eq _))
  exact congrArg rk ((congrArg₂ (· ⊓ ·) (w i).symm (same i 0)).trans (Hom.map_inf ..).symm)

theorem Along.generated (h : p.Along l v) (large : Tendsto (fun i => (v i : ℝ)) X.𝒰 atTop) (e : E.Off A) (n) (d : 0 < δ) :
    ∃ (B : Obj X) (b : B.Hom E), B.Off A ∧ size 0 (⊤ : p.Rays l n E) ≤ size 0 (push b (⊤ : p.Rays l n B)) + δ ∧
      ∀ U ≤ push b (⊤ : p.Rays l n B), size 0 (push b (⊤ : p.Rays l n B)) ≤ size 0 U → size v (push b (⊤ : p.Rays l n B)) ≤ size v U + δ := by
  have z := h.isRank.nonneg (⊤ : p.Rays l n E)
  obtain ⟨κ, k, big⟩ : ∃ κ > 0, κ * δ = size v (⊤ : p.Rays l n E) + δ := ⟨_, by positivity, div_mul_cancel₀ (size v (⊤ : p.Rays l n E) + δ) d.ne'⟩
  obtain ⟨Y, y, m⟩ := h.exists_least large n E k.le d
  obtain ⟨B, b, o, -, s⟩ := y.moved (V := ⊤) c off mov e fun i =>
    Class.inf _ (value_mem (off i) (fun _ _ _ => e ..) _ _) (Class.comap _ (Class.bot _))
  refine ⟨B, b, o, ?_⟩
  simp only [s]
  exact ⟨le_of_mul_le_mul_left (by linarith [m ⊤, h.isRank.nonneg Y]) k, fun U _ u => by linear_combination m U + κ * u⟩

theorem Along.sup (h : p.Along l v) (large : Tendsto (fun i => (v i : ℝ)) X.𝒰 atTop) (e : E.Off A) (f : E.Hom G) (U : p.Rays l n E)
    (o : ∀ i, On (A i)ᶜ ((U i).sub 0)) (μ0 : 0 ≤ μ) (d : 0 < δ) : ∃ (B : Obj X) (b : B.Hom E), B.Off A ∧
      μ * size 0 U - size v (push f U) ≤ μ * size 0 (push b (⊤ : p.Rays l n B)) - size v (push (f.comp b) (⊤ : p.Rays l n B)) + δ := by
  by_contra! no
  obtain ⟨M, m⟩ : ∃ M, ∀ Q ∈ ({E, G} : Set _), size 0 (⊤ : p.Rays l n Q) + (p.move l (v ·)).h (n - 1) Q ≤ M ∧ (p.move l (v ·)).h n Q ≤ M :=
    ((Set.toFinite _).eventually_all.2 fun _ _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)).exists
  obtain ⟨ε, ⟨pos, le⟩, small⟩ : ∃ ε ∈ Set.Ioo 0 1, ((4 * μ + 2) * M + μ + 1) * ε < δ :=
    (Eventually.and (Ioo_mem_nhdsGT one_pos) (nhdsWithin_le_nhds (((continuous_const_mul _).tendsto' 0 0 (by simp)).eventually_lt_const d))).exists
  have t := (tendsto_nat_floor_mul_div_atTop pos.le).comp large
  have large' := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_nat_floor_atTop.comp (large.const_mul_atTop pos))
  have av i : ⌊ε * v i⌋₊ ≤ v i := Nat.floor_le_of_le (mul_le_of_le_one_left (v i).cast_nonneg le.le)
  obtain ⟨a, av, t, large'⟩ : ∃ a : ℕ → ℕ, (∀ i, a i ≤ v i) ∧ Tendsto (fun i => (a i / v i : ℝ)) X.𝒰 (𝓝 ε) ∧ Tendsto (fun i => (a i : ℝ)) X.𝒰 atTop :=
    ⟨_, av, t, large'⟩
  have h' := h.mono (a := a) 1 (by simp [av])
  obtain ⟨V, uv, sat⟩ := h.saturate large av t (push f U)
  have lo (Q) (q : Q ∈ ({E, G} : Set _)) (C : p.Rays l n Q) : size 0 C ≤ size a C + ε * M := by
    linear_combination (h'.after large' h av t C).1 + ε * ((m Q q).1 + h.zero.isRank.mono (le_top (a := C)))
  have := (h'.nearly large' n E).value_le (h'.nearly large' n G) (h.zero.isLinear f) (h'.isLinear f) (fun _ u => IsImage.push u f)
    (fun _ u => IsImage.pull u f) uv μ0 (inv_pos.2 pos).le (lo E (by simp)) (lo G (by simp))
    (S := μ * size 0 U - size 0 V - ε⁻¹ * (size a V - size 0 V) + (μ + 1) * ε - δ)
    (by
      have := (h'.after large' h av t (⊥ : p.Rays l n E)).2
      rw [h'.isRank.bot, h.zero.isRank.bot] at this
      linear_combination this + ε * ((m E (by simp)).2 + h.zero.isRank.nonneg (⊤ : p.Rays l n E))) fun Y y => ?_
  · linarith
  obtain ⟨B, b, oB, x, s⟩ := IsImage.moved c off mov y e o
  refine ⟨_, ⟨B, b, rfl⟩, x, s _, s _, fun C bc => ?_⟩
  obtain ⟨B', g, oB', onto, gen⟩ := h.generated c off mov large oB n pos
  obtain ⟨D, dc, same, short⟩ := sat C
  have bad := no B' (b.comp g) oB'
  have x := h.zero.now.tame.le_comp n g b
  rw [← size_push, ← size_push, ← size_push, ← size_top] at x
  rw [push_comp _ f, push_comp g, ← push_comp b f] at bad; rw [push_comp] at x; rw [← push_comp] at bc
  generalize push g (⊤ : p.Rays l n B') = Z, f.comp b = k at *
  have y := gen (Z ⊓ pull k D) inf_le_left <| by
    linarith [(h.zero.isLinear k).exact Z D, h.zero.isRank.mono (sup_le (((h.isLinear k).gc.monotone_l (le_top (a := Z))).trans bc) dc)]
  have z : size v D - size v (push f U) ≤ size 0 C - size 0 V + ε⁻¹ * (size a C - size 0 C - (size a V - size 0 V)) := by field_simp; linarith
  linear_combination bad.le + μ * (x + onto) + y + z + (h.isLinear k).exact Z D + h.isRank.mono (le_sup_left (a := push k Z) (b := D))

end Probe
end SteinbergForms.Descent.Shadow
