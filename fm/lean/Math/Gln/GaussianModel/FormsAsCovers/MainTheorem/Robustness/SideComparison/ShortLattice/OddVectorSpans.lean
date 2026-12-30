import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.TwistHallCondition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.OddSubmodules

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Join.Short
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Submodule MulOpposite Robustness.Values Summit.Weak
variable {K V W J : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W]

theorem exists_img [Fintype J] {S : Submodule Kᵐᵒᵖ (J → K)} (stable : ∀ c : K, ∀ v ∈ S, ev c • v ∈ S) :
    ∃ Q : Matrix J J K, S ≤ Mx.img (Q.map od) ∧ Rk (Mx.img (Q.map od)) S = 0 := by
  classical
  obtain ⟨Q, o, k⟩ := (Summit.Model.exists_shows (ι := S.subtype) (by simp)).choose_spec.exists_odd fun c v => ⟨⟨_, stable c v v.2⟩, rfl⟩
  choose W e using fun i j => exists_oddEmbedding_eq ((o.apply i).apply j)
  exact ⟨W, (Matrix.ext e : Matrix.map W od = Q) ▸ ⟨fun v m => ⟨v, k.fix ⟨v, m⟩⟩, by simpa using k.dense⟩⟩

variable (f : K → Module.End Kᵐᵒᵖ V) (U : Submodule Kᵐᵒᵖ V)

def odds : Set V := {ξ ∈ U | ∀ c, f c ξ = op (ev c) • ξ}

def Spans : Prop := Rk U (span _ (odds f U)) = 0

namespace Spans
variable {f U} {f' : K → Module.End Kᵐᵒᵖ W} {g : V →ₗ[Kᵐᵒᵖ] W}

theorem iSup {ι : Sort*} {U : ι → Submodule Kᵐᵒᵖ V} (h : ∀ i, Spans f (U i)) : Spans f (⨆ i, U i) :=
  Rk.iSup_eq_zero.2 fun i => bot_unique ((Rk.anti_right (span_mono fun _ => And.imp_left (mem_iSup_of_mem i))).trans (h i).le)

theorem sup {U'} (h : Spans f U) (k : Spans f U') : Spans f (U ⊔ U') := sup_eq_iSup U U' ▸ iSup (Bool.rec k h)

theorem map (h : Spans f U) (comm : ∀ c ξ, f' c (g ξ) = g (f c ξ)) : Spans f' (U.map g) :=
  bot_unique ((Rk.anti_right ((map_span_le g (odds f U) _).2 fun ξ m => subset_span (s := odds f' (U.map g)) ⟨⟨ξ, m.1, rfl⟩, fun c => by rw [comm, m.2, map_smul]⟩)).trans ((Rk.map_le ..).trans h.le))

variable (J) in
theorem pi [Finite J] (h : Spans f U) : Spans (f · |>.compLeft J) (.pi .univ fun _ => U) := by
  classical
  rw [← iSup_map_single]
  exact iSup fun i => h.map fun c ξ => funext (Pi.apply_single (fun _ => f c) (fun _ => map_zero _) i ξ)

theorem ker (h : Spans f U) (closed : Saturated (⊥ : Submodule Kᵐᵒᵖ W)) (comm : ∀ c ξ, f' c (g ξ) = g (f c ξ)) : Spans f (U ⊓ g.ker) := by
  refine bot_unique (le_trans (Rk.anti_right fun ξ m => ?_) ((Rk.inf_inf U g.ker (span _ (odds f U)) g.ker).trans (by rw [h, Rk.self, add_zero]; rfl)))
  obtain ⟨n, k, v, rfl⟩ := mem_span_set'.1 m.1
  let φ : (Fin n → K) →ₗ[Kᵐᵒᵖ] V := ⟨⟨fun x => ∑ i, op (x i) • (v i).1, by simp [add_smul, Finset.sum_add_distrib]⟩, by simp [Finset.smul_sum, mul_smul]⟩
  have turn (c x) : f c (φ x) = φ (ev c • x) := by simp [φ, (v _).2.2, mul_smul]
  obtain ⟨Q, le, null⟩ := exists_img (S := (g ∘ₗ φ).ker) fun c x (z : g (φ x) = 0) => show g (φ _) = 0 by rw [← turn, ← comm, z, map_zero]
  obtain ⟨x, e⟩ := @le (k · |>.unop) m.2
  refine Set.mem_of_eq_of_mem (y := ∑ j, op (x j) • φ (od <| Q · j)) ((congrArg φ e).symm.trans ?_) (sum_smul_mem _ _ fun j _ => subset_span
    ⟨⟨sum_smul_mem U (t := .univ) (fun i => op (od (Q i j))) fun i _ => (v i).2.1, closed.comap (g ∘ₗ φ) null (Mx.mem_img.2 ⟨Pi.single j 1, Matrix.mulVec_single_one ..⟩)⟩, fun c => ?_⟩)
  · simp only [← map_smul, ← map_sum]; exact congrArg φ (Matrix.mulVec_eq_sum x (Q.map od))
  rw [turn, ← map_smul]; exact congrArg φ (funext fun _ => commute_evenEmbedding_oddEmbedding ..)

theorem inf_comap {U'} (h : Spans f U) (k : Spans f' U') (closed : Saturated (⊥ : Submodule Kᵐᵒᵖ W)) (comm : ∀ c ξ, f' c (g ξ) = g (f c ξ)) : Spans f (U ⊓ U'.comap g) := by
  have both : Spans (fun c => (f c).prodMap (f' c)) (U.prod U') := LinearMap.prod_eq_sup_map U U' ▸ (h.map (by simp)).sup (k.map (by simp))
  convert (both.ker (f' := f') (g := g ∘ₗ .fst .. - .snd ..) closed (by simp [comm])).map (f' := f) (g := .fst ..) fun _ _ => rfl
  ext; simp [sub_eq_zero]
end Spans

theorem closed_pi (h : Saturated (⊥ : Submodule Kᵐᵒᵖ V)) : Saturated (⊥ : Submodule Kᵐᵒᵖ (J → V)) := fun U z _ k => funext fun x =>
  h (bot_unique (by simpa [z] using Rk.map_le (.proj x) U ⊥)) (mem_map_of_mem (f := .proj x) k)

end FormsAsCovers.Summit.Robustness.Join.Short
