import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.AmbientSum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.JointPresentationBounds

noncomputable section
namespace FormsAsCovers.Summit.Robustness
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks Submodule Bridge
open QuaternionForms (Gauge consts)
open Grand.Variety (ev)
open scoped NNReal ENNReal
variable {R Λ V V' : Type} [Sections R] [Ring Λ] (G : Gauge Λ) [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V'] {k l j : ℕ} {a t ω T : ℚ} {δ ε : ℝ≥0∞}

structure Relates (S : Submodule Λ (V × V')) (A B : Submodule Λ V) (A' B' : Submodule Λ V') (δ : ℝ≥0∞) : Prop where
  fst : G A ((S ⊓ A'.comap (.snd ..)).map (.fst ..)) ≤ δ
  snd : G A' ((S ⊓ A.comap (.fst ..)).map (.snd ..)) ≤ δ
  ker : G ((S ⊓ B.comap (.fst ..)).map (.snd ..)) B' ≤ δ
  ker' : G ((S ⊓ B'.comap (.snd ..)).map (.fst ..)) B ≤ δ

variable {G} in
theorem Relates.of_le {S S' : Submodule Λ (V × V')} {A B A' B'} (h : Relates G S A B A' B' δ) (l : S' ≤ S) (k : G S S' ≤ ε) : Relates G S' A B A' B' (δ + ε) := by
  have near (C) : G (S ⊓ C) (S' ⊓ C) ≤ ε := (G.inf_inf ..).trans (by simpa)
  refine ⟨(G.triangle ..).trans (add_le_add h.fst ((G.map_le ..).trans (near _))), (G.triangle ..).trans (add_le_add h.snd ((G.map_le ..).trans (near _))), ?_, ?_⟩ <;> grw [l]
  exacts [le_add_right h.ker, le_add_right h.ker']

namespace Chart
variable {G} (C : Chart R j) {A : Ambient R Λ} (ψ : Fin (j + 1) → A.Γ ω →ₗ[Λ] V) {U U' : Submodule Λ A.V}

def graph (t : ℚ) : (Fin (j + 1) → A.Γ ω) →ₗ[Λ] V × A.V := .prod (∑ i, ψ i ∘ₗ .proj i) (A.row (C.E · 0 * C.L t) ∘ₗ (A.Γ ω).subtype.compLeft _)

@[simp] theorem graph_apply (ξ) : C.graph ψ t ξ = (∑ i, ψ i (ξ i), ∑ i, A.act (C.E i 0) (A.act (C.L t) (ξ i))) := by simp [graph, Ambient.row]

def left (U : Submodule Λ A.V) : Submodule Λ V := ⨆ i, (U.comap (A.Γ ω).subtype).map (ψ i)

theorem mem_left {v} : v ∈ left ψ U ↔ ∃ ξ : _ → A.Γ ω, (∀ i, (ξ i).1 ∈ U) ∧ ∑ i, ψ i (ξ i) = v := by
  have : left ψ U = (pi .univ fun _ => U.comap (A.Γ ω).subtype).map (LinearMap.lsum Λ (fun _ => A.Γ ω) ℕ ψ) := by
    simp only [left, ← iSup_map_single, Submodule.map_iSup, ← map_comp]; congr! 3; exact LinearMap.ext fun _ => (LinearMap.lsum_piSingle ..).symm
  simp [this]

theorem left_le (U U') : G (left ψ U) (left ψ U') ≤ (j + 1) * G U U' :=
  (G.iSup_le_sum ..).trans ((Finset.sum_le_sum (g := fun _ => G U U') fun i _ => (G.anti_right (le_iSup _ i)).trans ((G.map_le (ψ i) ..).trans (G.comap_le _ U U'))).trans (by simp))

def right (U : Submodule Λ A.V) : Submodule Λ A.V := ⨆ i, A.im (C.E i 0) U

theorem right_le (U U' : Submodule Λ A.V) : G (C.right U) (C.right U') ≤ (j + 1) * G U U' :=
  (G.iSup_le_sum ..).trans ((Finset.sum_le_sum (g := fun _ => G U U') fun i _ => (G.anti_right (le_iSup _ i)).trans (G.map_le _ U U')).trans (by simp))

theorem right_corner (h : ∀ x y, A.Holds U (C.E x y)) : C.right (A.im (C.E 0 0) U) = U := by
  refine le_antisymm (iSup_le fun i => map_le_iff_le_comap.2 (map_le_iff_le_comap.2 fun ξ m => h _ _ _ (h _ _ ξ m))) fun ξ m => ?_
  exact Set.mem_of_eq_of_mem (by simp [-map_mul, -map_sum, A.act_mul, C.units.mul, ← LinearMap.sum_apply, ← map_sum A.act, C.units.sum])
    (sum_mem_iSup fun i => mem_map_of_mem (mem_map_of_mem (h 0 i ξ m)))

variable {C ψ} {p : consts R}

variable (C ψ t p) in
structure Fits : Prop where
  source : C.L t * p = C.L t
  fix (i ξ) : ψ i ((A.whole ω).const p ξ) = ψ i ξ
  ker {ξ : _ → A.Γ ω} : ∑ i, ψ i (ξ i) = 0 → ∀ i, A.act p (ξ i) = 0

namespace Fits
variable (h : C.Fits t ψ p)
include h

theorem eq {ξ ζ : _ → A.Γ ω} (e : ∑ i, ψ i (ξ i) = ∑ i, ψ i (ζ i)) (i) : A.act (C.L t) (ξ i) = A.act (C.L t) (ζ i) := by
  have := congrArg (A.act (C.L t)) (h.ker (ξ := ξ - ζ) (by simp [e]) i)
  rwa [A.act_mul, h.source, map_zero, Pi.sub_apply, Submodule.coe_sub, map_sub, sub_eq_zero] at this

theorem forth (le : U ≤ A.Γ ω) : ((C.graph ψ t).range ⊓ (left ψ U).comap (.fst ..)).map (.snd ..) = C.right (A.im (C.L t) U) := by
  refine le_antisymm ?_ (iSup_le fun i => ?_)
  · rintro _ ⟨_, ⟨⟨ξ, rfl⟩, m⟩, rfl⟩
    rw [graph_apply] at m ⊢
    obtain ⟨ζ, m, e⟩ := (mem_left ψ).1 m
    exact sum_mem_iSup fun i => mem_map_of_mem ⟨_, m i, h.eq e i⟩
  rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩
  refine ⟨(ψ i ⟨ξ, le m⟩, _), ⟨⟨Pi.single i ⟨ξ, le m⟩, ?_⟩, mem_iSup_of_mem i ⟨_, m, rfl⟩⟩, rfl⟩
  rw [graph_apply, Fintype.sum_eq_single i (by simp +contextual), Fintype.sum_eq_single i (by simp +contextual), Pi.single_eq_same]; rfl

theorem back (holds : ∀ x y, A.Holds U (C.E x y)) : ((C.graph ψ t).range ⊓ U.comap (.snd ..)).map (.fst ..) ≤ left ψ (A.im p (A.Γ ω) ⊓ (A.im (C.E 0 0) U).comap (A.act (C.L t))) := by
  rintro _ ⟨_, ⟨⟨ξ, rfl⟩, m⟩, rfl⟩
  rw [graph_apply] at m ⊢
  refine sum_mem_iSup fun i => ⟨_, ⟨⟨_, (ξ i).2, rfl⟩, _, holds 0 i _ m, .trans ?_ (A.act_mul ..).symm⟩, h.fix i (ξ i)⟩
  simp only [LinearMap.snd_apply, map_sum, A.act_mul, ← mul_assoc, C.units.mul, ↓reduceIte]
  rw [Fintype.sum_eq_single i fun _ ne => by simp [ne.symm], if_pos rfl, mul_assoc, C.corner, C.corner, h.source]; rfl

theorem relates {B B' : Submodule Λ A.V} (le : U ≤ A.Γ ω) (le' : B ≤ A.Γ ω) (u : ∀ x y, A.Holds U' (C.E x y)) (b : ∀ x y, A.Holds B' (C.E x y))
    (into : G (A.im (C.L t) U) (A.im (C.E 0 0) U') ≤ δ) (onto : G (A.im (C.E 0 0) U') (A.im (C.L t) U) ≤ δ) (rels : G (A.im (C.L t) B) (A.im (C.E 0 0) B') ≤ δ)
    (ker : G (A.im p (A.Γ ω) ⊓ (A.im (C.E 0 0) B').comap (A.act (C.L t))) B ≤ δ) : Relates G (C.graph ψ t).range (left ψ U) (left ψ B) U' B' ((j + 1) * δ) := by
  refine ⟨(G.anti_right fun v m => ?_).trans ((left_le ψ U (U ⊓ (A.im (C.E 0 0) U').comap (A.act (C.L t)))).trans (by grw [G.self_inf, ← G.map_left, into])), ?_, ?_,
    by grw [h.back b, left_le, ker]⟩
  · obtain ⟨ξ, k, rfl⟩ := (mem_left ψ).1 m
    exact ⟨_, ⟨⟨ξ, graph_apply ..⟩, (C.right_corner u).le (sum_mem_iSup fun i => mem_map_of_mem (k i).2)⟩, rfl⟩
  · rw [h.forth le, ← C.right_corner u]; grw [right_le, onto]
  · rw [h.forth le', ← C.right_corner b]; grw [right_le, rels]

theorem defect {t'} {ψ₀ ψ' : Fin (j + 1) → A.Γ ω →ₗ[Λ] V} {σ q : consts R} {s r : Module.End Λ V} {σ' q' : R} (unit : IsUnit σ')
    (den : ∀ i ξ, s (ψ₀ i ξ) = ψ i ((A.whole ω).const σ ξ)) (num : ∀ i ξ, r (ψ₀ i ξ) = ψ' i ((A.whole ω).const q ξ)) (comm : ∀ i, Commute σ' (C.E i 0) ∧ Commute q' (C.E i 0)) :
    G (((left ψ₀ ⊤).prod U ⊓ (C.graph ψ t).range.comap (s.prodMap (A.act σ'))).map (r.prodMap (A.act q'))) (C.graph ψ' t').range ≤
      (j + 1) * G (A.im (σ' * C.L t' * q - q' * C.L t * σ) (A.Γ ω)) ⊥ + G (A.im (σ' * q' - q' * σ') U) ⊥ := by
  let E := C.right (A.im (σ' * C.L t' * q - q' * C.L t * σ) (A.Γ ω)) ⊔ A.im (σ' * q' - q' * σ') U
  have small := ((G.map_le (.inr Λ V A.V) ..).trans (G.comap_le (A.act σ') E ⊥)).trans ((G.sup_le_add ..).trans (add_le_add_left (by simpa [right] using C.right_le (G := G) _ ⊥ :
    _ ≤ (j + 1) * G (A.im (σ' * C.L t' * q - q' * C.L t * σ) (A.Γ ω)) ⊥) _))
  rw [comap_bot, LinearMap.ker_eq_bot.2 ((Module.End.isUnit_iff _).1 (unit.map A.act)).1, Submodule.map_bot] at small
  refine (G.mono_left ?_).trans ((G.sup_self ..).trans_le ((G.anti_right bot_le).trans small))
  rintro _ ⟨⟨u, v⟩, ⟨⟨m, k⟩, ζ, e⟩, rfl⟩
  obtain ⟨ξ, -, rfl : _ = u⟩ := (mem_left ψ₀).1 m
  simp only [graph_apply, LinearMap.prodMap_apply, Prod.mk.injEq, map_sum, den] at e
  refine mem_sup.2 ⟨_, ⟨A.act q' v - ∑ i, A.act (C.E i 0) (A.act (C.L t') (A.act q (ξ i))), mem_sup.2 ⟨_, neg_mem (sum_mem_iSup fun i =>
    mem_map_of_mem (mem_map_of_mem (ξ i).2)), _, mem_map_of_mem k, ?_⟩, rfl⟩, _, ⟨((A.whole ω).const q <| ξ ·), graph_apply ..⟩, Prod.ext (by simp [num]) (sub_add_cancel ..)⟩
  have := congrArg (A.act q') e.2
  simp only [h.eq e.1, show ∀ ξ, ((A.whole ω).const σ ξ).1 = A.act σ ξ from fun _ => rfl, map_sum, A.act_mul, (comm _).2.left_comm] at this
  simp only [map_sub, LinearMap.sub_apply, map_sum, A.act_mul, (comm _).1.left_comm, ← this, Finset.sum_sub_distrib, mul_assoc]; abel
end Fits
end Chart

variable {G} {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup L n} {X : Scheme c.R k l} {C : Chart c.R j}
  {A : Ambient c.R Λ} {π : ℚ → ℚ → c.R → consts c.R} {m : ℝ≥0}

theorem Matches.relates {𝓓 Z} {ψ : _ → A.Γ X.ω →ₗ[Λ] V} (h : Matches c X C A G π T m δ 𝓓 a t) (k : Mimics c X C A G π T m δ (t + a)) (fits : C.Fits (t + a) ψ (π (t + a) (t + a) 1))
    (free : A.IsThick G c.Y {0, T} m A.Γ) (thick : A.IsThick G c.Y {0, T} m Z) (scalar : Blur.True.IsScalar (c.Θ a)) :
    G (C.graph ψ (t + a)).range ((A.Γ (t + a)).comap (.snd ..)) ≤ (j + 1) * δ ∧
    Relates G (C.graph ψ (t + a)).range (Chart.left ψ (A.im (π t (t + a) (c.Θ a)) (A.Γ X.ω))) (Chart.left ψ (X.rels A π (t + a) ⊔ X.rows A π T Z (t + a)))
      (A.im (c.Θ a) (A.Γ t)) (Z (t + a)) ((j + 1) * (δ + δ)) := by
  have holds {Z} (h : A.IsThick G c.Y {0, T} m Z) (t x y) : A.Holds (Z t) (C.E x y) := h.1.1.2 (by simpa [sections] using const_mem (C.const x y).1)
  have le (x : consts c.R) : A.im x (A.Γ X.ω) ≤ A.Γ X.ω := map_le_iff_le_comap.2 (A.holds x.2 _)
  have mul (x y U) : A.im x (A.im y U) = A.im (x * y) U := by simp only [Ambient.im, map_mul, Module.End.mul_eq_comp, map_comp]
  refine ⟨?_, fits.relates (le _) ((k.sub thick.le).trans (le _)) (fun x y => (holds free t x y).im (scalar.commute _).symm) (holds thick _)
    (le_add_right (by rw [mul, mul]; exact h.into))
    (le_add_right (by rw [mul, mul]; exact h.onto)) (by rw [Ambient.im, Submodule.map_sup]; exact (G.sup_le_add ..).trans (add_le_add ((G.anti_right bot_le).trans k.rels) (k.rows thick).1)) ?_⟩
  · rw [← G.map_left, ← C.right_corner (holds free (t + a))]
    grw [← k.into free, ← C.right_le]
    exact G.mono_left (by rintro _ ⟨_, ⟨ξ, rfl⟩, rfl⟩; rw [Chart.graph_apply]; exact sum_mem_iSup fun i => mem_map_of_mem (mem_map_of_mem (ξ i).2))
  exact k.back inf_le_left (k.sub thick.le) le_sup_left ((G.mono (map_le_iff_le_comap.2 inf_le_right) (map_mono le_sup_right)).trans (k.rows thick).2)

end FormsAsCovers.Summit.Robustness
