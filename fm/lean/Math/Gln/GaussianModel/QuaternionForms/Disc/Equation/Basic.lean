import Gln.GaussianModel.QuaternionForms.Disc.Equation.RankOneLattices
import Gln.GaussianModel.QuaternionForms.Disc.Kernel.Theorems
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.SubstitutionCalculus02

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open PowerSeries (X C)
open scoped ENNReal PowerSeries Pointwise

variable {F D R : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing R] {c : Const F →ᵣ R}
  {S : Scaling F D} {A P P' Q Q' : Profile D} {σ : D} {a a' b : Pair F} {g : 𝔖} {γ : Type*} [MulAction 𝔖 γ] {z : γ}

namespace Equations

scoped instance : HasConst (𝒪 F) := ⟨_, _, _, VField.serves F⟩

section
omit [VComplete F]
variable (T : SeriesSpace F) {K : RIdeal (𝒪 F)⟦X⟧}

@[elab_as_elim] theorem pair_induction {p : Pair F → Prop} (h : a ⫫ z) (var : ∀ i a, a ⫫ z → p (ConfigurationRing.var F i a)) (add : ∀ a b, p a → p b → p (a + b))
    (mul : ∀ a b, a ⫫ z → p a → p b → p (a * b)) : p a := by
  have m := Act.mem_closure_apart (s := {b | ∃ i a, ConfigurationRing.var F i a = b}) (fun g _ ⟨i, a, e⟩ => ⟨i, g • a, by simp [← e]⟩)
    (a := a) (RTensor.mem (fun a => Subring.subset_closure (by exact ⟨0, _, (ConfigurationRing.var F 0).const a⟩)) (fun i a => Subring.subset_closure (by exact ⟨i, a, rfl⟩)) a) h
  have fix {α : Type} [MulAction 𝔖 α] {x : α} (e : ∀ g : 𝔖, g • x = x) : x ⫫ z := h.of fun g _ => e g
  refine And.right (a := a ⫫ z) ?_
  clear h
  induction m using Subring.closure_induction with
  | mem _ m =>
    obtain ⟨⟨i, a, rfl⟩, h⟩ := m
    obtain ⟨b, e, k⟩ := NHom.exists_preimage_apart _ h
    exact ⟨h, e ▸ var i b k⟩
  | zero => exact ⟨fix (by simp), by simpa using var 0 0 (fix (by simp))⟩
  | one => exact ⟨fix (by simp), by simpa using var 0 1 (fix (by simp))⟩
  | add _ _ _ _ i j => exact ⟨add_apart i.1 j.1, add _ _ i.2 j.2⟩
  | neg _ _ i => exact ⟨neg_apart i.1, by simpa using mul _ _ (fix (by simp)) (var 0 (-1) (fix (by simp))) i.2⟩
  | mul _ _ _ _ i j => exact ⟨mul_apart i.1 j.1, mul _ _ i.1 i.2 j.2⟩

theorem fixed_of_frame {f : Frame} (l : Lies (range f) z) (e : g • f = f) : g • z = z := l.fixed (forall_mem_range.2 (Frame.smul_eq_iff.1 e))

theorem pair_smul (e : g • T.frames 0 = T.frames 0) (a) : T.pair (g • a) = g • T.pair a := Act.smul_eq_iff.1 (fixed_of_frame T.lies_pair e) a

theorem pair_base {q : Const F} (h : q ⫫ T.frames 0) : T.pair (ConfigurationRing.base F _ q) = C (𝒪.ofConst F q) := by
  simpa using T.pair_snd ((𝒪.ofConst F).apart h)

variable {T} in
theorem pair_mem_stab (k : T.IsKernel K) (h : a ⫫ T.frames 0) [VComplete F] : T.pair a ∈ RIdeal.stab K := by
  refine pair_induction h (Fin.forall_fin_two.2 ⟨fun a h => ?_, fun a h => ?_⟩) (by simp +contextual [add_mem]) (by simp +contextual [mul_mem])
  · exact T.pair_fst h ▸ k.stable (T.frames_zero_fst ▸ Frame.apart_fst h)
  · obtain ⟨f, rfl, l⟩ := k.exists_img
    exact T.pair_snd h ▸ (Series.C_apart₁ (l.of_frame h)).comm.mem_stab

theorem series_pair (y : Point (𝒪.ofConst F)) (w : Point (ConfigurationRing.base F (Fin 2))) (e : ∀ a, w a = ConfigurationRing.var F 1 (y a)) (h : a ⫫ T.frames 0) :
    y.hom.series (T.pair a) = T.pair ((ConfigurationRing.var F 0).pair w a) := by
  refine pair_induction h (Fin.forall_fin_two.2 ⟨fun a h => ?_, fun a h => ?_⟩) (by simp +contextual) (by simp +contextual)
  · simp [T.pair_fst h, T.actOver_apply]
  · simp [T.pair_snd h, e, T.pair_snd (y.hom.apart h)]

theorem pair_move (h : a ⫫ T.frames 0) : T.pair ((ConfigurationRing.var F 0).pair (S.move σ (ConfigurationRing.var F 1)) a) = (S.int σ).series (T.pair a) :=
  (series_pair T (S.move σ (.id F)) _ (fun _ => rfl) h).symm

end

variable (Δ : PreDisc S)

theorem smul_K (e : g • Δ.frames 0 = Δ.frames 0) (P) : g • Δ.K P = Δ.K P := fixed_of_frame (Δ.lies_frames_zero (Δ.isKernel P).lies) e

theorem fresh_iff {p : (𝒪 F)⟦X⟧ → Prop} (h : a ⫫ Δ.frames 0) (inv : ∀ g : 𝔖, (∀ P, g • Δ.K P = Δ.K P) → ∀ u, p (g • u) ↔ p u) :
    (∀ g : 𝔖, g • a ⫫ Δ.frames → p (Δ.pair (g • a))) ↔ p (Δ.pair a) := by
  have key {g : 𝔖} (k : g • a ⫫ Δ.frames) : p (Δ.pair (g • a)) ↔ p (Δ.pair a) := by
    obtain ⟨l, e, f⟩ := h.exists_glue (g := g) (h := 1) (Δ.apart_frames k 0)
    rw [← e, pair_smul _ f, inv l (smul_K Δ f)]
  exact ⟨fun m => let ⟨g, k⟩ := exists_apart_copy a Δ.frames; (key k).1 (m g k), fun m _ k => (key k).2 m⟩

variable {Δ}

theorem vanishes_iff₀ (h : a ⫫ Δ.frames 0) : Δ.Vanishes P a ↔ Δ.pair a ∈ Δ.K P :=
  fresh_iff Δ (p := (· ∈ Δ.K P)) h fun g e u => by rw [← RIdeal.smul_mem_copy (g := g) (a := u), e]

theorem spans_iff₀ (h : a ⫫ Δ.frames 0) : Δ.Spans P a ↔ Δ.K P ≤ img (Δ.pair a) :=
  fresh_iff Δ (p := (Δ.K P ≤ img ·)) h fun g e u => by rw [← RIdeal.copy_le_copy (g := g) (J := img u), e, RIdeal.copy_img]

theorem len_eq₀ (h : a ⫫ Δ.frames 0) : SLen ⊤ (Δ.K P ⊔ img (Δ.pair a)) = ∫⁻ σ, len ((S.move σ (.id F)).pair (.id F) a : F) ∂P.measure := by
  obtain ⟨g, e, k⟩ := h.exists_away Δ.frames
  obtain ⟨f, i, l⟩ := (Δ.isKernel P).exists_img
  have := Δ.len_eq P k
  rw [pair_smul _ e, ← i, ← fixed_of_frame l e, gauge_copy, i] at this
  simpa using this

end Equations

open Equations

namespace PreDisc

variable {Δ : PreDisc S}

theorem vanishes_iff (h : a ⫫ Δ.frames) : Δ.Vanishes P a ↔ Δ.pair a ∈ Δ.K P := vanishes_iff₀ (Δ.apart_frames h 0)
theorem spans_iff (h : a ⫫ Δ.frames) : Δ.Spans P a ↔ Δ.K P ≤ img (Δ.pair a) := spans_iff₀ (Δ.apart_frames h 0)

@[simp] theorem vanishes_smul : Δ.Vanishes P (g • a) ↔ Δ.Vanishes P a := (Equiv.mulRight g).forall_congr (by simp [mul_smul])
@[simp] theorem spans_smul : Δ.Spans P (g • a) ↔ Δ.Spans P a := (Equiv.mulRight g).forall_congr (by simp [mul_smul])

@[simp] theorem isEqn_smul : Δ.IsEqn P Q (g • a) ↔ Δ.IsEqn P Q a :=
  ⟨fun h => ⟨vanishes_smul.1 h.1, spans_smul.1 h.2⟩, fun h => ⟨vanishes_smul.2 h.1, spans_smul.2 h.2⟩⟩

theorem Vanishes.mono (h : Δ.Vanishes Q a) (l : P ≤ Q) : Δ.Vanishes P a := fun g k => Δ.anti l (h g k)
theorem Spans.mono (h : Δ.Spans P a) (l : P ≤ Q) : Δ.Spans Q a := fun g k => (Δ.anti l).trans (h g k)

theorem Vanishes.mem_ker (h : Δ.Vanishes P a) (k : a ⫫ Δ.frames) (y : Point c) : y.hom.series (Δ.pair a) ∈ Δ.ker P y :=
  RIdeal.mem_push _ ((vanishes_iff k).1 h)

theorem Spans.ker_le (h : Δ.Spans P a) (k : a ⫫ Δ.frames) (y : Point c) : Δ.ker P y ≤ img (y.hom.series (Δ.pair a)) := by
  rw [ker, ← RIdeal.push_img]; gcongr; exact (spans_iff k).1 h

theorem Vanishes.zero : Δ.Vanishes P 0 := by simp [Vanishes]

theorem Vanishes.add (h : Δ.Vanishes P a) (k : Δ.Vanishes P a') : Δ.Vanishes P (a + a') := by
  obtain ⟨g, p⟩ := exists_apart_copy (a, a') Δ.frames
  obtain ⟨p, q⟩ := prod_apart.1 p
  rw [← vanishes_smul (g := g), smul_add, vanishes_iff (add_apart p q), map_add]
  exact add_mem (h g p) (k g q)

theorem Vanishes.mul_right (h : Δ.Vanishes P a) (a') : Δ.Vanishes P (a * a') := by
  obtain ⟨g, p⟩ := exists_apart_copy (a, a') Δ.frames
  obtain ⟨p, q⟩ := prod_apart.1 p
  rw [← vanishes_smul (g := g), smul_mul', vanishes_iff (mul_apart p q), map_mul]
  exact RIdeal.mul_mem (h g p) _

theorem Vanishes.mul_left (h : Δ.Vanishes P a) (a') : Δ.Vanishes P (a' * a) := by
  obtain ⟨g, p⟩ := exists_apart_copy (a, a') Δ.frames
  obtain ⟨p, q⟩ := prod_apart.1 p
  rw [← vanishes_smul (g := g), smul_mul', vanishes_iff (mul_apart q p), map_mul]
  exact pair_mem_stab (Δ.isKernel P) (Δ.apart_frames q 0) _ (h g p)

theorem Vanishes.move_right (h : Δ.Vanishes P a) (σ : D) : Δ.Vanishes (P.shift σ) ((ConfigurationRing.var F 0).pair (S.move σ (ConfigurationRing.var F 1)) a) := by
  obtain ⟨g, p⟩ := exists_apart_copy a Δ.frames
  rw [← vanishes_smul (g := g), ← map_smul, vanishes_iff (NHom.apart _ p), pair_move _ (Δ.apart_frames p 0), ← ker_id, ← ker_move]
  exact (vanishes_smul.2 h).mem_ker p (S.move σ (.id F))

theorem Spans.move_right (h : Δ.Spans P a) (σ : D) : Δ.Spans (P.shift σ) ((ConfigurationRing.var F 0).pair (S.move σ (ConfigurationRing.var F 1)) a) := by
  obtain ⟨g, p⟩ := exists_apart_copy a Δ.frames
  rw [← spans_smul (g := g), ← map_smul, spans_iff (NHom.apart _ p), pair_move _ (Δ.apart_frames p 0), ← ker_id, ← ker_move]
  exact (spans_smul.2 h).ker_le p (S.move σ (.id F))

end PreDisc
end QuaternionForms
