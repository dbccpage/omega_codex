import Gln.GaussianModel.MaassForms.RichFields.CountableSaturation
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub

theorem isPacking_iff_rk {Ω : Lin} [Ranked Ω] {Θ : Ω.Sub (Unit ⊕ Unit)} : IsPacking Θ ↔ rk Θ = 1 ∧ rk (Θ.map .fst) = 1 ∧ rk (Θ.map .snd) = 1 := by
  have a := rk_exact .fst Θ; have b := rk_exact .snd Θ
  refine ⟨fun p => by simpa [p.auto.map_fst, p.target, p.functional] using a.symm, fun ⟨r, s, t⟩ =>
    ⟨⟨_, (pow_unit _).symm⟩, rk_eq_card.1 (by simpa), rk_eq_zero.1 (by linarith), rk_eq_zero.1 (by linarith)⟩⟩

end Maass

namespace GaussianFoundations.Galois.SubField.Rich
open Maass Lin.Sub
variable {I ι κ α : Type} [Finite ι] [Finite κ] [Countable α] {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {K : I → Lin} [∀ i, Tensor (K i)]
  [∀ i, Complete (K i)] {F : ∀ i, SubField (K i)} {Y : α → (FieldUltraproduct 𝒰 K).Sub ι} (h : (SubField.uprod 𝒰 F).Rich)
include h

theorem exists_general_countable (y : ∀ a, old (.uprod 𝒰 F) (Y a)) {N} (n : SubField.uprod 𝒰 F N) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ rk N) :
    ∃ C, SubField.uprod 𝒰 F C ∧ C ≤ N ∧ rk C = t ∧ ∀ a, exc C (Y a) = min t (exc N (Y a)) := by
  let Z : α ⊕ Bool → _ := Sum.elim Y (bif · then N else ⊥)
  have z : ∀ a, old (.uprod 𝒰 F) (Z a) := by rintro (a | _ | _); exacts [y a, Class.bot _, le_baseConstantPart n]
  obtain ⟨B, m, r⟩ := FieldUltraproduct.exists_ranks (𝒰 := 𝒰) (ι := fun _ : Unit => ι) (fun _ => F) (fun _ => .univ) (fun c B => B () ⊔ Z c)
    (fun c => min t (exc N (Z c)) + rk (Z c)) (fun _ => by internal) fun s ε e => by
      obtain ⟨C, c, -, -, g⟩ := h.exists_general (fun a : s => z a) n lo hi
      exact ⟨fun _ => C, fun _ => ⟨c, on_univ _⟩, fun a m => by rw [← g ⟨a, m⟩]; simpa [exc]⟩
  have H (c) : exc (B ()) (Z c) = min t (exc N (Z c)) := sub_eq_of_eq_add (r c)
  exact ⟨B (), (m ()).1, by simpa [Z, lo] using H (.inr true), by simpa [Z, hi] using H (.inr false), fun a => H (.inl a)⟩

theorem exists_general_map_countable (y : ∀ a, old (.uprod 𝒰 F) (Y a)) {U} (u : SubField.uprod 𝒰 F U) :
    ∃ f : (FieldUltraproduct 𝒰 K).Map ι κ, (SubField.uprod 𝒰 F).HasMap f ∧ f.range ≤ U ∧ ∀ a, rk (f.image (Y a)) = min (rk (Y a)) (rk U) := by
  obtain ⟨G, g, -, l, r⟩ := h.exists_between (t := min (rk U) (Nat.card ι)) (Class.bot _) u bot_le (by simp) (by simp)
  obtain ⟨C, c, -, s, H⟩ := h.exists_general_countable (t := Nat.card ι - rk G) y (Class.top _) (by simp [r]) (by simp)
  obtain ⟨f, m, a, b⟩ := h.exists_map c g (by linarith)
  refine ⟨f, m, b ▸ l, fun i => ?_⟩
  rw [f.rk_image, a, excess_swap₂, H, excess_of_ge₂ le_top, rk_top]
  have := rk_le_card (Y i); grind

theorem exists_swap_countable {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, (FieldUltraproduct 𝒰 K).Sub (ι a)} (x : ∀ a, old (.uprod 𝒰 F) (X a))
    (g : Equiv.Perm Site) {R : Set Site} (c : R.Countable) (f : ∀ s ∈ R, g s = s) :
    ∃ Θ, SubField.uprod 𝒰 F Θ ∧ On Rᶜ Θ ∧ IsPacking Θ ∧ ∀ a, turn Θ (X a) = perm g (X a) := by
  obtain ⟨B, m, r⟩ := FieldUltraproduct.saturated_in (𝒰 := 𝒰) (ι := fun _ : Unit => Unit ⊕ Unit) (C := α ⊕ Unit)
    (f := Sum.elim (fun a B => dist (turn (B ()) (X a)) (perm g (X a)))
      fun _ B => max |rk (B ()) - 1| (max |rk ((B ()).map .fst) - 1| |rk ((B ()).map .snd) - 1|))
    (fun _ i => (F i).toClass ⊓ On Rᶜ) (by rintro (a | _) <;> simp only [Sum.elim_inl, Sum.elim_inr, turn, GaussianFoundations.pack, GaussianFoundations.packAlong] <;> internal)
    fun s ε e => by
      obtain ⟨Θ, m, o, p, d⟩ := h.exists_swap_family (fun a : s.toLeft => x a) g c f e
      refine ⟨fun _ => Θ, fun _ => Class.uprod_inf_on.2 ⟨m, o⟩, ?_⟩
      rintro (a | _) m; exacts [d ⟨a, by simpa⟩, by simpa [isPacking_iff_rk.1 p]]
  have m := Class.uprod_inf_on.1 (m ())
  exact ⟨B (), m.1, m.2, isPacking_iff_rk.2 (by simpa [sub_eq_zero] using r (.inr ())), fun a => dist_le_zero.1 (r (.inl a))⟩

end GaussianFoundations.Galois.SubField.Rich
