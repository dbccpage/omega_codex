import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Lifts.BoundedFillingSections
import Gln.GaussianModel.SteinbergForms.Canonical.Twins.Main

namespace SteinbergForms.Canonical
open GaussianFoundations Maass RankTwoForms ValuedField Filter PairedFactors
variable {n : ℕ} [n.AtLeastTwo] {ι : Type} [Finite ι] {C : ι → Chart n} {Q : Common C}

theorem Twigs.lifts (X : Twigs Q) (Z : ∀ p, (C p).Twinned) (wide : ∀ p, letI := (C p).datum; Wide (Z p).X (C p).scales.div)
    (frames : ∀ {δ T}, T ∈ X.frames δ → ∀ p, T.From (Z p) δ)
    (line : ∀ {N w η} {B : Family C (Fin N)}, X.Line w η B → ∀ p, letI := (C p).datum; (Z p).X.IsLine w η (B p))
    (sep : ∀ p {a : Type} [Finite a] {B : Family C a}, Q.Mem B → letI := (C p).datum; (Z p).X.Tells (B p)) : X.Lifts := fun w w₀ b b₀ => by
  filter_upwards [eventually_all.2 fun p => letI := (C p).datum; (wide p).lifts (Z p).packs w₀ b₀] with ε h
  refine (eventually_all.2 h).exists.imp fun k h => (eventually_all.2 h).mono fun w h δ₀ pos e e₀ => ?_
  filter_upwards [eventually_all.2 fun p => h p δ₀ pos e e₀]
  rintro δ h N U B θ one D D₀ u off o l T m d p ⟨window⟩
  let _ := (C p).datum
  replace off := off.mono_left (subset_allSites p)
  exact (frames m p).solves (fun ν Z S => ((C p).mean fun y => len S (ball D ⊔ sub (B p y ⊔ (Z y).pow _))) ≤ e * θ * ν)
    (fun _ => le_sup_of_le_left (ball_le_ball (by linarith))) fun R m width sites => h p one D₀ (line l p) (sep p (X.mem (X.line l))) window
      ⟨X.reads p (X.line l) u off (o p), o p⟩ u off m width (by rw [sites]; exact (T.off p).symm.union_right d.symm)

end SteinbergForms.Canonical
