import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.Main

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Interior
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Filter Finset Model Model.Over
open Grand.Limit (Divisors)
open Products (GradedSubmodules Shifted)
open Products.Rough (ex dm HasLengths ex_eq dim_map_eq_sub_dim_inf_ker dim_submodule_mono convex_of convex_add convex_smul convex_nsmul)
open Transport (IsAmple)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b c e o : Deg H} {s t : Y.Ring}

local notation "𝐡" => Tests.Space.polar H
local notation "Cvx" => Grand.Limit.IsConvex

open GaussianFoundations Grand Grand.Variety Topology Yoneda
open Split (row)
open FormsAsCovers.Summit.Products (power)

theorem isBroad_move {w} (J) : Y.IsBroad w t → Y.IsBroad w (QuaternionForms.move J <| t ·) := fun ⟨A, B, a, b, l, h⟩ => by
  obtain ⟨g, e⟩ := exists_move_on J (Set.countable_range t)
  rw [show (QuaternionForms.move J <| t ·) = g • t from funext fun n => e _ ⟨n, rfl⟩]
  exact ⟨A, B, a, b, l, fun s m => by simpa using Y.hasSwaps.copy g (h _ (Y.hasSwaps.copy g⁻¹ m))⟩

theorem exists_sect {p u ν D : Deg H} (J : Site ↪ Site) (eff : X.Effective (ν.1 - (D - (p + u)).1⁺)) (unit : Split.IsLinear u) (cp : Cvx p.1) (cv : Cvx ν.1) (D0 : 0 ≤ D) :
    ∃ τ : Sect Y H, τ.e = p + ν ∧ (∀ n, Lies (.range J) (τ.s n)) ∧ Y.IsBroad ↑(τ.e - D) τ.s ∧ ∀ W (pos : 0 ≤ W), p + u ≤ W → ∀ l : ℕ,
      ∃ y s : Sect Y H, s.e = l • ν ∧ IsUnit s.s ∧ y.s ∈ Subring.center Y.Ring ∧ τ ^ l * y = ⟨l • W, 1, Y.all.one (nsmul_nonneg pos l)⟩ * s := by
  obtain ⟨t, inv, broad⟩ := eff Y
  obtain ⟨⟨x, mx, ux⟩, y, my, uy⟩ := And.intro (Y.exists_central unit.2) (Y.exists_central unit.1)
  replace broad := isBroad_move J ((IsBroad.of_mem unit.2 mx).mul broad)
  replace inv : IsUnit (QuaternionForms.move J <| (x.1 * t) ·) := Pi.isUnit_iff.2 fun n => ((ux.mul inv).apply n).map (moveHom J)
  have lies n := (lies_move J (Nominal.lies ((x.1 * t) n))).mono Set.image_univ.le
  obtain ⟨τ, broad, inv, lies⟩ : ∃ τ : Y.Ring, Y.IsBroad _ τ ∧ IsUnit τ ∧ ∀ n, Lies (.range J) (τ n) := ⟨_, broad, inv, lies⟩
  have near : Y.IsBroad ↑(p + ν - D) τ := broad.mono fun q => by have := le_posPart ((D - (p + u)).1 q); simp at this ⊢; linarith
  let σ : Sect Y H := ⟨p + ν, τ, one_mul τ ▸ near.mem (cp.add cv) ((zero_add _).trans_le (sub_le_self _ D0)) (Y.all.one le_rfl)⟩
  refine ⟨σ, rfl, lies, near, fun W pos le l => ?_⟩
  have val (σ : Sect Y H) : (σ ^ l).s = σ.s ^ l := map_pow (⟨⟨Sect.s, rfl⟩, fun _ _ => rfl⟩ : Sect Y H →* _) ..
  refine ⟨⟨W - p, y, Y.sec_le (le_sub_iff_add_le'.2 le : u ≤ _) my⟩ ^ l, ⟨ν, y * τ, broad.mem cv (fun q => by simp [posPart_nonneg]) my⟩ ^ l, Sect.e_pow l,
    by rw [val]; exact (uy.mul inv).pow l, by rw [val]; exact pow_mem y.2 l, Sect.ext (by simp only [Sect.e_mul, Sect.e_pow, σ]; module) ?_⟩
  change Sect.s _ * Sect.s _ = 1 * Sect.s _
  have c : Commute τ y := Subring.mem_center_iff.1 y.2 τ
  rw [val, val, val, one_mul]; exact (c.mul_pow l).symm.trans (congrArg (· ^ l) c)

end FormsAsCovers.Summit.Prime.Interior
