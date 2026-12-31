import Gln.GaussianModel.MaassForms.RemoteFields.Depth.LocalEstimates
import Gln.GaussianModel.MaassForms.RemoteFields.Depth.GeneratedField
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives
import Gln.GaussianModel.Foundations.Motives.Reductions.Main

noncomputable section
namespace Maass.Remote.Depth
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Motives Lin.Sub Filter Topology Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {I J ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {S : Set Site}

section
variable {l : Filter J} {v : J → L.Place} {a : J → ℝ} {X : J → L.Sub ι} {c d : ℝ}

variable (l a) in
def Steady (u : J → ℝ → ℝ) (c : ℝ) : Prop := ∀ t > 0, Tendsto (fun j => u j (t * a j)) l (𝓝 c)

theorem Steady.tendsto {u} (h : Steady l a u c) : Tendsto (fun j => u j (a j)) l (𝓝 c) := by simpa using h 1 one_pos

variable (r : ∀ᶠ j in l, RegularPlace (v j) ∧ 0 < a j)
include r

theorem Steady.rk_map {f : Mat ι κ} (h : Steady l a (fun j b => rkAt (v j) b f (X j)) c) : Steady l a (fun j b => rk ((redAt (v j) b (X j)).map f)) c := by
  refine fun t p => tendsto_order.2 ⟨fun d k => ?_, fun d k => ?_⟩
  · obtain ⟨ε, k, e⟩ := (((ContinuousAt.eventually_lt (f := fun _ => d) (g := fun ε => (1 - ε) * c) (x₀ := 0) (by fun_prop) (by fun_prop) (by simpa)).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT one_pos)).exists
    filter_upwards [r, ((h _ (mul_pos e.1 p)).const_mul _).eventually_const_lt k] with j r k
    exact (mul_assoc ε t _ ▸ k).trans_le (rk_map_mem r.1 (mul_pos p r.2) f _ e).1
  · filter_upwards [r, (h t p).eventually_lt_const k] with j r using (rk_map_mem (ε := 1 / 2) r.1 (mul_pos p r.2) f _ (by norm_num)).2.trans_lt

theorem eq_mul_of_steady [l.NeBot] (o : ∀ j, On S (X j)) {f : Mat ι μ} {g : Mat ι ν} {Z : ∀ j, (Loc (v j) (a j)).Sub κ} {n e : ℝ}
    (z : ∀ j r p, images r p Sᶜ (Z j)) (hn : Steady l a (fun j b => rk (redAt (v j) b (X j) ⊓ ker f)) n)
    (hc : Steady l a (fun j b => rk ((redAt (v j) b (X j) ⊓ ker f).map g)) c) (hd : Tendsto (fun j => rk (Z j)) l (𝓝 d))
    (he : Tendsto (fun j => rk (((redAt (v j) (a j) (X j) ⊓ ker f).map g).tens (Z j))) l (𝓝 e)) : e = c * d := by
  have t : Tendsto (fun ε : ℝ => Nat.card κ * (Nat.card ν * ε)) (𝓝[>] 0) (𝓝 0) := (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine eq_of_abs_sub_nonpos (ge_of_tendsto t (mem_of_superset (Ioo_mem_nhdsGT one_pos) fun ε m => ?_))
  refine (le_of_tendsto_of_tendsto (he.sub ((hc ε m.1).mul hd)).abs ((((hc.tendsto.sub (hc ε m.1)).add (((hn ε m.1).sub
    ((hn.tendsto.sub ((hn _ (sub_pos.2 m.2)).const_mul (1 - ε))).div_const ε)).const_mul 2)).add_const (Nat.card ν * ε)).const_mul (Nat.card κ : ℝ))
    (r.mono fun j r => abs_rk_expr_sub_le r.1 r.2 (o j) f g (z j _ _) m)).trans_eq ?_
  have := m.1; field_simp; ring
end

theorem rk_map_inf_ker {K : Lin} [Ranked K] (X : K.Sub ι) (f : Mat ι κ) (g : Mat ι μ) : rk ((X ⊓ ker f).map g) = rk (X ⊓ ker f) - rk (X ⊓ ker (f.pair g)) := by
  rw [← rk_exact g (X ⊓ ker f), show X ⊓ ker f ⊓ ker g = X ⊓ ker (f.pair g) by ext; simp [funext_iff, and_assoc]]; ring

theorem exists_field {𝒱 : Ultrafilter I} {𝒲 : Ultrafilter J} [Unbounded (𝒲 : Filter J)] {π : J → I} (t : Tendsto π 𝒲 𝒱) {v : J → L.Place} {a : J → ℝ}
    (r : ∀ᶠ j in 𝒲, RegularPlace (v j) ∧ 0 < a j)
    (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : I → L.Sub ι), ∃ c, Steady 𝒲 a (fun j b => rkAt (v j) b f (X (π j))) c) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (red : Point (FieldUltrapower 𝒱 L) Ω), Generates red ∧ ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ)
      (X : I → L.Sub ι) [HasLim X], Steady 𝒲 a (fun j b => rkAt (v j) b f (X (π j))) (rk ((red (ulim 𝒱 X)).map f)) := by
  let P := Families.supported fun j => Loc (v j) (a j)
  obtain ⟨N, _, Λ, _⟩ := UltraOn.exists_sited 𝒲 P
  have := Λ.complete Families.closed_supported
  let R {ι : Type} [Finite ι] (X : I → L.Sub ι) (j) := redAt (v j) (a j) (X (π j))
  have m {ι : Type} [Finite ι] (X : I → L.Sub ι) [HasLim X] : P (R X) := (HasLim.exists_on X).imp fun _ o => ⟨o.1, fun _ => on_redAt (o.2 _)⟩
  have le {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : I → L.Sub ι) (Y : I → L.Sub κ) [HasLim X] [HasLim Y] (l : ulim 𝒱 X ≤ (ulim 𝒱 Y).comap f) :
      Λ.lim (R X) ≤ (Λ.lim (R Y)).comap f := by
    rw [← ultralimit_comap, ultralimit_le_iff] at l
    refine ((Λ.lim_le_iff (m X) (m fun i => (Y i).comap f)).2 (squeeze_zero (by simp) (fun _ => Spec.excess_spec_le ..) (l.comp t))).trans ?_
    exact Λ.lim_comap f (m Y) ▸ Λ.lim_mono (m fun i => (Y i).comap f) (P.comap (m Y)) (.of_forall fun j => (redAt _ _).comap_le (Y (π j)) f)
  choose Y s y using fun (ι : Type) [Finite ι] (Z : (FieldUltrapower 𝒱 L).Sub ι) => exists_ultralimit_eq Z
  have e {ι : Type} [Finite ι] (X : I → L.Sub ι) [HasLim X] : Λ.lim (R (Y _ (ulim 𝒱 X))) = Λ.lim (R X) :=
    le_antisymm (by simpa [y] using le 1 (Y _ (ulim 𝒱 X)) X) (by simpa [y] using le 1 X (Y _ (ulim 𝒱 X)))
  obtain ⟨ρ, e⟩ : ∃ ρ : Point (FieldUltrapower 𝒱 L) N, ∀ {ι : Type} [Finite ι] (X : I → L.Sub ι) [HasLim X], ρ (ulim 𝒱 X) = Λ.lim (R X) := by
    refine ⟨⟨⟨⟨fun Z => Λ.lim (R (Y _ Z)), ?_, ?_, fun l => le _ _ _ (by rwa [y, y])⟩, fun Z => ?_⟩, fun g Z => ?_⟩, e⟩
    · intro ι _; rw [← ultralimit_top₂, e]; simp [R]
    · intro ι _; rw [← ultralimit_bot, e]; simp [R]
    · exact tendsto_nhds_unique (Λ.tendsto_rk (m _)) (by simpa [R, y, Function.comp_def] using (tendsto_rk_ultralimit 𝒱 (Y _ Z)).comp t)
    · obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq Z
      dsimp only; rw [← ultralimit_perm, e, e, ← Λ.lim_perm g (m X)]; simp [R]
  have st {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : I → L.Sub ι) [HasLim X] :
      Steady 𝒲 a (fun j b => rkAt (v j) b f (X (π j))) (rk ((ρ (ulim 𝒱 X)).map f)) := by
    obtain ⟨c, h⟩ := h f X
    rwa [e, ← Λ.lim_map f (m X), tendsto_nhds_unique (Λ.tendsto_rk (P.map (m X))) (h.rk_map r).tendsto]
  have ker {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : I → L.Sub ι) [HasLim X] :
      Steady 𝒲 a (fun j b => rk (redAt (v j) b (X (π j)) ⊓ ker f)) (rk (ρ (ulim 𝒱 X) ⊓ ker f)) := fun c p => by
    simpa [eq_sub_of_add_eq (rk_exact f _)] using ((tendsto_rk_ultralimit 𝒱 X).comp t).sub ((st f X).rk_map r c p)
  obtain ⟨Ω, _, _, red, g, q⟩ := exists_generates ρ <| by
    rintro _ _ _ _ S _ _ ⟨_, _, _, _, _, f, g, o, rfl⟩ ⟨_, _, _, _, _, f', g', o', rfl⟩
    obtain ⟨X, _, x, rfl⟩ := exists_ultralimit_on o; obtain ⟨X', _, x', rfl⟩ := exists_ultralimit_on o'
    have ex {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] (X : I → L.Sub ι) [HasLim X] (f : Mat ι κ) (g : Mat ι μ) :
        P (fun j => (R X j ⊓ .ker f).map g) ∧ Λ.lim (fun j => (R X j ⊓ .ker f).map g) = (ρ (ulim 𝒱 X) ⊓ .ker f).map g := by
      have k := P.comap (f := f) P.bot
      exact ⟨P.map (P.inf (m X) k), by rw [Λ.lim_map _ (P.inf (m X) k), Λ.lim_inf (m X) k, Λ.lim_comap _ P.bot, Λ.lim_bot, e]⟩
    obtain ⟨p, q⟩ := ex X f g; obtain ⟨p', q'⟩ := ex X' f' g'
    refine eq_mul_of_steady r (fun j => x (π j)) (g := g) (fun j r p => ?_) (ker f X) (fun c p => ?_) (q' ▸ Λ.tendsto_rk p') ?_
    · have := images_redAt r p (x' (π j)); in_class
    · simpa only [rk_map_inf_ker] using (ker f X c p).sub (ker (f.pair g) X c p)
    · rw [← q, ← q', ← Λ.lim_tens p p']; exact Λ.tendsto_rk (P.tens p p')
  exact ⟨Ω, ‹_›, ‹_›, red, g, fun f X _ => q f _ ▸ st f X⟩

end Maass.Remote.Depth
