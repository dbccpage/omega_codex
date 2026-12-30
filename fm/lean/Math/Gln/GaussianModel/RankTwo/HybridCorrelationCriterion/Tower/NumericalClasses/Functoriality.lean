import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.DiskantInequality
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FamilyMaps

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {ι ι' κ : Type} [Fintype ι] [Fintype ι']
  {𝓕 : Varieties (fun _ : ℕ => Ω) ι} {𝓖 : Varieties (fun _ : ℕ => Ω') ι'} {φ : Sys Ω → Sys Ω'} {α : Type*}

theorem NS.exists_factor {M V W : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : M →ₗ[ℝ] V) (h : M →ₗ[ℝ] W) (k : ∀ x, f x = 0 → h x = 0) : ∃ g : V →ₗ[ℝ] W, ∀ x, g (f x) = h x := by
  obtain ⟨g, e⟩ := (f.ker.liftQ f le_rfl).exists_leftInverse_of_injective (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  exact ⟨f.ker.liftQ h k ∘ₗ g, fun x => congr(f.ker.liftQ h k ($e (.mk _ x)))⟩

def Cyc.ofNum : 𝓕.Num →ₐ[ℝ] Cyc 𝓕 := AlgHom.id ℝ 𝓕.Num

@[simp] theorem Cyc.ofNum_num (c) : Cyc.ofNum (𝓕.num c) = Cyc.mk c := rfl

namespace Arrow
variable [Complete Ω] {l : κ → ι} {r : κ → ι'} (h : Arrow 𝓕 𝓖 φ l r) {ξ η : 𝓕.Cl}

theorem exists_toNeronSeveri : ∃ g : 𝓕.Cl →ₗ[ℝ] NS 𝓖, ∀ ξ, (g ξ : Cyc 𝓖) = Cyc.ofNum (h.chow ξ) := by
  have (ξ : 𝓕.Cl) : ∃ η : NS 𝓖, η = Cyc.ofNum (h.chow ξ) := by
    obtain ⟨_, _, a, b, rfl⟩ := ξ.exists_sub
    obtain ⟨⟨X, x, rfl⟩, Y, y, rfl⟩ := And.intro a.exists_cls b.exists_cls
    exact ⟨NS.cls 𝓖 (φ <| X ·) - NS.cls 𝓖 (φ <| Y ·), by simp [h.chow_cls x, h.chow_cls y, NS.coe_mk]⟩
  choose g e using this
  exact ⟨⟨⟨g, fun _ _ => NS.coe_injective (by simp [e])⟩, fun _ _ => NS.coe_injective (by simp [e])⟩, e⟩

@[irreducible] def toNeronSeveri : 𝓕.Cl →ₗ[ℝ] NS 𝓖 := h.exists_toNeronSeveri.choose

theorem coe_toNeronSeveri (ξ) : (h.toNeronSeveri ξ : Cyc 𝓖) = Cyc.ofNum (h.chow ξ) := by rw [toNeronSeveri]; exact h.exists_toNeronSeveri.choose_spec ξ

theorem toNeronSeveri_cls {X} (x : 𝓕.Rational X) : h.toNeronSeveri (𝓕.cls X) = NS.cls 𝓖 fun i => φ (X i) :=
  NS.coe_injective (by rw [coe_toNeronSeveri, h.chow_cls x]; rfl)

theorem toNeronSeveri_ruling (a) : h.toNeronSeveri (𝓕.ruling (l a)) = NS.ruling 𝓖 (r a) := NS.coe_injective (by rw [coe_toNeronSeveri, h.chow_ruling]; rfl)

theorem toNeronSeveri_mono (le : ξ ≤ η) : h.toNeronSeveri ξ ≤ h.toNeronSeveri η := by
  obtain ⟨ρ, e⟩ := NS.mk_surjective (h.toNeronSeveri (η - ξ))
  rw [← sub_nonneg, ← map_sub, ← e]
  intro c m
  simpa only [NS.coe_zero, zero_mul, map_zero, NS.coe_mk, ← map_mul, Cyc.deg_mk] using
    h.nonneg (c := ρ) (sub_nonneg.2 le) ((h.coe_toNeronSeveri _).symm.trans congr(NS.cyc $e.symm)) m

variable [Complete Ω'] [Nonempty ι']

theorem nef_toNeronSeveri (n : Varieties.Nef ξ) : (h.toNeronSeveri ξ).Nef := by obtain ⟨X, x, rfl⟩ := n.exists_cls; simp [h.toNeronSeveri_cls x]

end Arrow

variable [Complete Ω] [Complete Ω'] [Nonempty ι] {𝓖 : Varieties (fun _ : ℕ => Ω') ι} {l : Filter α}

namespace Arrow
variable (h : Arrow 𝓕 𝓖 φ id id)

omit [Complete Ω] [Complete Ω'] [Nonempty ι] in
theorem deg_ofNum (c) : Cyc.deg 𝓖 (Cyc.ofNum (h.chow c)) = 𝓕.inter c := by
  obtain ⟨b, e⟩ := 𝓖.num_surjective (h.chow c)
  simpa [← e] using h.inter e.symm

theorem vol_toNeronSeveri (ξ) : (h.toNeronSeveri ξ).vol = (NS.mk ξ).vol := by rw [NS.vol_mk, NS.vol, coe_toNeronSeveri, ← map_pow, ← map_pow, deg_ofNum]; rfl

theorem tendsto_toNeronSeveri {x : α → 𝓕.Cl} {ξ} (n : ∀ᶠ a in l, (NS.mk (x a)).Nef ∧ (h.toNeronSeveri (x a)).Nef)
    (t : Tendsto (fun a => NS.mk (x a)) l (𝓝 (NS.mk ξ))) : Tendsto (fun a => h.toNeronSeveri (x a)) l (𝓝 (h.toNeronSeveri ξ)) := by
  obtain ⟨a, b, p, q, big, rfl⟩ : ∃ a b, Varieties.Nef a ∧ Varieties.Nef b ∧ 𝓕.rulings ≤ a ∧ ξ = a - b :=
    let ⟨a, b, p, q, e⟩ := ξ.exists_sub; ⟨_, _, p.add 𝓕.nef_rulings, q.add 𝓕.nef_rulings, le_add_of_nonneg_left p.nonneg, by simpa⟩
  suffices Tendsto (fun i => h.toNeronSeveri (x i) + h.toNeronSeveri b) l (𝓝 (h.toNeronSeveri a)) by simpa using this.sub_const (h.toNeronSeveri b)
  refine NS.tendsto_of_vol (n.mono fun _ n => n.2.add (h.nef_toNeronSeveri q)) (h.nef_toNeronSeveri p) ?_ fun s s0 => ?_
  · rw [vol_toNeronSeveri]; exact lt_of_lt_of_le (by rw [NS.vol_H]; exact one_pos) (NS.nef_H.vol_mono (NS.nef_mk p) (NS.mk_mono big))
  simp only [← map_smul, ← map_add, vol_toNeronSeveri]
  simpa using NS.tendsto_vol (n.mono fun _ n => (n.1.add (NS.nef_mk q)).add ((NS.nef_mk p).smul s0)) ((t.add_const _).add_const _)

theorem nef_toNeronSeveri_of_nef_mk {ξ} (n : (NS.mk ξ).Nef) : (h.toNeronSeveri ξ).Nef :=
  let ⟨_, p, t⟩ := n.exists_tendsto
  .of_tendsto (h.tendsto_toNeronSeveri (.of_forall fun m => ⟨NS.nef_mk (p m), h.nef_toNeronSeveri (p m)⟩) t) (.of_forall fun m => h.nef_toNeronSeveri (p m))

theorem exists_neronSeveri_map : ∃ g : NS 𝓕 →ₗ[ℝ] NS 𝓖, ∀ ξ, g (NS.mk ξ) = h.toNeronSeveri ξ := NS.exists_factor _ _ fun ξ e => by
  simpa [eq_comm] using h.tendsto_toNeronSeveri (l := atTop) (x := fun _ : ℕ => 0) (ξ := ξ) (by simp) (by simp [e])

end Arrow
end RankTwoForms.Hybrid
