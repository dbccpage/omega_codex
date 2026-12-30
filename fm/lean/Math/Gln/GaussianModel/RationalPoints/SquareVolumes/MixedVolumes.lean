import Gln.GaussianModel.RationalPoints.SharpPoints.Sections
import Gln.GaussianModel.RationalPoints.ProfileCalculus.SymmetryLeadingTerms
import Gln.GaussianModel.RationalPoints.Scalars.Tensor
import Gln.GaussianModel.RationalPoints.Scalars.ExtensionsAndLimits

noncomputable section
namespace GaussianFoundations.Points.Square
open Lin.Sub Filter Topology Rules
variable {k : Type} [Field k] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

section
variable {L : Lin} [Module k L.M] [Linear k L]

def mix (f : Matrix (ι × κ) μ k) (Y : L.Sub ι) (Y' : L.Sub κ) : L.Sub μ := (Y.left κ ⊔ Y'.right ι).scalarComap f

variable (f : Matrix (ι × κ) μ k) {X Y : L.Sub ι} {X' Y' : L.Sub κ}

theorem mix_swap (Y : L.Sub ι) (Y' : L.Sub κ) : mix (f.submatrix Prod.swap id) Y' Y = mix f Y Y' := by
  ext x
  simp only [mix, mem_scalarComap, Lin.Sub.mem_sup, mem_left, mem_right]
  constructor <;> exact fun ⟨a, h, b, h', e⟩ => ⟨b ∘ Prod.swap, h', a ∘ Prod.swap, h, funext fun p => (add_comm ..).trans (congrFun e p.swap)⟩

@[gcongr] theorem mix_mono (l : X ≤ Y) (l' : X' ≤ Y') : mix f X X' ≤ mix f Y Y' :=
  scalarComap_mono f (sup_le_sup (fun _ h => mem_left.2 fun _ => l (mem_left.1 h _)) fun _ h => mem_right.2 fun _ => l' (mem_right.1 h _))

variable {f} in
theorem mix_mem (P : Class L) [P.HasScalars k] (h : P Y) (h' : P Y') : P (mix f Y Y') := by unfold mix; in_class

macro_rules | `(tactic| in_class_step) => `(tactic| apply mix_mem)

end

variable {L L' : Lin} [World L] [World L'] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {Λ : Flat c L'} {F G : Axis c}
  {Y : L'.Sub ι} {Y' N : L'.Sub κ} {ψ : Z → ℝ} {t w : ℝ}

theorem off_of_const (h : Λ.C Y) (o : On F.sitesᶜ Y) : Λ.Off F Y := ⟨Λ.C_le_K h, (Λ.C_le_neutral h).1, o⟩

theorem rk_Γ_K (h : Λ.Off F Y) (p : Profile ψ) : F.width * rk (Λ.Γ F Y ⊓ (Λ.emb (F.K ψ)).pow ι) = h0 ⊥ Y (F.width - mass ψ) := by
  obtain ⟨X, q, o, g⟩ := Λ.exists_optimal_Γ F h
  refine tendsto_nhds_unique ((g.inf ((Λ.to_emb _).pow ι)).tendsto_rk.const_mul _) ((q.tendsto_h0 _).congr fun n => ?_)
  simpa [show (⊤ : L.Sub Unit).pow ι = ⊤ by ext; simp] using (F.rk_Γ_K (o n) p le_rfl).symm

theorem Γ_left_sup (h : Λ.Off F Y) (n : Λ.C N) (o : On F.sitesᶜ N) (i : Indep Y N) :
    Λ.Γ F (Y.left κ ⊔ N.right ι) = (Λ.Γ F Y).left κ ⊔ N.right ι := by
  have q := off_of_const n o
  have u := Λ.C_le_neutral n
  have j : Indep (Λ.Γ F Y) N := let ⟨S, a, b⟩ := i; ⟨F.sites ∪ S, Λ.on_Γ F Set.subset_union_left (On.inr a), Set.compl_union .. ▸ On.inter o b⟩
  refine .symm (eq_of_le_of_rk_le (le_trans (by simp [Λ.Γ_const F n o]) (Lax.sup_le ..)) (le_of_mul_le_mul_left ?_ F.width_pos))
  have b : Bdl Y := h.2.1
  have b' := u.1
  have s : IsSubbundlePair (N.right ι) (Y.left κ ⊔ N.right ι) := ⟨by in_class, by in_class, le_sup_right⟩
  have a := (adds_sub_tens (Y' := N) (Y := ⊤) b ⟨b', Bdl.top, le_top⟩).alike_left u Neutral.top
  have e : Y.tens (⊤ : L'.Sub κ) = Y.left κ := by ext; simp
  have a' : Alike (Y.tens N) (Y.left κ) (N.right ι) (Y.left κ ⊔ N.right ι) 1 := by
    refine alike_of_sup_inf ⟨by in_class, by in_class, inf_le_left⟩ s rfl rfl ?_
    have := (adds_tens_quot b b').ht_eq
    simp only [ht_top, u.2, rk_top, ht_right b', ht_left b, ht_tens b b'] at this ⊢; linarith
  have l := h0_subadd (Y'' := ⊥) ⟨Bdl.bot, by in_class, bot_le⟩ s F.width
  rw [e] at a
  rw [a'.h0_eq, a.h0_eq, h0_neutral Neutral.bot (Neutral.right u) bot_le, max_eq_left F.width_pos.le, ← Λ.rk_Γ F h] at l
  rw [Λ.rk_Γ F (by in_class), rk_left_sup_right j]
  simp only [rk_right, rk_bot, rk_top] at l; linarith

variable (Λ F G Y Y') in
structure Crossed : Prop where
  mem : (Λ.K ⊓ Bdl) Y
  mem' : (Λ.K ⊓ Bdl) Y'
  on : On (F.sitesᶜ ∩ G.sitesᶜ) Y
  on' : On (F.sitesᶜ ∩ G.sitesᶜ) Y'
  indep : Indep Y Y'
  disjoint : Disjoint F.sites G.sites

variable [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k] [Module k L'.M] [Scalars k L'] [Λ.emb.KeepsScalars k]

instance : Λ.KeepsScalars k := Λ.toPower.keepsScalars k

namespace Crossed
variable (h : Crossed Λ F G Y Y') (f : Matrix (ι × κ) μ k)
include h

theorem symm : Crossed Λ G F Y' Y := ⟨h.mem', h.mem, Set.inter_comm .. ▸ h.on', Set.inter_comm .. ▸ h.on, h.indep.symm, h.disjoint.symm⟩
theorem off : Λ.Off F Y := ⟨h.mem.1, h.mem.2, On.mono h.on Set.inter_subset_left⟩
theorem off' : Λ.Off G Y := ⟨h.mem.1, h.mem.2, On.mono h.on Set.inter_subset_right⟩
theorem on_Γ : On G.sitesᶜ (Λ.Γ F Y) := Λ.on_Γ F h.disjoint.subset_compl_right h.off'.2.2
theorem off_mix : Λ.Off G (mix f (Λ.Γ F Y) Y') := mix_mem _ (off_of_const (Λ.const_Γ F Y) h.on_Γ) h.symm.off

theorem indep_Γ : Indep (Λ.Γ F Y) Y' :=
  let ⟨S, a, b⟩ := h.indep; ⟨F.sites ∪ S, Λ.on_Γ F Set.subset_union_left (On.inr a), Set.compl_union .. ▸ On.inter h.symm.off'.2.2 b⟩

theorem Γ_mix : Λ.Γ G (mix f (Λ.Γ F Y) Y') = mix f (Λ.Γ F Y) (Λ.Γ G Y') := by
  rw [← mix_swap, mix, Λ.Sections_scalarComap, Γ_left_sup h.symm.off (Λ.const_Γ F Y) h.on_Γ h.indep_Γ.symm, ← mix, mix_swap]

theorem rk_mix : G.width * rk (mix f (Λ.Γ F Y) (Λ.Γ G Y')) = h0 ⊥ (mix f (Λ.Γ F Y) Y') G.width := by
  rw [← h.Γ_mix, Λ.rk_Γ G (h.off_mix f)]

theorem Γ_K (ψ) : Λ.Γ G (Λ.emb (F.K ψ)) = Λ.emb (G.Γ (F.K ψ)) := Λ.Γ_emb G ⟨F.alg_K ψ, F.on_K h.disjoint.subset_compl_right⟩

theorem rk_mix_T (b : Bdl (F.K ψ)) (l : t ≤ G.width) :
    G.width * rk (mix f (Λ.Γ F Y) (Λ.Γ G Y') ⊓ (Λ.emb (G.Γ (F.K ψ))).pow μ ⊓ (Λ.emb (G.T t)).pow μ) =
      h0 ⊥ (mix f (Λ.Γ F Y) Y' ⊓ (Λ.emb (F.K ψ)).pow μ) t := by
  have o : Λ.Off G (Λ.emb (F.K ψ)) := ⟨Λ.K_emb (F.alg_K ψ), Λ.emb.bdl_iff.2 b, Λ.emb.on_iff.2 (F.on_K h.disjoint.subset_compl_right)⟩
  rw [← Λ.rk_Γ_T G (Class.inf _ (h.off_mix f) (Class.pow _ o)) l, Λ.Γ_inf, h.Γ_mix, Lax.map_pow, h.Γ_K]

theorem h0_eq_zero (p : OpenProfile ψ) (b : Bdl (F.K ψ)) (l : t ≤ G.width)
    (e : mix f Y (Λ.Γ G Y') ⊓ (Λ.emb (G.K (Z.adj ψ) ⊓ G.T t)).pow μ = ⊥) : h0 ⊥ (mix f (Λ.Γ F Y) Y' ⊓ (Λ.emb (F.K ψ)).pow μ) t = 0 := by
  have q := congrArg (fun X => Λ.Γ F X) e
  have m := h.symm.Γ_mix (f.submatrix Prod.swap id)
  simp only [mix_swap] at m
  simp only [Λ.Γ_inf, m, Lax.map_pow, Hom.map_inf, h.symm.Γ_K, Lax.map_bot, ← Axis.symm h.disjoint p,
    Λ.Γ_const F (Λ.C_emb (G.const_T t)) (Λ.emb.on_iff.2 (G.on_T h.disjoint.subset_compl_left))] at q
  rw [← h.rk_mix_T f b l, mul_eq_zero, rk_eq_zero, ← q]
  exact .inr (by ext; simp [forall_and, and_assoc])

end Crossed
end GaussianFoundations.Points.Square
