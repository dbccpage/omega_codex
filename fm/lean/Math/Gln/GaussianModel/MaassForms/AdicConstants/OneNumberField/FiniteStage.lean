import Gln.GaussianModel.MaassForms.AdicConstants.OneNumberField.AdmissibleOperators
import Gln.GaussianModel.Foundations.Cube.InfinitelyManySites.FiniteStage

noncomputable section
namespace Maass.First
open GaussianFoundations GaussianFoundations.Cube GaussianFoundations.Cube.InfiniteSiteLimit NumberField IsDedekindDomain Filter Lin.Sub

variable {K : Type} [Field K] [NumberField K] (s : Type) [Fintype s] [DecidableEq s] (S : Finset (HeightOneSpectrum (𝓞 K))) (C D : ℝ)

structure WideStage extends Stage s S C D where
  wide (g) (a : Cube.Adm s S) : ∃ G, IsGraph (Module.toAddMonoidEnd (Op (Cube.Adm s S) s) F.L.M (.single g a)) G ∧ pre.Def G ∧
    ∀ E, Small a.1 E → pre.ht G ≤ pre.vol (Sum.elim (fun _ => 0) fun _ => divisor E) G

variable {s S C D}

theorem small_part {a : Cube.Adm s S} {E} (h : Small a.1 E) (p) : (coeffs s S).Small (places S p) a (part S p E) := fun b hb => by
  obtain τ | p := p; swap; exact h (some p.1) b hb
  have pos := Module.finrank_pos (R := ℚ) (M := K)
  refine (h none (Module.finrank ℚ K * b) ((inv_mul_lt_iff₀ (by positivity)).1 hb)).mono fun n h i j => ?_
  have h := h i j
  rw [mul_assoc, Real.exp_nat_mul] at h
  exact (norm_embedding_le_house _ τ).trans (le_of_pow_le_pow_left₀ pos.ne' (Real.exp_nonneg _) h)

theorem nonempty_wideStage (F : Fibre s (coeffs s S) (places S) C D) (hD : 0 < D) : Nonempty (WideStage s S C D) := by
  obtain ⟨p, deg, const, graph⟩ := F.lengths.exists_pre F.top_mem (𝒟 := finsuppDivisors K) (fun q => (part S q).comp (finsuppDivisors K).group.subtype) (by
    rintro (_ | _) E E'; exacts [mul_min_of_nonneg _ _ (by positivity), rfl])
  refine ⟨⟨F, p, fun E h => (deg _).trans ((sum_part S h).trans (degree_divisor E).symm),
    F.q_mem hD ?_ fun j => (const j).imp_right le_of_eq, fun r => (graph r).imp fun G h => ⟨h.1, h.2.1, ?_⟩⟩,
    fun g a => (graph _).imp fun G h => ⟨h.1, h.2.1, fun E l => h.2.2 _ fun q => Subring.subset_closure ⟨a, g, _, small_part l q, rfl⟩⟩⟩
  · refine ⟨⟨by simp, by simpa [p.ht_top, Lin.Sub.ker] using (p.ht_le (p.Def.top (ι := Unit)) (1 : Mat Unit Unit)).1⟩, ⟨by simp, p.ht_top.le⟩,
      fun h h' => ⟨p.Def.inf h.1 h'.1, ?_⟩, fun h h' => ⟨p.Def.sup h.1 h'.1, ?_⟩⟩
    all_goals have d := p.Def.prod h.1 h'.1; have l := (p.ht_prod h.1 h'.1).trans_le (add_nonpos h.2 h'.2)
    · rw [inf_eq_ker]; exact (p.ht_le (by in_class) _).2.trans ((p.ht_le d _).1.trans l)
    · rw [Lin.Sub.sup_eq_map]; exact (p.ht_le d _).2.trans l
  rintro g a E rfl l
  exact h.2.2 _ fun q => Subring.subset_closure ⟨a, g, _, small S l q, rfl⟩

namespace WideStage
variable (W : WideStage s S C D)

def op (g : Equiv.Perm (s → Bool)) (a : Cube.Adm s S) := Module.toAddMonoidEnd (Op (Cube.Adm s S) s) W.F.L.M (.single g a)

theorem op_mul (g h a b) : W.op g a * W.op h b = W.op (g * h) (a * b) := by simp only [op, ← map_mul, MonoidAlgebra.single_mul_single]

theorem op_one : W.op 1 1 = 1 := map_one (Module.toAddMonoidEnd _ _)

theorem op_add (a b) : W.op 1 a + W.op 1 b = W.op 1 (a + b) := by simp only [op, map_add, MonoidAlgebra.single_add]

theorem op_congr {a b : Cube.Adm s S} (h : ∀ᶠ n in hyperfilter ℕ, a.1 n = b.1 n) : W.op 1 a = W.op 1 b := by
  suffices W.op 1 (a - b) = 0 by simpa [this] using (W.op_add (a - b) b).symm
  obtain ⟨G, e, b, d⟩ := W.wide 1 (a - b)
  change IsGraph (W.op ..) G at e
  have d := d (.single none (-1)) fun v c _ => h.mono fun n e i j => by simp [e, Real.exp_nonneg]
  have l := ((W.degree (.single none (-1)) (by simp)).trans (degree_divisor _)).trans_lt (c := 0) (by simp [-Finsupp.single_neg])
  generalize divisor (K := K) (.single none (-1)) = E at d l
  have := (sub_nonneg.2 d).trans (W.pre.exact (f := .snd) (E := fun _ => 0 + E) (by simp +contextual [Mat.Integral]) b)
  have n := W.pre.ht_nonneg (X := G ⊓ ker .snd) (by in_class)
  have k : G ⊓ ker .snd = (G.comap .inl).prod ⊥ := by ext; simp +contextual [e _, funext_iff, Unique.forall_iff]
  rw [k] at this n
  rw [W.pre.vol_prod _ _ (by in_class) (by in_class), W.pre.vol_add _ _ (by in_class), W.pre.vol_zero, W.pre.vol_zero, W.pre.vol_bot] at this
  have z : G.map .snd = ⊥ := rk_eq_zero.1 (le_antisymm (by nlinarith [W.pre.ht_nonneg (X := G.map .snd) (by in_class)]) (rk_nonneg _))
  refine DFunLike.ext _ _ fun x => ?_
  simpa using congrFun (mem_bot.1 (z.le (mem_map.2 ⟨Sum.elim (fun _ => x) fun _ => W.op 1 _ x, (e _).2 rfl, rfl⟩))) ()

end WideStage
end Maass.First
