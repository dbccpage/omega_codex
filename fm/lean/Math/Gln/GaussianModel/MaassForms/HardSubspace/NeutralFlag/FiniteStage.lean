import Gln.GaussianModel.MaassForms.AdicConstants.OneNumberField.FiniteStage
import Gln.GaussianModel.MaassForms.HardSubspace.NeutralFlag.NearestCopiesFibre

noncomputable section
namespace Maass.HardSubspace₂.View
open GaussianFoundations GaussianFoundations.Cube GaussianFoundations.Cube.InfiniteSiteLimit Maass.First NumberField IsDedekindDomain Filter Lin.Sub

def neutral {𝒟 : Divisors} {L : Lin} [Ranked L] (p : PreDegrees 𝒟 L) : Class L :=
  have prod {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} {Y : L.Sub κ} (h : p.Def X ∧ p.ht X ≤ 0) (h' : p.Def Y ∧ p.ht Y ≤ 0) (f : Mat (ι ⊕ κ) κ) :
      p.ht ((X.prod Y ⊓ ker f).map .fst) ≤ 0 :=
    have d := p.Def.prod h.1 h'.1
    (p.ht_le (by in_class) _).2.trans ((p.ht_le d _).1.trans ((p.ht_prod h.1 h'.1).trans_le (add_nonpos h.2 h'.2)))
  { Mem X := p.Def X ∧ p.ht X ≤ 0
    top := ⟨p.Def.top, p.ht_top.le⟩
    inf h h' := ⟨p.Def.inf h.1 h'.1, by rw [inf_eq_ker]; exact prod h h' _⟩
    map h := ⟨p.Def.map h.1, (p.ht_le h.1 _).2.trans h.2⟩
    comap h := ⟨p.Def.comap h.1, by rw [comap_eq_ker]; exact prod ⟨p.Def.top, p.ht_top.le⟩ h _⟩ }

variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] (s : Type) [Fintype s] [DecidableEq s] (S : Finset (HeightOneSpectrum (𝓞 K)))
  (T : Letters ι) (D B : ℝ)

structure Stage where
  L : Lin
  [ranked : Ranked L]
  pre : PreDegrees (finsuppDivisors K) L
  degree (E : Spot K →₀ ℝ) : E.support.eraseNone ⊆ S → pre.degree (divisor E) = (finsuppDivisors K).degree (divisor E)
  op : Cube.Adm s S →+* AddMonoid.End L.M
  wide (a : Cube.Adm s S) : ∃ G, IsGraph (op a) G ∧ pre.Def G ∧
    ∀ E, First.Small a.1 E → pre.ht G ≤ pre.vol (Sum.elim (fun _ => 0) fun _ => divisor E) G
  y : GaussianFoundations.Flag (L.Sub ι)
  top : y (-B) = ⊤
  bot : y B = ⊥
  obeys : Obeys T y
  far : D ≤ displacement y unimodular_swap ^ 2
  keeps (a t) : ∀ x ∈ y t, (fun i => op a (x i)) ∈ y t
  neutral (t) : neutral pre (y t)

attribute [instance] Stage.ranked
variable {s S T D B}

theorem Fibre.stage [DecidableEq ι] (F : Fibre (coeffs s S) T (places S) D B) (hD : 0 ≤ D) : Nonempty (Stage s S T D B) := by
  obtain ⟨p, deg, const, graph⟩ := F.lengths.exists_pre F.top_mem (𝒟 := finsuppDivisors K) (fun q => (part S q).comp (finsuppDivisors K).group.subtype) (by
    rintro (_ | _) E E'; exacts [mul_min_of_nonneg _ _ (by positivity), rfl])
  refine ⟨{ L := F.L, pre := p, y := F.y.map (turning (Cube.Adm s S) ι), top := by simp [F.top], bot := by simp [F.bot]
            far := by linarith [F.far]
            degree E h := (deg _).trans ((sum_part S h).trans (degree_divisor E).symm)
            op := (Module.toAddMonoidEnd _ _).comp (Matrix.scalar ι)
            wide a := (graph (Matrix.scalar ι a)).imp fun G h => ⟨h.1, h.2.1, fun E l => h.2.2 _ fun q => Subring.subset_closure ⟨_, _, fun i j => ?_, rfl⟩⟩
            obeys q h t _ := letter_mem_turn (F.obeys q h t)
            keeps a t _ := scalar_mem_turn (F.keeps a t)
            neutral t := class_image _ (Class.pow _ ?_) fun i k => (graph _).imp fun G h => ⟨h.1, h.2.1, ?_⟩ }⟩
  · obtain ⟨j, e⟩ := F.step_mem t; exact e ▸ (const j).imp_right le_of_eq
  · refine (h.2.2 0 fun q => Subring.subset_closure ⟨_, _, fun i j => ?_, rfl⟩).trans_eq (by rw [Sum.elim_lam_const_lam_const, p.vol_zero])
    rw [map_zero, exchange, Matrix.of_apply, Matrix.single_apply]; split; exacts [CubeVolumes.small_one le_rfl, Volume.small_nil]
  rw [Matrix.scalar_apply, Matrix.diagonal_apply]; split; exacts [small_part l q, Volume.small_nil]

namespace Stage
variable (W : Stage s S T D B)

theorem op_congr {a b : Cube.Adm s S} (h : ∀ᶠ n in hyperfilter ℕ, a.1 n = b.1 n) : W.op a = W.op b := by
  suffices W.op (a - b) = 0 by rwa [map_sub, sub_eq_zero] at this
  obtain ⟨G, e, b, d⟩ := W.wide (a - b)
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
  simpa using congrFun (mem_bot.1 (z.le (mem_map.2 ⟨Sum.elim (fun _ => x) fun _ => W.op _ x, (e _).2 rfl, rfl⟩))) ()

end Stage
end Maass.HardSubspace₂.View
