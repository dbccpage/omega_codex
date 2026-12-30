import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.RationalFunctions

noncomputable section
namespace FormsAsCovers.Summit.Line.Rational
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Function Filter Topology Finset
open Cover.Model (Independent)

variable {K F G E E' : Type} [OpField K] [OpField F] [OpField G] [Consts K F] [Algebra ℚ K] [AddCommGroup E] [Module ℚ E] [Countable E] [AddCommGroup E'] [Module ℚ E']
  [Countable E'] (R : Rational K F E)

theorem independent : Independent (emb F R.G) R.x := Cover.Model.isFree_iff.1 R.isFree

theorem generates : GaussianFoundations.Laurent.Generates (Sum.elim (emb F R.G) R.x) := fun φ N h a => by
  choose s eq using fun q => exists_scalar (R.fixed · q)
  obtain ⟨L, _, k, t, i, gen, old, new⟩ := exists_adjoin (emb F R.G) s
  replace old (a) : i (k a) = emb F R.G a := DFunLike.congr_fun old a
  replace new (q) : i (algebraMap _ L (t q)) = R.x q := by rw [← OpHom.algebraMap_scalar, new, eq]
  obtain ⟨a, rfl⟩ : a ∈ Set.range i := R.mem_range (.id _) i (fun q => ⟨_, new q⟩) (fun s => ⟨_, old s⟩) a
  exact gen (φ.comp i) N (by simpa [old, new] using h) a

theorem exists_hom (j : F →ₒ G) (t : AddChar E G) (fix : ∀ (g : 𝔖) q, g • t q = t q) (free : Independent j t) :
    ∃ φ : R.G →ₒ G, (∀ s, φ (emb F R.G s) = j s) ∧ ∀ q, φ (R.x q) = t q := by
  have comm (q s) : Commute (t q) s := Apart.commute (.of_fixed (fix · q))
  let a : AddMonoidAlgebra F E →+* R.G := AddMonoidAlgebra.liftNCRingHom (emb F R.G).toRingHom R.x.toMonoidHom fun _ _ => (R.commute ..).symm
  let b : AddMonoidAlgebra F E →+* G := AddMonoidAlgebra.liftNCRingHom j.toRingHom t.toMonoidHom fun _ _ => (comm ..).symm
  have single (q s) : a (.single q s) = emb F R.G s * R.x q ∧ b (.single q s) = j s * t q := ⟨AddMonoidAlgebra.liftNC_single .., AddMonoidAlgebra.liftNC_single ..⟩
  obtain ⟨φ, e⟩ := GaussianFoundations.Laurent.Generates.extend (a := a)
    (fun φ N h => R.generates φ N (Sum.forall.2 ⟨fun a => by simpa [single] using h (.single 0 a), fun k => by simpa [single] using h (.single k 1)⟩))
    b AddMonoidAlgebra.singleZeroRingHom (emb F R.G) j (by simp [single])
    (fun p => (R.independent.norm_le free R.commute comm p.coeff).antisymm (free.norm_le R.independent comm R.commute p.coeff)) fun g p => by
      induction p using AddMonoidAlgebra.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add _ _ a b => obtain ⟨⟨p, a⟩, q, b⟩ := a, b; exact ⟨p + q, by simp [a, b]⟩
      | single φ a => exact ⟨.single φ (g • a), by simp [single, fix, R.fixed]⟩
  exact ⟨φ, fun a => by simpa [single] using e (.single 0 a), fun k => by simpa [single] using e (.single k 1)⟩

theorem independent_lift {α : Type} [Consts K G] (R' : Rational K G E) (c : Change K F K G) {u : α → G} (h : Independent c.hom u) :
    Independent (R.lift R' c).hom (emb G R'.G <| u ·) := fun ι _ e inj y m d => by
  have lim : R'.lim.comp (R.lift R' c).hom = (UltraPower.map late c.hom).comp R.lim := GaussianFoundations.Laurent.Generates.ext R.generates <| Sum.forall.2 ⟨by simp [limEmb₂], fun q => by
    simp only [Sum.elim_inr, OpHom.comp_apply, lift_x, lim_x, UltraPower.map_mk, Subsingleton.elim (rat K G) (c.hom.toRingHom.comp (rat K F))]; rfl⟩
  choose w d using d
  choose r rep using fun a => UltraPower.mk_surjective late (R.lim a)
  choose s rep' using fun a => UltraPower.mk_surjective late (R'.lim a)
  replace lim a : UltraPower.mk late (c.hom <| r a ·) = R'.lim ((R.lift R' c).hom a) := by simpa [← rep] using (DFunLike.congr_fun lim a).symm
  let f b ω := ∑ a, u (e a) * c.hom (r (m a b) ω)
  have small b : Tendsto (f b - s y * s (w b)) late (𝓝 0) := (UltraPower.mk_eq_zero _).1 <| by
    rw [map_sub, map_mul, rep', rep', ← map_mul, ← d, ← Pads.sum_mk]; simp [lim, limEmb₂]
  rw [← Mx.rk_map (φ := R.lim) R.lim.rank_map]
  refine le_of_tendsto_of_tendsto' (f := fun ω => Mx.rk (Matrix.of fun a b => r (m a b) ω)) (g := fun ω => Fintype.card ι * (‖s y ω‖ + ∑ b, ‖f b ω - s y ω * s (w b) ω‖))
    (by simpa only [rep] using! tendsto_rk_mk late fun a b => r (m a b))
    (by simpa [rep'] using ((UltraPower.tendsto_rank late (s y)).add (tendsto_finsetSum univ fun b _ => (small b).norm)).const_mul (Fintype.card ι : ℝ)) fun ω => ?_
  obtain ⟨z, d, l⟩ := exists_dvd_all univ (Option.elim · (s y ω) fun b => f b ω - s y ω * s (w b) ω)
  exact (h inj z _ fun b => (dvd_sub_left ((d none (mem_univ _)).mul_right _)).1 (d (some b) (mem_univ _))).trans (mul_le_mul_of_nonneg_left (by simpa using l) (by simp))

theorem exists_extend (T : Rational K F E') (Δ : Change K F K T.G) (j : R.G →ₒ G) (t : AddChar E' G) (fix : ∀ (g : 𝔖) q, g • t q = t q) (free : Independent j t) :
    ∃ (φ : T.G →ₒ G) (ψ : R.G →ₒ G), (∀ s, φ (emb F T.G s) = j (emb F R.G s)) ∧ (∀ q, φ (T.x q) = t q) ∧
      (∀ s, ψ (emb F R.G s) = φ (Δ.hom s)) ∧ ∀ q, ψ (R.x q) = j (R.x q) := by
  obtain ⟨α, a, b⟩ := (rational K R.G E').exists_hom j t fix free
  obtain ⟨β, c, d⟩ := (rational K T.G E).exists_hom _ ((emb R.G (rational K R.G E').G).toRingHom.toMonoidHom.compAddChar R.x)
    (fun g q => (map_smul (emb R.G _) g _).symm.trans (congrArg _ (R.fixed g q))) (T.independent_lift _ R.change R.independent)
  exact ⟨α.comp (T.lift _ R.change).hom, α.comp (β.comp (R.lift _ Δ).hom), by simp [a, b, c, d, show R.change.hom = emb F R.G from rfl]⟩

end FormsAsCovers.Summit.Line.Rational
