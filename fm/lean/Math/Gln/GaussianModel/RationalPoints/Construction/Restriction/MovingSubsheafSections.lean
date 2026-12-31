import Gln.GaussianModel.RationalPoints.Construction.Restriction.OneAxis
import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.Cut
open Filter Topology MeasureTheory Rules Lin.Sub Function
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {ι : Type} [Finite ι] {V : Vars c} {F : Axis c} {φ ψ b g₀ g₁ : Z → ℝ}
  {w : ℝ} {A : L.Sub ι} {D : Axis c → Z → ℝ}

theorem fits_update (n : V.New F w) (f : V.Fits D) (s : Smooth φ) (l : w + mass φ < F.width) : n.vars.Fits (update D F φ) := by
  constructor <;> intro G m <;> by_cases e : G = F <;> simp_all [f.smooth, f.lt]

theorem ev_update (n : F ∉ V.axes) (D φ) : V.ev (update D F φ) = V.ev D := Vars.ev_congr fun _ m => update_of_ne (ne_of_mem_of_not_mem m n) ..

def along (n : V.New F w) (D : Axis c → Z → ℝ) (A : L.Sub ι) : L.Sub ι := n.vars.ev (update D F 0) (F.Γ A ⊓ (F.T w).pow ι)

variable (V F) in
structure Moving (A : L.Sub ι) : Prop where
  mov : V.Mov A
  off : On F.sitesᶜ A
  bdl : Bdl A
  le : A ≤ V.amb.pow ι

variable [c.Spectral] [c.spectrum.Growth]

namespace Moving
variable (h : Moving V F A) (n : V.New F w) (f : V.Fits D)
include h f

theorem ev_eq {a} (n' : V.New F a) (s : Smooth φ) (e : a + mass φ = w) : n'.vars.ev (update D F φ) (F.Γ A ⊓ (F.T a).pow ι) = along n D A ⊓ (F.K φ).pow ι := by
  obtain rfl : a + mass (update D F φ F) = w := by simpa
  rw [n'.ev_sections h.mov h.off h.bdl (fits_update n' f s (e ▸ n.lt)) n, update_idem, along]; simp

theorem along_le : along n D A ≤ (F.T w).pow ι := by
  have m : F ∈ n.vars.axes := by simp
  have t := Vars.moving_of_subsheaf (Vars.sh_T m)
  refine ((n.vars.ev _).mono (Vars.moving_of_subsheaf (n.sh_sections h.mov h.off h.bdl)) (Class.pow _ t) (by simp)).trans ?_
  rw [PHom.map_pow _ t, (fits_update n f .zero (by simpa using n.lt)).ev_T m]; simp

theorem family : Family F φ w (along n D A) (h0 ⊥ A) := by
  refine ⟨convexOn_h0 (Class.bot _) bot_le, fun {χ} s _ l => ?_⟩
  have n' : V.New F (w - mass χ) := ⟨n.1, n.2, sub_pos.2 l, by linarith [n.lt, s.profile.mass_nonneg]⟩
  rw [← h.ev_eq n f n' s (by ring), PartialRankEmbedding.rk_eq _ (Vars.moving_of_subsheaf (n'.sh_sections h.mov h.off h.bdl)), F.rk_Γ_T ⟨Vars.alg_of_moving h.mov, h.off⟩ n'.lt.le]

theorem leads : Leads F φ w (along n D A) fun z => V.ev D (c.tr z A) := fun z ε p => by
  obtain ⟨δ, q, H⟩ := n.exc_thin_layer_le h.mov h.off h.bdl h.le p
  refine ⟨δ, q, fun χ β s _ s' t l => ?_⟩
  have n' : V.New F (w - mass χ) := ⟨n.1, n.2, by linarith [s'.profile.mass_nonneg], by linarith [n.lt, s.profile.mass_nonneg]⟩
  refine le_trans ?_ (H z β t n' _ (fits_update n' f s (by simpa using n.lt)))
  rw [h.ev_eq n f n' s (by ring), ev_update n.notMem, update_self]
  gcongr <;> order

include n in
theorem on_graph (z) : On F.sitesᶜ (V.ev D (c.tr z A)) :=
  f.on_ev (Vars.moving_shift h.mov z) n.disjoint.subset_compl_right (c.on_tr z h.off)

end Moving

theorem lifts_update {x : Axis c → c.spectrum.N} (n : V.New F w) (d : V.Lifts x D) (s : c.spectrum.Divisor φ) (l : w + mass φ < F.width) :
    n.vars.Lifts (update x F (c.spectrum.classOf φ)) (update D F φ) := by
  constructor <;> intro G m <;> by_cases e : G = F <;> simp_all [d.divisor, d.classOf, d.lt]

theorem Moving.cut {v : Axis c → c.spectrum.N} {t : c.spectrum.N} {w' b₀ : ℝ} (h : Moving V F A) (n : V.New F w) (n' : V.New F w') (d : V.Lifts v D)
    (s : c.spectrum.Divisor ψ) (e : w' + mass ψ = w) (fin : n.vars.Fin (update v F t) (F.Γ A ⊓ (F.T w).pow ι))
    (ib : Integrable fun z => ψ z * b z) (mean : ∫ z, ψ z * b z = mass ψ * b₀) (i₀ : Integrable fun z => ψ z * g₀ z) (i₁ : Integrable fun z => ψ z * g₁ z)
    (l₀ : ∀ z, h0 ⊥ (V.ev D (c.tr z A)) (w * Z.exp z + 2 * t.eval z + b z + V.ν D) ≤ g₀ z)
    (l₁ : ∀ z, h0 ⊥ (V.ev D (c.tr z A)) (w' * Z.exp z + 2 * (t + c.spectrum.classOf ψ).eval z - comass ψ + b z + V.ν D) ≤ g₁ z) :
    n'.vars.Fin (update v F (t + c.spectrum.classOf ψ)) (F.Γ A ⊓ (F.T w').pow ι) ∧
    F.width * (n.vars.deg (update v F t) (F.Γ A ⊓ (F.T w).pow ι) - n'.vars.deg (update v F (t + c.spectrum.classOf ψ)) (F.Γ A ⊓ (F.T w').pow ι)) +
      comass ψ * h0 ⊥ A w' + b₀ * (h0 ⊥ A w - h0 ⊥ A w') ≤ ((∫ z, ψ z * g₀ z) + ∫ z, ψ z * g₁ z) / 2 := by
  obtain ⟨φ, p, rfl, small, -⟩ := c.spectrum.exists_divisor_high t 0 (half_pos (sub_pos.2 n.lt))
  have N : V.New F (w + mass φ) := ⟨n.1, n.2, by linarith [n.pos, p.profile.mass_nonneg], by linarith [n.lt]⟩
  have key {a χ} (n : V.New F a) (s : c.spectrum.Divisor χ) (e : a + mass χ = w + mass φ) :
      (n.vars.Fin (update v F (c.spectrum.classOf χ)) (F.Γ A ⊓ (F.T a).pow ι) ↔ Bdl (along N D A ⊓ (F.K χ).pow ι)) ∧
      F.width * rk (along N D A ⊓ (F.K χ).pow ι) = h0 ⊥ A a ∧ (Bdl (along N D A ⊓ (F.K χ).pow ι) →
        n.vars.deg (update v F (c.spectrum.classOf χ)) (F.Γ A ⊓ (F.T a).pow ι) =
          (comass χ + V.ν D) * rk (along N D A ⊓ (F.K χ).pow ι) - ht (along N D A ⊓ (F.K χ).pow ι)) := by
    have k := lifts_update n d s (e ▸ N.lt)
    have sh := n.sh_sections h.mov h.off h.bdl
    have le : F.Γ A ⊓ (F.T a).pow ι ≤ n.vars.amb.pow ι := by
      rw [n.newVars_ambient, Lin.Sub.pow_inf, inf_comm]; gcongr
      exact (F.Γ.mono h.le).trans (F.Γ_const (Class.pow _ (Vars.const_of_sh V.subsheaf_ambient))
        (Class.pow _ (Class.finsetInf _ fun G m => G.on_T ((V.sites_subset m).trans n.disjoint.subset_compl_right)))).le
    rw [← h.ev_eq N d.fits n s.smooth e, PartialRankEmbedding.rk_eq _ (Vars.moving_of_subsheaf sh)]
    refine ⟨k.fin_iff sh le, F.rk_Γ_T ⟨Vars.alg_of_moving h.mov, h.off⟩ n.lt.le, fun b => ?_⟩
    rw [k.deg_eq ((k.fin_iff sh le).2 b) le, Vars.ν, n.vars_axes, Finset.sum_insert n.notMem, update_self, Vars.ν]
    congr! 5 with G m; exact update_of_ne (ne_of_mem_of_not_mem m n.notMem) ..
  have m := p.test.mass_add s.test
  obtain ⟨f₀, r₀, d₀⟩ := key n p rfl
  obtain ⟨f₁, r₁, d₁⟩ := key n' (p.add s) (by linarith)
  have sub {χ} (s : Smooth χ) (l : φ ≤ χ) : along N D A ⊓ (F.K φ).pow ι ⊓ (F.K χ).pow ι = along N D A ⊓ (F.K χ).pow ι := by
    rw [inf_assoc, inf_of_le_right (pow_mono (κ := ι) (F.K_anti p.profile s.profile l) :)]
  have sub' := sub (p.add s).smooth (le_add_of_nonneg_right s.nonneg)
  have x := f₀.1 fin
  have x' := sub' ▸ Bdl.inf x (Bdl.pow (F.bundle_kernel (p.add s).smooth))
  have fam := h.family N d.fits (φ := φ)
  have := Room.chain ⟨p, s, by linarith [n'.pos], N.lt.le⟩ (m := 0) (t := fun _ => comass φ + V.ν D + b₀) (b := fun z => b z - b₀) (fun _ _ => h.leads N d.fits)
    (fun z _ _ => ⟨by simp, h.on_graph n d.fits z⟩) (by simp) (by simp) x inf_le_left (by have := h.along_le N d.fits; rw [Lin.Sub.pow_inf]; order)
    (.inr ⟨_, fam.1, fun s l k => sub s l ▸ fam.2 s l k⟩) (by simpa only [mul_sub] using ib.sub' (s.test.integrable.mul_const b₀))
    (by simp only [mul_sub, integral_sub ib (s.test.integrable.mul_const b₀), mean, integral_mul_const, mass, sub_self]) i₀ i₁
    (fun z => (l₀ z).trans_eq' (by simp only [pieces, slope, p.fin.eval_eq, Finset.sum_range_zero]; ring_nf))
    fun z => (l₁ z).trans_eq' (by
      simp only [pieces, slope, (p.add s).fin.eval_eq, Finset.sum_range_zero, c.spectrum.classOf_add p.fin s.fin, m, p.test.comass_add s.test, ← e]; ring_nf)
  rw [← c.spectrum.classOf_add p.fin s.fin, d₀ x, d₁ x', ← r₀, ← r₁, p.test.comass_add s.test]
  simp only [sub', weighted, Finset.sum_range_zero] at this
  exact ⟨f₁.2 x', by linarith⟩

end GaussianFoundations.Points.Construction.Cut
