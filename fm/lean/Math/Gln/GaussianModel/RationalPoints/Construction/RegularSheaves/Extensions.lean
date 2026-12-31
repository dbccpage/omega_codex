import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.AmbientSheaf
import Gln.GaussianModel.RationalPoints.Construction.Peeling.RiemannRoch

noncomputable section
namespace GaussianFoundations.Points.Construction.Vars
open Finset Lin.Sub Construction.Regular Function Filter
open Rules (mass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {ι : Type} [Finite ι]
  {V : Vars c} {A B Y Y' : L.Sub ι} {F : Axis c} {w : ℝ} {y : c.Point} {φ : Z → ℝ} {D : Axis c → Z → ℝ} {x : Axis c → c.spectrum.N}
  {χ χ' : (Axis c → c.spectrum.N) → (Axis c → c.spectrum.N) → ℝ}

structure BoundedBelow (V : Vars c) (Y : L.Sub ι) : Prop where
  fin (x : Axis c → c.spectrum.N) : V.Fin x Y
  le : Y ≤ V.amb.pow ι
  slopes {x D : _} : V.Lifts x D → ∃ K, SlopesGe 0 ⊥ (V.ev D Y) K

structure BoundedAbove (V : Vars c) (Y : L.Sub ι) : Prop where
  subq (x : Axis c → c.spectrum.N) : V.IsFiniteDegreeSubquotient x Y (V.amb.pow ι)
  slopes {x D : _} : V.Lifts x D → ∃ K, SlopesLe 0 (V.ev D Y) (V.ev D (V.amb.pow ι)) K

theorem Exact.boundedBelow (h : V.Exact Y χ) : V.BoundedBelow Y := ⟨h.fin, h.le, fun {x D} d => by
  obtain ⟨K, k, -⟩ := (h.bounded x).exists
  have q : V.IsFiniteDegreeSubquotient x ⊥ Y := ⟨Class.bot _, h.fin x, bot_le, h.le⟩
  rw [d.h1_eq q, ← neg_neg (K + _)] at k
  exact ⟨_, by simpa only [PHom.map_bot] using (slopesGe_iff (d.isFiniteDegreeSubquotient_eval q)).2 k.le⟩⟩

theorem Exact.boundedAbove (h : V.Exact Y χ) : V.BoundedAbove Y := by
  have q x : V.IsFiniteDegreeSubquotient x Y (V.amb.pow ι) := ⟨h.fin x, Class.pow _ finite_ambient, h.le, le_rfl⟩
  refine ⟨q, fun {x D} d => ?_⟩
  obtain ⟨K, -, k⟩ := (h.bounded x).exists
  rw [d.h0_eq (q x), ← neg_neg (-K + _)] at k
  exact ⟨_, (slopesLe_iff (d.isFiniteDegreeSubquotient_eval (q x))).2 k.le⟩

namespace BoundedBelow
variable (a : V.BoundedBelow A)
include a

theorem bundle_eval_of_lifts (d : V.Lifts x D) : Bdl (V.ev D A) := (d.fin_iff (a.fin x).1 a.le).1 (a.fin x)
theorem moving_extension : V.Mov A := (a.fin 0).2.1

theorem sup (b : V.BoundedBelow B) : V.BoundedBelow (A ⊔ B) := ⟨fun x => Class.sup _ (a.fin x) (b.fin x), sup_le a.le b.le, fun d => by
  obtain ⟨K, k⟩ := a.slopes d
  obtain ⟨M, m⟩ := b.slopes d
  exact ⟨min K M, by simpa [a.moving_extension, b.moving_extension] using (k.mono (min_le_left K M)).sup (m.mono (min_le_right K M)) (isSubbundlePair_bot (a.bundle_eval_of_lifts d)) (isSubbundlePair_bot (b.bundle_eval_of_lifts d))⟩⟩

theorem bounded (b : V.BoundedAbove A) (v) : (V.single ι v).Bounded A :=
  let ⟨K, k⟩ := a.slopes (V.lifts v)
  let ⟨M, m⟩ := b.slopes (V.lifts v)
  bounded_single (a := -K - V.ν (V.lift v)) (w := -M - V.ν (V.lift v)) (a.fin v) a.le
    (by rw [Vars.h1, PHom.map_bot]; exact k.h1_eq (isSubbundlePair_bot (a.fin v).2.2) (by simp)) (m.h0_eq ((V.lifts v).isFiniteDegreeSubquotient_eval (b.subq v)) (by simp))

end BoundedBelow

theorem BoundedAbove.inf (a : V.BoundedAbove A) (b : V.BoundedAbove B) : V.BoundedAbove (A ⊓ B) :=
  ⟨fun x => ⟨Class.inf _ (a.subq x).1 (b.subq x).1, (a.subq x).2, inf_le_left.trans (a.subq x).3, le_rfl⟩, fun {x _} d => by
    obtain ⟨K, k⟩ := a.slopes d
    obtain ⟨M, m⟩ := b.slopes d
    exact ⟨max K M, by simpa only [PHom.map_inf _ (a.subq x).1.2.1 (b.subq x).1.2.1, inf_idem] using
      (k.mono (le_max_left K M)).inf (m.mono (le_max_right K M)) (d.isFiniteDegreeSubquotient_eval (a.subq x)) (d.isFiniteDegreeSubquotient_eval (b.subq x))⟩⟩

theorem Roch.sup_exact {χ₀} (r : V.Roch Y A χ₀) (a : V.BoundedBelow A) (i : V.Exact (A ⊓ B) χ) (b : V.Exact B (χ + χ')) (u : V.BoundedAbove (A ⊔ B))
    (add : ∀ x, V.deg x (A ⊔ B) + V.deg x (A ⊓ B) = V.deg x A + V.deg x B) : V.Roch Y (A ⊔ B) (χ₀ + χ') := by
  have b' := b.boundedBelow
  have s := a.sup b'
  refine ⟨r.le.trans le_sup_left, r.left, s.bounded u, fun {x D} d v δ p => ?_⟩
  have t : Tendsto (· + V.ν D) atTop atTop := tendsto_atTop_add_const_right atTop (V.ν D) tendsto_id
  have rank {X : L.Sub ι} (h : V.BoundedBelow X) : ∀ᶠ a in atTop, GaussianFoundations.h0 ⊥ (V.ev D X) (a + V.ν D) = V.deg x X + a * rk X := by
    obtain ⟨K, k⟩ := h.slopes d
    filter_upwards [t.eventually_ge_atTop (-K)] with a l
    rw [k.h0_eq (isSubbundlePair_bot (h.bundle_eval_of_lifts d)) (neg_le_iff_add_nonneg'.1 l), d.deg_eq (h.fin x) h.le]; simp [h.moving_extension]; ring
  filter_upwards [r.out d v p, t.eventually (b.sections d), t.eventually_gt_atTop 0, i.q_eq d, b.q_eq d, rank a, rank b', rank s, rank i.boundedBelow]
    with w h k pos e e' r₁ r₂ r₃ r₄
  obtain ⟨F, n : d.fits.wide.New F (w + V.ν D), k, o, o'⟩ := exists_fresh (k.and ((eventually_off A).and (eventually_off B))) d.fits.wide pos
  let H (X : L.Sub ι) := F.Γ (V.ev D X) ⊓ (F.T (w + V.ν D)).pow ι
  have off {X : L.Sub ι} (h : V.BoundedBelow X) (o : On F.sitesᶜ X) : F.Off (V.ev D X) :=
    ⟨alg_of_moving (d.fits.moving_eval h.moving_extension), d.fits.on_ev h.moving_extension n.1.subset_compl_right o⟩
  have q {X : L.Sub ι} (h : V.BoundedBelow X) (o : On F.sitesᶜ X) (f : n.vars.Fin (update v F 0) (H X)) :
      d.fits.q X w v 0 = F.width * n.vars.deg (update v F 0) (H X) := (n.q_eq (d.fits.moving_eval h.moving_extension) (off h o).2 (h.bundle_eval_of_lifts d)
    ((PHom.mono _ h.moving_extension (u.subq x).2.2.1 h.le).trans (eval_ambient_pow.le.trans (pow_mono d.fits.eval_ambient_le_wide))) f).symm
  have inf : H (A ⊓ B) = H A ⊓ H B := by simp only [H, PHom.map_inf _ a.moving_extension b'.moving_extension, Axis.Γ_inf, ← inf_inf_distrib_right]
  have sup : H A ⊔ H B = H (A ⊔ B) := by
    have ρ {X : L.Sub ι} h o : F.width * rk (H X) = _ := F.rk_Γ_T (off h o) n.lt.le
    refine F.eq_of_le (_root_.sup_le (inf_le_inf_right _ (F.Γ.mono (PHom.mono _ a.moving_extension s.moving_extension le_sup_left)))
      (inf_le_inf_right _ (F.Γ.mono (PHom.mono _ b'.moving_extension s.moving_extension le_sup_right)))) ?_
    have m := rk_sup_add_inf (H A) (H B)
    rw [← inf] at m
    linarith [ρ a o, ρ b' o', ρ s (Class.sup _ o o'), ρ i.boundedBelow (Class.inf _ o o'), congr(F.width * $m), add x, congr(w * $(rk_sup_add_inf A B))]
  have f : n.vars.Fin (update v F 0) (H A) := d.fin_sections (P := ⟨1, fun _ : Unit => v, fun _ => one_pos⟩) (bounded_mix r.right) (a.fin x) n o () 0
  have f' : n.vars.Fin (update v F 0) (H B) := (k n v).1
  have m := mul_le_mul_of_nonneg_left (deg_super f f') F.width_pos.le
  rw [sup, ← inf] at m
  have e' := e' v
  simp only [Pi.add_apply] at e' ⊢
  linarith [q a o f, q b' o' f', q s (Class.sup _ o o') (sup ▸ Class.sup _ f f'), q i.boundedBelow (Class.inf _ o o') (inf ▸ Class.inf _ f f'), e v, congr(w * $(add v))]

end GaussianFoundations.Points.Construction.Vars
