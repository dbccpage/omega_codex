import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Family.MixedSections
import Gln.GaussianModel.RationalPoints.Construction.Peeling.IntegerVector

noncomputable section
namespace GaussianFoundations.Points.Construction
open Finset Filter Topology Lin.Sub Fam
variable {k : Type} [Field k] [Ground k] [Uncountable k] {ι J σ : Type} [Finite ι] [Finite J] [Fintype σ] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  {E E' : (Fam (J → M k) L).Sub ι} {g : (J → ℤ) → ℝ} (t v : J → ℤ)

variable (k L) in
def FibreDeg.none : FibreDeg k L where
  amb := ⊤
  C := ⊤
  d _ := 0
  mem_ambient := trivial
  d_bot := rfl
  d_right := by simp
  kfibre _ _ _ _ _ := le_rfl
  nonpos _ _ := le_rfl
  closed _ _ r := isClosed_const (p := True ∧ r ≤ 0)
  general _ := ⟨0, by simp⟩

abbrev Vectors.just : Vectors J Unit := ⟨1, fun _ => v, fun _ => one_pos⟩

theorem FibreDeg.mix_none : (none k L).mix ι (.just v) = toDeg k ι L v := by
  unfold mix toDeg; congr 1 <;> ext Y
  · exact ⟨fun h => h.fin (), fun h => ⟨.of_forall fun _ => trivial, by simp [none], fun _ => h⟩⟩
  · simp [deg_eq (B := none k L) (Y := Y) (r := 0) (.of_forall fun _ => rfl)]

variable [CharZero k]

theorem Fam.IsLine.tendsto (h : IsLine E' E g) :
    Tendsto (fun a : ℕ => Fam.deg v (sec t E a) - Fam.deg v (sec t E' a) - a * g v) atTop (𝓝 (IntForm.ch g t v)) := by
  let χ (E : (Fam (J → M k) L).Sub ι) := (FibreDeg.none k L).chi E (.just v) t
  have tame {E : (Fam (J → M k) L).Sub ι} (h : IsStep E) : (FibreDeg.none k L).Tame E (.just v) t := by
    refine ⟨?_, by rw [FibreDeg.mix_none]; exact h.bounded v, h.plain.2 t⟩
    rw [FibreDeg.mix_none, show (FibreDeg.none k L).top ι J = ⊤ by simp [FibreDeg.top, FibreDeg.none]]
    exact ⟨0, (Fam.Fin v).top, le_rfl, fun _ => by simpa using deg_nonpos⟩
  have lim {E} (h : IsStep E) : Tendsto (fun a : ℕ => Fam.deg v (sec t E a) - a * Fam.deg v E) atTop (𝓝 (χ E)) := by
    simpa only [FibreDeg.mix_none, toDeg_d] using (tame h).tendsto_chi
  have le {E' E g} (h : IsLine E' E g) : χ E - χ E' ≤ IntForm.ch g t v := by
    have fin {E : (Fam (J → M k) L).Sub ι} (h : IsStep E) := Eventually.of_forall (f := atTop) fun a => (Plain.Γ h.plain t (isBasis_std a).inSystem).2
    refine (FibreDeg.chi_le (tame h.left) (tame h.right) h.le h.left.plain.2 h.right.plain.2 (fin h.left) (fin h.right) (l := g v) ?_ ?_
      fun _ => -((g (t + v) - g t - g v) / 2)).trans_eq ?_
    · rw [FibreDeg.mix_none]; exact (HarderNarasimhanLattice.le_iff _ ⟨h.left.plain.2 v, h.right.plain.2 v, h.le⟩).1 (h.slopesLe v)
    · rw [FibreDeg.mix_none]; simp [h.deg_eq, h.rk_eq]
    · simp [Vectors.cost, h.deg_eq, h.rk_eq, IntForm.ch]; ring
  suffices χ E - χ E' = IntForm.ch g t v from this ▸ ((lim h.right).sub (lim h.left)).congr fun a => by rw [h.deg_eq]; ring
  obtain ⟨W, n, G, w, j, l, rfl, rfl, rfl⟩ := h
  have zero {j} (l : j ≤ n) (N) (e : W j = const _ N) : χ (W j) = 0 := tendsto_nhds_unique (lim ⟨W, n, G, w, j, l, rfl⟩) <|
    tendsto_const_nhds.congr fun a => by rw [e, sec, Γ_const _ (isBasis_std a), deg_const, deg_const]; simp
  refine (sum_eq_sum_iff_of_le fun j m => le (w.line (mem_range.1 m))).1 ?_ j (mem_range.2 l)
  rw [sum_range_sub fun j => χ (W j), w.ch, zero le_rfl ⊤ (by simp [w.top]), zero n.zero_le ⊥ (by simp [w.bot]), sub_self]

namespace RegularFamily
variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {V : Vars c} (R : RegularFamily k ι J σ V)

theorem tendsto_sec : Tendsto (fun a : ℕ => Fam.deg v (sec t R.hi a) - Fam.deg v (sec t R.lo a) - a * (Fam.deg v R.hi - Fam.deg v R.lo)) atTop
    (𝓝 (∑ i, R.weight i * IntForm.ch (R.form i).1 t v)) := (tendsto_finsetSum _ fun i _ => ((R.line i).tendsto t v).const_mul _).congr fun a => by
  rw [deg_sec, deg_hi, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring

omit [CharZero k] in
theorem bounded_degreeAlongProbe_step (s x) : (V.degreeAlongProbe _ ι x).Bounded (R.step s) := by
  have y := R.famFin_step s x
  have amb : (V.Fin x).fam (J → M k) (const _ (V.amb.pow ι)) := Class.fam_const.2 (Class.pow _ V.finite_ambient)
  obtain ⟨K, pos, key⟩ : ∃ K ≥ 0, ∀ᶠ p in general _, V.h1 x ⊥ ((R.step s).fibre p) K = 0 ∧ V.h0 x ((R.step s).fibre p) (V.amb.pow ι) (-K) = 0 := by
    have h : ∀ᶠ p in general _, V.h1 x ⊥ ((R.step s).fibre p) = V.familyH1 x ⊥ (R.step s) ∧
        V.h0 x ((R.step s).fibre p) (V.amb.pow ι) = V.familyH0 x (R.step s) (const _ (V.amb.pow ι)) := by
      filter_upwards [Vars.h1_general (Class.bot _) y.fin bot_le, Vars.h0_general y.fin amb (Vars.famFin_iff.1 y).2, fibre_bot _ ι L, fibre_const _ (V.amb.pow ι)]
        with p a b i j
      rw [← a, ← b, i, j]; simp
    obtain ⟨p, e, a, b⟩ := ((R.exact_mix R.bare_E (R.bare_bundles s)).and h).exists
    obtain ⟨K, pos, z⟩ := ((eventually_ge_atTop 0).and (e.bounded x)).exists
    exact ⟨K, pos, h.mono fun _ h => by rw [h.1, h.2, ← a, ← b]; exact z⟩
  refine ⟨K, y, pos, fun {X} (m : V.FamFin x X) => eventually_const (f := general (J → M k)).1 ?_⟩
  filter_upwards [key, y, m, Vars.deg_general y.fin, Vars.deg_general m.fin, fibre_dist X (R.step s)] with p ⟨a, b⟩ y m i j d
  have lo := Vars.le_h0 ⟨Class.bot _, y.1, bot_le, y.2⟩ (Class.inf _ m.1 y.1) bot_le inf_le_right K
  have hi := Vars.le_h0 ⟨y.1, Class.pow _ V.finite_ambient, y.2, le_rfl⟩ (Class.sup _ m.1 y.1) le_sup_right (sup_le m.2 y.2) (-K)
  simp only [Vars.degreeAlongProbe_d]; rw [← i, ← j, ← d, dist_eq_rk]
  linarith [Vars.deg_super m.1 y.1, V.h0_sub_h1 (x := x) (Class.bot _) y.1.1 K]

end RegularFamily
end GaussianFoundations.Points.Construction
