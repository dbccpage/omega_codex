import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Family.Summands
import Gln.GaussianModel.RationalPoints.Construction.Family.SpecialLineBundles
import Gln.GaussianModel.RationalPoints.Construction.Family.Curve.Bundles

noncomputable section
namespace GaussianFoundations.Points.Construction
open Finset Filter Topology Lin.Sub Fam
variable {k : Type} [Field k] [Ground k] [Uncountable k] {ι β J σ : Type} [Finite ι] [Finite β] [Finite J] [Fintype σ] {L : Lin} [World L] [Module k L.M]
  [Scalars k L] {w : β → M k → k}

theorem eventually_eq_of_int {f : ℕ → ℝ} {r : ℝ} (h : ∀ n, ∃ m : ℤ, f n = m) (t : Tendsto f atTop (𝓝 r)) : ∀ᶠ n in atTop, f n = r := by
  choose m e using h
  obtain ⟨z, rfl⟩ := Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto t (.of_forall fun n => ⟨_, (e n).symm⟩)
  simpa [e] using (Int.isClosedEmbedding_coe_real.tendsto_nhds_iff (g := m)).2 (t.congr e)

namespace Fam.Plain
variable {E : (Fam (J → M k) L).Sub ι} (h : Plain k J L E) (t : J → ℤ)
include h

theorem exists_rk : ∃ n : ℤ, rk E = n := by
  obtain ⟨p, o, r⟩ := (Eventually.and h.1 (fibre_rk E)).exists
  obtain ⟨e, o⟩ := ordinary_iff_ofSpace.1 o
  exact ⟨Module.finrank k e, by simp [← r, ← o]⟩

protected theorem Γ (s : InSystem w) : Plain k J L (Γ t w E) := by
  let S (n : ℕ) := (range n).map (Infinite.natEmbedding (M k))
  have p n : Plain k J L (Curve.cut w (S n) fun u => shift t u E) :=
    have o : (Ordinary k L).fam _ (Curve.cut w (S n) fun u => shift t u E) := Class.finsetInf _ fun u _ => Class.kcomap _ (Class.fam_pull _ _ h.1)
    ⟨o, fin_of_ordinary o⟩
  obtain ⟨n, e⟩ := (eventually_eq_of_int (fun n => exists_rk (p n)) (Flag.tendsto_rk
    (tendsto_cut t E s (fun _ _ l => map_subset_map.2 (range_mono l)) (tendsto_id.congr (by simp [S]))))).exists
  rw [eq_of_le_of_rk_le (Finset.le_inf fun u _ => (le_Γ_iff t E s).1 le_rfl u) e.le]; exact p n

theorem count_eq : ∀ᶠ a : ℕ in atTop, rk (sec t E a) = a * rk E + Fam.deg t E := by
  refine (eventually_eq_of_int (fun a => ?_) (tendsto_count (h.2 t))).mono fun a e => eq_add_of_sub_eq' e
  obtain ⟨n, e⟩ := exists_rk h
  obtain ⟨m, f⟩ := exists_rk (Plain.Γ h t (isBasis_std a).inSystem)
  exact ⟨m - a * n, by push_cast; rw [← e, ← f]; rfl⟩

end Fam.Plain

namespace RegularFamily
variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {V : Vars c} (R : RegularFamily k ι J σ V)
  (s : Finset σ) (x : Axis c → c.spectrum.N) (t v : J → ℤ)

theorem plain_blocks (i) : Plain k J L (Sum.elim R.E (R.bundles s) i) := IsStep.plain (i.rec (fun a => (R.line a).right) (R.isStep_bundles s))

theorem famFin_Γ {n} (b : IsBasis w n) : V.FamFin x (Γ t w (R.step s)) := by
  rw [step, R.Γ_mix b]; exact R.famFin_mix (fun a => Bare.Γ (R.bare_E a) b.inSystem t) (fun a => Bare.Γ (R.bare_bundles s a) b.inSystem t) x

theorem fin_Γ {n} (b : IsBasis w n) : Fam.Fin v (Γ t w (R.step s)) := by
  rw [step, mix, R.direct_block.Γ_total b]
  exact fin_total fun i => (Plain.Γ (R.plain_blocks s i) t b.inSystem).2 v

theorem count_step : ∀ᶠ a : ℕ in atTop, count t (R.step s) a = a * rk (R.step s) + Fam.deg t (R.step s) := by
  have p := R.plain_blocks s
  filter_upwards [eventually_all.2 fun i => Plain.count_eq (p i) t] with a h
  have d := R.direct_block; have b := isBasis_std (k := k) a
  rw [count, step, mix, d.Γ_total b, d.rk_total fun i => Plain.on (Plain.Γ (p i) t b.inSystem), d.rk_total fun i => Plain.on (p i),
    d.deg_total (fun i => Plain.on (p i)) fun i => (p i).2 t, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [h]; ring

theorem famDeg_sec : ∀ᶠ a : ℕ in atTop, V.famDeg x (sec t R.hi a) - V.famDeg x (sec t R.lo a) =
    a * (V.famDeg x R.hi - V.famDeg x R.lo) + ∑ i, R.weight i * ((R.form i).1 t * R.chern i x) := by
  filter_upwards [eventually_all.2 fun i => (Plain.count_eq (R.line i).right.plain t).and (Plain.count_eq (R.line i).left.plain t)] with a h
  have b := isBasis_std (k := k) a
  have e i := Bare.Γ (R.bare_E i) b.inSystem t
  rw [famDeg_hi, hi_eq, lo_eq, sec, sec, R.Γ_mix b, R.Γ_mix b,
    R.famDeg_mix e e (fun i => Bare.Γ (R.line i).left.bare b.inSystem t) fun i => Γ_mono' (R.line i).le, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [(h i).1, (h i).2, (R.line i).rk_eq, (R.line i).deg_eq]; ring

theorem deg_sec (a) : Fam.deg v (sec t R.hi a) - Fam.deg v (sec t R.lo a) = ∑ i, R.weight i * (Fam.deg v (sec t (R.E i) a) - Fam.deg v (sec t (R.E' i) a)) := by
  have b := isBasis_std (k := k) a
  have e i := Bare.Γ (R.bare_E i) b.inSystem t
  have f i := (Plain.Γ (R.line i).right.plain t b.inSystem).2 v
  rw [hi_eq, lo_eq, sec, sec, R.Γ_mix b, R.Γ_mix b,
    R.deg_mix e e (fun i => Bare.Γ (R.line i).left.bare b.inSystem t) f f fun i => (Plain.Γ (R.line i).left.plain t b.inSystem).2 v]

variable {x} {D : Axis c → Z → ℝ} (d : V.Lifts x D)
include d

theorem exists_sections : ∃ S : Set Site, S.Countable ∧ ∀ᶠ w in atTop, ∀ F : Axis c, Disjoint S F.sites → w ≤ F.width → ∃ K, Direct K ∧
    (∀ a, F.width * rk (K (.inr a)) = R.weight a * (w - V.ν D + R.chern a x)) ∧
      ∀ s, ∀ᶠ p in general _, (total K (Sum.elim R.E (R.bundles s)) univ).fibre p = F.Γ (V.ev D ((R.step s).fibre p)) ⊓ (F.T w).pow ι := by
  obtain ⟨S, n, o⟩ := exists_on_family R.consts
  refine ⟨V.sites ∪ S, V.countable.union n, ?_⟩
  have large {κ : Type} [Finite κ] {Y : L.Sub κ} {χ} (h : V.Exact Y χ) : ∀ᶠ w in atTop, V.h0 x ⊥ Y (w - V.ν D) = V.deg x Y + (w - V.ν D) * rk Y :=
    ((tendsto_atTop_add_const_right _ (-V.ν D) tendsto_id).eventually (h.bounded x)).mono fun w b => by
      have := V.h0_sub_h1 (x := x) (Class.bot _) h.sh (w - V.ν D)
      rw [show V.h1 x ⊥ Y (w - V.ν D) = 0 from b.1] at this; simpa using this
  have b (s i) : Bare k J c (Sum.elim R.E (R.bundles s) i) := i.rec R.bare_E (R.bare_bundles s)
  have key s : ∀ᶠ w in atTop, V.familyH0 x ⊥ (R.step s) (w - V.ν D) =
      ∑ i, rk (R.consts i) * (V.deg x (R.bonds (i.elim id id)) + (w - V.ν D) * rk (R.bonds (i.elim id id))) * rk (Sum.elim R.E (R.bundles s) i) := by
    obtain ⟨p, ⟨r, h⟩, e, z, f⟩ := ((R.fibre_blocks (F' := ⊥) (b s) (fun _ => Class.bot _) fun _ => bot_le).and <|
      (Vars.h0_bot_general (R.famFin_step s x).fin).and <| (fibre_bot _ ι L).and (fibre_rk (R.step s))).exists
    refine (large r.right).mono fun w l => (congrFun e _).symm.trans (l.trans ?_)
    have h := (h x).1
    rw [show total R.block (⊥ : _ → (Fam (J → M k) L).Sub ι) univ = ⊥ by simp [total], z, Vars.deg_bot, sub_zero] at h
    rw [step, mix] at f
    rw [h, f, R.direct_block.rk_total fun i => Bare.on (b s i), mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [block, Indep.rk_inf (On.indep_compl (R.isGas _).on (R.coef_consts _).2), Pi.bot_apply, rk_bot]; ring
  filter_upwards [eventually_all.2 key, eventually_all.2 fun a => large (R.isGas a).exact] with w key gas F apart wide
  have ⟨s₁, s₂⟩ := Set.union_subset_iff.1 apart.subset_compl_right
  have rank {κ : Type} [Finite κ] {Y : L.Sub κ} (h : V.SubsheafClass Y) (l : Y ≤ V.amb.pow κ) (o : On F.sitesᶜ Y) :
      F.width * rk (F.Γ (V.ev D Y) ⊓ (F.T w).pow κ) = V.h0 x ⊥ Y (w - V.ν D) := by
    rw [d.h0_bot_eq h l, sub_add_cancel, F.rk_Γ_T (Axis.off (Vars.alg_of_moving (d.fits.moving_eval (V.moving_of_subsheaf h))) (d.fits.on_ev (V.moving_of_subsheaf h) s₁ o)) wide]
  have coef {κ : Type} [Finite κ] {Y C : L.Sub κ} (h : V.SubsheafClass Y) (m : V.Coef C) (o : On F.sitesᶜ C) : F.Γ (V.ev D (Y ⊓ C)) = F.Γ (V.ev D Y) ⊓ C := by
    rw [(V.ev D).map_inf (V.moving_of_subsheaf h) (V.moving_of_rational (V.rat_of_coef m)), V.ev_rat (V.rat_of_coef m), F.Γ_inf, F.Γ_const m.1 o]
  have sh i : V.SubsheafClass (R.block i) := Class.inf _ (R.isGas _).exact.sh (V.sh_of_coef (R.coef_consts i))
  have off i : On F.sitesᶜ (R.block i) := Class.inf _ (On.mono (R.isGas _).on s₁) (On.mono (o i) s₂)
  let K i := F.Γ (V.ev D (R.block i)) ⊓ F.T w
  have dir : Direct K := R.direct_consts.mono fun i =>
    inf_le_of_left_le ((coef (R.isGas _).exact.sh (R.coef_consts i) (On.mono (o i) s₂)).trans_le inf_le_right)
  have r i : F.width * rk (K i) = rk (R.consts i) * (V.deg x (R.bonds (i.elim id id)) + (w - V.ν D) * rk (R.bonds (i.elim id id))) := by
    have g := R.isGas (i.elim id id)
    have h := (V.coef_inf x (g.exact.fin x) (by simpa using g.exact.le) g.on (Class.bot _) (R.coef_consts i) bot_le).2.2 (w - V.ν D)
    rw [← gas]; simpa using (rank (sh i) (inf_le_of_left_le g.exact.le) (off i)).trans (by simpa [block, inf_comm] using h)
  refine ⟨K, dir, fun a => by rw [r, weight_eq, deg_bonds]; dsimp; ring, fun s => ?_⟩
  filter_upwards [fibre_total K (Sum.elim R.E (R.bundles s)) univ, fibre_total R.block (Sum.elim R.E (R.bundles s)) univ, eventually_all.2 (b s),
    R.famFin_step s x, Vars.h0_bot_general (R.famFin_step s x).fin, fibre_rk (total K (Sum.elim R.E (R.bundles s)) univ)] with p e f m fin h z
  have free {T} i : On T _ := On.mono (m i).2 (Set.empty_subset _)
  refine F.eq_of_le (e ▸ Finset.sup_le fun i _ => ?_) ?_
  · have y := Class.pow (κ := ι) _ (sh i)
    rw [pow_inf, inf_right_comm, ← Lax.map_pow, ← (V.ev D).map_pow (V.moving_of_subsheaf (sh i)), ← coef y ⟨(m i).1, free i⟩ (free i)]
    exact inf_le_inf_right _ (F.Γ.mono ((V.ev D).mono (V.moving_of_subsheaf (Class.inf _ y (V.sh_of_coef ⟨(m i).1, free i⟩))) (V.moving_of_subsheaf fin.1.1)
      (Finset.sup_le_iff.1 f.ge i (mem_univ i))))
  · rw [rank fin.1.1 fin.2 (by rw [step, mix, f]; exact Class.finsetSup _ fun i _ => Class.inf _ (Class.pow _ (off i)) (free i)), h, key, z,
      dir.rk_total fun i => Bare.on (b s i), mul_sum]
    simp only [← mul_assoc, r, le_rfl]

theorem deg_sections : ∃ S : Set Site, S.Countable ∧ ∀ᶠ w in atTop, ∀ F : Axis c, Disjoint S F.sites → w ≤ F.width → ∃ A B : (Fam (J → M k) L).Sub ι,
    (∀ᶠ p in general _, A.fibre p = F.Γ (V.ev D (R.lo.fibre p)) ⊓ (F.T w).pow ι) ∧ (∀ᶠ p in general _, B.fibre p = F.Γ (V.ev D (R.hi.fibre p)) ⊓ (F.T w).pow ι) ∧
    Fam.Fin t A ∧ Fam.Fin t B ∧
    F.width * (Fam.deg t B - Fam.deg t A) = (w - V.ν D) * (Fam.deg t R.hi - Fam.deg t R.lo) + ∑ a, R.weight a * (R.chern a x * (R.form a).1 t) := by
  refine (R.exists_sections d).imp fun S => .imp_right fun h => h.mono fun w h F apart wide => ?_
  obtain ⟨K, dir, r, e⟩ := h F apart wide
  have p := R.plain_blocks
  refine ⟨_, _, R.step_empty ▸ e ∅, R.step_univ ▸ e univ, fin_total fun i => (p _ i).2 t, fin_total fun i => (p _ i).2 t, ?_⟩
  rw [deg_hi]
  simp only [fun s => dir.deg_total (s := univ) (fun i => Plain.on (p s i)) fun i => (p s i).2 t, Fintype.sum_sum_type, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp [bundles, (R.line a).deg_eq]; linear_combination (R.form a).1 t * r a

end RegularFamily
end GaussianFoundations.Points.Construction
