import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.PieceSections
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Values
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Points

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Rules Function
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι]

theorem Grid.Good.odd_eq_zero {g : Grid c} (h : g.Good) {m : ℝ} {k : ℕ} (free : ∀ j : ℕ, 2 * j + 1 = k → m ≤ j * g.ε) {z} (n : g.point k z ≠ 0) :
    g.odd m z = 0 := by
  have near {k : ℕ} (n : g.point k z ≠ 0) : |Z.pos z - 3 * k| ≤ 1 := by simpa [offset, sub_eq_add_neg] using h.small n
  rw [odd, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j l => mul_eq_zero_of_right _ (by_contra fun n' => ?_)
  have a := abs_le.1 (near n); have b := abs_le.1 (near n')
  have : 2 * j + 1 < k + 1 ∧ k < 2 * j + 1 + 1 := by constructor <;> rify at b ⊢ <;> linarith [a.1, a.2, b.1, b.2]
  exact (free j (by omega)).not_gt ((lt_div_iff₀ h.pos).1 (Nat.lt_ceil.1 (Finset.mem_range.1 l)))

namespace Flat.Spot

structure Narrows (σ : Spot c U) (s : Finset ℕ) (w : ℝ) : Prop where
  lt : σ.grid.ε < w
  room : s.card * σ.grid.ε < w
  le : w ≤ σ.w
  free (k : ℕ) : 2 * k + 1 ∈ s → σ.w - w ≤ k * σ.grid.ε

def drop (σ : Spot c U) (w : ℝ) : Axis c → Z → ℝ := update 0 σ.F (σ.grid.odd (σ.w - w))

abbrev rest (σ : Spot c U) (w : ℝ) : L.Sub Unit := σ.F.value σ.grid.y (σ.grid.odd (σ.w - w))

variable [c.spectrum.Growth] {σ : Spot c U} {s : Finset ℕ} {w a : ℝ} {X : L.Sub ι}

theorem van_eq_top (e : σ.w = σ.width a) : σ.van a = ⊤ := by simp [van, ← e, Grid.odd, σ.F.value_zero σ.good.general.fine]

namespace Narrows
variable (h : σ.Narrows s w)

abbrev spot : Spot c U := σ.narrow w h.lt (h.le.trans_lt σ.w_lt)

abbrev up : PartialRankEmbedding h.spot.vars.Mov L := h.spot.vars.tr σ.grid.y (σ.drop w)

include h

theorem mass_eq : w + mass (σ.grid.odd (σ.w - w)) = σ.w := by simp [σ.good.mass_odd, h.le]

theorem fits : h.spot.vars.Fits (σ.drop w) where
  smooth {G} _ := by by_cases e : G = σ.F <;> simp [drop, e, σ.good.smooth_odd, Smooth.zero]
  lt {G} m := by
    by_cases e : G = σ.F
    · simpa [drop, e, h.mass_eq] using σ.w_lt
    · simpa [drop, e, mass] using h.spot.vars.lt m

theorem wide_eq : h.fits.wide = σ.vars := Vars.ext rfl fun G m => by
  rw [h.fits.wide_w m]
  by_cases e : G = σ.F
  · simpa [drop, e] using h.mass_eq
  · simp [drop, e, mass]

theorem up_off (m : σ.wide.Mov X) (o : On σ.F.sitesᶜ X) : h.spot.vars.Mov X ∧ h.up X = X ∧ σ.wide.tr σ.grid.y (σ.drop w) X = X := by
  have o : On (h.spot.vars.sites \ σ.wide.sites)ᶜ X := On.mono o (by rw [h.spot.new.vars_sites]; exact fun _ a b => a (b.1.resolve_right b.2))
  have e : σ.wide.tr σ.grid.y (σ.drop w) X = X := by
    rw [Vars.tr_congr (V := σ.wide) (x := σ.drop w) (v := 0) fun G m => update_of_ne (ne_of_mem_of_not_mem m σ.notMem) ..,
      σ.wide.fits_zero.tr_freeze σ.good.general (V' := ∅) (fun _ m => (Finset.notMem_empty _ m).elim) (fun _ _ _ => rfl) m]
    exact Vars.tr_rat ⟨Vars.alg_of_moving m, On.mono o fun _ _ m => by simpa using Set.mem_iUnion₂.1 m |>.elim fun _ k => Finset.notMem_empty _ k.1⟩
  exact ⟨Vars.moving_extend h.spot.new.le m o, (h.fits.tr_extend σ.good.general h.spot.new.le m o).trans e, e⟩

theorem up_T : h.up (σ.F.T w) = σ.rest w ⊓ σ.F.T σ.w := by
  simpa [up, drop, h.mass_eq] using h.fits.tr_T σ.good.general (Finset.mem_insert_self σ.F _)

theorem up_J {k} (m : k ∈ s) : h.up (σ.grid.J k σ.F ⊓ σ.F.T w) = σ.grid.J k σ.F ⊓ (σ.rest w ⊓ σ.F.T σ.w) := by
  have p := (σ.good.smooth_odd (σ.w - w)).profile; have q := (σ.good.smooth_point k).profile
  have e : σ.grid.odd (σ.w - w) ⊔ σ.grid.point k = σ.grid.odd (σ.w - w) + σ.grid.point k := funext fun z => by
    by_cases n : σ.grid.point k z = 0
    · simpa [n] using p.nonneg z
    · simpa [σ.good.odd_eq_zero (fun j e => h.free j (e ▸ m)) n] using q.nonneg z
  have := h.fits.tr_value σ.good.general σ.good.general (Finset.mem_insert_self σ.F _) (σ.good.smooth_point k) (by
    rw [drop, update_self, ← σ.F.value_sup σ.good.general.fine p q, e, ← p.mass_add q]; exact σ.F.ideal_value σ.good.general.fine (p.add q))
  rw [inf_left_comm, ← inf_assoc]
  simpa [up, drop, h.mass_eq, Grid.J] using this

theorem up_sec (x : σ.Has X) (f : σ.P.vars.Fin (σ.P.probe σ.x) X) : h.spot.vars.SubsheafClass (h.spot.sec X) ∧ h.up (h.spot.sec X) = σ.sec X ⊓ (σ.rest w).pow ι := by
  have m : σ.wide.Mov (σ.movingSubsheaf X) := (σ.lifts.moving_and_subquotient_poleSheaf (x.isSubbundlePair_piece_bot f) (σ.has_bot.off_pole x)).1
  refine ⟨h.spot.new.sh_sections m x.off_movingSubsheaf.2 (x.bundle_movingSubsheaf f), (h.spot.new.tr_sections m x.off_movingSubsheaf.2 (x.bundle_movingSubsheaf f) h.fits σ.good.general).trans ?_⟩
  rw [(h.up_off m x.off_movingSubsheaf.2).2.2]
  simp only [drop, update_self, h.mass_eq, sec, pow_inf]; ac_rfl

theorem up_values {X : ℕ → L.Sub ι} (x : ∀ k, σ.Has (X k)) : h.up (h.spot.values s X) = σ.values s X ⊓ (σ.rest w).pow ι := by
  have a := h.up_off (Class.pow (κ := ι) _ (Vars.moving_of_subsheaf σ.wide.subsheaf_ambient)) (Class.pow _ σ.off_wide)
  have b k := h.up_off (Vars.moving_of_subsheaf ((x k).sh_val k)) ((x k).off_val k)
  have t := Vars.moving_of_subsheaf (sh_T h.spot.new)
  have j k := Vars.moving_of_subsheaf (sh_J h.spot.new σ.good k)
  have p k := Class.inf _ (b k).1 (Class.pow _ t)
  have e : h.spot.values s X = box (σ.F.T w) (σ.grid.J · σ.F ⊓ σ.F.T w) (σ.wide.amb.pow ι) s fun k => σ.val k (X k) :=
    (values_eq (σ := h.spot) fun k => ⟨(x k).1, (x k).2⟩).trans (onGrid_eq_box (n := h.spot.new) fun k => (x k).off_val k)
  have e' : σ.values s X ⊓ (σ.rest w).pow ι = box (σ.rest w ⊓ σ.F.T σ.w) (σ.grid.J · σ.F ⊓ (σ.rest w ⊓ σ.F.T σ.w)) (σ.wide.amb.pow ι) s fun k => σ.val k (X k) := by
    rw [← inf_eq_box (S := σ.F.sites) (J := (σ.grid.J · σ.F)) (by in_class) (fun _ => σ.F.on_value le_rfl) fun k => (x k).off_val k, values_eq x, newVars_ambient_pow, pow_inf]; ac_rfl
  rw [e, e', box, box, PHom.map_inf _ (Class.inf _ a.1 (Class.pow _ t)) (Class.finsetInf _ fun k _ => Class.sup _ (Class.pow _ (j k)) (p k)),
    PHom.map_inf _ a.1 (Class.pow _ t), PHom.map_finsetInf _ fun k _ => Class.sup _ (Class.pow _ (j k)) (p k), PHom.map_pow _ t, a.2.1, h.up_T]
  refine congrArg _ (Finset.inf_congr rfl fun k m => ?_)
  rw [PHom.map_sup _ (Class.pow _ (j k)) (p k), PHom.map_pow _ (j k), PHom.map_inf _ (b k).1 (Class.pow _ t), PHom.map_pow _ t, (b k).2.1, h.up_T, h.up_J m]

theorem sh_up (x : h.spot.vars.SubsheafClass X) : σ.vars.SubsheafClass (h.up X) := h.wide_eq ▸ h.fits.sh_tr σ.good.general x

theorem agree (v) : h.spot.vars.Agree σ.vars v v (fun Y : L.Sub ι => h.spot.vars.SubsheafClass Y ∧ Y ≤ h.spot.vars.amb.pow ι) (h.up ·) :=
  h.wide_eq ▸ h.fits.agree σ.good.general v

theorem on_up {T : Set Site} (l : σ.vars.sites ⊆ T) (x : h.spot.vars.SubsheafClass X) : On T (h.up X) ↔ On T X := by
  have m := Vars.moving_of_subsheaf x
  refine ⟨fun ⟨R, r, n, e⟩ => ⟨_, Set.union_subset l r, σ.vars.countable.union n, fun g k => ?_⟩, h.fits.on_tr σ.good.general m l⟩
  have copy := Vars.copy_self (V := h.spot.vars) fun s m => k s (.inl m)
  refine (h.up.eq_iff (copy.moving_perm m) m).1 (.trans ?_ (e g fun s m => k s (.inr m)))
  exact (h.fits.tr σ.good.general).copy copy (h.fits.tr σ.good.general)
    (fun G n _ _ => (On.fixed (S := (id G).sites) (by in_class) fun s m => k s (.inl (σ.vars.sites_subset n m))).symm) m

end Narrows
end Flat.Spot
end GaussianFoundations.Points.Construction
