import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.RelationLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.FineLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.ThickComplexes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.CoveredModuleRounding

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Tests.Filtration Finset Filter Topology Transport
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (rowsOf irreg Below rowModuleFunctor)
open FormsAsCovers.Shear (tw sec)
open Covers (total Respects)
open scoped ENNReal

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Gauged R] {ι : Type} [Fintype ι] {M N : ι → GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)}

theorem act_of_sec {x g} {X : 𝔸.Mod R} (z : sec x g X = 0) (a) : (Language.Thick.coh 0 X).act a (a + g) x = 0 := by
  obtain ⟨_, e⟩ := Ranks.exists_twist X (a := a) (g := g) rfl
  rw [← e, z]; simp

theorem Across.spaces (f : ∀ i, M i ⟶ N i) : letI e a : ℝ≥0∞ := 2 * ∑ i, .ofReal (isoError ((f i).app a)); letI M' i := (rowModuleFunctor R 𝒜).obj (M i); letI N' i := (rowModuleFunctor R 𝒜).obj (N i)
    Across M' N' e (fun c a σ => 2 * (spill M' c a σ + spill N' c a σ)) ∧ Across N' M' e 0 :=
  near ((rowModuleFunctor R 𝒜).map <| f ·) (fun _ => mul_le_mul_right (sum_le_sum fun _ _ => (off_points _).le) 2) fun _ _ _ => kernelCokernelLength_le₂ _
end

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [NeZero d] [Fintype ι] {k a : Deg H} {D : Set (P → ℝ)}

theorem Stands.offField_le {ε E} {N : Y.Mod H} (s : Stands k ε E N) (dom : Dom (Y.all.rich H) k a) : Frame.offField N a ≤ .ofReal ε := by
  obtain ⟨M, u, h⟩ := s.field
  grw [(Frame.isDefect_field (Set.mem_singleton 0)).push u, Frame.offField_eq_zero (h a dom).1, zero_add, Rate.elen_cokernel_eq_Rk]; exact le_add_self.trans (h a dom).2

def ratioOf (d : ℕ) [NeZero d] : ℝ := 52 * (d + 1) / (plan d).w

set_option maxHeartbeats 1600000 in
theorem exists_exact {κ : Type} [Fintype κ] {F : ι → Y.Cx H} {Q : ι → Y.Cx H} {T : Rel (rowsOf <| Q ·)} {w v : ℝ → κ → _} {γ n h J} {Δ : Set (Deg H)} (big : X.IsBig H)
    (am : IsAmple (Y.all.rich H) k) (eq : ratioOf d • h = k) (nonneg : ∀ Z ∈ D, 0 ≤ Z) (fine : ∀ i, IsFine ∅ k (F i)) (quot : ∀ i, IsQuotient (frame Y am) (F i) (Q i)) (thick : ∀ i, IsThick (Q i))
    (kill : ∀ i (g : Deg H), g.1 ∈ D → sec (Y.all.cen g 1) g (Q i) = 0) (keeps : (sitesOn Y H J).Keeps T) (reg : ∀ i a, .ofReal (irreg (Q i) a) ≤ γ a) (rifts : ∀ i a, projectionDefect Rk i (T a) ≤ γ a)
    (gen : ∀ t ∈ (plan d).steps, ∃ e, Dom (Y.all.rich H) (t • k) e ∧ Generates (Y.all.deg H) d (t • k) e (Set.center _ ∩ Y.all.deg H (t • k)) (w t)) 
    (free : ∀ t ∈ (plan d).steps, ∀ j, w t j ∈ (sitesOn Y H J).free) (zero : 0 ∈ Δ) :
    letI p := plan d; letI ω c a σ := ⨆ g ∈ Δ, losses Q (c + g) (a + g) σ
    (∀ t ∈ p.steps, Nearly (rowsOf <| Q ·) n γ ω (t • k) (w t) (v t) ∧
      ∀ a, ∑ j, (defect T a (a + t • k) (v t j) + Rk (⊤ : Submodule Y.Cᵐᵒᵖ (∀ i, (rowsOf (Q i)).obj a)) ⊥ / (n + 1)) ≤ γ a) →
    ∃ (N : p.rows → ι → Y.flat.Mod H) (R : ∀ t i, Rounding (Y.flat.all.axes H) {a | Dom (Y.flat.all.rich H) ((d + 1 : ℝ) • h) a} (N t i)),
      (∀ i a, Dom (Y.all.rich H) ((d + 1 : ℝ) • h) a → (Q i).obj.chi a = ∑ t : p.rows, p.coef t * (R t i).cx.obj.chi a) ∧
      (∀ t i, (∀ a, IsLat Y.flat.C ((N t i).obj a)) ∧ IsFine D ((d + 1 : ℝ) • h) (R t i).cx ∧
        Frame.Within h (Frame.coneLimitCostConstant d (cost d 1 * (p.cost d * cost d (ratioOf d)))) (R t i).cx (Q i)) ∧
      ∀ t, ∃ U : Rel (N t), (∀ {a x}, (∀ u ∈ p.rows, γ (a + u • k + t.1 • k) ≤ x) → ∀ i, projectionDefect Rk i (U a) ≤ 2 * (p.C * Fintype.card ι * x)) ∧
        ∀ {g a b θ θ' δ f}, IsAmple (Y.all.rich H) g → θ' < θ → (∀ u ∈ p.rows, Respects (N := total (rowsOf <| Q ·)) g T θ δ (a + u • k + t.1 • k) (b + u • k + t.1 • k) f ∧
          ∀ ⦃e σ q⦄, Covers.IsRatio g θ (b - a) e (ground Y f) σ q → ω (a - e + u • k + t.1 • k) (a + u • k + t.1 • k) (Y.all.of e σ) ≤ .ofReal δ) →
            Respects (N := total (N t)) g U θ' (p.C * δ) a b f := fun small => by
  classical
  set p := plan d
  have w0 := p.pos; have nef : k ∈ (Y.all.rich H).nef := am.nef
  have one : 1 ≤ ratioOf d := (one_le_div w0).2 (by linarith only [p.le, d.cast_nonneg (α := ℝ)])
  have ample : IsAmple (Y.all.rich H) h := inv_smul_smul₀ (one_pos.trans_le one).ne' h ▸ eq ▸ am.smul (by positivity)
  have range : (26 * (d + 1 : ℝ)) • h = (p.w / 2) • k := by rw [← eq, smul_smul]; congr 1; change _ = _ * (_ / p.w); field_simp; ring
  obtain ⟨E, units, odd⟩ := (sitesOn Y H J).exists_spectator (κ → Fin (n + 1))
  have letters : p.Letters k (Y.all.rich H) 0 1 ((sitesOn Y H J).turned E <| w ·) := ⟨fun _ _ => by simpa using SetLike.one_mem_graded (Y.all.deg H), fun t m => (gen t m).imp fun _ h =>
    ⟨h.1, (h.2.turned units odd).mono (by simpa using! fun s m => ⟨s, m, (sitesOn Y H J).fix ⟨s, m.1⟩⟩)⟩⟩
  choose A tri band using fun i => (quot i).1
  obtain ⟨s, le⟩ := (eventually_all.2 fun i => (eventually_ge_atTop (size k (A i))).and (eventually_ge_atTop (size k (Q i)))).exists
  choose V has main using fun n : ℕ => exists_factors Y (sitesOn Y H J) am (ζ := 0) (by simp) (by simp) E letters
    (fun t m j => Sites.turned_free _ E ((gen t m).choose_spec.2.mem j) (free t m j)) s (1 / (n + 1)) Nat.one_div_pos_of_nat
  have lost (E : Y.Cx H) : (plan d).lost k 0 1 E = 0 := sum_eq_zero fun t _ => by
    rw [zero_smul, smul_zero, loss_eq_sum]; exact sum_eq_zero fun n _ => by rw [add_zero]; exact (hasSum_lossAt ..).unique (hasSum_zero.congr_fun fun j => by simp [isoError_eq])
  simp only [lost, mul_zero, add_zero] at main
  have good n i := main n (quot i).2 (le i).2
  choose U follows _ using fun n => Plan.regroup (regroupPermOn J) ((has n).turned reg rifts keeps units odd zero small)
  have dom (t : p.rows) : Dom (Y.all.rich H) ((p.w / 2) • k) (t.1 • k) := .of_abs nef ((abs_of_nonneg (p.rows_mem t t.2).1).trans_le (p.rows_mem t t.2).2)
  have stands n t i := Stands.twist (k := (26 * (d + 1 : ℝ)) • h) (by
    rw [range, ← add_smul, add_halves]; exact (has n).stands nef (tri i) (fine i) ((Dom.of_abs (x := 2⁻¹) (y := 1) nef (by norm_num)).congr) (main n (band i) (le i).1)) (dom t)
  choose L R thick' fine lim within using fun t i => exists_limit (w := fun _ => 1) (ε := fun n => 2 * (1 / (n + 1))) big ample (thick i) nonneg le_rfl (fun _ => by positivity)
    ((Frame.tendsto_of_le (c := 2) fun _ => (abs_of_pos (by positivity)).le).comp tendsto_stage) (stands · t i |>.1)
    (fun n => Below.of_smul (eq ▸ Plan.Smoothed.below (y := 1) (k := k) ((one_smul ℝ k).symm ▸ good n i) (by simp) ((dom t).of_le (y := 1) nef (by linarith only [p.le])).congr) ample.nef one)
    (fun n a m => by grw [one_mul, irreg_tw, (good n i).regular ((range ▸ m).add (dom t)).congr]; linarith only [Nat.one_div_pos_of_nat (α := ℝ) (n := n)])
    (fun n a m => ((stands n t i).offField_le (m.of_le ample.nef (by linarith only [d.cast_nonneg (α := ℝ)]))).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_two_mul_self Nat.one_div_pos_of_nat)))
    fun n g m => act_of_sec (x := Y.all.cen g 1) (sec_twisted ((good n i).kill ⟨g, _, of_mem g 1, fun s => (Subring.mem_center_iff.1 (Y.all.cen g 1).2 s).symm⟩ (kill i g m)) _)
  refine ⟨fun t i => (L t i).mod, R, fun i a m => tendsto_nhds_unique (tendsto_const_nhds.congr fun q => ((good q.1 i).chi a).trans ?_)
    (tendsto_finsetSum univ fun t _ => (lim t i a m).const_mul _), fun t i => ⟨inferInstance, fine t i, within t i⟩, fun t => ?_⟩
  · rw [← sum_coe_sort]; simp [Axes.Large.chi, p]
  refine ⟨fun a => ((ultra (L t)).l a).lim fun q => U q.1 (a + t.1 • k), fun {a _} le i => isoDefect_lim_le (e := fun _ => rfl) ((ultra (L t)).whole a) (Covers.isWhole_rowLimit ..).onto fun q =>
    ((follows q.1).twist _).graph le i, fun am lt r => respects_lim (L t) big (thick' t) am (fun q => ((follows q.1).twist _).respects fun u m => (r u m).imp_left respects_twist) lt⟩

end FormsAsCovers.Summit.Robustness.Exact
