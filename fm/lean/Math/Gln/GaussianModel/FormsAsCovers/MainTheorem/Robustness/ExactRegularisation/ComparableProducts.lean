import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.ProductInHeart
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.CyclicShifts

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory Limits Finset RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational Transport Ranks
open FormsAsCovers.Rate.Fast (Models exists_models)
open Language.Thick (coh len_coh)
open Transport.Frame (rowsOf irreg rowModuleFunctor)
open scoped ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Gauged R] {K : GradedComplex 𝒜 R} {X : 𝔸.Mod R} {ι κ Φ : Type} [Fintype ι] [Fintype κ] {h a b c : G} {σ : B}
local notation "ℓ" => Gauged.gauge (R := R)

theorem off_null {V W : ModuleCat.{0} R} (f : V ⟶ W) [i : IsIso ((toQuot R).map f)] : off ℓ f.hom = 0 :=
  have k := (ObjectProperty.SerreClassLocalization.isIso_map_iff (toQuot R) (BigLength.null R) f).1 i
  (off_eq f).trans (add_eq_zero.2 k)

theorem exists_points {N : GrMod 𝒜 (ModuleCat.{0} R)} {W fin} (e : W ≅ Rate.Fast.toSpaces.obj ⟨N, fin⟩) : ∃ f : N ⟶ (rowModuleFunctor R 𝒜).obj W, ∀ a, off ℓ (f.app a).hom = 0 :=
  ⟨(⟨fun _ => (Frame.toPoints R).app _, fun _ _ _ => (Frame.toPoints R).naturality _⟩ : N ⟶ (rowModuleFunctor R 𝒜).obj (Rate.Fast.toSpaces.obj ⟨N, fin⟩)) ≫ (rowModuleFunctor R 𝒜).map e.inv,
    fun a => off_null (i := (congrArg IsIso ((toQuot R).map_comp ((Frame.toPoints R).app (N.obj a)) ((rowModuleFunctor R 𝒜 ⋙ GrMod.eval _ _ a).map e.inv))).mpr inferInstance)⟩

theorem exists_rows (m : Models 𝔸 K X) (o : ℤ) : ∃ f : K.homology o ⟶ rowsOf (X⟦o⟧), ∀ a, off ℓ (f.app a).hom = 0 :=
  exists_points ((Rate.Fast.rows_shift o X).some ≪≫ (m.rows o).2.some)

theorem gauge_points {V W : Spaces R} (f : V ⟶ W) : letI u := (((isFinite R).ι ⋙ Frame.points R).map f).hom
    ℓ u.ker ⊥ = .ofReal (len (kernel f)) ∧ ℓ ⊤ u.range = .ofReal (len (cokernel f)) := by
  have e (V : Spaces R) : elen (((isFinite R).ι ⋙ Frame.points R).obj V) = .ofReal (len V) :=
    serreQuotientLength_obj.symm.trans ((serreQuotientLength_congr ((Frame.pointsIso R).app V.obj)).symm.trans (ENNReal.ofReal_toReal V.2).symm)
  have k : erank (((isFinite R).ι ⋙ Frame.points R).map f) = .ofReal (rank f) := by
    rw [Language.Thick.rank_eq_erank f _ (Arrow.isoOfNatIso (Frame.pointsIso R) (.mk f.hom))]
    exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (e V ▸ ENNReal.ofReal_ne_top) (imageLength_le_src _))).symm
  rw [len_kernel, len_cokernel, ENNReal.ofReal_sub _ (rank_nonneg _), ENNReal.ofReal_sub _ (rank_nonneg _)]
  constructor <;> refine ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ?_ <;> rw [← k, ← e, Sub.erank_eq, Gauged.eq]
  exacts [(add_comm ..).trans (QuaternionForms.Gauge.range_add_ker ..), QuaternionForms.Gauge.add_of_le _ le_top bot_le]

theorem off_points {V W : Spaces R} (f : V ⟶ W) : off ℓ (((isFinite R).ι ⋙ Frame.points R).map f).hom = .ofReal (isoError f) :=
  (congrArg₂ _ (gauge_points f).1 (gauge_points f).2).trans (ENNReal.ofReal_add (len_nonneg _) (len_nonneg _)).symm

theorem spill_null {M N : ι → GrMod 𝒜 (ModuleCat.{0} R)} (f : ∀ i, M i ⟶ N i) (z : ∀ i, ∀ x ∈ [c, a], off ℓ ((f i).app x).hom = 0) : spill M c a σ ≤ spill N c a σ := by
  have k x (m : x ∈ [c, a]) := add_eq_zero.1 (show off ℓ (along f x) = 0 by simp [along, off_pi, z _ x m])
  refine add_le_add ((gauge_le_map ℓ (along f c) le_top le_top).trans ?_) ((gauge_le_map ℓ (along f a) le_top le_top).trans ?_) <;> rw [top_inf_eq, (k _ (by simp)).1, add_zero]
  · exact QuaternionForms.Gauge.mono _ (Submodule.map_le_iff_le_comap.2 fun v (m : _ = _) => show _ = _ by rw [← along_tot, m, map_zero]) bot_le
  refine (QuaternionForms.Gauge.mono _ le_top ?_).trans ((QuaternionForms.Gauge.top_map_le ℓ (tot N c a σ) (along f c).range).trans (by rw [(k c (by simp)).2, add_zero]))
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨_, ⟨v, rfl⟩, along_tot f v⟩

def losses (Q : ι → 𝔸.Mod R) (c a : G) (σ : B) : ℝ≥0∞ := ∑ i, .ofReal (lossAt c a σ (Q i))

theorem spill_le_losses (Q : ι → 𝔸.Mod R) (j) : spill (fun i => (rowModuleFunctor R 𝒜).obj (coh j (Q i))) c a σ ≤ losses Q c a σ :=
  (off_pi _).trans_le (sum_le_sum fun _ _ => (off_points _).trans_le (ENNReal.ofReal_le_ofReal (isoError_le_lossAt ..)))

@[simp] theorem losses_one (Q : ι → 𝔸.Mod R) : losses Q a a 1 = 0 :=
  sum_eq_zero fun i _ => ENNReal.ofReal_eq_zero.2 ((hasSum_lossAt ..).unique (hasSum_zero.congr_fun fun j => by simp [isoError_eq])).le

theorem Sites.losses_map (𝒮 : Sites 𝒜) (Q : ι → 𝔸.Mod R) (m : σ ∈ 𝒜 (a - c)) : losses Q c a (𝒮.map σ) = losses Q c a σ :=
  let ⟨θ, e⟩ := 𝒮.conj m
  sum_congr rfl fun i _ => congrArg _ ((hasSum_lossAt ..).unique ((hasSum_lossAt ..).congr_fun fun j => by simp only [isoError_eq, ← e, 𝒮.rank_conj _ θ m]))

variable [Module ℝ G] {p : Plan} {𝒮 : Sites 𝒜} {F : List (Factor 𝒮.toMoves)} {w v : ℝ → κ → B} {Q : ι → 𝔸.Mod R} {γ : G → ℝ≥0∞} {ω : G → G → B → ℝ≥0∞} {T : Rel (rowsOf <| Q ·)}

theorem Plan.Follows.letter {N : ι → GrMod 𝒜 (ModuleCat.{0} R)} {U : Rel N} (f : p.Follows h γ ω T U) (one : ∀ a, ω a a 1 = 0) {s x} (m : s ∈ 𝒜 (b - a))
    (le : ∀ t ∈ p.rows, defect T (a + t • h) (b + t • h) s ≤ x) : defect U a b s ≤ p.C * x :=
  ratio_one U ▸ f.ratio (by simpa using SetLike.one_mem_graded 𝒜) m (by simpa [one])

variable (reg : ∀ i a, .ofReal (irreg (Q i) a) ≤ γ a) (rifts : ∀ i a, projectionDefect (Gauged.gauge (R := R)) i (T a) ≤ γ a) (keeps : 𝒮.Keeps T)
include reg rifts keeps

theorem Plan.Has.follows {E : Φ → Φ → _} (has : p.Has h 𝒮 E w F) (one : ∀ a, ω a a 1 = 0) (thin : losses Q ≤ ω) (U : Rel (rowsOf <| Q ·))
    (graph : ∀ i a, projectionDefect ℓ i (U a) ≤ projectionDefect ℓ i (T a) + F.length * γ a) (fits : Fits γ (ratio U) F)
    (old : ∀ {c a b σ q}, σ ∈ 𝒜 (a - c) → q ∈ 𝒜 (b - c) → ratio U c a b (𝒮.map^[F.length] σ) (𝒮.map^[F.length] q) ≤ ratio T c a b σ q + F.length * (4 * ω c a σ)) :
    ∃ V : Rel (rowsOf <| smooth F <| Q ·), p.Follows h γ ω T V ∧ 𝒮.Keeps V := by
  suffices ∃ V : Rel (rowsOf <| smooth F <| Q ·), p.Follows h γ ω T V by
    obtain ⟨V, f⟩ := this
    exact ⟨_, ⟨fun m n l => (ratio_closure V).trans_le (f.1 m n l), fun l i => (isoDefect_closure_le ..).trans (f.2 l i)⟩, 𝒮.keeps_closure fun a c => by
      simpa using f.letter one (𝒮.mem_sub c a) fun t _ => (mapsToDefect_eq_zero ℓ (keeps _ c)).le⟩
  choose K m using fun i => exists_models (Q i)
  obtain ⟨T₀, u, v⟩ := (Across.null fun i => exists_points ((m i).rows 0).2.some).2 U
  have le a : γ a ≤ (4 * F.length + 2) * γ a := le_mul_of_one_le_left' (le_add_left one_le_two)
  have lost c a σ : spills K c a σ ≤ losses Q c a σ := iSup_le fun j => by
    choose f z using fun i => exists_points ((m i).rows j).2.some
    exact (spill_iso (homsIso K j)).trans ((spill_null f fun i x _ => z i x).trans (spill_le_losses Q j))
  obtain ⟨V, x, y⟩ := exists_tied (𝔸 := 𝔸) (F := F) (K := K) (φ := fun a => univ.sup fun i => (irreg (Q i) a).toNNReal) (γ := fun a => (4 * F.length + 2) * γ a)
    (δ := fun c a b σ q => ratio U c a b σ q + losses Q c a σ)
    (fun i j n a => ((m i).elen_homology_eq_len_rows j a).trans_le (ENNReal.coe_le_coe.2 (le_sup_of_le (mem_univ i) (Real.toNNReal_mono (le_sub_iff_add_le.2 (by
      simpa [n] using! sum_le_hasSum {j, 0} (fun _ _ => len_nonneg _) (hasSum_row (Q i) a))))))) T₀
    (fun i a => by grw [u, graph, rifts]; exact le_iff_exists_add.2 ⟨(3 * F.length + 1) * γ a, by rw [Pi.zero_apply]; ring⟩)
    (fun a => le_trans (by rw [ENNReal.coe_finset_sup]; exact Finset.sup_le fun i _ => reg i a) (le a)) (by intros; grw [v, lost]; simp) (fits.mono le (by simp)) (-(2 * (r + 1)))
  have big : 21 * (4 * F.length + 2) * (bulk F : ℝ≥0∞) ≤ p.C := mod_cast has.big
  refine ((Across.null fun i => exists_rows (models_iterate_factors (m i) F) _).1 V).imp fun _ k => ⟨fun {c a b σ q z} m n le => ?_, fun {c z} le i => ?_⟩
  · grw [k.2, x (x := (4 * F.length + 2) * z) ⟨m, n⟩ fun l s => by
      obtain ⟨t, i, e⟩ := has.rows l s
      rw [← add_sub_add_right_eq_sub _ c (t • h)] at m n
      grw [← e, old m n, (Function.Iterate.rec (fun s => s ∈ 𝒜 _ ∧ losses Q _ _ s = losses Q (c + t • h) (a + t • h) σ) ⟨m, rfl⟩
        (fun _ h => ⟨𝒮.mem h.1, (𝒮.losses_map Q h.1).trans h.2⟩) F.length).2, thin _ _ σ, (le t i).1, (le t i).2]
      exact le_of_eq (by ring), ← big]
    exact le_iff_exists_add.2 ⟨7 * (4 * F.length + 2) * bulk F * z, by simp only [Pi.zero_apply]; ring⟩
  grw [k.1, y i c ((4 * F.length + 2) * z) fun l s => let ⟨t, n, e⟩ := has.rows l s; mul_le_mul_right (e ▸ le t n) _, ← big]
  exact le_of_eq (by rw [Pi.zero_apply]; ring)

theorem Plan.Has.plain {E : Φ → Φ → _} (has : p.Has h 𝒮 E w F) (mem : ∀ t ∈ p.steps, ∀ k, w t k ∈ 𝒜 (t • h))
    (small : ∀ t ∈ p.steps, ∀ a (c : κ → 𝒮.consts), defect T a (a + t • h) (∑ k, c k * w t k) ≤ γ a) : ∃ V : Rel (rowsOf <| smooth F <| Q ·), p.Follows h γ (losses Q) T V ∧ 𝒮.Keeps V := by
  refine has.follows reg rifts keeps (by simp) le_rfl T (by simp) ?_ fun m n => le_add_right (keeps.even m n _)
  replace has := has.uses
  induction F with
  | nil => trivial
  | cons f F ih =>
    obtain ⟨⟨t, n, e, θ, -, entry⟩, rest⟩ := List.forall_mem_cons.1 has
    refine ⟨fun j i => ?_, ih rest⟩
    obtain ⟨c, -, k⟩ := entry j i
    have m : ∑ k, c k * w t k ∈ 𝒜 (t • h) := sum_mem fun k _ => by simpa using SetLike.mul_mem_graded (𝒮.zero (c k)) (mem t n k)
    have deg : (f.x j i).1 ∈ 𝒜 f.g := by simpa [← k, e] using SetLike.mul_mem_graded (SetLike.mul_mem_graded (𝒮.zero θ) m) (𝒮.zero θ⁻¹.1)
    refine ⟨deg, fun a => ?_⟩
    have le := keeps.even (c := a) (a := a) (b := a + f.g) (σ := (1 : B)) (q := (f.x j i).1) (𝒮.mem_sub 1 a) (by rwa [add_sub_cancel_left]) F.length
    rw [iterate_map_one] at le
    grw [le, ratio_one, ← k, e]; exact (keeps.conj (by simpa) ..).trans (small t n a c)

theorem Plan.Has.turned [DecidableEq κ] {n} {E : (κ → Fin (n + 1)) → _ → _} (has : p.Has h 𝒮 E (𝒮.turned E <| w ·) F) (units : AreUnits E) (odd : ∀ i j x, Commute (E i j).1 (𝒮.map x))
    {Δ : Set G} (zero : 0 ∈ Δ) : letI ω c a σ := ⨆ g ∈ Δ, losses Q (c + g) (a + g) σ
    (∀ t ∈ p.steps, Nearly (rowsOf <| Q ·) n γ ω (t • h) (w t) (v t) ∧ ∀ a, ∑ k, (defect T a (a + t • h) (v t k) + ℓ (⊤ : Submodule R (∀ i, (rowsOf (Q i)).obj a)) ⊥ / (n + 1)) ≤ γ a) →
      ∃ V : Rel (rowsOf <| smooth F <| Q ·), p.Follows h γ ω T V ∧ 𝒮.Keeps V := fun small => by
  obtain ⟨U, a, b, c⟩ := keeps.exists_adapted (γ := γ) (ω := fun c a σ => ⨆ g ∈ Δ, losses Q (c + g) (a + g) σ) (F := F) units odd (by simp)
    (fun m => iSup₂_mono fun g _ => (𝒮.losses_map Q (by simpa)).le) fun f m => let ⟨t, n, e, use⟩ := has.uses f m; ⟨_, _, use, e ▸ small t n⟩
  exact has.follows reg rifts keeps (by simp) (fun _ _ _ => le_iSup₂_of_le 0 zero (by simp)) U a b c

end FormsAsCovers.Summit.Robustness.Exact
