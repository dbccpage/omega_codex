import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Units.ValueOfGraph
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Units.ExactFlip
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Place

noncomputable section
namespace RankTwoForms.Integers.Pascal.Units
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Moduli GaussianFoundations.Moduli.Tripod Maass Maass.Reduction Lin.Sub Function
variable {L k : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {V : Rough L ι} {V' : Rough L κ} {i : ι} {j : κ} {S S' : Set Site} {ε ε' : ℝ} {n : ℕ}

theorem coord_app [DecidableEq ι] (i : ι) (y : Unit → L.M) : (coord i).app y = Pi.single i (y ()) := by
  ext a; by_cases e : i = a <;> simp [coord, extend_def, e, Pi.single_apply, eq_comm (a := a)]

theorem inf_le_comap_tens (Y : L.Sub ι) (Y' : L.Sub κ) : Y.comap (coord i) ⊓ Y'.comap (coord j) ≤ (Y.tens Y').comap (coord (i, j)) := fun y => by
  classical
  simp only [Lin.Sub.mem_inf, Lin.Sub.mem_comap, coord_app, mem_tens]
  refine And.imp (fun m b => ?_) fun m a => ?_
  · by_cases e : b = j
    exacts [by simpa [e, Pi.single_apply] using (show (fun a => _) ∈ Y from m), by simp [e]]
  · by_cases e : a = i
    exacts [by simpa [e, Pi.single_apply] using (show (fun a => _) ∈ Y' from m), by simp [e]]

theorem rk_comap_coord [Ranked L] (i : ι) (Y : L.Sub ι) : rk (Y.comap (coord i)) = rk ((⊤ : L.Sub Unit).map (coord i) ⊓ Y) := by
  classical
  rw [← Lin.Sub.map_inf_comap, top_inf_eq, rk_map_eq fun y _ e => funext fun _ => by simpa [coord_app] using e]

variable [World L] [Tensor k] {x : Point L k}

def Joined (x : Point L k) (ε : ℝ) (V : Rough L ι) (i : ι) (V' : Rough L κ) (j : κ) : Prop :=
  ∃ U : L.Map Unit Unit, IsSplit x U ∧ ∀ t, ∀ Y ∈ steps V V' t, dist (U.image (Y.1.comap (coord i))) (Y.2.comap (coord j)) ≤ ε

theorem Joined.trans {W : Rough L μ} {l} : Joined x ε V i V' j → Joined x ε' V' j W l → Joined x (ε + ε') V i W l := fun ⟨U, u, h⟩ ⟨U', u', h'⟩ => by
  have key {X Y Z} (a : dist (U.image X) Y ≤ ε) (b : dist (U'.image Y) Z ≤ ε') : dist ((U'.comp U).image X) Z ≤ ε + ε' := by
    grw [Lin.Map.image_comp, dist_triangle _ (U'.image Y), U'.dist_image_le, a, b]
  refine ⟨_, u'.mul u, fun t => ?_⟩; simp only [List.forall_mem_cons] at h h' ⊢
  exact ⟨key (h t).1 (h' t).1, key (h t).2.1 (h' t).2.1, key (h t).2.2.1 (h' t).2.2.1, nofun⟩

theorem joined_of_disjoint [Complete k] [IsRich k] {C} (const : Valuation.HasConstants x C) (onto : Onto x) (s : Starts V i) (s' : Starts V' j)
    (c : S.Countable) (c' : S'.Countable) (d : Disjoint S S') (o : V.In (On S)) (o' : V'.In (On S')) (two : 2 ≤ n) (h : V.Close (bandTolerance 2 (n ^ 2)) V')
    (r : (V.map (x ·)).Near (bandTolerance 2 (n ^ 2))) (r' : (V'.map (x ·)).Near (bandTolerance 2 (n ^ 2))) : Joined x (12 * (98 / n)) V i V' j := by
  have q : 0 < n ^ 2 := by positivity
  have half : (n : ℝ)⁻¹ ≤ 2⁻¹ := by gcongr; exact_mod_cast two
  have one : n * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have pos : 0 < (n : ℝ)⁻¹ := by positivity
  have sq : ((n ^ 2 : ℕ) : ℝ)⁻¹ = (n : ℝ)⁻¹ ^ 2 := by simp
  rw [div_eq_mul_inv]; generalize (n : ℝ)⁻¹ = η at *
  have quarter : η ^ 2 ≤ η / 2 := by nlinarith
  have div {a b : ℝ} (l : a ≤ η * b) : n * a ≤ b := by grw [l, ← mul_assoc, one, one_mul]
  obtain ⟨K, a, b, near⟩ := exists_step x s.zero s'.zero s.unit s'.unit o (o'.on d.subset_compl_left) q h r r' (c := η + η ^ 2) ⟨by positivity, by linarith⟩
  simp only [div_eq_mul_inv, sq] at a b near
  have facts {ι : Type} [Finite ι] {V : Rough L ι} {i} (s : Starts V i) (h : V.Near (bandTolerance 2 (n ^ 2))) :
      (V.A 1).comap (coord i) = ⊤ ∧ 1 ≤ n * rk ((V.A (η + η ^ 2)).comap (coord i)) ∧ rk (V.A (η + η ^ 2)) ≤ η + 2 * η ^ 2 := by
    have t := (h.rk_step (t := η + η ^ 2) (tolerance_pos₂ two_pos q) (le_trans (by linarith) (le_inv_tolerance two_pos q)) 0 0).trans
      (tolerance_le₂.trans (b := _) (c := η ^ 2) (by rw [sq]; nlinarith))
    simp only [h.step_A, s.zero, s.unit, excess_bot₂, div_one, max_self, sub_zero, max_eq_left (add_pos pos (pow_pos pos 2)).le, abs_le] at t
    refine ⟨top_unique (map_le_iff.1 s.one.ge), one.ge.trans (mul_le_mul_of_nonneg_left ?_ n.cast_nonneg), by linarith⟩
    rw [rk_comap_coord, ← s.one, inf_eq_right.2 (h.mono (by linarith))]; linarith
  obtain ⟨top, lo, hi⟩ := facts s h.left; obtain ⟨top', lo', hi'⟩ := facts s' h.right
  have small {Y Y'} (l : rk (x (Lin.Sub.tens Y Y') ⊓ x K) ≤ 68 * η ^ 2) :
      n * rk (x (Y.comap (coord i) ⊓ Y'.comap (coord j)) ⊓ x (K.comap (coord (i, j)))) ≤ 98 * η := div <| by
    grw [inf_le_comap_tens, x.comap_le, x.comap_le, ← Lin.Sub.comap_inf, rk_comap_coord, rk_mono inf_le_right, l]; linarith [sq_nonneg η]
  have big (t Y) (m : Y ∈ steps V V' t) : On S Y.1 ∧ On S' Y.2 ∧ n * exc (Y.1.comap (coord i) ⊓ (V'.A (η + η ^ 2)).comap (coord j) ⊔
      (V.A (η + η ^ 2)).comap (coord i) ⊓ Y.2.comap (coord j)) (K.comap (coord (i, j))) ≤ (rk (Y.1.comap (coord i)) + rk (Y.2.comap (coord j))) / 2 + 98 * η := by
    obtain ⟨y, y'⟩ : On S Y.1 ∧ On S' Y.2 := by have a := o.2 t; have b := o'.2 t; clear * - a b m; aesop
    have p := inf_le_comap_tens (i := i) (j := j) (V.A 1 ⊓ Y.1) (V'.A (η + η ^ 2))
    have p' := inf_le_comap_tens (i := i) (j := j) (V.A (η + η ^ 2)) (V'.A 1 ⊓ Y.2)
    simp only [Lin.Sub.comap_inf, top, top', top_inf_eq] at p p'
    have key (P Q) : exc (P ⊔ Q) K ≤ (rk P + rk Q + dist (P ⊔ K) (Q ⊔ K)) / 2 := by
      rw [dist_eq_two_mul_excess, exc, exc, sup_sup_distrib_right]; linarith [rk_sup_le P K, rk_sup_le Q K]
    refine ⟨y, y', div ((excess_mono₃ (sup_le (p.trans (Lin.Sub.comap_mono _ le_sup_left)) (p'.trans (Lin.Sub.comap_mono _ le_sup_right))) le_rfl).trans ?_)⟩
    have u := rk_le_one (Y.1.comap (coord i)); have u' := rk_le_one (Y.2.comap (coord j))
    simp only [rk_comap_coord, ← s.one, ← s'.one] at u u' ⊢
    have := rk_nonneg (V.A 1 ⊓ Y.1); have := rk_nonneg (V'.A 1 ⊓ Y.2)
    grw [excess_comap_le₄, key, near t Y m, rk_tens (On.indep (Class.inf _ (o.2 1).1 y) (o'.2 _).1 d), rk_tens (On.indep (o.2 _).1 (Class.inf _ (o'.2 1).1 y') d), hi, hi']
    linear_combination η ^ 2 * (u + u' + quarter + 3 * half + pos.le / 2) + 3 / 2 * sq_nonneg η
  obtain ⟨U, u, H⟩ := exists_flip const onto c c' (Class.comap _ (On.compl (o.2 _).1 d.symm)) (Class.comap _ (On.compl (o'.2 _).1 d)) lo lo'
    (K := K.comap (coord (i, j))) (e := 98 * η) (by simpa only [top', inf_top_eq] using small b) (by simpa only [top, top_inf_eq] using small a)
    (by simpa [top, top'] using (big 1 _ (.head _)).2.2)
  exact ⟨U, u, fun t Y m => let ⟨y, y', l⟩ := big t Y m; H _ _ (Class.comap _ y) (Class.comap _ y') l⟩

theorem exists_perm_into {T : Set Site} (c : S.Countable) (t : T.Infinite) (d : Disjoint S T) (X : L.Sub ι) :
    ∃ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) ∧ On (S ∪ T) (perm g X) := by
  obtain ⟨R, r, d', o⟩ := exists_on_union S X; obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1 r
  obtain ⟨h, e⟩ := Site.exists_extend r ((Subtype.val_injective.comp t.natEmbedding.injective).comp_injOn i)
  have l : h '' R ⊆ T := Set.image_subset_iff.2 fun s m => by simp [e s m]
  obtain ⟨g, fix, e⟩ := Site.exists_glue₂ c r 1 h d' (d.mono (by simp) l)
  exact ⟨g, fix, On.mono (On.copy o fix) (Set.union_subset_union_right _ (Set.image_congr e ▸ l))⟩

instance [Sheaves L] [Places L] [HasCopies L] : HasUnits L := ⟨fun ε p => by
  obtain ⟨n, two, l⟩ := ((Filter.eventually_ge_atTop 2).and ((tendsto_const_div_atTop_nhds_zero_nat (98 : ℝ)).eventually_le_const (u := ε / 36) (by positivity))).exists
  refine ⟨bandTolerance 2 (n ^ 2), tolerance_pos₂ two_pos (by positivity), fun ι κ _ _ V V' i j S T v s s' c t d o o' h r r' => ?_⟩
  obtain ⟨k, _, _, _, x, σ, onto, const, e⟩ := (placePoint_constants v).exists_onto
  have near {ι : Type} [Finite ι] {V : Rough L ι} {δ} (r : (V.map (Places.val v ·)).Near δ) (g) : ((V.map (perm g ·)).map (x ·)).Near δ := by
    rw [← Rough.near_map σ.toEmb]; convert (r.map (perm g)).map (placeEmb v).toEmb using 1
    simp only [Rough.map_map, e, placePoint_apply, Places.val_perm]
  have starts {ι : Type} [Finite ι] {V : Rough L ι} {i} (s : Starts V i) (g) : Starts (V.map (perm g ·)) i :=
    ⟨by simp [Rough.map, s.zero], s.unit, by simp [Rough.map, s.one]⟩
  have go {g g' : Equiv.Perm Site} (d) := joined_of_disjoint const onto (starts s g) (starts s' g') (c.image g) (c.image g') d
    (o.map fun _ o => On.image o g) (o'.map fun _ o => On.image o g') two (h.perm g g') (near r g) (near r' g')
  obtain ⟨g, a⟩ := Site.exists_disjoint c c; obtain ⟨g', b⟩ := Site.exists_disjoint c (c.union (c.image g)); rw [Set.disjoint_union_left] at b
  have J := ((go (g := 1) (g' := g) (by simpa)).trans (joined_of_disjoint const onto (starts s' g) (starts s g') (c.image g) (c.image g') b.2
    (o'.map fun _ o => On.image o g) (o.map fun _ o => On.image o g') two (h.symm.perm g g') (near r' g) (near r g'))).trans (go (g' := 1) (by simpa using b.1.symm))
  simp only [perm_one, Rough.map_id] at J; obtain ⟨U, u, H⟩ := J
  obtain ⟨f, fix, lies⟩ := exists_perm_into c t d U.graph; replace u := u.perm f
  have unit {k : Lin} [Ranked k] {U : k.Map Unit Unit} (i : Injective U) : IsUnit U := Lin.Map.isUnit_iff.2 ⟨i, (U.injective_iff_surjective rfl).1 i⟩
  rw [Hom.map_graph] at lies; refine ⟨(unit u.injective).unit, lies, ?_, fun t _ Y m => ?_⟩
  · rw [IsUnit.unit_spec]; obtain ⟨b, val, i⟩ := u
    have z {m : Mat Unit _} (z : b.graph.comap m = ⊥) : (Places.val v ((perm f : Emb L L).onMap U).graph).comap m = ⊥ := by
      rw [← (placeEmb v).eq_iff, Hom.map_comap, ← placePoint_apply, ← e, val, ← Hom.map_comap, z]; simp
    obtain ⟨a, val⟩ := (Places.val v).exists_map (z (by simp))
    rw [Lin.Map.injective_iff, Lin.Map.ker, Lin.Map.preimage, relPreimage_bot] at i
    exact ⟨(unit (a.injective_iff.2 ((relPreimage_bot _).trans (val ▸ z i)))).unit, val⟩
  obtain ⟨y, y'⟩ : On S Y.1 ∧ On S Y.2 := by have a := o.2 t; have b := o'.2 t; clear * - a b m; aesop
  have := H t Y m; rw [← (perm f : Emb L L).dist_eq, Hom.map_image, Hom.map_comap, Hom.map_comap, On.fixed y fix, On.fixed y' fix] at this
  exact this.trans (by linarith)⟩

end RankTwoForms.Integers.Pascal.Units
