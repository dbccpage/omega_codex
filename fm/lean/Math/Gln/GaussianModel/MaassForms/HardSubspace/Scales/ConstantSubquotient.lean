import Gln.GaussianModel.MaassForms.HardSubspace.Scales.Clipping
import Gln.GaussianModel.MaassForms.HardSubspace.Separating
import Gln.GaussianModel.MaassForms.RichFields.Stack
import Gln.GaussianModel.MaassForms.RichFields.AmbientField

noncomputable section
namespace Maass.HardSubspace₂.Scales
open GaussianFoundations GaussianFoundations.Galois MeasureTheory Set Lin.Sub
open GaussianFoundations.Flag (Integrates)
variable {L : Lin} {β κ ρ : Type} [Finite β] [Finite κ] [Finite ρ] {a : ℝ}

section
variable [Ranked L]

def mapExcess (g : Mat β β) (X : L.Sub β) : ℝ := exc (X.map g) X

theorem mapExcess_le_add_dist (g : Mat β β) (X Y : L.Sub β) : mapExcess g X ≤ mapExcess g Y + dist X Y := by
  rw [mapExcess, mapExcess, dist_eq_excess_add_excess]; linarith [excess_triangle₄ (X.map g) (Y.map g) X, excess_triangle₄ (Y.map g) Y X, excess_map_le₃ g X Y]

theorem slip_sup_inf_le {g : Mat β β} {A B : L.Sub β} (a : A.map g ≤ A) (b : B.map g ≤ B) (X) : mapExcess g ((X ⊔ A) ⊓ B) ≤ mapExcess g X := by
  have : ((X ⊔ A) ⊓ B).map g ≤ (X.map g ⊔ A) ⊓ B := le_inf (by grw [inf_le_left, Lin.Sub.map_sup, a]) (by grw [inf_le_right, b])
  grw [mapExcess, this, excess_inf_right_le, excess_sup_right_le, mapExcess]

variable (κ) in
def copies : GaussianFoundations.Flag.Map (L.Sub (β × ρ)) (L.Sub ((κ × β) × ρ)) := spread ((Equiv.prodComm ..).trans (Equiv.prodAssoc ..).symm)

@[simp] theorem mem_copies {X : L.Sub (β × ρ)} {v} : v ∈ copies κ X ↔ ∀ k, (fun p => v ((k, p.1), p.2)) ∈ X := mem_spread

theorem dist_copies (X Y : L.Sub (β × ρ)) : dist (copies κ X) (copies κ Y) = Nat.card κ * dist X Y := by
  change dist ((X.left κ).reindex _) ((Y.left κ).reindex _) = _; simp

theorem map_copies_le (g : Mat (κ × β) (κ × β)) (E : L.Sub ρ) : (copies κ (E.right β)).map (g.left ρ) ≤ copies κ (E.right β) := by
  refine Lin.Sub.map_le_iff.2 fun v m => ?_
  simp only [mem_comap, mem_copies, mem_right, Mat.left_app] at m ⊢
  intro k b
  convert sum_mem (S := E) (t := (g.row (k, b)).support) fun i _ => zsmul_mem (m i.1 i.2) (g.row (k, b) i)
  simp [Mat.app, Finsupp.linearCombination_apply, Finsupp.sum]
end

variable [World L] (s : (Neutral : Class L).HasSwaps)
include s

theorem exists_down {E' E : L.Sub Unit} {X : L.Sub β} (e' : Neutral E') (e : Neutral E) (x : Neutral X) (l : E' < E) (lo : E'.pow β ≤ X) (hi : X ≤ E.pow β) :
    ∃ Z : L.Sub β, Neutral Z ∧ ∀ {κ : Type} [Finite κ] g, mapExcess g (Z.right κ) = mapExcess g (X.right κ) / (rk E - rk E') := by
  obtain ⟨S, cS, o⟩ := exists_on_family ![E', E]
  obtain ⟨T, cT, t⟩ := exists_on X
  obtain ⟨c, n, d⟩ := (SubField.Rich.of_hasSwaps (k := Integers.constants L) (Integers.hasPackings le_rfl) s le_rfl).exists_cancel
    (Nullstellensatz.Constants.le_baseConstantPart e') e l cS (o 0) (o 1) cT
  refine ⟨c.down X, n.down e' x, fun {κ} _ g => ?_⟩
  have t : On c.newᶜ (X.right κ) := Class.right _ (On.mono t d.symm.subset_compl_right)
  have lo' : E'.pow _ ≤ X.right κ := by simpa using right_mono (κ := κ) lo
  have hi : X.right κ ≤ E.pow _ := by simpa using right_mono (κ := κ) hi
  have : (c.down X).right κ = c.down (X.right κ) := by
    ext v; simp only [mem_right, c.mem_down, sup_eq_left.2 lo, sup_eq_left.2 lo']; exact forall_comm
  rw [mapExcess, this, ← c.down_map t hi, c.excess_down (Class.map _ t) t, sup_eq_left.2 lo', inf_eq_left.2 (Lin.Sub.map_le_iff.2 (hi.trans (pow_le_comap _ g))), mapExcess]

variable [Nonempty ρ]

theorem exists_down' {E' E : L.Sub ρ} {X : L.Sub (β × ρ)} (e' : Neutral E') (e : Neutral E) (x : Neutral X) (l : E' < E) (lo : E'.right β ≤ X) (hi : X ≤ E.right β) :
    ∃ Z : L.Sub β, Neutral Z ∧ ∀ {κ : Type} [Finite κ] g, mapExcess g (Z.right κ) = mapExcess (g.left ρ) (copies κ X) / (rk E - rk E') := by
  obtain ⟨S, cS, o⟩ := exists_on_family ![E', E]
  obtain ⟨T, cT, t⟩ := exists_on X
  obtain ⟨Φ, p, b, h, f⟩ := exists_fresh_packing L ρ (cS.union cT)
  have n : Neutral Φ := ⟨b, h⟩
  have i' : Indep E' Φ := On.indep (o 0) f (by grind)
  have i : Indep E Φ := On.indep (o 1) f (by grind)
  obtain ⟨Z, z, k⟩ := exists_down s (Neutral.pack n e') (Neutral.pack n e) (Neutral.pack (Neutral.packAlong n) x)
    ((pack_mono l.le).lt_of_not_ge (mt (p.packs.pack_le_iff i.base i'.base p.base_ne_bot).1 l.not_ge))
    (p.pack_right (κ := β) E' ▸ pack_mono lo) (p.pack_right (κ := β) E ▸ pack_mono hi)
  refine ⟨Z, z, fun {κ} _ g => ?_⟩
  have t : On T (copies κ X) := Class.reindex _ (Class.left _ t)
  have j : Indep (copies κ X) Φ := On.indep t f (by grind)
  have : pack (packAlong _ Φ) (copies κ X) = (pack (packAlong β Φ) X).right κ := (p.along _).pack_eq fun v w m => by
    rw [mem_copies, mem_right]
    exact forall_congr' fun k => ((p.along β).mem_pack_iff (mem_packAlong.2 fun b => mem_packAlong.1 m (k, b))).symm
  rw [k, mapExcess, ← this, ← p.pack_map g j, (p.along _).excess_pack_eq_mul_rank (On.indep (Class.map _ t) f (by grind)).base j.base, p.rk_base, p.rk_pack i, p.rk_pack i',
    ← sub_div, ← div_eq_mul_inv, div_div_div_cancel_right₀ (card_pos ρ).ne', mapExcess]

theorem exists_window {x : SubspaceFlag₂ L ρ} {Y : SubspaceFlag₂ L (β × ρ)} (b : Bounded x) (nx : ∀ t, Neutral (x t)) (n : ∀ t, Neutral (Y t)) (p : 0 < a)
    (lo : ∀ t, (x (t + a)).right β ≤ Y t) (hi : ∀ t, Y t ≤ (x (t - a)).right β) :
    ∃ Z : L.Sub β, Neutral Z ∧ ∀ {κ : Type} [Finite κ] g, Integrates (fun t => mapExcess (g.left ρ) (copies κ (Y t))) (2 * a * Nat.card ρ * mapExcess g (Z.right κ)) := by
  obtain ⟨B, B0, top, bot⟩ : ∃ B > 0, (∀ t ≤ a - B, x t = ⊤) ∧ ∀ t ≥ B - a, x t = ⊥ := let ⟨B, u, v⟩ := b
    ⟨|B| + a, by positivity, fun t o => top_unique (u ▸ x.antitone (by linarith [le_abs_self B])), fun t o => bot_unique (v ▸ x.antitone (by linarith [le_abs_self B]))⟩
  obtain ⟨S, cS, o⟩ := exists_on_of_separable x.antitone.stronglyMeasurable.isSeparable_range
  obtain ⟨T, cT, o'⟩ := exists_on_of_separable Y.antitone.stronglyMeasurable.isSeparable_range
  obtain ⟨u, U, w, i, -, d, t⟩ := (Integers.hasPackings (L := L) le_rfl).exists_isUniform (cS.union cT)
  have I (c : ℝ) := Label.hasIntegral_of_antitone (u := u) (A := fun t => x (2 * B * t - B + c)) (fun _ _ _ => x.antitone (by gcongr))
    fun _ => t.off_of_disjoint (d.mono_left subset_union_left) (o _ ⟨_, rfl⟩)
  have J := Label.hasIntegral_of_antitone (u := u) (A := fun t => Y (2 * B * t - B)) (fun _ _ _ => Y.antitone (by gcongr))
    fun _ => t.off_of_disjoint (d.mono_left subset_union_right) (o' _ ⟨_, rfl⟩)
  have sum (f : ℝ → ℝ) (l : ∀ t ≤ -B, f t = 0) (r : ∀ t > B, f t = 0) : ∫ t in 0..1, f (2 * B * t - B) = (∫ t, f t) / (2 * B) := by
    rw [intervalIntegral.integral_comp_mul_sub f (by positivity), intervalIntegral.integral_eq_integral_of_support_subset, smul_eq_mul, inv_mul_eq_div]
    exact fun t n => ⟨lt_of_not_ge fun o => n (l _ (by linarith)), le_of_not_gt fun o => n (r _ (by linarith))⟩
  have le := (I a).le (I (-a)) fun _ => x.antitone (by linarith)
  have e := (w.exc_eq_intervalIntegral (I (-a)) (I a)).trans <| sum (fun t => exc (x (t + -a)) (x (t + a))) (fun t o => by simp [top (t + a) (by linarith)])
    fun t o => by simp [bot (t + -a) (by linarith)]
  rw [excess_of_ge₂ le, (((x.shift a).integrates_rk_sub (x.shift (-a))).congr (v := 2 * a * Nat.card ρ) (g := fun t => exc (x (t + -a)) (x (t + a)))
    (fun t => by rw [excess_of_ge₂ (x.antitone (by linarith))]; simp [sub_eq_add_neg]) (by simp; ring)).2] at e
  have r := card_pos ρ
  obtain ⟨Z, z, k⟩ := exists_down' s ((I a).mem closed_neutral i fun _ => nx _) ((I (-a)).mem closed_neutral i fun _ => nx _) (J.mem closed_neutral i fun _ => n _)
    (le.lt_of_ne fun h => by rw [h, sub_self] at e; exact e.not_lt (by positivity)) ((I a).right.le J fun _ => lo _) (J.le (I (-a)).right fun _ => hi _)
  refine ⟨Z, z, fun {κ} _ g => ⟨?_, ?_⟩⟩
  · have c : Continuous fun X : L.Sub (β × ρ) => mapExcess (g.left ρ) (copies κ X) := by unfold mapExcess; fun_prop
    refine ((Y.integrates_dist 0).1.const_mul (Nat.card κ)).mono' (c.comp_stronglyMeasurable Y.antitone.stronglyMeasurable).aestronglyMeasurable (.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (r := mapExcess _ _) (exc_nonneg ..), ← dist_copies]
    refine (mapExcess_le_add_dist _ _ (copies κ ((0 : SubspaceFlag₂ L _) t))).trans_eq (add_eq_right.2 ?_)
    rw [GaussianFoundations.Flag.zero_apply]; split <;> simp [mapExcess]
  have K : u.HasIntegral (fun t => copies κ (Y (2 * B * t - B))) (copies κ _) := J.left.comap _
  rw [k, e, mapExcess, w.exc_eq_intervalIntegral (K.map _) K]
  erw [sum (fun t => mapExcess (g.left ρ) (copies κ (Y t)))]
  · field_simp
  · intro t o; have := lo t; rw [top _ (by linarith)] at this; simp_all only [right_top, top_le_iff]; simp [mapExcess]
  · intro t o; have := hi t; rw [bot _ (by linarith)] at this; simp_all only [right_bot, le_bot_iff]; simp [mapExcess]

end Maass.HardSubspace₂.Scales
