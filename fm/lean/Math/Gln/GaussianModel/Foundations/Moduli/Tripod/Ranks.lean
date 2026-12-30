import Gln.GaussianModel.Foundations.Moduli.Tripod.PlaneConstruction

noncomputable section
namespace GaussianFoundations.Moduli.Tripod
open Lin.Sub Set Filter Topology
variable {T : ℝ} {k : ℕ}

theorem exists_width (p : 0 < T) (C : ℝ) : ∃ k : ℕ, 0 < k ∧ T ^ 2 * (C * (k : ℝ)⁻¹ + 4 * (k : ℝ)⁻¹) ≤ T⁻¹ :=
  have h := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  ((eventually_gt_atTop 0).and ((((h.const_mul C).add (h.const_mul 4)).const_mul _).eventually_le_const (by simpa))).exists

structure Case (T : ℝ) (k : ℕ) where
  {Ω : Lin} [tensor : Tensor Ω] {ι κ : Type} [finite : Finite ι] [finite' : Finite κ] {S : Set Site} {V : Rough Ω ι} {V' : Rough Ω κ}
  (u : Cut S V T k) (v : Cut Sᶜ V' T k)

attribute [instance] Case.tensor Case.finite Case.finite'

abbrev Case.P (c : Case T k) := c.u.plane c.v

def IsTermDefinable (Y : ∀ c : Case T k, (c.u.prod c.v).Sub) : Prop := ∃ τ, ∀ c, (Y c).1 = c.V.eval c.V' τ

namespace IsTermDefinable
variable {Y Z : ∀ c : Case T k, (c.u.prod c.v).Sub}

theorem inf : IsTermDefinable Y → IsTermDefinable Z → IsTermDefinable fun c => Y c ⊓ Z c := fun ⟨σ, a⟩ ⟨τ, b⟩ => ⟨σ.inf τ, fun c => congrArg₂ (· ⊓ ·) (a c) (b c)⟩
theorem sup : IsTermDefinable Y → IsTermDefinable Z → IsTermDefinable fun c => Y c ⊔ Z c := fun ⟨σ, a⟩ ⟨τ, b⟩ => ⟨σ.sup τ, fun c => congrArg₂ (· ⊔ ·) (a c) (b c)⟩

theorem stair {a : ∀ c : Case T k, ℝ → c.u.toRankedSubquotient.Sub} {b : ∀ c : Case T k, ℝ → c.v.toRankedSubquotient.Sub} (p : ℝ → ℝ × ℝ × ℝ)
    (e : ∀ c s, (a c s).1 = c.V.step (p s) ∧ (b c s).1 = c.V'.step (p s)) (t) :
    IsTermDefinable fun c => stair (12 * k ^ 2) (fun s => c.P.l (a c s)) (fun s => c.P.r (b c s)) t := by
  have l (s) : IsTermDefinable fun c => c.P.l (a c s) := ⟨.box (p s) (T, 0, 0), fun c => by simp [Cut.val_l, Rough.eval, e, c.v.near.step_A]⟩
  have r (s) : IsTermDefinable fun c => c.P.r (b c s) := ⟨.box (T, 0, 0) (p s), fun c => by simp [Cut.val_r, Rough.eval, e, c.u.near.step_A]⟩
  unfold Tripod.stair; induction grid (12 * k ^ 2) using Finset.cons_induction with
  | empty => exact ⟨.box (T, 0, 0) (T, 0, 0), fun c => by rw [Rough.eval, Term.eval, c.u.near.step_A, c.v.near.step_A]; rfl⟩
  | cons s _ _ ih => simp only [Finset.inf_cons]; exact (((l _).sup (r _)).inf ((r _).sup (l _))).inf ih

theorem R (t) : IsTermDefinable fun c : Case T k => c.P.R t := stair (fun s => (min T (T * s), 0, 0))
  (fun c s => by simp [c.u.near.step_A, c.v.near.step_A, c.u.near.mono.map_inf, c.v.near.mono.map_inf]) t
theorem X (t) : IsTermDefinable fun c : Case T k => c.P.X t := stair (fun s => (T, T * s, 0)) (fun c s => by simp [c.u.near.step_x, c.v.near.step_x]) t
theorem M (t) : IsTermDefinable fun c : Case T k => c.P.M t := stair (fun s => (T, 0, T * s)) (fun c s => by simp [c.u.near.step_m, c.v.near.step_m]) t

theorem bands (j t) : IsTermDefinable fun c : Case T k => c.P.bands k j t := by
  induction j with
  | zero => exact ⟨.zero, fun _ => rfl⟩
  | succ j ih => simp only [Plane.bands_succ]; exact (((R _).inf (X _)).inf (M _)).sup ih

theorem eventually (h : IsTermDefinable Y) (e : ℝ) : ∀ᶠ s : Finset Term in atTop, ∀ c d : Case T k,
    (∀ τ ∈ s, |c.V.rank c.V' τ - d.V.rank d.V' τ| ≤ T ^ 2 * e) → -e ≤ rk (Y c) - rk (Y d) ∧ rk (Y c) - rk (Y d) ≤ e := by
  obtain ⟨τ, h⟩ := h
  have r (c : Case T k) : c.V.rank c.V' τ = T ^ 2 * rk (Y c) := by rw [← excess_bot₂, ← Cut.excess_val_div_unit, h]; rfl
  filter_upwards [Flag.eventually_mem_finset τ] with s m c d l
  exact abs_le.1 (le_of_mul_le_mul_left (by simpa [r, ← mul_sub] using l τ m) (pow_pos c.u.pos 2))

end IsTermDefinable

instance byRanks : ByRanks := ⟨fun ε p => by
  replace p := inv_pos.2 p; obtain ⟨k, q, l⟩ := exists_width p 17
  have B := IsTermDefinable.bands (T := ε⁻¹) (k := k) k
  obtain ⟨s, H⟩ := ((grid k).eventually_all.2 fun c _ => (grid k).eventually_all.2 fun t _ => ((B c).eventually (k : ℝ)⁻¹).and <|
    (((B c).inf (.R t)).eventually (k : ℝ)⁻¹).and <| (((B c).inf (.X t)).eventually (k : ℝ)⁻¹).and (((B c).inf (.M t)).eventually (k : ℝ)⁻¹)).exists
  refine ⟨_, tolerance_pos₂ p q, s, fun Ω Ω' _ _ _ _ ι κ ι' κ' _ _ _ _ V V' W W' a ⟨S', o₂, o₂'⟩ h n n' r => ?_⟩
  obtain ⟨G, g⟩ := h.exists_graph a; obtain ⟨S, o, o'⟩ := a
  let C : Case ε⁻¹ k := ⟨⟨p, q, o, h.left⟩, p, q, o', h.right⟩; let D : Case ε⁻¹ k := ⟨⟨p, q, o₂, n⟩, p, q, o₂', n'⟩
  rw [← inv_inv ε]; refine D.u.close D.v (D.P.anti_bands (k := k) (j := k)) (fun c m t m' => ?_) l
  obtain ⟨a, b, d⟩ : C.P.Fits _ (C.P.bands k k c) c t := (C.u.isStep C.v g (grid_mem m)).fits_bands (grid_mem m')
  obtain ⟨w, x, y, z⟩ := H c m t m'; replace r := fun τ m => (r τ m).trans (tolerance_le₂.trans (mul_le_mul_of_nonneg_left Leg.sq_le (sq_nonneg _))); rw [excess_eq_rank_sub_rank_inf₂] at b d
  exact ⟨by linarith [x C D r], by rw [excess_eq_rank_sub_rank_inf₂]; linarith [w C D r, y C D r], by rw [excess_eq_rank_sub_rank_inf₂]; linarith [w C D r, z C D r]⟩⟩

instance quotients : Quotients := ⟨fun r hr ε p => by
  replace p := inv_pos.2 p; obtain ⟨k, q, l⟩ := exists_width p (4 + 20 * r⁻¹)
  refine ⟨_, tolerance_pos₂ p q, fun Ω _ _ ι _ U V h n e z le onto => ?_⟩
  obtain ⟨S, c, o, o'⟩ := Site.exists_large (h.left.eventually_on.and n.eventually_on); obtain ⟨g, d⟩ := Site.exists_disjoint c c
  have off {V : Rough Ω ι} (o : V.In (On S)) : (V.map (perm g ·)).In (On Sᶜ) := o.map fun _ o => On.compl (On.image o g) d
  obtain ⟨G, hG⟩ := ((Rough.close_perm_right (g := g)).2 h).exists_graph ⟨S, o, off o⟩
  rw [← inv_inv ε, ← Rough.close_perm_right (g := g)]; generalize ε⁻¹ = T at *
  have u : Cut S U T k := ⟨p, q, o, h.left⟩; have v' : Cut Sᶜ _ T k := ⟨p, q, off o, h.left.map _⟩; have v : Cut Sᶜ _ T k := ⟨p, q, off o', n.map _⟩
  have nu : U.null (U.map (perm g ·)) ≤ U.null (V.map (perm g ·)) := sup_le_sup_left (right_mono ((perm g).mono z)) _
  have key {X Y} (l : X ≤ Y) : X ⊔ U.null (U.map (perm g ·)) ⊔ U.null (V.map (perm g ·)) ≤ Y ⊔ U.null (V.map (perm g ·)) := by
    grw [sup_assoc, sup_eq_right.2 nu, l]
  have top := (perm g).mono (le T).1
  let f : SupBotHom (u.prod v').Sub (u.prod v).Sub :=
    ⟨⟨fun Y => ⟨Y.1 ⊔ _, trivial, le_sup_right, (sup_le_sup_right Y.4 _).trans (key (tens_mono le_rfl top))⟩,
      fun _ _ => RankedSubquotient.Sub.ext (sup_sup_distrib_right ..)⟩, RankedSubquotient.Sub.ext (sup_eq_right.2 nu)⟩
  refine u.close v (G := fun c => f (u.ind v' (G (T * c))))
    (fun _ _ l => OrderHomClass.mono f (inf_le_inf_right (α := Ω.Sub _) _ (sup_le_sup_right (hG.1 (by gcongr)) _)))
    (fun c m t m' => Plane.Onto.fits ⟨by positivity, fun Y Z => ?_, fun t => ?_, fun t => ?_, fun s t m => ?_⟩ (u.isStep v' hG (grid_mem m)) m') l
  · rw [RankedSubquotient.exc_eq_div_unit, RankedSubquotient.exc_eq_div_unit]
    exact (div_le_div_of_nonneg_right (excess_sup_right_le ..) (u.prod v).pos.le).trans_eq (by simp only [Rough.map, e]; ring)
  · refine ⟨?_, ?_, ?_⟩ <;> exact key (tens_mono le_rfl top)
  · refine ⟨?_, ?_, ?_⟩ <;> exact key (tens_mono le_rfl (inf_le_inf top ((perm g).mono (by simp [le]))))
  have i := (perm g).mono (onto (T * t) ⟨mul_nonneg p.le m.1, (mul_le_of_le_one_right p.le m.2).trans (le_inv_tolerance p q)⟩)
  change RankedSubquotient.Sub.val _ ≤ RankedSubquotient.Sub.val _ ⊔ U.null _
  rw [Cut.val_l_r, Cut.val_l_r, Cut.plane_V, Cut.plane_V, v.val_A' m.2, v'.val_A' m.2]
  refine sup_le ((tens_mono le_rfl i).trans ?_) le_sup_right
  rw [Hom.map_sup]; refine (tens_sup (On.indep_compl (u.leg.A s).2 (v'.sites.2 _).1) (On.indep_compl (u.leg.A s).2 v.sites.1)).trans_le ?_
  exact sup_le_sup le_sup_left (inf_le_right.trans le_sup_right)⟩

end GaussianFoundations.Moduli.Tripod
