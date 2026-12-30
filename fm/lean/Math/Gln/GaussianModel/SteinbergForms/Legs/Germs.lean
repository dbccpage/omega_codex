import Gln.GaussianModel.SteinbergForms.Legs.Defs
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Lin.Sub Filter Topology

variable {L Ω : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {I ι κ : Type} [Finite ι] [Finite κ] {ε : ℝ} {l : Filter I} {z : I → Z}

instance : Unbounded (remote Z) := .of_tendsto tendsto_comap

namespace Legs
variable (N ι) in
structure Formula where
  κ : Type
  [finite : Finite κ]
  X : L.Sub (κ ⊕ ι)
  Y : L.Sub κ
  x : N.field X
  y : N.field Y

namespace Formula
attribute [instance] finite
variable (f : Formula N ι)

def eval (z : Z) : L.Sub ι := f.X.relImage (N.act z f.Y)
def value [Sited Ω] (E : Legs N Ω) : Ω.Sub ι := (E.fst f.X).relImage (E.snd f.Y)

theorem eval_mem (z) : N.field (f.eval z) := N.field.relImage f.x (N.act.mem _ f.y)
theorem value_mem [Sited Ω] (E : Legs N Ω) : E.field (f.value E) := E.field.relImage (E.fst_mem f.x) (E.snd_mem f.y)

instance : HasLim fun i => f.eval (z i) := have := PartialFieldEmb.hasLim (fun i => N.act (z i)) f.y; .natural₂ (fun _ => f.X) _ relImage (by simp [relImage])

theorem act_eval (u z) : N.act u (f.eval z) = (N.act u f.X).relImage (N.act (z * u) f.Y) := by
  rw [eval, (N.act u).map_relImage f.x (N.act.mem _ f.y), N.act.apply_apply _ _ f.y]

@[simp] theorem transfer_value {Ω' : Lin} [Sited Ω] [Sited Ω'] [Complete Ω'] (E : Legs N Ω) (E' : Legs N Ω') : E.transfer E' (f.value E) = f.value E' := by
  rw [value, (E.transfer E').map_relImage (E.fst_mem f.x) (E.snd_mem f.y), transfer_fst _ _ f.x, transfer_snd _ _ f.y, value]

variable [HasCopies L]

@[simp] theorem emb_value [Sited Ω] [Complete Ω] (E : Legs N Ω) : E.emb (f.value (legs N)) = f.value E := f.transfer_value _ _

theorem ultralimit_eval₂ {𝒰 : Ultrafilter I} (h : Tendsto z 𝒰 (remote Z)) : ulim 𝒰 (fun i => f.eval (z i)) = (ultra N 𝒰 z h).emb (f.value (legs N)) := by
  have := PartialFieldEmb.hasLim (fun i => N.act (z i)) f.y
  rw [emb_value]; exact (ultralimit_natural₂ 𝒰 (fun _ => f.X) _ relImage (by simp [relImage])).2

theorem tendsto_dist (g : Formula N ι) : Tendsto (fun z => dist (f.eval z) (g.eval z)) (remote Z) (𝓝 (dist (f.value (legs N)) (g.value (legs N)))) :=
  (tendsto_iff_ultrafilter ..).2 fun 𝒰 h => by
    have := tendsto_dist_ultralimit 𝒰 (fun z => f.eval (id z)) fun z => g.eval (id z)
    rwa [f.ultralimit_eval₂ (z := id) h, g.ultralimit_eval₂ (z := id) h, Emb.dist_eq] at this
end Formula

theorem exists_formula [Sited Ω] (E : Legs N Ω) {B : Ω.Sub ι} (b : E.field B) (e : 0 < ε) : ∃ f : Formula N ι, dist B (f.value E) < ε := by
  rw [field, ← E.snd.range.gen_members] at b
  obtain ⟨α, _, p, g, _, ⟨X, x, rfl⟩, d⟩ := SubField.exists_expr b e
  obtain ⟨Y, y, h⟩ := blockOf_mem (F := E.snd.range) (A := fun X : E.snd.range.Members => X.2.1) (fun X => X.2.2) p g
  exact ⟨⟨_, X, Y, x, y⟩, by rwa [Formula.value, h]⟩

theorem field_le_of_neutral [Tensor Ω] [HasCopies L] (E : Legs N Ω) {k : SubField Ω} (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Neutral X → k (E.fst X)) : E.field ≤ old k :=
  E.field_le.2 fun _ _ X x => ⟨(Integers.rich le_rfl).compatible_with_map E.fst N.act.constants_le h x (exchangeable_of_constants_le le_rfl X),
    (Integers.rich le_rfl).compatible_with_map E.snd N.act.constants_le (fun _ _ _ n => E.snd_neutral n ▸ h n) x (exchangeable_of_constants_le le_rfl X)⟩

theorem rich_field_legs [Tensor Ω] [HasCopies L] (E : Legs N Ω) : E.field.Rich :=
  ((Integers.rich N.act.constants_le).range E.fst).hasPackingsAndSwaps_of_le_of_le le_sup_left (E.field_le_of_neutral fun _ _ _ n => E.fst.range_self (N.act.constants_le n))

instance [HasCopies L] : IsRich (LegField N) := ⟨legs_field N ▸ (legs N).rich_field_legs⟩

variable [HasCopies L] (B : (LegField N).Sub ι)

theorem exists_germ : ∃ A : Z → L.Sub ι, (∀ z, N.field (A z)) ∧ HasLim A ∧ Tends (remote Z) id A B := by
  choose f d using fun n : ℕ => (legs N).exists_formula (B := B) (by simp) (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨k, large, h⟩ := exists_slow (l := remote Z) fun n => (Finset.range n).eventually_all.2 fun m _ =>
    ((f n).tendsto_dist (f m)).eventually_lt_const ((dist_triangle_left ..).trans_lt (add_lt_add (d n) (d m)))
  choose S c o using fun n => HasLim.exists_on fun z => (f n).eval (id z)
  refine ⟨fun z => (f (k z)).eval z, fun _ => Formula.eval_mem .., .of_on (Set.countable_iUnion c) fun z => On.mono (o _ z) (Set.subset_iUnion S _), fun ε e => ?_⟩
  obtain ⟨m, l⟩ := exists_nat_one_div_lt (half_pos e)
  refine ⟨_, inferInstance, _, _, (f m).x, (f m).y, (d m).trans (by linarith), ?_⟩
  filter_upwards [h, large.eventually_gt_atTop m] with z h g
  exact (h _ le_rfl m (by simpa)).trans (by linarith [Nat.one_div_le_one_div (α := ℝ) g.le])

@[irreducible] def germ : Z → L.Sub ι := (exists_germ B).choose

theorem germ_spec : (∀ z, N.field (germ B z)) ∧ HasLim (germ B) ∧ Tends (remote Z) id (germ B) B := by rw [germ]; exact (exists_germ B).choose_spec
theorem germ_mem (z) : N.field (germ B z) := (germ_spec B).1 z
instance hasLim_germ : HasLim fun i => germ B (z i) := (germ_spec B).2.1.comp _ z

theorem tends_germ (h : Tendsto z l (remote Z)) : Tends l z (fun i => germ B (z i)) B := fun ε e =>
  let ⟨κ, f, X, Y, x, y, d, k⟩ := (germ_spec B).2.2 ε e; ⟨κ, f, X, Y, x, y, d, h.eventually k⟩
end Legs

variable [HasCopies L] {A A' : I → L.Sub ι} {B B' : (LegField N).Sub ι}
open SteinbergForms.Legs

theorem tends_iff_formula : Tends l z A B ↔ ∀ ε > 0, ∃ f : Formula N ι, dist B (f.value (legs N)) < ε ∧ ∀ᶠ i in l, dist (A i) (f.eval (z i)) < ε :=
  forall₂_congr fun _ _ => ⟨fun ⟨κ, _, X, Y, x, y, h⟩ => ⟨⟨κ, X, Y, x, y⟩, h⟩, fun ⟨f, h⟩ => ⟨_, _, _, _, f.x, f.y, h⟩⟩

namespace Tends
theorem comp {J : Type} {l' : Filter J} {e : J → I} (a : Tends l z A B) (h : Tendsto e l' l) : Tends l' (z ∘ e) (A ∘ e) B :=
  tends_iff_formula.2 fun ε p => (tends_iff_formula.1 a ε p).imp fun _ => And.imp_right h.eventually

theorem of_near (h : ∀ ε > 0, ∃ A' B', Tends l z A' B' ∧ dist B B' < ε ∧ ∀ᶠ i in l, dist (A i) (A' i) < ε) : Tends l z A B := tends_iff_formula.2 fun ε e => by
  obtain ⟨A', B', t, b, a⟩ := h _ (half_pos e)
  obtain ⟨f, c, d⟩ := tends_iff_formula.1 t _ (half_pos e)
  exact ⟨f, by grw [dist_triangle B B']; linarith, (a.and d).mono fun i k => by grw [dist_triangle _ (A' i)]; linarith⟩

theorem ultralimit_eq_emb {𝒰 : Ultrafilter I} [HasLim A] (a : Tends 𝒰 z A B) (h : Tendsto z 𝒰 (remote Z)) : ulim 𝒰 A = (ultra N 𝒰 z h).emb B :=
  eq_of_forall_dist_le fun ε e => by
    obtain ⟨f, c, d⟩ := tends_iff_formula.1 a _ (half_pos e)
    grw [dist_triangle_right _ _ (ulim 𝒰 fun i => f.eval (z i)), dist_ultralimit_le (d.mono fun _ => le_of_lt), f.ultralimit_eval₂ h, Emb.dist_eq, c, add_halves]

theorem tendsto_dist (a : Tends l z A B) (b : Tends l z A' B') (h : Tendsto z l (remote Z)) : Tendsto (fun i => dist (A i) (A' i)) l (𝓝 (dist B B')) :=
  Metric.tendsto_nhds.2 fun ε e => by
    replace e : 0 < ε / 5 := by positivity
    obtain ⟨f, c, a⟩ := tends_iff_formula.1 a _ e
    obtain ⟨g, d, b⟩ := tends_iff_formula.1 b _ e
    filter_upwards [a, b, h.eventually (Metric.tendsto_nhds.1 (f.tendsto_dist g) _ e)] with i a b k
    grw [dist_triangle4 _ (dist (f.eval (z i)) (g.eval (z i))) (dist (f.value (legs N)) (g.value (legs N))), k, dist_dist_dist_le, dist_comm _ (dist B B'),
      dist_dist_dist_le]
    linarith
end Tends

theorem tends_iff (h : Tendsto z l (remote Z)) : Tends l z A B ↔ Tendsto (fun i => dist (A i) (germ B (z i))) l (𝓝 0) :=
  ⟨fun a => dist_self B ▸ a.tendsto_dist (tends_germ B h) h, fun t => .of_near fun _ e => ⟨_, B, tends_germ B h, by simpa, t.eventually_lt_const e⟩⟩

theorem Legs.ultralimit_germ {𝒰 : Ultrafilter I} (h : Tendsto z 𝒰 (remote Z)) (B : (LegField N).Sub ι) : ulim 𝒰 (fun i => germ B (z i)) = (ultra N 𝒰 z h).emb B :=
  (tends_germ B h).ultralimit_eq_emb h

namespace Tends
variable (h : Tendsto z l (remote Z))

theorem congr_dist (a : Tends l z A B) (t : Tendsto (fun i => dist (A' i) (A i)) l (𝓝 0)) : Tends l z A' B :=
  of_near fun _ e => ⟨_, B, a, by simpa, t.eventually_lt_const e⟩

include h

theorem tends_of_ultralimit [HasLim A] (k : ∀ (𝒰 : Ultrafilter I) (h : Tendsto z 𝒰 (remote Z)), 𝒰 ≤ l → ulim 𝒰 A = (ultra N 𝒰 z h).emb B) : Tends l z A B :=
  (tends_iff h).2 ((tendsto_iff_ultrafilter ..).2 fun 𝒰 u => ultralimit_eq_iff.1 ((k 𝒰 (h.mono_left u) u).trans (ultralimit_germ ..).symm))

theorem unique [l.NeBot] (a : Tends l z A B) (b : Tends l z A B') : B = B' := by simpa [eq_comm] using a.tendsto_dist b h

theorem fst {X : L.Sub ι} (x : N.field X) : Tends l z (fun _ => X) ((legs N).fst X) := tends_of_ultralimit h (by simp [x])

theorem snd {X : L.Sub ι} (x : N.field X) : Tends l z (fun i => N.act (z i) X) ((legs N).snd X) :=
  have := PartialFieldEmb.hasLim (fun i => N.act (z i)) x; tends_of_ultralimit h (by simp [x])

protected theorem inf (a : Tends l z A B) (b : Tends l z A' B') : Tends l z (fun i => A i ⊓ A' i) (B ⊓ B') :=
  (tends_of_ultralimit h (A := fun i => germ B (z i) ⊓ germ B' (z i)) fun _ h _ => by simp [ultralimit_germ h]).congr_dist <|
    squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_inf_inf ..) (by simpa using ((tends_iff h).1 a).add ((tends_iff h).1 b))

protected theorem map (a : Tends l z A B) (f : Mat ι κ) : Tends l z (fun i => (A i).map f) (B.map f) :=
  (tends_of_ultralimit h (A := fun i => (germ B (z i)).map f) fun _ h _ => by simp [ultralimit_germ h]).congr_dist <|
    squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_map_le ..) ((tends_iff h).1 a)

protected theorem comap (a : Tends l z A B) (f : Mat κ ι) : Tends l z (fun i => (A i).comap f) (B.comap f) :=
  (tends_of_ultralimit h (A := fun i => (germ B (z i)).comap f) fun _ h _ => by simp [ultralimit_germ h]).congr_dist <|
    squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_comap_le ..) ((tends_iff h).1 a)

protected theorem perm (a : Tends l z A B) (g) : Tends l z (fun i => perm g (A i)) (perm g B) :=
  (tends_of_ultralimit h (A := fun i => perm g (germ B (z i))) fun _ h _ => by simp [ultralimit_germ h]).congr_dist (by simpa using (tends_iff h).1 a)

theorem tendsto_rk (a : Tends l z A B) : Tendsto (fun i => rk (A i)) l (𝓝 (rk B)) := by
  simpa [dist_eq_rk] using a.tendsto_dist (fst h (N := N) (Class.bot _)) h

omit h in
theorem act (a : Tends l z A B) (u : Z × Z) (m : ∀ᶠ i in l, N.field (A i)) :
    Tends l (fun i => u.2⁻¹ * z i * u.1) (fun i => N.act u.1 (A i)) ((legs N).act u B) := tends_iff_formula.2 fun ε e => by
  obtain ⟨f, c, d⟩ := tends_iff_formula.1 a ε e
  refine ⟨⟨_, _, _, N.act.mem u.1 f.x, N.act.mem u.2 f.y⟩, ?_, (d.and m).mono fun i k => ?_⟩
  · rwa [← ((legs N).transfer ((legs N).shift u)).dist_eq (by simp) (by simp), f.transfer_value] at c
  · rw [← (N.act u.1).dist_eq k.2 (f.eval_mem _), f.act_eval] at k
    simpa [Formula.eval, f.y, mul_assoc] using k.1
end Tends

theorem Legs.germ_near (B : (LegField N).Sub ι) (e : 0 < ε) : ∃ V ∈ 𝓝 (1 : Z), ∀ᶠ z in remote Z, ∀ u ∈ V, dist (germ B (u * z)) (germ B z) ≤ ε := by
  replace e : 0 < ε / 3 := by positivity
  obtain ⟨f, -, d⟩ := tends_iff_formula.1 (tends_germ B tendsto_id) _ e
  have t : Tendsto (fun x : Z × Z => x.1 * x.2) (𝓝 1 ×ˢ remote Z) (remote Z) := tendsto_comap_iff.2 <| by
    simpa [Function.comp_def] using ((Z.continuous_pos.tendsto 1).comp tendsto_fst).add_atTop ((tendsto_comap (f := Z.pos)).comp tendsto_snd)
  obtain ⟨V, v, W, w, h⟩ := eventually_prod_iff.1 (((t.eventually d).and (d.prod_inr _)).and ((Metric.tendsto_nhds.1 (N.act.tendsto_one f.y) _ e).prod_inl _))
  refine ⟨_, v, w.mono fun z a u b => ?_⟩
  obtain ⟨⟨a, b⟩, c⟩ := h b a
  have k := N.act.dist_mul f.y f.y u 1 z
  rw [one_mul, N.act.one_apply f.y] at k
  have : dist (f.eval (u * z)) (f.eval z) ≤ _ := dist_relImage ..
  simp only [dist_self, id] at this a b
  linarith [dist_triangle4 (germ B (u * z)) (f.eval (u * z)) (f.eval z) (germ B z), dist_comm (f.eval z) (germ B z)]

end SteinbergForms
