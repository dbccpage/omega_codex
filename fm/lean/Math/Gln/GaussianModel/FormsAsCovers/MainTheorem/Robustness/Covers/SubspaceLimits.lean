import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.AmbientFunctor

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

section
variable {K K' U U' : Type} [OpField K] [OpField K'] {V V' : I → Type} [∀ q, AddCommGroup (V q)] [∀ q, Module Kᵐᵒᵖ (V q)] [∀ q, AddCommGroup (V' q)] [∀ q, Module Kᵐᵒᵖ (V' q)]
  [AddCommGroup U] [Module K'ᵐᵒᵖ U] [AddCommGroup U'] [Module K'ᵐᵒᵖ U']

variable (K V K' U) in
structure Limit where
  κ : Next K →+* K'
  vec : (∀ q, V q) →+ U
  smul (c : I → K) (v : ∀ q, V q) : op (κ (mk₃ c)) • vec v = vec fun q => op (c q) • v q

namespace Limit
variable (p : Limit K K' U V) (p' : Limit K K' U' V') {A B : ∀ q, Submodule Kᵐᵒᵖ (V q)} {r : ℝ≥0∞}

def lim (A : ∀ q, Submodule Kᵐᵒᵖ (V q)) : Submodule K'ᵐᵒᵖ U := Rk.closure (.span _ (p.vec '' {v | ∀ q, v q ∈ A q}))

theorem closed (A) : Rk.Closed (p.lim A) := Rk.closed_closure _

theorem mem {v} (m : ∀ q, v q ∈ A q) : p.vec v ∈ p.lim A := Rk.le_closure _ (Submodule.subset_span ⟨v, m, rfl⟩)

theorem lim_le {C} (c : Rk.Closed C) (h : ∀ v, (∀ q, v q ∈ A q) → p.vec v ∈ C) : p.lim A ≤ C :=
  c ((Rk.closure_left ..).trans (Rk.eq_zero (Submodule.span_le.2 (Set.image_subset_iff.2 h))))

theorem mono (l : ∀ q, A q ≤ B q) : p.lim A ≤ p.lim B := p.lim_le (p.closed B) fun _ m => p.mem fun q => l q (m q)

theorem Rk_top_img {α : Type} [Fintype α] (a : Matrix α α K) : Rk ⊤ (Mx.img a) + .ofReal (Mx.rk a) = Fintype.card α := by
  rw [← Mx.Rk_img, Rk.add_of_le le_top bot_le]; simp

theorem span_le {α : Type} [Fintype α] (w : α → ∀ q, V q) (h : ∀ᶠ q in tripleUltrafilter, Rk (.span Kᵐᵒᵖ (.range (w · q))) (B q) ≤ r) :
    Rk (.span K'ᵐᵒᵖ (.range (p.vec <| w ·))) (p.lim B) ≤ r := ENNReal.le_of_forall_pos_le_add fun ε z _ => by
  have ex (q : I) : ∃ a : Matrix α α K, Mx.img a ≤ (B q).comap (Free.comb (w · q)) ∧ Rk ((B q).comap (Free.comb (w · q))) (Mx.img a) ≤ ε := by
    obtain ⟨Z, l, fg, near⟩ := Rk.exists_fg_near (X := (B q).comap (Free.comb (C := K) (w · q))) (Rk.ne_top _ ⊥) (ε := ε) (mod_cast z.ne')
    obtain ⟨a, rfl⟩ := Mx.exists_eq_img fg
    exact ⟨a, l, by simpa using near.le⟩
  choose a sub near using ex
  have low : (Fintype.card α : ℝ≥0∞) ≤ r + ε + .ofReal (Mx.rk (limitMatrix a)) := ge_of_tendsto ((ENNReal.tendsto_ofReal (tendsto_limitMatrix a)).const_add _) <| h.mono fun q h => by
    rw [← Free.range_comb, Rk.range_left] at h
    grw [← Rk_top_img (a q), Rk.triangle _ ((B q).comap (Free.comb (w · q))), h, near]
  rw [← Rk_top_img ((limitMatrix a).map p.κ), Mx.rk_map (φ := p.κ) (norm_hom p.κ), ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top] at low
  rw [← Free.range_comb, Rk.range_left]
  refine (Rk.anti_right fun x m => ?_).trans low
  obtain ⟨c, rfl⟩ := Mx.mem_img.1 m
  have col (k) : ∑ i, op (p.κ (limitMatrix a i k)) • p.vec (w i) ∈ p.lim B := by
    classical
    simp only [limitMatrix, Matrix.of_apply, p.smul, ← map_sum]
    exact p.mem fun q => by simpa [Free.comb] using sub q (Mx.mem_img.2 ⟨Pi.single k 1, rfl⟩)
  rw [Submodule.mem_comap]
  convert Submodule.sum_mem _ fun k (_ : k ∈ Finset.univ) => (p.lim B).smul_mem (op (c k)) (col k) using 1
  simp only [Finset.smul_sum]; rw [Finset.sum_comm]; simp [Free.comb, Matrix.mulVec, dotProduct, Finset.sum_smul, mul_smul]

theorem los (h : ∀ᶠ q in tripleUltrafilter, Rk (A q) (B q) ≤ r) : Rk (p.lim A) (p.lim B) ≤ r := by
  classical
  rw [lim, Rk.closure_left]
  refine Rk.le_of_fg fun Z l fg => ?_
  obtain ⟨s, rfl⟩ := fg
  obtain ⟨t, sub, le⟩ := Submodule.subset_span_finite_of_subset_span (Submodule.span_le.1 l)
  choose w m e using fun x : t => sub x.2
  refine (Rk.mono_left (Submodule.span_le.2 (le.trans (Submodule.span_mono (t := .range (p.vec <| w ·)) fun x i => ⟨⟨x, i⟩, e _⟩)))).trans
    (p.span_le w (h.mono fun q => le_trans (Rk.mono_left ?_)))
  exact Submodule.span_le.2 (Set.range_subset_iff.2 (m · q))

theorem le_of_null (h : Tendsto (fun q => Rk (A q) (B q)) tripleUltrafilter (𝓝 0)) : p.lim A ≤ p.lim B :=
  p.closed B (bot_unique (le_of_forall_gt_imp_ge_of_dense fun _ z => p.los (h.eventually_le_const z)))

theorem Rk_sup (C) : Rk C (p.lim A ⊔ p.lim B) ≤ Rk C (p.lim fun q => A q ⊔ B q) := (Rk.closure_right ..).ge.trans <| Rk.anti_right <|
  p.lim_le (Rk.closed_closure _) fun w m => by
    choose a i b j e using fun q => Submodule.mem_sup.1 (m q)
    exact Rk.le_closure _ (Submodule.mem_sup.2 ⟨_, p.mem i, _, p.mem j, by rw [← map_add]; exact congrArg _ (funext e)⟩)

theorem Rk_bot (C) : Rk C (p.lim fun _ => ⊥) = Rk C ⊥ := (Rk.anti_right bot_le).antisymm <| (Rk.closure_right ..).ge.trans <| Rk.anti_right <|
  p.lim_le (Rk.closed_closure _) fun w m => by rw [show w = 0 from funext m, map_zero]; exact zero_mem _

theorem lim_top (h : Function.Surjective p.vec) : p.lim (fun _ => ⊤) = ⊤ := Submodule.eq_top_iff'.2 (h.forall.2 fun _ => p.mem fun _ => trivial)

theorem lim_closure : p.lim (fun q => Rk.closure (A q)) = p.lim A := (p.le_of_null (by simp)).antisymm (p.mono fun _ => Rk.le_closure _)

def Tracks (g : ∀ q, V q →ₗ[Kᵐᵒᵖ] V' q) (f : U →ₗ[K'ᵐᵒᵖ] U') : Prop := ∀ v, f (p.vec v) = p'.vec fun q => g q (v q)

structure IsWhole : Prop where
  values : Function.Surjective p.κ
  onto : Function.Surjective p.vec
  null {v} : p.vec v = 0 → Tendsto (fun q => Rk (Kᵐᵒᵖ ∙ v q) ⊥) tripleUltrafilter (𝓝 0)

theorem IsWhole.exists_vec {p : Limit K K' U V} (w : p.IsWhole) {x} (m : x ∈ Submodule.span K'ᵐᵒᵖ (p.vec '' {v | ∀ q, v q ∈ B q})) : x ∈ p.vec '' {v | ∀ q, v q ∈ B q} := by
  refine Submodule.span_induction (p := fun x _ => x ∈ p.vec '' {v | ∀ q, v q ∈ B q}) (fun _ => id) ⟨0, fun _ => zero_mem _, map_zero _⟩ ?_ ?_ m
  · rintro _ _ - - ⟨a, i, rfl⟩ ⟨b, j, rfl⟩; exact ⟨a + b, fun q => add_mem (i q) (j q), map_add ..⟩
  rintro c _ - ⟨a, i, rfl⟩
  obtain ⟨c, rfl⟩ := (op_surjective.comp (w.values.comp mk₃_surjective)) c
  exact ⟨_, fun q => (B q).smul_mem _ (i q), (p.smul ..).symm⟩

variable {p p'} {g : ∀ q, V q →ₗ[Kᵐᵒᵖ] V' q} {f : U →ₗ[K'ᵐᵒᵖ] U'} (h : p.Tracks p' g f)
include h

theorem Tracks.le {B} (l : ∀ q, A q ≤ (B q).comap (g q)) : p.lim A ≤ (p'.lim B).comap f :=
  p.lim_le ((p'.closed _).comap f) fun v m => Submodule.mem_comap.2 (h v ▸ p'.mem fun q => l q (m q))

theorem Tracks.map (A) : p'.lim (fun q => (A q).map (g q)) = Rk.closure ((p.lim A).map f) := le_antisymm (p'.lim_le (Rk.closed_closure _) fun w m => by
  choose v i e using m; exact Rk.le_closure _ ⟨_, p.mem i, by simp [h v, e]⟩)
  (p'.closed _ ((Rk.closure_left ..).trans (Rk.eq_zero (Submodule.map_le_iff_le_comap.2 (h.le fun _ => Submodule.le_comap_map ..)))))

theorem Tracks.range (onto : Function.Surjective p.vec) : p'.lim (fun q => (g q).range) = Rk.closure f.range := by simpa [p.lim_top onto] using h.map fun _ => ⊤

theorem Tracks.coker (a : Function.Surjective p.vec) (b : Function.Surjective p'.vec) (l : ∀ᶠ q in tripleUltrafilter, Rk ⊤ (g q).range ≤ r) : Rk ⊤ f.range ≤ r := by
  simpa only [h.range a, p'.lim_top b, Rk.closure_right] using p'.los l

theorem Tracks.comap (onto : Function.Surjective p.vec) (w : p'.IsWhole) (B) : (p'.lim B).comap f = p.lim fun q => (B q).comap (g q) := by
  refine le_antisymm ?_ (h.le fun _ => le_rfl)
  rw [lim, ← Rk.closure_comap]
  refine p.closed _ ((Rk.closure_left ..).trans (Rk.eq_zero (onto.forall.2 fun v m => ?_)))
  obtain ⟨b, i, e⟩ := w.exists_vec m
  refine p.le_of_null (A := fun q => Kᵐᵒᵖ ∙ v q) (squeeze (w.null (v := (fun q => g q (v q)) - b) (by rw [map_sub, ← h, e, sub_self])) fun q => ?_)
    (p.mem fun _ => Submodule.mem_span_singleton_self _)
  rw [← Rk.map_left, Submodule.map_span, Set.image_singleton]
  refine le_trans (Rk.mono_left ?_) ((Rk.sup_self _ (B q)).trans_le (Rk.anti_right bot_le))
  exact (Submodule.span_singleton_le_iff_mem ..).2 (Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, i q, sub_add_cancel ..⟩)

theorem Tracks.inf_ker (w : p.IsWhole) (w' : p'.IsWhole) (A) : p.lim A ⊓ f.ker ≤ p.lim fun q => A q ⊓ (g q).ker := by
  refine (inf_le_inf_left _ (Rk.le_closure _)).trans ((Rk.closure_inf ..).ge.trans (p.closed _ ((Rk.closure_left ..).trans (Rk.eq_zero fun x m => ?_))))
  obtain ⟨v, i, rfl⟩ := w.exists_vec m.1
  refine p.le_of_null (A := fun q => Kᵐᵒᵖ ∙ v q) (squeeze (w'.null ((h v).symm.trans m.2)) fun q => ?_) (p.mem fun _ => Submodule.mem_span_singleton_self _)
  grw [Rk.inf_le_add, Rk.eq_zero ((Submodule.span_singleton_le_iff_mem ..).2 (i q)), zero_add, ← Rk.map_bot, Submodule.map_span, Set.image_singleton]

end Limit
end

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : I → Y.Mod H} (L : Flat M) (a : Deg H)

abbrev rowLimit : Limit Y.C Y.flat.C (L.mod.obj a) fun q => (M q).obj a := ⟨.id _, L.lim a, fun _ _ => (L.lim_smul ..).symm⟩

theorem isWhole_rowLimit : (rowLimit L a).IsWhole := ⟨Function.surjective_id, L.lim_surjective, L.lim_eq_zero.1⟩

def next : Limit Y.C Y.flat.C ((Over.spread L.mod).obj a) fun q => (M q).obj a :=
  ⟨MulSemiringAction.toRingHom 𝔖 _ regroup, (unspread L.mod a).symm.toAddMonoidHom.comp (L.lim a), fun c v =>
    (unspread_smul L.mod (a := a) _ _).trans (.trans (congrArg (op · • L.lim a v) (inv_smul_smul regroup (mk₃ c))) (L.lim_smul c v).symm)⟩

theorem isWhole_next : (next L a).IsWhole := ⟨MulAction.surjective regroup, L.lim_surjective, L.lim_eq_zero.1⟩

end FormsAsCovers.Summit.Robustness.Covers
