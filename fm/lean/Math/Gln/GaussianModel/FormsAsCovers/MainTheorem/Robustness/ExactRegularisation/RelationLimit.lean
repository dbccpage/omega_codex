import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.ProductAtLevel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.RelationInLimit

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety RamanujanBound Filter Topology Transport Submodule
open Grand.Limit (Divisors IsConvex)
open Covers (Limit total Respects)
open Summit.Model.Over (Flat AreUniformlyThick mul fn_mem_wideSec)

local notation "I" => ℕ × ℕ × ℕ

section
variable {K K' ι : Type} [OpField K] [OpField K'] [Fintype ι] {V : I → ι → Type} [∀ q i, AddCommGroup (V q i)] [∀ q i, Module Kᵐᵒᵖ (V q i)] {U : ι → Type} [∀ i, AddCommGroup (U i)]
  [∀ i, Module K'ᵐᵒᵖ (U i)] (p : ∀ i, Limit K K' (U i) (V · i))

def piLimit (κ : Covers.Next K →+* K') (e : ∀ i, (p i).κ = κ) : Limit K K' (∀ i, U i) fun q => ∀ i, V q i :=
  ⟨κ, .mk' (fun v i => (p i).vec (v · i)) fun _ _ => funext fun i => map_add (p i).vec .., fun c v => funext fun i => e i ▸ (p i).smul c (v · i)⟩

variable {p} {κ : Covers.Next K →+* K'} {e : ∀ i, (p i).κ = κ}

theorem isWhole_pi (onto : Function.Surjective κ) (w : ∀ i, (p i).IsWhole) : (piLimit p κ e).IsWhole := by
  classical
  refine ⟨onto, fun u => ?_, fun {v} z => Covers.squeeze (g := fun q => ∑ i, Rk (Kᵐᵒᵖ ∙ v q i) ⊥) (by simpa using tendsto_finsetSum .univ fun i _ => (w i).null (congrFun z i)) fun q => ?_⟩
  · choose v h using fun i => (w i).onto (u i); exact ⟨fun q i => v i q, funext h⟩
  refine ((Rk.iSup_le_sum (fun i => (Kᵐᵒᵖ ∙ v q i).map (.single _ (V q) i)) ⊥).trans (Finset.sum_le_sum fun i _ => (Rk.map_left ..).trans_le (Rk.anti_right bot_le))).trans'
    (Rk.mono_left ((span_singleton_le_iff_mem ..).2 (Set.mem_of_eq_of_mem (Finset.univ_sum_single _).symm (sum_mem fun i _ => mem_iSup_of_mem i ⟨_, mem_span_singleton_self _, rfl⟩))))

theorem isoDefect_lim_le {R : ∀ q, Submodule Kᵐᵒᵖ (∀ i, V q i)} {i x} (w : (piLimit p κ e).IsWhole) (onto : Function.Surjective (p i).vec) (le : ∀ q, projectionDefect Rk i (R q) ≤ x) :
    projectionDefect Rk i ((piLimit p κ e).lim R) ≤ 2 * x := by
  classical
  rw [two_mul]
  refine add_le_add (((p i).los (.of_forall fun q => le_self_add.trans (le q))).trans' ?_) (((piLimit p κ e).los (.of_forall fun q => le_add_self.trans (le q))).trans' ?_)
  · rw [(p i).lim_top onto, Limit.Tracks.map (p := piLimit p κ e) (g := fun q => .proj (φ := V q) i) (f := .proj i) fun _ => rfl, Rk.closure_right]
  have t : (piLimit p κ e).Tracks (piLimit p κ e) (fun _ => .piMap fun j => if j = i then 0 else .id) (.piMap fun j => if j = i then 0 else .id) :=
    fun v => funext fun j => by by_cases h : j = i <;> simp [piLimit, h]; exact (_root_.map_zero _).symm
  rw [Limit.Rk_bot]
  refine Rk.mono_left fun v m => ?_
  have k : LinearMap.piMap (R := K'ᵐᵒᵖ) (φ := U) (fun j => if j = i then 0 else .id) v = v := funext fun j => by obtain rfl | h := eq_or_ne j i <;> simp_all
  exact k ▸ t.le (B := fun q => R q ⊓ (LinearMap.proj i).ker) (fun q _ m => ⟨m, by simp⟩) ((t.comap w.onto w R).le (mem_comap.2 (k.symm ▸ m.1)))
end

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [NeZero d] [Fintype ι] {M : I → ι → Y.Mod H} (L : ∀ i, Flat (M · i))

def ultra : Covers.Ultra (total <| M ·) fun a => ∀ i, (L i).mod.obj a where
  l a := piLimit (fun i => Covers.rowLimit (L i) a) (.id _) fun _ => rfl
  whole a := isWhole_pi Function.surjective_id fun i => Covers.isWhole_rowLimit (L i) a
  finite q a := by
    have := Rk.pi (fun i => (⊤ : Submodule Y.Cᵐᵒᵖ ((M q i).obj a))) fun _ => ⊥
    rw [pi_top, pi_univ_bot] at this; exact this.trans_ne (ENNReal.sum_ne_top.2 fun i _ => (L i).finite q a)
  act a b s := .piMap fun i => (Covers.ultraFlat (L i)).act a b s
  comp m n := congrArg LinearMap.piMap (funext fun i => (Covers.ultraFlat (L i)).comp m n)
  tracks m n v := by simp only [mul_total]; exact funext fun i => (Covers.ultraFlat (L i)).tracks m n (v · i)

theorem areThick_total (t : ∀ i, AreUniformlyThick tripleUltrafilter.1 (M · i)) : AreUniformlyThick tripleUltrafilter.1 (total <| M ·) := fun a ε pos => by
  obtain ⟨η, z, small⟩ := exists_pos_mul_lt pos (Fintype.card ι)
  choose δ z h using fun i => t i a η z
  obtain ⟨x, z, le⟩ := (eventually_all.2 fun i => eventually_le_nhds (z i)).exists_gt
  refine ⟨x, z, (eventually_all.2 h).mono fun q h θ m s n r => ?_⟩
  have k := Finset.univ.le_sum_of_subadditive (ι := ι) ENNReal.toReal le_rfl fun _ _ => ENNReal.toReal_add_le
  have e := gauge_piMap (R := Y.Cᵐᵒᵖ) fun i => (mul (M q i) (a - θ • (convex P).polar H) a s).hom
  rw [Summit.Model.Over.loss, mul_total]
  exact (add_le_add ((congrArg ENNReal.toReal e.1).trans_le (k _)) ((congrArg ENNReal.toReal e.2).trans_le (k _))).trans (Finset.sum_add_distrib.ge.trans
    ((Finset.sum_le_sum fun i _ => h i θ ⟨m.1, m.2.trans (le i)⟩ s n (by linarith [le i])).trans (by simpa using small.le)))

theorem respects_lim {p a b θ θ' δ f} (big : X.IsBig H) (thick : ∀ i, AreUniformlyThick tripleUltrafilter.1 (M · i)) (am : IsAmple (Y.all.rich H) p) {R : ∀ q, Rel (M q)}
    (h : ∀ q, Respects (N := total (M q)) p (R q) θ δ a b f) (lt : θ' < θ) : Respects (N := total (L · |>.mod)) p (fun a => ((ultra L).l a).lim (R · a)) θ' δ a b f := fun e σ q r => by
  have eq {a b : Deg H} {s} (m : s ∈ Y.flat.all.sec ↑(b - a)) : (mul (total (L · |>.mod)) a b s).hom = (ultra L).act a b (Y.flat.fn s) :=
    (mul_total s).trans (congrArg LinearMap.piMap (funext fun i => congrArg (·.hom) ((Y.flatMap H).res_act (L i).wide m)))
  have x : σ ∈ Y.flat.all.sec ↑(a - (a - e)) := by rw [sub_sub_cancel]; exact r.den
  have y : q ∈ Y.flat.all.sec ↑(b - (a - e)) := by rw [← sub_add]; exact r.num
  rw [eq x, eq y]
  exact (ultra L).respects big (areThick_total thick) am (.of_forall h) lt (Covers.Cvx.of r.convex).congr (Covers.Cvx.of r.narrow).congr (fn_mem_wideSec x) (fn_mem_wideSec y) r.rank r.near

end FormsAsCovers.Summit.Robustness.Exact
