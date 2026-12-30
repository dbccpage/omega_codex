import Gln.GaussianModel.Varieties.Descent.SplitKernel
import Gln.GaussianModel.Varieties.Descent.Convolution
import Gln.GaussianModel.Varieties.Descent.ConjugateTypes
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Filter
open GaussianFoundations (Site)
variable {R α : Type} [OpField R] [Algebra Qbar R] {S : Blocks} {n : ℕ → ℕ} {T T' : Set Site} {𝒰 : Ultrafilter ℕ}
local notation "𝕌" => UltraPower R 𝒰

theorem limRing_mono {s t : ℕ → Set R} (l : ∀ i, s i ⊆ t i) : limRing 𝒰 s ≤ limRing 𝒰 t :=
  limRing_le (fun i => .closure (t i)) (fun i => (l i).trans Subring.subset_closure) fun x m => ⟨x, Subring.mem_iInf.2 m, rfl⟩

theorem path_concat {α : Type*} (t : α → α → Submodule 𝕌 𝕌) (a l b c) : path t a (l ++ [b] ++ [c]) = path t a (l ++ [b]) ⊓ t b c := by
  induction l generalizing a <;> simp only [path, List.nil_append, List.cons_append, inf_assoc, top_inf_eq, inf_top_eq, *]

variable (𝒰) in
abbrev Model.diag (M M' : Model R S n) := ⨅ p : S.Spot, M.mark 𝒰 p.mark ⊔ M'.mark 𝒰 (p.dual 1)

namespace Middle
variable {a l : ℕ} (M : Middle R S n a (l + 1)) (𝒰)

abbrev stem (v : Model R S n) := (⨅ k, (M.nth k).deg 𝒰 fun _ => (a + a : ℕ)) ⊓ path (Model.diag 𝒰) v (.ofFn M.nth)
abbrev chain (v w : Model R S n) := M.stem 𝒰 v ⊓ (M.nth (.last l)).diag 𝒰 w

theorem chain_eq (v w) : M.chain 𝒰 v w = (⨅ k, (M.nth k).deg 𝒰 fun _ => (a + a : ℕ)) ⊓ path (Model.diag 𝒰) v (.ofFn M.nth ++ [w]) := by
  rw [chain, stem, List.ofFn_succ_last, path_concat, inf_assoc]

theorem countable : M.sites.Countable := (Set.countable_iUnion fun _ => M.base.countable.image _).union (Set.countable_range _)
theorem subset (k) : (M.nth k).sites ⊆ M.sites := fun _ m => .inl (Set.mem_iUnion_of_mem k m)
end Middle

variable [Nonempty S.ι]

namespace Window
variable (v w : Window R S n)

variable (𝒰 T) in
def actions : Subring 𝕌 := limRing 𝒰 (v.forms · ∪ lying R T) ⊔ .closure (v.var 𝒰).ops

theorem actions_lies : v.actions T 𝒰 ≤ lying 𝕌 (v.sites ∪ T) := sup_le (limRing_le (fun _ => lying R (v.sites ∪ T))
  (by rintro i _ (⟨_, _, _, rfl⟩ | l); exacts [v.lies_op.mono Set.subset_union_left, Lies.mono l Set.subset_union_right]) fun _ => UltraPower.lies_mk _)
  (Subring.closure_le.2 fun o m => (v.lies_ops o m).mono Set.subset_union_left)

theorem actions_keep (d : Disjoint v.sites T) (m) : v.actions T 𝒰 ≤ keeping (v.mark 𝒰 m) := sup_le (limRing_le _ (fun i => by
  rintro _ (⟨_, _, _, rfl⟩ | l); exacts [v.keeps_mark fun _ => Ideal.mul_mem_right _ _, Real.keeps_cond _ (Lies.mono l d.subset_compl_left)]) fun _ => keeps_lim)
    (Subring.closure_le.2 (v.ops_keep m))

variable (𝒰 T) in
def pairForms : Subring 𝕌 := limRing 𝒰 (v.forms · ∪ lying R (w.sites ∪ T)) ⊓ limRing 𝒰 (w.forms · ∪ lying R (v.sites ∪ T))

variable (𝒰 T) in
def pairRing : Subring 𝕌 := .closure (v.pairForms T 𝒰 w ∪ ((v.var 𝒰).ops ∪ (w.var 𝒰).ops))

theorem pairRing_comm : v.pairRing T 𝒰 w = w.pairRing T 𝒰 v := by rw [pairRing, pairForms, inf_comm, Set.union_comm (v.var 𝒰).ops]; rfl
theorem ops_subset : (v.var 𝒰).ops ⊆ v.actions T 𝒰 := fun _ m => le_sup_right (α := Subring _) (Subring.subset_closure m)

theorem pairRing_le (l : w.sites ∪ T ⊆ T') : v.pairRing T 𝒰 w ≤ v.actions T' 𝒰 := Subring.closure_le.2 <| Set.union_subset
  (fun _ m => le_sup_left (α := Subring _) (limRing_mono (fun _ => Set.union_subset_union_right _ fun _ k => by exact Lies.mono k l) m.1)) <|
    Set.union_subset v.ops_subset <| by
  rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩) <;>
    exact le_sup_left (α := Subring _) ⟨_, Subring.mem_iInf.2 fun i => Subring.subset_closure (.inr (by exact w.lies_op.mono (Set.subset_union_left.trans l))), rfl⟩

theorem commute_forms (a : Disjoint v.sites T) (b : Disjoint v.sites T') (d : Disjoint T T') :
    ∀ x ∈ limRing 𝒰 (v.forms · ∪ lying R T), ∀ y ∈ limRing 𝒰 (v.forms · ∪ lying R T'), Commute x y := commute_limRing <| by
  rintro i _ (⟨_, _, m, rfl⟩ | l) _ (⟨_, _, m', rfl⟩ | l')
  exacts [by rw [commute_iff_eq, ← v.form_mul m m', mul_comm, v.form_mul m' m], commute_lies v.lies_op l' b, commute_lies l v.lies_op a.symm, commute_lies l l' d]
end Window

variable {κ : Type} [Fintype κ]

variable (𝒰) in
structure Core (C : ℕ) (v : Window R S n) (T : Set Site) (w : Window R S n) (f g : κ → 𝕌) : Prop where
  disjoint : Disjoint v.sites w.sites
  link : Link C (v.var 𝒰) (w.var 𝒰) (v.pairRing T 𝒰 w) f g
  mem (k) : g k ∈ v.pairForms T 𝒰 w

namespace Core
variable {C : ℕ} {u v w : Window R S n} {f g : κ → UltraPower R 𝒰} (h : Core 𝒰 C v T w f g)
include h

theorem symm : Core 𝒰 C w T v f g :=
  ⟨h.1.symm, v.pairRing_comm w ▸ h.link.symm fun i j => commute_lies (v.lies_ops _ (.inl ⟨i, rfl⟩)) (w.lies_ops _ (.inl ⟨j, rfl⟩)) h.1, fun k => And.symm (h.mem k)⟩

theorem lies (k) : Lies (v.sites ∪ (w.sites ∪ T)) (g k) := v.actions_lies (le_sup_left (α := Subring _) (h.mem k).1)

theorem keeps {N : Type} [OpField N] {B} {β : 𝕌 →+ N} (hom : HomOn B β) (a : v.pairRing T 𝒰 w ≤ B) (b : v.pairRing T' 𝒰 u ≤ B) (dv : Disjoint v.sites T)
    (du : Disjoint (u.sites ∪ T') (v.sites ∪ (w.sites ∪ T))) {x} (m : x ∈ v.pairRing T' 𝒰 u) : β x ∈ keeping (kernel (β <| g ·)) := (hom.mono b).mem (fun x m => by
  have f (c : ∀ k, Commute x (g k)) : β x ∈ keeping (kernel (β <| g ·)) := fun _ z => mem_kernel.2 fun k => by
    rw [(hom.commute (b (Subring.subset_closure m)) (a (h.link.right k)) (c k)).right_comm, mem_kernel.1 z, zero_mul]
  obtain m | m | m := m
  · exact f fun k => v.commute_forms (du.mono_right Set.subset_union_left).symm (h.1.union_right dv) (du.mono_right Set.subset_union_right) _ m.1 _ (h.mem k).1
  · exact (h.link.map (hom.mono a)).ops_keep ((Var.ops_map ..).superset ⟨x, m, rfl⟩)
  · exact f fun k => commute_lies (u.lies_ops _ m) (h.lies k) (du.mono_left Set.subset_union_left)) m
end Core

variable (𝒰) in
structure GivesSmoothingKernel {a l : ℕ} (C : ℕ) (v : Window R S n) (M : Middle R S n a (l + 1)) (w : Window R S n) (f g : κ → 𝕌) : Prop extends Core 𝒰 C v M.sites w f g where
  between {s t} : s ∈ Finset.Icc (0 : ℤ) v.L → t ∈ Finset.Icc (0 : ℤ) w.L → (v.var 𝒰).deg s ⊓ (w.var 𝒰).deg t ⊓ M.chain 𝒰 v.1 w.1 ≤ kernel g ∧
    ∀ k, f k * ((v.var 𝒰).e s * (w.var 𝒰).e t) ∈ (v.var 𝒰).deg s ⊓ (w.var 𝒰).deg t ⊓ M.chain 𝒰 v.1 w.1

variable (R S) in
structure Smoother where
  (a l C size : ℕ)
  thick {n : ℕ → ℕ} (_ : ∀ i, 0 < n i) (𝒰 : Ultrafilter ℕ) (M M' : Model R S n) (x y : S.ι → ℝ) : (∀ k, a ≤ x k) → (∀ k, a ≤ y k) → M.Has x → M'.Has y → Disjoint M.sites M'.sites →
    M.deg 𝒰 x ⊓ M'.deg 𝒰 y ⊓ lim 𝒰 (M.thickAt M' ·) = M.deg 𝒰 x ⊓ M'.deg 𝒰 y ⊓ M.diag 𝒰 M'
  out {n : ℕ → ℕ} (𝒰 : Ultrafilter ℕ) (v : Window R S n) (M : Middle R S n a (l + 1)) (w : Window R S n) : Disjoint v.sites w.sites → Disjoint v.sites M.sites → Disjoint w.sites M.sites →
    (∀ k, a ≤ v.a k) → (∀ k, a ≤ w.a k) → ∃ f g : Option (Fin size) → _, GivesSmoothingKernel 𝒰 C v M w f g

set_option maxHeartbeats 800000 in
variable (R S) in
theorem exists_smoother : ∀ᶠ a in atTop, ∃ K : Smoother R S, K.a = a := by
  filter_upwards [exists_splittingAt R S, eventually_thick R S] with a h thick
  obtain ⟨l, c, e, C, deg, h⟩ := ((tendsto_add_atTop_nat 1).eventually h).exists
  refine ⟨⟨a, l, ((S.prod S).width + 1) * c + e + room (Fin (S.width + 1)) (Fin ((S.prod S).width + 1)) + Fintype.card (Fin (S.width + 1)), C, thick, fun {n} 𝒰 v M w d dv dw lv lw => ?_⟩, rfl⟩
  choose f g sp ker im using h v w M d dv dw
  choose p q mem eq using (sp · |>.5)
  have forms {k} {o : ℕ → R} (m : ∀ i, o i ∈ v.opsAt M.sites w i k) :
      .mk 𝒰 o ∈ limRing 𝒰 (v.forms · ∪ lying R (w.sites ∪ M.sites)) ∧ .mk 𝒰 o ∈ limRing 𝒰 (w.forms · ∪ lying R (v.sites ∪ M.sites)) := by
    have l (v : Window R S n) i : v.forms i ⊆ lying R (v.sites ∪ M.sites) := by rintro _ ⟨_, _, _, rfl⟩; exact v.lies_op.mono Set.subset_union_left
    constructor <;> refine ⟨o, Subring.mem_iInf.2 fun i => Subring.closure_mono ?_ (m i).1, rfl⟩ <;> rintro x ((m | m) | m)
    exacts [.inl m, .inr (l w i m), .inr (Lies.mono m Set.subset_union_right), .inr (l v i m), .inl m, .inr (Lies.mono m Set.subset_union_right)]
  have ops {k} {o : ℕ → R} (m : ∀ i, o i ∈ v.opsAt M.sites w i k) : .mk 𝒰 o ∈ v.pairRing M.sites 𝒰 w ∧
      (v.var 𝒰).HasDeg k (.mk 𝒰 o) ∧ (w.var 𝒰).HasDeg k (.mk 𝒰 o) :=
    ⟨Subring.subset_closure (.inl (forms m)), Var.hasDeg_lim (m · |>.2.1), Var.hasDeg_lim (m · |>.2.2)⟩
  refine ⟨fun k => .mk 𝒰 (f · k), fun k => .mk 𝒰 (g · k), ⟨d, ⟨⟨v.valid, w.valid⟩, Set.union_subset_iff.1 (Set.subset_union_right.trans Subring.subset_closure), _, segre S, c, e,
    fun a b => ((exists_segre S).choose_spec.2 a b).imp fun j e => by simp only [Window.var, Var.lim, Var.map, Window.varAt, axis, Blocks.axes, segre, e, and_self], le_rfl,
    fun j => map_mul (UltraPower.mk (F := R) 𝒰) .. ▸ ops (sp · |>.1 j), fun k => ops (sp · |>.2 k), fun j k => (map_mul ..).symm.trans ((congrArg _ (funext (sp · |>.3 j k))).trans (map_zero _)),
    deg, fun k => ops (sp · |>.4 k), fun j => ⟨_, _, fun k => ⟨ops (mem · j k |>.1), ops (mem · j k |>.2)⟩, ?_⟩⟩, fun k => forms (sp · |>.4 k)⟩, fun {s t} ms mt => ?_⟩
  · simp only [Window.var, Var.lim, Var.map, ← map_mul, ← map_sum, ← map_add, ← map_pow]; exact congrArg _ (funext fun i => by simpa using eq i j)
  have same : (v.var 𝒰).deg s ⊓ (w.var 𝒰).deg t ⊓ M.chain 𝒰 v.1 w.1 = (v.var 𝒰).deg s ⊓ (w.var 𝒰).deg t ⊓ lim 𝒰 (M.chainAt v.1 w.1) := by
    have top k i : R ∙ ((M.nth k).real i).top = (M.nth k).degAt (fun _ => (a + a : ℕ)) i := left_eq_inf.2 fun _ _ => (Real.mem_cond _).2 fun _ => (M.Γ_eq i).le (Real.slice_mem _)
    rw [M.chain_eq, lim_inf, lim_iInf, lim_path 𝒰 fun i => (Model.thickAt · · i), v.deg_eq ms, w.deg_eq mt]
    simp only [top]
    refine Submodule.ext fun x => and_congr_right fun ends => and_congr_right fun mid => ?_
    have all : ∀ N ∈ v.1 :: (List.ofFn M.nth ++ [w.1]), ∃ y : S.ι → ℝ, (∀ k, a ≤ y k) ∧ N.Has y ∧ x ∈ N.deg 𝒰 y :=
      List.forall_mem_cons.2 ⟨⟨_, fun k => le_add_of_le_of_nonneg (lv k) (mod_cast (Finset.mem_Icc.1 ms).1), v.has ms, ends.1⟩, List.forall_mem_append.2
        ⟨List.forall_mem_ofFn_iff.2 fun k => ⟨_, by simp, fun i => (M.Γ_eq i).ge, (Submodule.mem_iInf _).1 mid k⟩,
          List.forall_mem_singleton.2 ⟨_, fun k => le_add_of_le_of_nonneg (lw k) (mod_cast (Finset.mem_Icc.1 mt).1), w.has mt, ends.2⟩⟩⟩
    have dis : (v.1 :: (List.ofFn M.nth ++ [w.1])).Pairwise (Disjoint ·.sites ·.sites) := .cons (List.forall_mem_append.2 ⟨List.forall_mem_ofFn_iff.2 (dv.mono_right <| M.subset ·), by simpa⟩)
      (List.pairwise_append.2 ⟨List.pairwise_ofFn.2 fun _ _ l => M.disjoint l.ne, by simp, List.forall_mem_ofFn_iff.2 fun k => List.forall_mem_singleton.2 (dw.mono_right (M.subset k)).symm⟩)
    generalize List.ofFn M.nth ++ [w.1] = L, v.1 = N at all dis
    induction L generalizing N with
    | nil => rfl
    | cons N' L ih =>
      obtain ⟨y, ly, hy, my⟩ := all N (by simp)
      obtain ⟨z, lz, hz, mz⟩ := all N' (by simp)
      exact and_congr (and_congr_right_iff.1 (SetLike.ext_iff.1 (thick v.n_pos 𝒰 N N' y z ly lz hy hz (List.rel_of_pairwise_cons dis (by simp))) x) ⟨my, mz⟩).symm
        (ih N' (fun _ m => all _ (.tail _ m)) dis.of_cons)
  rw [same]
  constructor
  · rw [v.deg_eq ms, w.deg_eq mt, ← lim_inf, ← lim_inf]
    exact (lim_mono fun i => (inf_le_inf_right _ (inf_le_inf inf_le_left inf_le_left)).trans (ker i)).trans (by simp only [kernel, lim_iInf, lim_pre, lim_bot, le_rfl])
  refine fun k => ⟨Ideal.mul_mem_left _ _ ((v.valid.projects s).inf (w.valid.projects t) (commute_lies (v.lies_ops _ (.inr ⟨s, rfl⟩)) (w.lies_ops _ (.inr ⟨t, rfl⟩)) d)).mem, ?_⟩
  simp only [Window.var, Var.lim, Var.map, ← map_mul, lim]
  refine Ideal.mem_map_of_mem _ fun i => ?_
  obtain ⟨s, rfl⟩ := add_right_surjective (e : ℤ) s
  obtain ⟨t, rfl⟩ := add_right_surjective (e : ℤ) t
  have := im i s t k ms mt
  rwa [mul_assoc, ((sp i).2 k).2.2.1, ← mul_assoc, ((sp i).2 k).2.1.1, mul_assoc] at this
end GaussianVarieties.Descent
