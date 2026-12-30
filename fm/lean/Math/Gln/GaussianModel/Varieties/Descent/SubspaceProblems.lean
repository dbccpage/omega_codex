import Gln.GaussianModel.Varieties.Descent.RegularSmoothing
import Gln.GaussianModel.Varieties.Product.Main
import Gln.GaussianModel.Varieties.CycleClasses.Reindex
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent
open GaussianFoundations (Site)
open RamanujanBound (IsHard)
variable {F R N J α : Type} [OpField F] [OpField R] [OpField N] {S S' : Blocks} {T T' : Set Site}

theorem mem_sup_inf {D M Y : Submodule N N} [Module.Finite N D] [Module.Finite N M] [Module.Finite N Y] (a : Y ⫫ D) (b : Y ⫫ M) {x} (m : x ∈ D) : x ∈ D ⊓ M ⊔ Y ↔ x ∈ M ⊔ Y := by
  obtain ⟨o, p, d⟩ := exists_projects_apart (apart_prod.2 ⟨a, b⟩)
  refine ⟨(sup_le_sup_right (α := Submodule N N) inf_le_right Y ·), fun h => Submodule.mem_sup.2
    ⟨x - x * o, ⟨sub_mem m (keeps_apart (apart_prod.1 d).1.symm x m), ?_⟩, _, Y.smul_mem x p.mem, sub_add_cancel ..⟩⟩
  obtain ⟨y, a, z, b, rfl⟩ := Submodule.mem_sup.1 h
  simpa [add_mul, p.mul b] using sub_mem a (keeps_apart (apart_prod.1 d).2.symm y a)

theorem iInf_two (X : Fin 2 → Submodule N N) : ⨅ k, X k = X 0 ⊓ X 1 := eq_of_forall_le_iff (by simp)

theorem lies_elim [Countable J] {m m' : J → Submodule N N} (a : Lies T m) (b : Lies T m') : Lies T (Sum.elim m m') := lies_pi.2 (Sum.rec a.apply b.apply)

instance instFiniteSubtypeMemSubmoduleElim (m m' : J → Submodule N N) [a : ∀ j, Module.Finite N (m j)] [b : ∀ j, Module.Finite N (m' j)] : ∀ j, Module.Finite N ↥(Sum.elim m m' j) := Sum.rec a b

theorem pre_eq_sup {M : Submodule N N} [Module.Finite N M] {f : N} (h : M ⫫ f) : pre M f = pre ⊥ f ⊔ M := by
  obtain ⟨o, p, d⟩ := exists_projects_apart h
  exact le_antisymm (fun x m => Submodule.mem_sup.2 ⟨x - x * o, by simp [sub_mul, d.commute.right_comm, p.mul (mem_pre.1 m)], _, M.smul_mem x p.mem, sub_add_cancel ..⟩)
    (sup_le (Submodule.comap_mono bot_le) (keeps_apart h))

abbrev meet (mark : S.Mark → Submodule N N) (φ : F → N) (W : Problem S F Unit) := ⨅ c : W, pre (mark c.1.1) (φ (c.1.2 ()))

omit [OpField F] in
theorem mem_meet {mark : S.Mark → Submodule N N} {φ : F → N} {W x} : x ∈ meet mark φ W ↔ ∀ c ∈ W, x * φ (c.2 ()) ∈ mark c.1 := by
  simp only [Submodule.mem_iInf, mem_pre, Subtype.forall]

omit [OpField F] in
theorem meet_map {mark : S.Mark → Submodule N N} {φ : F → N} {ψ : α → F} {W : Problem S α Unit} : meet mark φ (W.map ψ) = meet mark (φ <| ψ ·) W := by
  ext; rw [mem_meet, mem_meet]; exact Set.forall_mem_image

abbrev mark₂ (m : S.Mark → Submodule N N) (m' : S'.Mark → Submodule N N) (c : (S.prod S').Mark) := m (c <| .inl ·) ⊔ m' (c <| .inr ·)
abbrev problem (μ : J → S.Mark) (f : J → F) : Problem S F Unit := .range fun j => (μ j, fun _ => f j)

theorem liesOn_problem {μ : J → S.Mark} {f : J → F} (l : Lies T f) : (problem μ f).LiesOn T := Set.forall_mem_range.2 fun j _ => l.apply j

variable [Algebra Qbar F] [Algebra Qbar R] (γ : Germs F R)
local notation "𝕌" => UltraPower R γ.filter

def Port (T : Set Site) (C : ℕ) (b : S.ι → ℝ) (D : Submodule 𝕌 𝕌) (mark : S.Mark → Submodule 𝕌 𝕌) : Prop :=
  ∃ M : Model R S γ.n, M.Has b ∧ M.sites = T ∧ M.C = C ∧ M.deg _ b = D ∧ M.mark _ = mark

namespace Port
variable {γ} {C C' : ℕ} {b : S.ι → ℝ} {b' : S'.ι → ℝ} {D D' Y : Submodule (UltraPower R γ.filter) (UltraPower R γ.filter)}
  {mark : S.Mark → Submodule (UltraPower R γ.filter) (UltraPower R γ.filter)} {mark' : S'.Mark → Submodule (UltraPower R γ.filter) (UltraPower R γ.filter)} (h : Port γ T C b D mark)
include h

theorem countable : T.Countable := by obtain ⟨M, -, rfl, -⟩ := h; exact M.countable
theorem finite : Module.Finite 𝕌 D ∧ ∀ c, Module.Finite 𝕌 (mark c) := by obtain ⟨M, -, -, -, rfl, rfl⟩ := h; exact ⟨inferInstance, inferInstance⟩
theorem lies : Lies T D ∧ ∀ c, Lies T (mark c) := by obtain ⟨M, -, rfl, -, rfl, rfl⟩ := h; exact ⟨(M.lies_deg _).apply _, (M.lies_mark _).apply⟩

theorem dim {W} (l : Problem.LiesOn W Tᶜ) : γ.dim W b = C * rdim 𝕌 ↥(D ⊓ meet mark γ.emb W) := by obtain ⟨M, h, rfl, rfl, rfl, rfl⟩ := h; exact M.dim_eq l h

theorem prod (k : Port γ T' C' b' D' mark') (d : Disjoint T T') : Port (S := S.prod S') γ (T ∪ T') (C * C') (Sum.elim b b') (D ⊓ D') (mark₂ mark mark') := by
  obtain ⟨M, h, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨M', k, rfl, rfl, rfl, rfl⟩ := k
  exact ⟨M.prod M' d, M.has_prod M' d h k, rfl, rfl, M.deg_prod .., funext (M.mark_prod M' d)⟩

theorem zero [Module.Finite 𝕌 Y] (l : Lies Tᶜ Y) {x} (m : x ∈ D) : x ∈ Y ⊔ mark .zero ↔ x ∈ Y := by
  have := h.finite.1; have := h.finite.2
  rw [sup_comm, ← mem_sup_inf (l.apart h.lies.1 disjoint_compl_left) (l.apart (h.lies.2 _) disjoint_compl_left) m, show D ⊓ _ = ⊥ from ?_, bot_sup_eq]
  obtain ⟨M, -, -, -, rfl, rfl⟩ := h
  rw [← lim_inf, eq_bot_iff, ← lim_bot]
  exact lim_mono fun i x m => (Real.vector_eq_zero _ m.1.1).1 (by simpa [Real.cond_eq, markSpace, Blocks.Mark.map_zero (γ.un_pos_blocks S i)] using m.2)

theorem beside (k : Port γ T' C' b' D' mark') (d : Disjoint T T') {μ : J → S.Mark} {μ' : α → S'.Mark} {m : J ⊕ α → Submodule 𝕌 𝕌} [∀ j, Module.Finite 𝕌 (m j)] (l : Lies (T ∪ T')ᶜ m) :
    D ⊓ D' ⊓ ⨅ j, m j ⊔ mark₂ mark mark' (Sum.elim (μ · |>.inl S') (μ' · |>.inr S) j) = (D ⊓ ⨅ j, m (.inl j) ⊔ mark (μ j)) ⊓ (D' ⊓ ⨅ j, m (.inr j) ⊔ mark' (μ' j)) := by
  have := h.finite.2; have := k.finite.2
  rw [inf_inf_inf_comm D (iInf _), iInf_sum]
  refine Submodule.ext fun x => and_congr_right fun o => and_congr ?_ ?_ <;> simp only [SetLike.mem_coe, Submodule.mem_iInf] <;> refine forall_congr' fun j => ?_
  · rw [← sup_assoc]; exact k.zero (lies_sup ((l.apply _).mono (by grind)) ((h.lies.2 _).mono d.subset_compl_right)) o.2
  · rw [← sup_assoc, sup_right_comm]; exact h.zero (lies_sup ((l.apply _).mono (by grind)) ((k.lies.2 _).mono d.subset_compl_left)) o.1

omit h in
theorem square {T : Fin 4 → Set Site} {b : ℝ} {D mark} (h : ∀ k, Port (S := S) γ (T k) C (fun _ => b) ((D : Fin 4 → _) k) ((mark : Fin 4 → _) k))
    (d : Pairwise fun k l => Disjoint (T k) (T l)) {N N' W W' : Problem (S.prod S) F Unit} (l : ∀ V ∈ [N, N', W, W'], V.LiesOn (⋃ k, T k)ᶜ) :
    γ.dim (N.square N' W W') (fun _ => b) = C ^ 4 * rdim 𝕌 ↥(D 0 ⊓ D 1 ⊓ meet (mark₂ (mark 0) (mark 1)) γ.emb N ⊓ (D 2 ⊓ D 3 ⊓ meet (mark₂ (mark 2) (mark 3)) γ.emb N') ⊓
      (meet (mark₂ (mark 0) (mark 2)) γ.emb W ⊓ meet (mark₂ (mark 1) (mark 3)) γ.emb W')) := by
  have := (h · |>.finite.1); have := (h · |>.finite.2)
  have sub := Set.subset_iUnion T
  simp only [List.forall_mem_cons] at l
  have eq := (((h 0).prod (h 1) (d (by decide))).prod ((h 2).prod (h 3) (d (by decide)))
    (.union_left (.union_right (d (by decide)) (d (by decide))) (.union_right (d (by decide)) (d (by decide))))).dim (W := N.square N' W W') fun c m a =>
      Lies.mono (S := (⋃ k, T k)ᶜ) (by obtain ((⟨c, m, rfl⟩ | ⟨c, m, rfl⟩) | ⟨c, m, rfl⟩) | ⟨c, m, rfl⟩ := m; exacts [l.1 c m a, l.2.1 c m a, l.2.2.1 c m a, l.2.2.2.1 c m a])
        (Set.compl_subset_compl.2 (by simp only [Set.union_subset_iff, sub, and_self]))
  simp only [Sum.elim_lam_const_lam_const] at eq
  refine eq.trans (congrArg₂ (fun c (X : Submodule 𝕌 𝕌) => c * rdim 𝕌 X) (by push_cast; ring) ?_)
  rw [inf_inf_inf_comm (D 0 ⊓ D 1) (meet ..), inf_assoc (_ ⊓ (D 2 ⊓ D 3))]
  refine Submodule.ext fun x => and_congr_right fun m => ?_
  replace m k : x ∈ D k := by fin_cases k; exacts [m.1.1, m.1.2, m.2.1, m.2.2]
  have drop {V : Problem (S.prod S) F Unit} (l : V.LiesOn (⋃ k, T k)ᶜ) (i j p q) (n : i ≠ p ∧ j ≠ p ∧ i ≠ q ∧ j ≠ q ∧ p ≠ q) {Z : (S.prod S).Mark → Submodule 𝕌 𝕌}
      (e : ∀ c, Z c = mark₂ (mark i) (mark j) c ⊔ mark p .zero ⊔ mark q .zero) : (∀ c ∈ V, x * γ.emb (c.2 ()) ∈ Z c.1) ↔ x ∈ meet (mark₂ (mark i) (mark j)) γ.emb V :=
    have o {i p} (n : i ≠ p) c := ((h i).lies.2 c).mono (d n).subset_compl_right
    .trans (forall₂_congr fun c k => have f i := keeps_apart (((h i).lies.1.mono (sub i)).apart (γ.emb.lies_iff.2 (l c k ())) disjoint_compl_right) x (m i)
      e _ ▸ ((h q).zero (lies_sup (lies_sup (o n.2.2.1 _) (o n.2.2.2.1 _)) (o n.2.2.2.2 _)) (f q)).trans ((h p).zero (lies_sup (o n.1 _) (o n.2.1 _)) (f p))) mem_meet.symm
  refine mem_meet.trans (.trans ?_ (and_congr (and_congr (drop l.1 0 1 2 3 (by decide) fun _ => (sup_assoc ..).symm)
    (drop l.2.1 2 3 0 1 (by decide) fun _ => (sup_comm ..).trans (sup_assoc ..).symm)) (and_congr (drop l.2.2.1 0 2 1 3 (by decide) fun _ => (sup_sup_sup_comm ..).trans (sup_assoc ..).symm)
      (drop l.2.2.2.1 1 3 0 2 (by decide) fun _ => (sup_sup_sup_comm ..).trans ((sup_comm ..).trans (sup_assoc ..).symm)))))
  simp only [Problem.square, Set.mem_union, or_imp, forall_and, Set.forall_mem_image]; exact and_assoc
end Port

variable [IsHard (lin R)] [AlgClosed R] (X : RamanujanBound.Variety Qbar) [Embedded X S]

def HasClass (a₀ : ℕ) (μ : J → S.Mark) (m : J → Submodule 𝕌 𝕌) (x : Λ X γ) : Prop :=
  ∃ f : J → F, (fun j => pre ⊥ (γ.emb (f j))) = m ∧ γ.RegularFrom a₀ (problem μ f) ∧ γ.cl X (problem μ f) = x

variable {γ X} {a₀ : ℕ} {μ : J → S.Mark} {m : J → Submodule (UltraPower R γ.filter) (UltraPower R γ.filter)} {x : Λ X γ}

omit [IsHard (lin R)] [AlgClosed R] in
theorem Port.meet_eq {C b D mark} (h : Port (S := S) γ T C b D mark) {f : J → F} (l : Lies Tᶜ f) : meet mark γ.emb (problem μ f) = ⨅ j, pre ⊥ (γ.emb (f j)) ⊔ mark (μ j) :=
  have := h.finite.2
  (Set.rangeFactorization_surjective.iInf_comp _).symm.trans (iInf_congr fun j => pre_eq_sup ((h.lies.2 _).apart (γ.emb.lies_iff.2 (l.apply j)) disjoint_compl_right))

omit [IsHard (lin R)] [AlgClosed R] in
theorem isCycle_of {W : Problem S F Unit} (h : γ.RegularFrom a₀ W) : γ.IsCycle W := (Filter.eventually_ge_atTop fun _ => (a₀ : ℝ)).mono h.2

theorem regular_smul {W : Problem S F Unit} (h : γ.RegularFrom a₀ W) (g : Sym) : γ.RegularFrom a₀ (W.map (g • ·)) ∧ γ.cl X (W.map (g • ·)) = γ.cl X W := by
  rw [show (g • · : F → F) = RamanujanBound.copyAlong g.toEmbedding from funext fun x => (RamanujanBound.copyAlong_eq (Nominal.lies x) fun _ _ => rfl).symm]
  exact ⟨⟨h.1.image _, fun a l => (γ.defect_along _ a).trans (h.2 a l)⟩, ((isCycle_of h).cl_copy X _).2⟩

theorem hasClass_of [Countable J] (rat : ∀ j, IsRat γ.emb.toOpHom (m j)) (c : T.Countable) (l : Lies Tᶜ m)
    (h : ∀ f : J → F, Lies Tᶜ f → (fun j => pre ⊥ (γ.emb (f j))) = m → ∀ a : S.ι → ℝ, (∀ k, a₀ ≤ a k) → γ.defect (problem μ f) a = 0) : ∃ x, HasClass γ X a₀ μ m x := by
  choose f e using (rat · |>.exists_kernel)
  obtain ⟨g, fix, o⟩ := l.exists_copy c (Nominal.lies f)
  have : (fun j => pre ⊥ (γ.emb ((g • f) j))) = m := .trans (funext fun j => by simp [e j]) fix
  exact ⟨_, _, this, ⟨Set.countable_range _, h _ o this⟩, rfl⟩

theorem HasClass.exists_off [Countable J] (h : HasClass γ X a₀ μ m x) (c : T.Countable) (l : Lies Tᶜ m) :
    ∃ f : J → F, (fun j => pre ⊥ (γ.emb (f j))) = m ∧ Lies Tᶜ f ∧ γ.RegularFrom a₀ (problem μ f) ∧ γ.cl X (problem μ f) = x := by
  obtain ⟨f, rfl, r, rfl⟩ := h
  obtain ⟨g, e, o⟩ := l.exists_copy c (Nominal.lies f)
  exact ⟨g • f, .trans (funext fun j => by simp) e, o, by simpa only [problem, Problem.map_range] using! regular_smul (X := X) r g⟩
end GaussianVarieties.Descent
