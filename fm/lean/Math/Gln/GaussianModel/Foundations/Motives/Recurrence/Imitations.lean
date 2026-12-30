import Gln.GaussianModel.Foundations.Motives.Recurrence.Growth
import Gln.GaussianModel.Foundations.Integers.FinitenessCriterion.UltrapowerHulls
import Gln.GaussianModel.Foundations.Classes.Extension

noncomputable section
namespace GaussianFoundations.Motives.Recurrence
open Galois Lin.Sub Filter Topology Integers.Criterion
variable {L L' M : Lin} [Tensor L] [Tensor L'] [Tensor M] {ι κ : Type} [Finite ι] [Finite κ] {K : SubField L} {S T W : Set Site}
  {A : L.Sub Unit} {η π : ℝ}

structure Imitation (K : SubField L) (S : Set Site) extends PartialRankEmbedding (On Sᶜ : Class L) L where
  countable : S.Countable
  mem {ι : Type} [Finite ι] {X : L.Sub ι} : On Sᶜ X → K (toFun X)
  fix {ι : Type} [Finite ι] {X : L.Sub ι} : On Sᶜ X → K X → toFun X = X
  map_perm {ι : Type} [Finite ι] {X : L.Sub ι} {g : Equiv.Perm Site} : On Sᶜ X → (∀ s ∈ S, g s = s) → toFun (perm g X) = perm g (toFun X)

instance : CoeFun (Imitation K S) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L.Sub ι := ⟨fun φ => @PHom.toFun _ _ _ φ.toPHom⟩

def Mixes (S W : Set Site) (B A : L.Sub Unit) (η π : ℝ) : Prop :=
  ∀ ⦃l : List (Term S)⦄ ⦃c : ℝ⦄, l ≠ [] → ForPairs W (rk A) η (fun X Y => c ≤ Term.total X Y l) → π * c ≤ Term.total B A l

theorem exists_avoid {X : L.Sub ι} (o : On Sᶜ X) (cS : S.Countable) (cT : T.Countable) :
    ∃ g : Equiv.Perm Site, perm g X = X ∧ Disjoint S (g '' T) := by
  obtain ⟨R, sub, cR, o⟩ := On.exists_countable o
  obtain ⟨g, f, d⟩ := exists_copy cR (cT.mono Set.sdiff_subset) cS (Set.disjoint_sdiff_right (t := T))
  refine ⟨g, On.fixed o f, Set.disjoint_right.2 (Set.forall_mem_image.2 fun s m => ?_)⟩
  by_cases r : s ∈ R
  exacts [(f s r).symm ▸ sub r, Set.disjoint_right.1 d ⟨s, ⟨m, r⟩, rfl⟩]

def moved (P : Class L) (c : P.Closed) (S : Set Site) : SubField L where
  Mem X := ∀ᶠ T in Site.large, ∀ g : Equiv.Perm Site, Disjoint S (g '' T) → P (perm g X)
  top := by simp
  inf h k := by filter_upwards [h, k] with T h k g d using by simpa using P.inf (h g d) (k g d)
  map h := h.mono fun T h g d => by simpa using P.map (h g d)
  comap h := h.mono fun T h g d => by simpa using P.comap (h g d)
  closed ι _ := IsSeqClosed.isClosed fun _ X h t => by
    simp only [Set.mem_ofPred_eq] at h ⊢
    exact (eventually_countable_forall.2 h).mono fun _ h g d => (c ι).mem_of_tendsto (((perm g).continuous.tendsto X).comp t) (.of_forall fun n => h n g d)
  perm_mem k _ h := by
    obtain ⟨T, cT, h⟩ := Site.exists_large h
    filter_upwards [Site.eventually_subset (cT.image k)] with R l g d
    rw [← perm_mul]; exact h (g * k) (d.mono_right ((Set.image_comp g k T).trans_le (Set.image_mono l)))

variable (Λ : Power L L') [Λ.Termwise] {G B : ℕ → L.Sub Unit} {δ : ℕ → ℝ}

theorem Term.eval_lim (t : Term S) : t.eval (Λ.lim B) (diag Λ A) = Λ.lim fun n => t.eval (B n) A := by
  induction t with
  | leaf b => cases b <;> simp [diag_apply]
  | _ => simp [*]

variable (f : ∀ n, Frame K W A (δ n) (G n) (B n)) (lim : Tendsto δ (hyperfilter ℕ) (𝓝 0)) (p : K.HasPackings) (cS : S.Countable)
  (d : Disjoint S W) (o : ∀ n, On S (G n)) (a : On W A)
include f lim p cS d o a

theorem Interpolates.mixes (h : Interpolates K A η π) : Mixes S W (Λ.lim B) (diag Λ A) η π := fun l c n k => by
  have t : Tendsto (fun n => Term.total (B n) A l) (hyperfilter ℕ) (𝓝 (Term.total (Λ.lim B) (diag Λ A) l)) :=
    tendsto_list_sum l fun t _ => t.eval_lim Λ ▸ Λ.tendsto_rk _
  simpa using ge_of_tendsto' (t.add (lim.const_mul _)) fun i => (f i).le_total p h cS d (o i) a n (by simpa using k)

theorem exists_imitation [Complete M] (cW : W.Countable) (i : SitedFieldEmbedding M L') {A' : M.Sub Unit} (e : i A' = diag Λ A) (le : star Λ K ≤ i.range)
    (gen : (star Λ K).preimage i ⊔ .single A' = ⊤) : ∃ e : Imitation ((star Λ K).preimage i) S, i (e A') = Λ.lim B := by
  let R {ι : Type} [Finite ι] (X Y : M.Sub ι) := ∃ x y : ℕ → L.Sub ι, i X = Λ.lim x ∧ i Y = Λ.lim y ∧ (∀ n, On Sᶜ (x n)) ∧ (∀ n, K (y n)) ∧
    ∃ C, ∀ n, exc (x n ⊓ (G n).pow ι) (y n) ≤ C * (δ n * rk (G n))
  have same {ι : Type} [Finite ι] {X : M.Sub ι} (x) (e : i X = Λ.lim x) (o : ∀ n, On Sᶜ (x n)) (k : ∀ n, K (x n)) : R X X :=
    ⟨x, x, e, e, o, k, 0, by simp [excess_eq_zero₂.2 inf_le_left]⟩
  have top {ι : Type} [Finite ι] : R (⊤ : M.Sub ι) ⊤ := same (fun _ => ⊤) (by simp) (by simp) (by simp)
  have inf {ι : Type} [Finite ι] {X Y X' Y' : M.Sub ι} : R X X' → R Y Y' → R (X ⊓ Y) (X' ⊓ Y') :=
    fun ⟨x, x', e, e', u, k, C, h⟩ ⟨y, y', q, q', v, k', C', h'⟩ => ⟨fun n => x n ⊓ y n, fun n => x' n ⊓ y' n, by simp [e, q], by simp [e', q'],
      fun n => (On _).inf (u n) (v n), fun n => K.inf (k n) (k' n), C + C', fun n => by
        rw [inf_inf_distrib_right, add_mul]; exact (excess_inf_inf ..).trans (add_le_add (h n) (h' n))⟩
  have map {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) {X X'} : R X X' → R (X.map m) (X'.map m) :=
    fun ⟨x, x', e, e', u, k, C, h⟩ => ⟨fun n => (x n).map m, fun n => (x' n).map m, by simp [e], by simp [e'], fun n => (On _).map (u n),
      fun n => K.map (k n), C, fun n => by rw [← map_inf_pow (On.indep_compl (o n) (u n)).symm]; exact (excess_map_le₃ ..).trans (h n)⟩
  have comap {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) {X X'} : R X X' → R (X.comap m) (X'.comap m) :=
    fun ⟨x, x', e, e', u, k, C, h⟩ => ⟨fun n => (x n).comap m, fun n => (x' n).comap m, by simp [e], by simp [e'], fun n => (On _).comap (u n),
      fun n => K.comap (k n), C, fun n => by rw [comap_inf_pow]; exact (excess_mono₃ inf_le_left le_rfl).trans ((excess_comap_le₄ ..).trans (h n))⟩
  have sup {ι : Type} [Finite ι] {X Y X' Y' : M.Sub ι} (h : R X X') (k : R Y Y') : R (X ⊔ Y) (X' ⊔ Y') := by
    simp only [Lin.Sub.sup_eq_map]; exact map _ (inf (comap _ h) (comap _ k))
  have copy {ι : Type} [Finite ι] {X X' : M.Sub ι} {g : Equiv.Perm Site} (fix : ∀ s ∈ S, g s = s) : R X X' → R (perm g X) (perm g X') :=
    fun ⟨x, x', e, e', u, k, C, h⟩ => ⟨fun n => perm g (x n), fun n => perm g (x' n), by simp [e], by simp [e'], fun n => on_compl_of_fix (u n) fix,
      fun n => K.perm_mem g (k n), C, fun n => by simpa [← (perm g).excess_hom_eq _ (x' n), On.fixed (o n) fix] using h n⟩
  have rank {ι : Type} [Finite ι] {X Y : M.Sub ι} : R X Y → rk X ≤ rk Y := fun ⟨x, y, e, e', u, k, C, h⟩ => by
    have := le_of_tendsto_of_tendsto' (Λ.tendsto_rk x) ((Λ.tendsto_rk y).add (lim.const_mul (C + Nat.card ι))) fun n => by
      have := h n; rw [excess_eq_rank_sub_rank_inf₂, rk_inf_pow (On.indep_compl (o n) (u n)).symm] at this
      exact le_of_mul_le_mul_left (by linarith [(f n).bound.pow p (k n), rk_mono (show x n ⊓ (G n).pow ι ⊓ y n ≤ y n ⊓ (G n).pow ι by order)]) (f n).pos
    simpa [← e, ← e'] using this
  obtain ⟨B', b⟩ := i.range_apply.1 (le (star_lim Λ fun n => (f n).mem))
  have base : R A' B' := ⟨fun _ => A, B, e, b, fun _ => On.compl a d, fun n => (f n).mem, 1, fun n => by simpa [inf_comm] using (f n).exc_le⟩
  have const {ι : Type} [Finite ι] {X : M.Sub ι} (k : star Λ K (i X)) :
      ∀ᶠ T in Site.large, ∀ g : Equiv.Perm Site, Disjoint S (g '' T) → R (perm g X) (perm g X) := by
    obtain ⟨x, k, e⟩ := (star_apply Λ).1 k
    filter_upwards [eventually_countable_forall.2 fun n => eventually_on (x n)] with T o g d
    exact same _ (by simp [e]) (fun n => On.compl (On.image (o n) g) d) fun n => K.perm_mem g (k n)
  have mem {ι : Type} [Finite ι] {X Y : M.Sub ι} : R X Y → star Λ K (i Y) := fun ⟨_, _, _, e, _, k, _⟩ => e ▸ star_lim Λ k
  have r : rk B' ≤ rk A' := by
    simpa [← b, ← i.rk_eq A', e] using le_of_tendsto_of_tendsto' (Λ.tendsto_rk B) (lim.const_add _) fun n => (f n).rk_le
  clear_value R
  let m : Matching M M := ⟨fun X Y => R X Y ∧ rk Y ≤ rk X, ⟨top, le_rfl⟩,
    fun {_ _ X Y X' Y'} h k => ⟨inf h.1 k.1, by linarith [h.2, k.2, rank (sup h.1 k.1), rk_sup_add_inf X Y, rk_sup_add_inf X' Y']⟩,
    fun m X X' h => ⟨map m h.1, by
      linarith [h.2, rank (inf h.1 (comap m (same (X := ⊥) (fun _ => ⊥) (by simp) (by simp) (by simp)))), rk_exact m X, rk_exact m X']⟩,
    fun m X X' h => ⟨comap m h.1, by simp only [rk_comap, exc]; linarith [h.2, rank (sup (map m top) h.1)]⟩, fun h => h.2.antisymm (rank h.1)⟩
  obtain ⟨φ, val⟩ : ∃ φ : PartialRankEmbedding m.dom.closure M, ∀ {ι : Type} [Finite ι] {X : M.Sub ι} {Y}, m.Rel X Y → φ X = Y :=
    have ⟨φ, e⟩ := m.exists_pEmb le_rfl; ⟨φ.closure, fun r => (φ.closure_apply ⟨_, r⟩).trans (e r)⟩
  have all : ⊤ ≤ moved _ m.dom.closed_closure S := gen ▸ sup_le (fun _ _ _ k => (const k).mono fun _ h g d => m.dom.le_closure ⟨_, h g d, le_rfl⟩)
    (SubField.single_le.2 ((Site.eventually_subset cW).mono fun T l g d' => by
      obtain ⟨k, fix, eq⟩ := Site.exists_glue₂ cS cW 1 g d (by simpa using d'.mono_right (Set.image_mono l))
      exact On.congr (i.on_iff.1 (e ▸ (diag Λ).on a)) eq ▸ m.dom.le_closure ⟨_, copy fix base, by simpa⟩))
  have off : On Sᶜ ≤ m.dom.closure := fun ι _ X o => by
    obtain ⟨T, cT, h⟩ := Site.exists_large (all (X := X) trivial)
    obtain ⟨g, e, d⟩ := exists_avoid o cS cT
    exact e ▸ h g d
  have ind {ι : Type} [Finite ι] {X : M.Sub ι} (o : On Sᶜ X) :
      ∃ x y : ℕ → M.Sub ι, (∀ n, m.Rel (x n) (y n)) ∧ Tendsto x atTop (𝓝 X) ∧ Tendsto y atTop (𝓝 (φ X)) := by
    obtain ⟨x, h, t⟩ := Class.closure_iff_seq.1 (off o)
    exact ⟨x, _, fun n => (h n).elim fun _ r => (val r).symm ▸ r, t, (φ.tendsto_iff (.of_forall fun n => m.dom.le_closure (h n)) (off o)).2 t⟩
  refine ⟨⟨φ.restrict off, cS, fun {ι _ X} o => ?_, fun o k => ?_, fun {ι _ X g} o fix => ?_⟩, (congrArg _ (val ⟨base, r⟩)).trans b⟩
  · obtain ⟨x, y, h, -, t⟩ := ind o
    exact (((star Λ K).preimage i).closed ι).mem_of_tendsto t (.of_forall fun n => mem (h n).1)
  · obtain ⟨T, cT, h⟩ := Site.exists_large (const k)
    obtain ⟨g, e, d⟩ := exists_avoid o cS cT
    exact val ⟨e ▸ h g d, le_rfl⟩
  · obtain ⟨x, y, h, s, t⟩ := ind o
    have k n : m.Rel (perm g (x n)) (perm g (y n)) := ⟨copy fix (h n).1, by simpa using (h n).2⟩
    exact tendsto_nhds_unique (((φ.tendsto_iff (.of_forall fun n => m.dom.le_closure ⟨_, k n⟩) (off (on_compl_of_fix o fix))).2
      (((perm g).continuous.tendsto _).comp s)).congr fun n => val (k n)) (((perm g).continuous.tendsto _).comp t)

end GaussianFoundations.Motives.Recurrence
