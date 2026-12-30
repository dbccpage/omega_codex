import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.ImageRanks
import Gln.GaussianModel.MaassForms.RichFields.Hall
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism

noncomputable section

namespace FormsAsCovers.Tuples.Stable
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open Finset

variable {L : Lin} {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {R : Set Site} {ε : ℝ}

open Classical in
def matMap (A : κ → ι → Op L) : L.Map ι κ :=
  ⟨fun x k => ∑ i, A k i (x i), Op.null fun k => Sum.elim (A k) fun l => if k = l then -1 else 0, fun x y => by
    simp [Lin.Sub.Rel, DFunLike.ite_apply, funext_iff, add_neg_eq_zero]⟩

@[simp] theorem matMap_apply (A : κ → ι → Op L) (x k) : matMap A x k = ∑ i, A k i (x i) := rfl

theorem ker_matMap (A : κ → ι → Op L) : (matMap A).ker = Op.null A := by ext; simp [funext_iff]

def box (X : ι → L.Sub Unit) : L.Sub ι := (Lin.Sub.pi X).reindex (.prodPUnit ι)

@[simp] theorem mem_box {X : ι → L.Sub Unit} {x} : x ∈ box X ↔ ∀ i, (fun _ => x i) ∈ X i := by simp [box]

def column (c : κ → Op L) : L.Sub κ := (inter fun k => (c k).graph.comap (.pull (Sum.map id fun _ => k)) : L.Sub (Unit ⊕ κ)).map .snd

@[simp] theorem mem_column {c : κ → Op L} {v} : v ∈ column c ↔ ∃ x, ∀ k, c k x = v k := by
  simp only [column, Lin.Sub.mem_map, Lin.Sub.mem_inter, Lin.Sub.mem_comap, mem_graph, Mat.pull_app]
  exact ⟨fun ⟨x, h, e⟩ => ⟨x (.inl ()), fun k => (h k).trans (congrFun e k)⟩, fun ⟨x, h⟩ => ⟨Sum.elim (fun _ => x) v, h, rfl⟩⟩

variable [Tensor L] [Complete L] [Products L]

theorem exists_column {G : L.Sub κ} (cR : R.Countable) (o : On Rᶜ G) (r : rk G = 1) : ∃ c : κ → Op L, Lies Rᶜ c ∧ column c = G := by
  obtain ⟨f, -, -, e⟩ := (Products.out (L := L)).rich.exists_map (E := (⊥ : L.Sub Unit)) (F := G) trivial trivial (by simp [r])
  obtain ⟨A, h⟩ := Op.exists_matrix (Γ := f.graph) (by simp) (by simp [eq_comm])
  have e : column (A · ()) = G := by ext v; simp only [Lin.Map.rel_graph] at h; simp [← e, h, exists_unit_fun]
  obtain ⟨S, l, s, fix⟩ := o
  obtain ⟨g, k, o⟩ := exists_copy s cR (A · ())
  exact ⟨_, o.mono (Set.union_subset l le_rfl), by rw [← fix g k, ← e]; simp [column]⟩

theorem exists_generic (κ : Type) [Fintype κ] [Nonempty κ] (cR : R.Countable) (pos : 0 < ε) : ∃ c : κ → Op L, Lies Rᶜ c ∧
    ∀ {ι : Type} [Fintype ι] (a : κ → ι → ι → Op L), (∀ k m i, Lies R (a k m i)) → ∃ X Y : L.Sub ι, (∀ k, ∀ x ∈ X, matMap (a k) x ∈ Y) ∧
      rk (Op.null fun m i => ∑ k, a k m i * c k) + rk Y ≤ rk X + ε * Fintype.card ι := by
  classical
  obtain ⟨G, -, o, r, H⟩ := Maass.exists_hall_matrix κ (Products.out (L := L)).rich cR zero_le_one (Nat.one_le_cast.2 Nat.card_pos) pos
  obtain ⟨c, l, rfl⟩ := exists_column cR o r
  refine ⟨c, l, fun {ι} _ a h => ?_⟩
  let Φ := matMap fun m (p : ι × κ) => a p.2 m p.1
  let T := matMap fun m i => ∑ k, a k m i * c k
  obtain ⟨X, -, -, -, b⟩ := H (X := (⊤ : L.Sub ι)) (J := Φ.ker) ⟨R, Class.top _, o⟩
    ⟨R, by rw [ker_matMap]; exact Op.null_mem fun _ _ => Op.lies_iff.1 (h ..), o⟩
  refine ⟨X, Φ.image (X.left κ), fun k x m => Lin.Map.mem_image.2 ⟨fun p => if p.2 = k then x p.1 else 0, mem_left.2 fun l => ?_, ?_⟩, ?_⟩
  · by_cases e : l = k <;> simp [e, m]
  · ext m; simp [Φ, Fintype.sum_prod_type, apply_ite]
  have le : Φ.image (tens ⊤ (column c)) ≤ T.range := Lin.Map.image_le_iff.2 fun v m => by
    choose x e using fun i => mem_column.1 ((mem_tens.1 m).2 i)
    exact Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨x, trivial, by ext m; simp [T, Φ, Fintype.sum_prod_type, e]⟩)
  have := rk_mono le; have := T.rk_ker_add_range
  rw [← Φ.rk_image, ← Φ.rk_image, rk_top] at b
  rw [← ker_matMap, ← Nat.card_eq_fintype_card]; linarith

theorem one_le_rk_ker {β : Type*} (s : Finset β) (a : β → Op L) : 1 ≤ rk (s.inf fun i => (a i).ker) + ∑ i ∈ s, ‖a i‖ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ h =>
    rw [inf_cons, sum_cons]
    linarith [rk_sup_add_inf (a i).ker (s.inf fun i => (a i).ker), rk_le_one ((a i).ker ⊔ s.inf fun i => (a i).ker), Op.rk_ker (x := a i)]

theorem exists_hall [Nonempty α] (i₀ : ι) (cR : R.Countable) (s : ι → α → ι) {a : ι → α → Op L} (h : ∀ i x, Lies R (a i x)) (pos : 0 < ε) :
    ∃ (c u : ι → α → Op L) (B C : ι → L.Sub Unit), (∀ i x, Lies Rᶜ (c i x)) ∧ (∀ i x, Lies Rᶜ (u i x) ∧ ‖1 - c i x * u i x‖ ≤ ε) ∧
      (∀ i x, img (a i x) (B (s i x)) ≤ C i) ∧ ∀ w : ι → Op L, w i₀ = 1 →
        1 + ∑ i, rk (C i) ≤ ∑ i, rk (B i) + ∑ i, ‖∑ x, a i x * c i x * w (s i x)‖ + ε * Fintype.card ι := by
  classical
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨c, l, H⟩ := exists_generic (L := L) (ι × α) cR pos
  have inv k : ∃ u, Lies Rᶜ u ∧ ‖1 - c k * u‖ ≤ ε := by
    obtain ⟨X, Y, m, b⟩ := H (fun l (_ _ : Unit) => if l = k then 1 else 0) fun _ _ _ => .of_fixed (by simp)
    have le : X ≤ Y := fun x y => by convert m k x y; ext; simp
    rw [show Op.null _ = (c k).ker by ext; simp, Op.rk_ker] at b
    obtain ⟨u, e⟩ := OpField.regular (c k)
    obtain ⟨g, f, o⟩ := (l.apply k).exists_copy cR (Nominal.lies u)
    have e : c k * g • u * c k = c k := by simpa [f] using congrArg (g • ·) e
    refine ⟨_, o, ?_⟩
    rw [rank_one_sub (by rw [← mul_assoc, e]), rank_mul_quasi e]; simp at b; linarith [rk_mono le]
  choose u hu using inv
  obtain ⟨X, Y, m, b⟩ := H (fun k m i => if k.1 = m then if s k.1 k.2 = i then a k.1 k.2 else 0 else 0) fun k _ _ =>
    by split_ifs; exacts [h .., zero_mem (lying _ R), zero_mem (lying _ R)]
  let B i : L.Sub Unit := X.map (.pull fun _ => i)
  let C i : L.Sub Unit := Y.comap (.of fun x m => if i = m then x () else 0)
  refine ⟨fun i x => c (i, x), fun i x => u (i, x), B, C, fun _ _ => l.apply _, fun _ _ => hu _, fun i x => ?_, fun w e => ?_⟩
  · refine img_le_iff.2 (map_le_iff.2 fun v y => ?_)
    simp only [Lin.Sub.mem_comap, mem_pre, C]; convert m (i, x) v y; ext l; by_cases e : i = l <;> simp [e, DFunLike.ite_apply]
  have h₁ : X ≤ box B := fun x y => mem_box.2 fun i => Lin.Sub.mem_map.2 ⟨x, y, by simp⟩
  have h₂ : box C ≤ Y := fun x y => by
    convert sum_mem (S := Y) (t := (univ : Finset ι)) fun i _ => Lin.Sub.mem_comap.1 (mem_box.1 y i); ext; simp
  let W : L.Map Unit ι := matMap fun i _ => w i
  have inj : Injective W := fun x y k => funext fun _ => by simpa [W, e] using congrFun k i₀
  have h₃ := one_le_rk_ker (univ : Finset ι) fun i => ∑ x, a i x * c (i, x) * w (s i x)
  rw [← W.rk_image_eq _ inj] at h₃
  generalize n : Op.null (κ := ι) (ι := ι) (L := L) _ = N at b
  have h₄ : W.image (univ.inf fun i => (∑ x, a i x * c (i, x) * w (s i x)).ker) ≤ N := Lin.Map.image_le_iff.2 fun v y => by
    rw [← n, Lin.Map.mem_preimage, Op.mem_null]; intro m
    simp only [Op.sum_apply]; rw [sum_comm, Fintype.sum_prod_type, sum_eq_single m (by simp +contextual) (by simp)]
    simpa [W, DFunLike.ite_apply] using mem_finsetInf.1 y m (mem_univ _)
  have h₁ := rk_mono h₁; have h₂ := rk_mono h₂
  simp only [box, rk_reindex, rk_pi] at h₁ h₂; linarith [rk_mono h₄]

end FormsAsCovers.Tuples.Stable
