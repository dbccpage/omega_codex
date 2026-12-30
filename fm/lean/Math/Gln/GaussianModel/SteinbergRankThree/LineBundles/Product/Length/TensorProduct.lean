import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Length.LatticesOffSites

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms ValuedField Lam MulOpposite

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ α β : Type} {S : Set Site} {t : ℝ} {M M' : Type*} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M]
  [AddCommGroup M'] [Module (Bop K)ᵐᵒᵖ M'] [LeftOps K M] [LeftOps K M'] {a b : Bop K}

@[simp] theorem LeftOps.left_eq_mul (a b : Bop K) : LeftOps.left a b = a * b := rfl

@[simp] theorem LeftOps.left_apply (a : Bop K) (m : α → M) (i) : LeftOps.left a m i = LeftOps.left a (m i) := rfl

namespace ActsOff

theorem of_forms {J : Type*} (c : S.Countable) (f : J → M →ₗ[(Bop K)ᵐᵒᵖ] Bop K) (h : ∀ x, (∀ j, f j x = 0) → x = 0)
    (l : ∀ j (a : Bop K), a.On Sᶜ → ∀ x, f j (LeftOps.left a x) = a * f j x) : ActsOff K M S :=
  ⟨c, fun n => let ⟨j, n⟩ := not_forall.1 (mt (h _) n); ⟨f j, n, l j⟩⟩

theorem self (c : S.Countable) : ActsOff K (Bop K) S := ⟨c, fun n => ⟨.id, n, fun _ _ _ => rfl⟩⟩

variable (h : ActsOff K M S)
include h

theorem pi : ActsOff K (α → M) S := ⟨h.countable, fun n =>
  let ⟨i, n⟩ := Function.ne_iff.1 n; let ⟨f, n, l⟩ := h.forms n; ⟨f ∘ₗ .proj i, n, fun a o x => l a o (x i)⟩⟩

theorem ext {x y : M} (e : ∀ f : M →ₗ[(Bop K)ᵐᵒᵖ] Bop K, (∀ a : Bop K, a.On Sᶜ → ∀ x, f (LeftOps.left a x) = a * f x) → f x = f y) : x = y :=
  by_contra fun n => let ⟨f, n, l⟩ := h.forms (sub_ne_zero.2 n); n (by rw [map_sub, e f l, sub_self])

theorem nonsingular : Nonsingular K M := nonsingular_iff.2 fun _ m => h.ext fun f _ => by rw [Nonsingular.map_eq_zero f m, map_zero]

theorem left_zero (m : M) : LeftOps.left (0 : Bop K) m = 0 := h.ext fun f l => by simp [l]

theorem left_one (m : M) : LeftOps.left (1 : Bop K) m = m := h.ext fun f l => by simp [l]

theorem left_add (o : a.On Sᶜ) (p : b.On Sᶜ) (m : M) : LeftOps.left (a + b) m = LeftOps.left a m + LeftOps.left b m :=
  h.ext fun f l => by simp [l, o, p, o.add p, add_mul]

theorem left_mul (o : a.On Sᶜ) (p : b.On Sᶜ) (m : M) : LeftOps.left (a * b) m = LeftOps.left a (LeftOps.left b m) :=
  h.ext fun f l => by simp [l, o, p, o.mul p, mul_assoc]

theorem left_central (o : a.On ∅) (m : M) : LeftOps.left a m = op a • m :=
  h.ext fun f l => by rw [l a (o.mono (Set.empty_subset _)), map_smul]; exact o.central _

end ActsOff

variable [Datum] {N N' : Submodule (UnitBallSubring₆ K) (α → Bop K)} {P : Submodule (UnitBallSubring₆ K) (β → Bop K)} {f : (α → Bop K) →ₗ[UnitBallSubring₆ K] β → Bop K}
  {Λ Λ₁ : Submodule (UnitBallSubring₆ K) M} {Λ' : Submodule (UnitBallSubring₆ K) M'} {F : (α → M) →ₗ[UnitBallSubring₆ K] β → M} {g : M →ₗ[UnitBallSubring₆ K] M'}

namespace StableOff

protected theorem bot : StableOff S (⊥ : Submodule (UnitBallSubring₆ K) M) := fun _ _ _ _ e => by rw [(Submodule.mem_bot _).1 e, map_zero]; exact zero_mem _

protected theorem inf (s : StableOff S Λ) (s' : StableOff S Λ₁) : StableOff S (Λ ⊓ Λ₁) := fun a o l m k => ⟨s a o l m k.1, s' a o l m k.2⟩

protected theorem sup (s : StableOff S Λ) (s' : StableOff S Λ₁) : StableOff S (Λ ⊔ Λ₁) := fun a o l _ k => by
  obtain ⟨x, m, y, n, rfl⟩ := Submodule.mem_sup.1 k
  rw [map_add]; exact Submodule.add_mem_sup (s a o l x m) (s' a o l y n)

protected theorem map (s : StableOff S Λ) (c : ∀ a : Bop K, a.On Sᶜ → ∀ m ∈ Λ, g (LeftOps.left a m) = LeftOps.left a (g m)) : StableOff S (Λ.map g) :=
  fun a o l _ ⟨m, k, e⟩ => ⟨_, s a o l m k, e ▸ c a o m k⟩

protected theorem deep (s : StableOff S Λ) (t) : StableOff S (deep t Λ) := s.map fun a _ m _ => ((LeftOps.left a).map_smul _ m).symm

end StableOff

@[simp] theorem outer_apply (v : α → Bop K) (m : M) (a) : outer v m a = LeftOps.left (v a) m := rfl

theorem colMapOn_apply [Fintype ι] (v : ι → α → Bop K) (m : ι → M) : colMapOn M v m = ∑ k, outer (v k) (m k) := LinearMap.sum_apply ..

theorem outer_mem {v m} (h : v ∈ N) (o : IsOff S v) (k : m ∈ Λ) : outer v m ∈ tensorOff S N Λ := Submodule.mem_iSup_of_mem ⟨v, h, o⟩ ⟨m, k, rfl⟩

theorem tensorOff_le {X} : tensorOff S N Λ ≤ X ↔ ∀ v ∈ N, IsOff S v → ∀ m ∈ Λ, outer v m ∈ X :=
  ⟨fun l _ h o _ k => l (outer_mem h o k), fun h => iSup_le fun v => Submodule.map_le_iff_le_comap.2 (h v v.2.1 v.2.2)⟩

theorem mem_tensorOff {z} : z ∈ tensorOff S N Λ ↔ ∃ (ι : Type) (_ : Fintype ι) (v : ι → α → Bop K) (m : ι → M), (∀ k, v k ∈ N) ∧ (∀ k, IsOff S (v k)) ∧
    (∀ k, m k ∈ Λ) ∧ colMapOn M v m = z := by
  simp only [colMapOn_apply]
  refine ⟨fun h => ?_, fun ⟨ι, _, v, m, h, o, l, e⟩ => e ▸ sum_mem fun k _ => outer_mem (h k) (o k) (l k)⟩
  induction h using Submodule.iSup_induction' with
  | mem v z h => obtain ⟨m, k, rfl⟩ := h; exact ⟨Unit, inferInstance, fun _ => v, fun _ => m, fun _ => v.2.1, fun _ => v.2.2, fun _ => k, by simp⟩
  | zero => exact ⟨Empty, inferInstance, 0, 0, nofun, nofun, nofun, rfl⟩
  | add x y _ _ h k =>
    obtain ⟨⟨ι, _, v, m, a, b, c, rfl⟩, κ, _, w, n, d, e, f, rfl⟩ := And.intro h k
    exact ⟨ι ⊕ κ, inferInstance, Sum.elim v w, Sum.elim m n, Sum.forall.2 ⟨a, d⟩, Sum.forall.2 ⟨b, e⟩, Sum.forall.2 ⟨c, f⟩, Fintype.sum_sum_type _⟩

@[gcongr] theorem tensorOff_mono (h : N ≤ N') (k : Λ ≤ Λ₁) : tensorOff S N Λ ≤ tensorOff S N' Λ₁ := tensorOff_le.2 fun _ a o _ b => outer_mem (h a) o (k b)

@[simp] theorem tensorOff_bot_right : tensorOff S N (⊥ : Submodule (UnitBallSubring₆ K) M) = ⊥ := by simp [tensorOff]

theorem tensorOff_sup_right : tensorOff S N (Λ ⊔ Λ₁) = tensorOff S N Λ ⊔ tensorOff S N Λ₁ := by simp only [tensorOff, Submodule.map_sup, iSup_sup_eq]

theorem tensorOff_iSup_right {J : Sort*} (Λ : J → Submodule (UnitBallSubring₆ K) M) : tensorOff S N (⨆ j, Λ j) = ⨆ j, tensorOff S N (Λ j) := by
  simp only [tensorOff, Submodule.map_iSup]; exact iSup_comm

theorem tensorOff_deep_right : tensorOff S N (deep t Λ) = deep t (tensorOff S N Λ) := by simp only [tensorOff, map_deep, deep_iSup]

theorem tensorOff_latticeInterior_right : tensorOff S N (opn Λ) = opn (tensorOff S N Λ) := by simp only [tensorOff, map_latticeInterior, latticeInterior_iSup]

theorem tensorOff_map_right (c : ∀ a : Bop K, a.On Sᶜ → ∀ m ∈ Λ, g (LeftOps.left a m) = LeftOps.left a (g m)) :
    tensorOff S N (Λ.map g) = (tensorOff S N Λ).map (g.compLeft α) := by
  simp only [tensorOff, Submodule.map_iSup, ← Submodule.map_comp]
  exact iSup_congr fun v => SetLike.coe_injective (Set.image_congr fun m k => funext fun a => (c _ (v.2.2 a) m k).symm)

theorem StableOff.colMapOn_mem [Fintype ι] (s : StableOff S Λ) {v : ι → α → Bop K} (o : ∀ k, IsOff S (v k)) (l : ∀ k a, ‖v k a‖ ≤ 1) {m : ι → M}
    (h : ∀ k, m k ∈ Λ) (a) : colMapOn M v m a ∈ Λ := by
  rw [colMapOn_apply, Finset.sum_apply]; exact sum_mem fun k _ => s _ (o k a) (l k a) _ (h k)

theorem Extends.colMapOn [Fintype ι] (e : Extends S N f F) {v : ι → α → Bop K} (h : ∀ k, v k ∈ N) (o : ∀ k, IsOff S (v k)) (m) :
    F (colMapOn M v m) = colMapOn M (fun k => f (v k)) m := by simp only [colMapOn_apply, map_sum, (e _ (h _) (o _)).2]

namespace ActsOff
variable (h : ActsOff K M S)
include h

theorem «extends» [Fintype ι] {v : ι → α → Bop K} (o : ∀ k, IsOff S (v k)) {N} : Extends S N (colMap v) (colMapOn M v) := fun c _ p =>
  ⟨isOff_colMap o p, fun m => funext fun a => h.ext fun f l => by
    rw [outer_apply, l _ (isOff_colMap o p a), colMap_apply]; simp [colMapOn_apply, l _ (o _ _), l _ (p _), Finset.sum_mul, mul_assoc]⟩

theorem fixed [Fintype ι] {v : ι → α → Bop K} (o : ∀ k, IsOff S (v k)) {e : ι → ι → Bop K} (p : ∀ j, IsOff S (e j)) (k : IsKernel v e) (m)
    (z : colMapOn M v m = 0) : colMapOn M e m = m := funext fun i => h.ext fun f l => by
  have r {α : Type} {v : ι → α → Bop K} (o : ∀ k, IsOff S (v k)) (a) : f (colMapOn M v m a) = colMap v (fun k => f (m k)) a := by
    rw [colMap_apply]; simp [colMapOn_apply, l _ (o _ _)]
  rw [r p, k.fixed _ (funext fun a => (r o a).symm.trans (by simp [z]))]

theorem exists_kernel [Fintype ι] {v : ι → α → Bop K} (o : ∀ k, IsOff S (v k)) : ∃ e : ι → ι → Bop K, (∀ j, IsOff S (e j)) ∧
    (∀ j k, ‖e j k‖ ≤ 1) ∧ (∀ j, colMap v (e j) = 0) ∧ (∀ c, colMap v c = 0 → colMap e c = c) ∧ ∀ m, colMapOn M v m = 0 → colMapOn M e m = m :=
  (exists_isKernel_off h.countable o).imp fun _ ⟨p, k⟩ => ⟨p, k.norm, k.zero, k.fixed, h.fixed o p k⟩

theorem outer_zero (m : M) : outer (0 : α → Bop K) m = 0 := funext fun _ => h.left_zero m

theorem outer_smul {v : α → Bop K} (o : IsOff S v) (p : a.On Sᶜ) (m : M) : outer (op a • v) m = outer v (LeftOps.left a m) :=
  funext fun i => h.left_mul (o i) p m

theorem tensor_bot : tensorOff S (⊥ : Submodule (UnitBallSubring₆ K) (α → Bop K)) Λ = ⊥ := bot_unique (tensorOff_le.2 (by simp [h.outer_zero]))

theorem tensor_deep : tensorOff S (deep t N) Λ = deep t (tensorOff S N Λ) := by
  have k (t) (N : Submodule (UnitBallSubring₆ K) (α → Bop K)) : tensorOff S (deep t N) Λ ≤ deep t (tensorOff S N Λ) := by
    rw [← tensorOff_deep_right, tensorOff_le]
    rintro _ ⟨v, n, rfl⟩ o m l
    have o := isOff_mulPower.1 o
    rw [mulPower_apply, h.outer_smul o (Bop.on_power ..), h.left_central (Bop.on_power ..)]; exact outer_mem n o ⟨m, l, rfl⟩
  exact (k ..).antisymm (deep_le_iff.2 (by simpa using k (-t) (deep t N)))

theorem tensorOff_latticeInterior_left : tensorOff S (opn N) Λ = opn (tensorOff S N Λ) := le_antisymm
  (tensorOff_le.2 fun _ n o _ l => let ⟨_, p, n⟩ := mem_submoduleInterior.1 n; deep_le_latticeInterior p (h.tensor_deep.le (outer_mem n o l)))
  (iSup_le fun t => h.tensor_deep.ge.trans (tensorOff_mono (deep_le_latticeInterior t.2) le_rfl))

theorem tensor_le (s : StableOff S Λ) {T X} (l : N ≤ .span _ T) (k : ∀ v ∈ T, IsOff S v ∧ ∀ m ∈ Λ, outer v m ∈ X) : tensorOff S N Λ ≤ X :=
  tensorOff_le.2 fun w n o m i => by
    obtain ⟨_, v, d, t, p, b, rfl⟩ := o.exists_colMap h.countable (fun v t => (k v t).1) (l n)
    rw [← (h.extends (N := ⊤) (fun j => (k _ (t j)).1) d trivial p).2, colMapOn_apply]
    exact sum_mem fun j _ => (k _ (t j)).2 _ (s _ (p j) (b j) m i)

theorem tensor_span (s : StableOff S Λ) {v : ι → α → Bop K} (o : ∀ k, IsOff S (v k)) : tensorOff S (.span _ (.range v)) Λ = ⨆ k, Λ.map (outer (v k)) :=
  le_antisymm (h.tensor_le s le_rfl (Set.forall_mem_range.2 fun k => ⟨o k, fun m l => Submodule.mem_iSup_of_mem k ⟨m, l, rfl⟩⟩))
    (iSup_le fun k => Submodule.map_le_iff_le_comap.2 fun _ => outer_mem (Submodule.subset_span ⟨k, rfl⟩) (o k))

theorem tensor_openLat (s : StableOff S Λ) (p : opn Λ = Λ) {v : ι → α → Bop K} (o : ∀ k, IsOff S (v k)) :
    tensorOff S (openLat K v) Λ = ⨆ k, Λ.map (outer (v k)) := by rw [openLat, h.tensorOff_latticeInterior_left, ← tensorOff_latticeInterior_right, p, h.tensor_span s o]

theorem isLat_tensor (s : StableOff S Λ) (n : OffLat S N) (l : IsLat Λ) : IsLat (tensorOff S N Λ) := by
  obtain ⟨_, v, o, rfl⟩ := n
  rw [h.tensor_openLat s l.latticeInterior_eq_self_of_isLat o]; exact .iSup fun _ => l.map _

theorem tensor_iSup (s : StableOff S Λ) {J : Sort*} {N : J → Submodule (UnitBallSubring₆ K) (α → Bop K)} (n : ∀ j, GenOff S (N j)) :
    tensorOff S (⨆ j, N j) Λ = ⨆ j, tensorOff S (N j) Λ := le_antisymm
  (h.tensor_le s ((iSup_mono n).trans (Submodule.span_iUnion _).ge) fun _ t =>
    let ⟨j, a, o⟩ := Set.mem_iUnion.1 t; ⟨o, fun _ l => Submodule.mem_iSup_of_mem j (outer_mem a o l)⟩)
  (iSup_le fun j => tensorOff_mono (le_iSup N j) le_rfl)

theorem tensor_sup (s : StableOff S Λ) (n : GenOff S N) (n' : GenOff S N') : tensorOff S (N ⊔ N') Λ = tensorOff S N Λ ⊔ tensorOff S N' Λ := by
  simpa only [iSup_bool_eq, Bool.cond_true, Bool.cond_false] using h.tensor_iSup s (N := (cond · N N')) (Bool.forall_bool.2 ⟨n', n⟩)

theorem tensor_map (s : StableOff S Λ) (n : GenOff S N) (e : Extends S N f F) : tensorOff S (N.map f) Λ = (tensorOff S N Λ).map F := le_antisymm
  (h.tensor_le s ((Submodule.map_mono n).trans (Submodule.map_span ..).le)
    (Set.forall_mem_image.2 fun v ⟨a, o⟩ => ⟨(e v a o).1, fun m l => ⟨_, outer_mem a o l, (e v a o).2 m⟩⟩))
  (Submodule.map_le_iff_le_comap.2 (tensorOff_le.2 fun v a o m l => by rw [Submodule.mem_comap, (e v a o).2]; exact outer_mem ⟨v, a, rfl⟩ (e v a o).1 l))

theorem tensor_inf_comap (e : Extends S N f F) : tensorOff S (N ⊓ P.comap f) Λ = tensorOff S N Λ ⊓ (tensorOff S P Λ).comap F := by
  refine le_antisymm (le_inf (tensorOff_mono inf_le_left le_rfl) (tensorOff_le.2 fun v a o m l => ?_)) fun z k => ?_
  · rw [Submodule.mem_comap, (e v a.1 o).2]; exact outer_mem a.2 (e v a.1 o).1 l
  obtain ⟨ι, _, v, m, a, o, l, rfl⟩ := mem_tensorOff.1 k.1
  obtain ⟨κ, _, w, m', b, p, l', z⟩ := mem_tensorOff.1 (neg_mem (Submodule.mem_comap.1 k.2))
  have q : ∀ j, IsOff S (Sum.elim (fun k => f (v k)) w j) := Sum.forall.2 ⟨fun k => (e _ (a k) (o k)).1, p⟩
  obtain ⟨d, r, i⟩ := exists_isKernel_off h.countable q
  rw [e.colMapOn a o, colMapOn_apply, colMapOn_apply] at z
  have x := h.fixed q r i (Sum.elim m m') (by simp [colMapOn_apply, z])
  refine mem_tensorOff.2 ⟨_, inferInstance, fun j => colMap v (d j ∘ .inl), Sum.elim m m', fun j => ?_, fun j => isOff_colMap o fun _ => r j _,
    Sum.forall.2 ⟨l, l'⟩, ?_⟩
  · exact inf_le_inf (Submodule.span_le.2 (Set.range_subset_iff.2 a)) (Submodule.comap_mono (Submodule.span_le.2 (Set.range_subset_iff.2 b)))
      (i.inf_comap.ge (Submodule.subset_span ⟨j, rfl⟩))
  rw [← (h.extends (N := ⊤) o).colMapOn (v := fun j => d j ∘ .inl) (fun _ => trivial) fun j _ => r j _]
  exact congrArg _ (funext fun k => by simpa [colMapOn_apply] using congrFun x (.inl k))

theorem tensor_inf_ker (e : Extends S N f F) : tensorOff S (N ⊓ LinearMap.ker f) Λ = tensorOff S N Λ ⊓ LinearMap.ker F :=
  (h.tensor_inf_comap e).trans (by rw [h.tensor_bot]; rfl)

theorem tensor_inf : tensorOff S (N ⊓ N') Λ = tensorOff S N Λ ⊓ tensorOff S N' Λ := h.tensor_inf_comap (f := .id) (F := .id) fun _ _ o => ⟨o, fun _ => rfl⟩

theorem tensor_inf_comap_right (h' : ActsOff K M' S) (s : StableOff S Λ) (s' : StableOff S Λ')
    (c : ∀ a : Bop K, a.On Sᶜ → ∀ m ∈ Λ, g (LeftOps.left a m) = LeftOps.left a (g m)) :
    tensorOff S N (Λ ⊓ Λ'.comap g) = tensorOff S N Λ ⊓ (tensorOff S N Λ').comap (g.compLeft α) := by
  refine le_antisymm (le_inf (tensorOff_mono le_rfl inf_le_left) ?_) fun z k => ?_
  · rw [← Submodule.map_le_iff_le_comap, ← tensorOff_map_right (Λ := Λ ⊓ Λ'.comap g) fun a o m l => c a o m l.1]
    exact tensorOff_mono le_rfl (Submodule.map_le_iff_le_comap.2 inf_le_right)
  obtain ⟨ι, _, v, m, m', a, o, l, l', rfl, e⟩ : ∃ (ι : Type) (_ : Fintype ι) (v : ι → α → Bop K) (m : ι → M) (m' : ι → M'), (∀ k, v k ∈ N) ∧
      (∀ k, IsOff S (v k)) ∧ (∀ k, m k ∈ Λ) ∧ (∀ k, m' k ∈ Λ') ∧ colMapOn M v m = z ∧ colMapOn M' v m' = g.compLeft α z := by
    obtain ⟨⟨ι, _, v, m, a, o, l, e⟩, κ, _, w, m', b, p, l', e'⟩ := And.intro (mem_tensorOff.1 k.1) (mem_tensorOff.1 (Submodule.mem_comap.1 k.2))
    exact ⟨ι ⊕ κ, inferInstance, Sum.elim v w, Sum.elim m 0, Sum.elim 0 m', Sum.forall.2 ⟨a, b⟩, Sum.forall.2 ⟨o, p⟩, by simpa, by simpa,
      by simpa [colMapOn_apply] using e, by simpa [colMapOn_apply] using e'⟩
  have n {α : Type} {v : ι → α → Bop K} (o : ∀ k, IsOff S (v k)) (a) : g (colMapOn M v m a) = colMapOn M' v (g ∘ m) a := by
    simp [colMapOn_apply, c _ (o _ _) _ (l _)]
  obtain ⟨d, r, i⟩ := exists_isKernel_off h.countable o
  have x := h'.fixed o r i (g ∘ m - m') (by rw [map_sub, e, sub_eq_zero]; exact (funext (n o)).symm)
  refine mem_tensorOff.2 ⟨ι, inferInstance, v, m - colMapOn M d m, a, o, fun k => ⟨sub_mem (l k) (s.colMapOn_mem r i.norm l k), Submodule.mem_comap.2 ?_⟩, ?_⟩
  · rw [map_sub, eq_comm, sub_eq_sub_iff_sub_eq_sub] at x
    rw [Pi.sub_apply, map_sub, n r]; exact (congrArg (· k ∈ Λ') x).mpr (sub_mem (l' k) (s'.colMapOn_mem r i.norm l' k))
  rw [map_sub, (h.extends (N := ⊤) o).colMapOn (fun _ => trivial) r, sub_eq_self, colMapOn_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [show colMap v (d j) = 0 from i.zero j, h.outer_zero]

theorem tensor_inf_ker_right (h' : ActsOff K M' S) (s : StableOff S Λ) (c : ∀ a : Bop K, a.On Sᶜ → ∀ m ∈ Λ, g (LeftOps.left a m) = LeftOps.left a (g m)) :
    tensorOff S N (Λ ⊓ LinearMap.ker g) = tensorOff S N Λ ⊓ LinearMap.ker (g.compLeft α) :=
  (h.tensor_inf_comap_right h' s .bot c).trans (by rw [tensorOff_bot_right]; rfl)

theorem tensor_inf_right (s : StableOff S Λ) (s' : StableOff S Λ₁) : tensorOff S N (Λ ⊓ Λ₁) = tensorOff S N Λ ⊓ tensorOff S N Λ₁ :=
  h.tensor_inf_comap_right (g := .id) h s s' fun _ _ _ _ => rfl

end ActsOff
end SteinbergRankThree.Bundles
