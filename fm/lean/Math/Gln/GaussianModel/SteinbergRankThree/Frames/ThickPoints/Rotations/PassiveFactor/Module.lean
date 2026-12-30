import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.PassiveFactor.OperatorLift
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Subspaces

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms Half Lam Filter Function MulOpposite

variable {K : Lin} [Tensor K] [ValuedField K] {Y Z : K.Sub Unit}

theorem Bop.range_le_idem_iff {e a : Bop K} (i : e * e = e) : (val a).range ≤ (val e).range ↔ e * a = a := by
  refine ⟨fun l => ?_, fun h => h ▸ (range_mul e a).le.trans (Lin.Map.image_mono _ le_top)⟩
  obtain ⟨c, k⟩ := exists_comp_of_range_le l
  refine ext ?_
  rw [map_mul, ← k]; exact (mul_assoc ..).symm.trans (congrArg (val · * c) i)

namespace Rotations

theorem mem_opsIn {a : Bop K} : a ∈ opsIn Z ↔ (Bop.val a).range ≤ Z := by simp [opsIn, columnsOf]

variable [Datum] {σ : Scale} [AdicField σ K] {T : DisjointFramings K (Fin 4)} {s : T.label.Fun}

theorem mem_passive : s ∈ T.passive Z ↔ ∀ z, T.apart.slice 3 z s ∈ (T 3).label.sections (canonical (T 3).w) ∧
    (Bop.val ((T 3).source.code (T.apart.slice 3 z s))).range ≤ Z := (Submodule.mem_iInf _).trans (forall_congr' fun _ => and_congr_right' mem_opsIn)

theorem subset_last (T : DisjointFramings K (Fin 4)) : (T 3).source.sites ⊆ ((T 0).source.sites ∪ (T 1).source.sites ∪ (T 2).source.sites)ᶜ :=
  (((T.disjoint (by decide)).union_left (T.disjoint (by decide))).union_left (T.disjoint (by decide))).subset_compl_left

theorem isPassiveFactor_space (T : DisjointFramings K (Fin 4)) : IsPassiveFactor T (T 3).source.space := ⟨On.mono (T 3).source.on_space (subset_last T), le_rfl⟩

theorem passive_mono (l : Y ≤ Z) : T.passive Y ≤ T.passive Z := fun _ m => mem_passive.2 fun z => (mem_passive.1 m z).imp_right (·.trans l)

theorem full_passive (T : DisjointFramings K (Fin 4)) (Z) : Lam.Full (T.passive Z) :=
  .iInf fun _ => .comap (.inf (Label.full_sections ..) (.comap (fun _ h a m => mem_opsIn.2
    ((le_opSpan m).trans ((opSpan_le_opSpan.2 h).trans (opSpan_le_iff.2 fun _ => mem_opsIn.1)))) _)) _

theorem sections_le_passive (T : DisjointFramings K (Fin 4)) : T.label.sections T.cocycle ≤ T.passive (T 3).source.space := fun _ m => mem_passive.2 fun z =>
  have k := T.apart.mem_sections.1 m 3 z; ⟨k, (Bop.range_le_idem_iff (T 3).source.proj_mul_proj).2 ((T 3).source.proj_mul_code k)⟩

namespace IsPassiveFactor
variable (h : IsPassiveFactor T Z)
include h

theorem exists_proj : ∃ π : Bop K, (∀ a ≠ 3, π.On (T a).source.sitesᶜ) ∧ (∀ c, (Bop.val c).range ≤ Z ↔ π * c = c) ∧
    (∀ s, s ∈ T.passive Z ↔ ∀ z, (T 3).source.sec (z 3) * (π * ∑ y ∈ (T 3).source.points, (T 3).source.inv y * s (update z 3 y)) = s z) ∧
      π * π = π := by
  obtain ⟨π, o, -, i, rfl⟩ := Bop.exists_proj_off (((T 0).source.countable.union (T 1).source.countable).union (T 2).source.countable) h.off
  have p : (T 3).source.code (T 3).source.sec * π = π := (Bop.range_le_idem_iff (T 3).source.proj_mul_proj).1 h.le
  refine ⟨π, fun a n => o.mono (by fin_cases a <;> simp at n ⊢ <;> grind), fun _ => Bop.range_le_idem_iff i, fun s => ?_, i⟩
  have c (z) : ∑ y ∈ (T 3).source.points, (T 3).source.inv y * s (update z 3 y) = (T 3).source.code (T.apart.slice 3 z s) :=
    ((T 3).source.code_apply (T.apart.slice 3 z s)).symm
  simp only [mem_passive, Bop.range_le_idem_iff i]
  refine ⟨fun k z => ?_, fun k z => ?_⟩
  · rw [c, (k z).2]; exact congr($((T 3).source.code_smul_sec (k z).1) (z 3)).trans (congrArg s (update_eq_self ..))
  have e : op (π * (T 3).source.code (T.apart.slice 3 z s)) • (T 3).source.sec = T.apart.slice 3 z s :=
    Jets.Fun.ext fun y => .trans (by simp [c]) (k (update z 3 y))
  rw [← e]
  refine ⟨Submodule.smul_mem _ _ (T 3).source.sec_mem, ?_⟩
  simp only [map_smul, op_smul_eq_mul, ← mul_assoc, p, i]

theorem mem_of_lifts {Φ Φ₁} (l : (isProduct T).Lifts Φ Φ₁) (m : s ∈ T.passive Z) : Φ s ∈ T.passive Z := by
  obtain ⟨π, o, -, e, -⟩ := h.exists_proj
  have u (z) : (Label.pi (fun _ : Fin 1 => (T 3).label) Subsingleton.pairwise).cut .univ * s z = s z := by
    have := congr($((Label.mem_sections.1 (mem_passive.1 m z).1).1) (z 3))
    rw [Cuts.only_apply] at this
    change _ * s (update z 3 (z 3)) = s (update z 3 (z 3)) at this
    exact (congrArg (· * s z) (Apart.cut_univ (L := fun _ : Fin 1 => (T 3).label) Subsingleton.pairwise)).trans (by simpa [Bop.prod] using this)
  refine (e _).2 fun z => ?_
  let a (y) := (T 3).source.sec (z 3) * (π * (T 3).source.inv y)
  have off (y) : (a y).On (front T).allSitesᶜ := by
    have k (b : Fin 3) : (a y).On (T b.castSucc).label.allSitesᶜ :=
      have d := (T.disjoint (b.castSucc_ne_last)).subset_compl_left
      ((((T 3).source.on_sec _).mono d).mul ((o _ b.castSucc_ne_last).mul (((T 3).source.on_inv _).mono d))).mono
        (Set.compl_subset_compl.2 (Set.union_subset (T _).source.label_subset (T _).source.chart_subset))
    refine ((k 0).inter ((k 1).inter (k 2))).mono fun x m n => ?_
    obtain ⟨b, n⟩ := Set.mem_iUnion.1 ((Apart.allSites_pi _).le n)
    fin_cases b; exacts [m.1 n, m.2.1 n, m.2.2 n]
  have k : ∑ y ∈ (T 3).source.points, (front T).left (a y) ((isProduct T).slice (fun _ => y) s) = (isProduct T).slice (fun _ => z 3) s := by
    ext1 x
    have w (y) : update ![x 0, x 1, x 2, z 3] 3 y = ![x 0, x 1, x 2, y] := by funext b; fin_cases b <;> rfl
    simpa [(Cuts.off (off _)).left_apply, factors_pair, w, Finset.mul_sum, mul_assoc, a] using (e s).1 m ![x 0, x 1, x 2, z 3]
  replace k := congr(Φ₁ $k (Fin.init z))
  have w (y) : factors.leaf.pair (Fin.init z) (fun _ => y) = update z 3 y := by funext b; fin_cases b <;> rfl
  simp only [map_sum, l.own.left (off _), ← l.out u] at k
  simpa [(Cuts.off (off _)).left_apply, w, Finset.mul_sum, mul_assoc, a] using k

theorem app_mem {A} (o : IsOper A) (m : s ∈ T.passive Z) : T.label.app (fun i => lift (A i)) s ∈ T.passive Z :=
  h.mem_of_lifts ⟨.app o, fun _ w => slice_lift T o w _⟩ m

theorem app_onFactor_mem {a : Fin 4} (n : a ≠ 3) {A : σ → (Hs → Cl) → Hs → Cl} (o : IsOper A) (m : s ∈ T.passive Z) :
    T.label.app (fun i => onFactor (P := fun _ => Hs) a (A i)) s ∈ T.passive Z := by
  obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 n
  simpa only [lift_onFactor] using h.app_mem (o.onFactor (P := fun _ => Hs) (a := a)) m

theorem only_init_mem {V : Set (Fin 3 → G)} (v : MeasurableSet V) (m : s ∈ T.passive Z) : T.label.only (Fin.init ⁻¹' V) s ∈ T.passive Z :=
  h.mem_of_lifts ((isProduct T).lifts_only v) m

theorem only_mem {a : Fin 4} (n : a ≠ 3) {V : Set G} (v : MeasurableSet V) (m : s ∈ T.passive Z) : T.label.only (eval a ⁻¹' V) s ∈ T.passive Z := by
  obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 n
  exact h.only_init_mem (measurable_pi_apply a v) m

theorem pointJets_mem {a : Fin 4} (n : a ≠ 3) {V : Set G} (v : MeasurableSet V) (p t) (m : s ∈ T.passive Z) : T.label.pointJets a V p t s ∈ T.passive Z :=
  h.only_mem n v (h.app_onFactor_mem n (isOper_taylorPoly (.expo t) p) m)

theorem decode_mem {c} (l : (Bop.val c).range ≤ Z) : T.source.decode c ∈ T.passive Z := by
  obtain ⟨π, o, r, -⟩ := h.exists_proj
  refine mem_passive.2 fun z => ?_
  have e := (map_smul (T.apart.slice 3 z) (op c) _).trans (congrArg _ (T.apart.slice_tensor (Label.Source.separate _ T.disjoint) 3 z))
  rw [smul_smul, ← op_mul] at e
  have k : (Bop.val ((Bop.prod .univ fun b : {b : Fin 4 // b ≠ 3} => (T b).source.sec (z b)) * c)).range ≤ Z := by
    rw [r, (Bop.commute_prod fun (b : {b : Fin 4 // b ≠ 3}) _ => (o b b.2).commute ((T b).source.on_sec _) disjoint_compl_left).left_comm, (r c).1 l]
  rw [show T.apart.slice 3 z (T.source.decode c) = _ from e, map_smul, op_smul_eq_mul, ← Label.Source.proj,
    (Bop.range_le_idem_iff (T 3).source.proj_mul_proj).1 (k.trans h.le)]
  exact ⟨Submodule.smul_mem _ _ (T 3).source.sec_mem, k⟩

theorem sub_eq : T.source.sub (T.passive Z) = T.source.space ⊓ Z := by
  refine le_antisymm (le_inf (T.source.sub_le _) (opSpan_le_iff.2 ?_))
    (T.source.sub_eq _ ▸ inf_le_inf_left _ (le_of_ranges fun c l => le_opSpan (h.decode_mem l)))
  rintro c ⟨s, ⟨m, p⟩, e⟩
  obtain ⟨π, o, r, -, i⟩ := h.exists_proj
  have idem {c} := Bop.range_le_idem_iff (a := c) (T 3).source.proj_mul_proj
  have comm {x : Bop K} (k : ∀ a ≠ 3, x.On (T a).source.sitesᶜ) {g : Fin 4 → Bop K} (o : ∀ a, (g a).On (T a).source.sites) :=
    Bop.commute_prod (F := .univ) fun (b : {b : Fin 4 // b ≠ 3}) _ => (k b b.2).commute (o b) disjoint_compl_left
  have split : T.source.proj = _ := (Label.Source.proj_pi _ T.disjoint).trans (Bop.prod_split T.disjoint (fun a => (T a).source.on_proj) 3)
  have fix : (T 3).source.proj * c = c := by rw [← e, ← T.source.proj_mul_code m, split]; simp [← mul_assoc]
  have k : op (π * c) • T.source.sec = s := Jets.Fun.ext fun z => by
    have q (c : Bop K) : T.apart.slice 3 z (op c • T.source.sec) = _ := (map_smul (T.apart.slice 3 z) (op c) _).trans
      (congrArg _ (T.apart.slice_tensor (Label.Source.separate _ T.disjoint) 3 z))
    simp only [smul_smul, ← op_mul] at q
    have k := (r _).1 (mem_passive.1 p z).2
    rw [← T.source.code_smul_sec m, e] at k ⊢
    rw [q, map_smul, op_smul_eq_mul, ← Label.Source.proj,
      (comm (fun a n => (T 3).source.on_proj.mono (T.disjoint n).subset_compl_left) fun a => (T a).source.on_sec (z a)).left_comm, fix,
      (comm o fun a => (T a).source.on_sec (z a)).left_comm] at k
    rw [← update_eq_self 3 z]
    have := q (π * c)
    rw [k, ← q] at this
    exact DFunLike.congr_fun this (z 3)
  rw [← e, ← k, map_smul, op_smul_eq_mul, ← Label.Source.proj, split, mul_assoc, ← (comm o fun a => (T a).source.on_proj).left_comm, ← mul_assoc,
    idem.1 (((r π).2 i).trans h.le), r, ← mul_assoc, i]

end IsPassiveFactor
end SteinbergRankThree.Rotations
