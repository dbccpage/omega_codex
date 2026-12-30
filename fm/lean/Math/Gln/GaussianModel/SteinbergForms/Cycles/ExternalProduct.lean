import Gln.GaussianModel.SteinbergForms.Cycles.SplittingTransport
import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.Endomorphisms

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι ι' κ κ' : Type} [MulAction G P] [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : Variety Ω G P} {F : S.Ground} {U V : Set Site} {v v' ε : ℝ} {Y : Sheaf Ω G P ι} {Y' : Sheaf Ω G P ι'} {cells : Finset (Cell G)}
set_option linter.unusedSectionVars false

theorem Tuple.Within.rk_le {T : Tuple Ω G P ι} (w : T.Within F v) : rk T.space ≤ G.vol (fun _ => v) ^ Fintype.card ι * T.unit := by
  rw [T.rk_space, mul_comm, ← card_univ, ← prod_const]
  exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun i _ => (G.vol_pos (T.frame i).width_pos).le) fun i _ =>
    G.vol_mono (T.frame i).width_pos.le fun a => (w.width i a).2) T.unit_pos.le

namespace Cycle
variable {f g φ p φ' p' : Ω.Map Unit Unit} {A B A' B' : Ω.Sub Unit}

theorem image_inf (i : Indep f.graph B) (j : Indep A B) : f.image (A ⊓ B) = f.image A ⊓ B := by
  have k : Indep f.ker B := Class.HasMap.preimage (P := Apart B) i (Class.bot _)
  refine (eq_of_le_of_rk_le ?_ ?_).symm
  · have := map_inf_pow (X := f.graph ⊓ A.comap .fst) (Q := B) (by indep) .snd
    rintro y ⟨a, b⟩
    obtain ⟨x, m, rfl⟩ := Lin.Map.mem_image.1 a
    obtain ⟨z, h, e⟩ := Lin.Sub.mem_map.1 (this.ge (x := f x) (Lin.Sub.mem_inf.2
      ⟨Lin.Sub.mem_map.2 ⟨Sum.elim x (f x), by simpa [Lin.Map.mem_graph], by simp⟩, by simpa using b⟩))
    simp only [Lin.Sub.mem_inf, Lin.Map.mem_graph, Lin.Sub.mem_comap, Mat.pull_app, Lin.Sub.mem_pow] at h e
    exact Lin.Map.mem_image.2 ⟨_, ⟨h.1.2, h.2 (.inl ())⟩, h.1.1.trans e⟩
  · rw [Indep.rk_inf (Class.HasMap.image (P := Apart B) i j), f.rk_image, f.rk_image, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, j.rk_inf, (j.inf_left k).rk_inf, sub_mul]

theorem image_mul (o : On U f.graph) (a : On U A) (o' : On Uᶜ g.graph) (b : On Uᶜ B) : (f * g).image (A ⊓ B) = f.image A ⊓ g.image B := by
  have := Class.HasMap.image o' b
  rw [show f * g = f.comp g from rfl, Lin.Map.image_comp, inf_comm, image_inf (f := g) (by sites) (by sites), inf_comm, image_inf (by sites) (by sites)]

theorem excess_inf_eq_mul_rank (a : On U A) (a' : On U A') (b : On Uᶜ B) : exc (A ⊓ B) A' = exc A A' * rk B := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, Indep.rk_inf (by sites), Indep.rk_inf (R := A ⊓ A') (by sites), sub_mul]

theorem finsetSup_inf {I : Type} {s : Finset I} {A : I → Ω.Sub Unit} (h : ∀ i, Indep (A i) B) : s.sup A ⊓ B = s.sup fun i => A i ⊓ B := by
  simpa using finsetSup_inf_pow (s := s) fun i _ => h i

theorem excess_prod₂ (a : On U A) (a' : On U A') (b : On Uᶜ B) (b' : On Uᶜ B') (l : A' ≤ A) (k : B' ≤ B) :
    exc (A ⊓ B) (A' ⊓ B ⊔ A ⊓ B') = exc A A' * exc B B' := by
  have h := rk_sup_add_inf (A' ⊓ B) (A ⊓ B')
  rw [inf_inf_inf_comm, inf_eq_left.2 l, inf_eq_right.2 k, (On.indep_compl a' b).rk_inf, (On.indep_compl a b').rk_inf, (On.indep_compl a' b').rk_inf] at h
  rw [excess_of_ge₂ l, excess_of_ge₂ k, excess_of_ge₂ (sup_le (by gcongr) (by gcongr)), (On.indep_compl a b).rk_inf]; linarith

end Cycle
namespace Sheaf
open SteinbergForms.Cycle
variable (h : Y.LiesOn U) (h' : Y'.LiesOn Uᶜ)

@[simp] theorem mul_toTuple : (Y.mul Y' h h').toTuple = Y.sum Y'.toTuple (disjoint_compl_right.mono h.sites h'.sites) := rfl

theorem LiesOn.mul (a : Y.LiesOn V) (b : Y'.LiesOn V) : (Y.mul Y' h h').LiesOn V :=
  ⟨Sum.forall.2 ⟨a.frame, b.frame⟩, by rw [mul_rel]; sites [a.rel, a.space, b.rel, b.space]⟩

theorem null_mul {M : Tuple Ω G P κ} {M' : Tuple Ω G P κ'} (m : M.sites ⊆ U) (m' : M'.sites ⊆ Uᶜ) (o : Y.LiesOn M.sitesᶜ) (o' : Y'.LiesOn M'.sitesᶜ) (π π' g g') :
    (Y.mul Y' h h').null (M.sum M' (disjoint_compl_right.mono m m')) (Sum.map π π') (Sum.elim g g') =
      Y.null M π g ⊓ (Y'.space ⊓ M'.space) ⊔ Y.space ⊓ M.space ⊓ Y'.null M' π' g' := by
  have k {ι κ} [Fintype ι] [Fintype κ] {Y : Sheaf Ω G P ι} {M : Tuple Ω G P κ} {U B} (h : Y.LiesOn U) (m : M.sites ⊆ U) (b : On Uᶜ B) (π g) :
      Y.null M π g ⊓ B = Y.space ⊓ M.space ⊓ Y.rel ⊓ B ⊔
        univ.sup fun i => Y.space ⊓ M.space ⊓ ((M.frame (π i)).translate (g i)⁻¹).D (Y.frame i) (Y.cell i) ⊓ B := by
    have a := Class.inf _ h.space (On.mono M.on_space m)
    have d (i) := Class.inf _ a (On.mono (((M.frame (π i)).translate (g i)⁻¹).on_D (Y.frame i) (Y.cell i))
      (Set.union_subset ((M.subset_sites _).trans m) (h.frame i)))
    rw [null, Indep.sup_inf (On.indep_compl (Class.inf _ a h.rel) b) (On.indep_compl (Class.finsetSup _ fun i _ => d i) b),
      finsetSup_inf fun i => On.indep_compl (d i) b]
  have := h.space; have := h'.space; have := h.rel; have := h'.rel; have := M.on_space; have := M'.on_space
  rw [k h m (by sites), inf_comm _ (Y'.null ..), k h' m' (by sites), sup_sup_sup_comm, null]; congr 1
  · rw [mul_toTuple, Tuple.sum_space, Tuple.sum_space, inf_right_comm, inf_eq_right.2 (show (Y.mul Y' h h').rel ≤ _ from
      sup_le (inf_le_inf_right _ inf_le_left) (inf_le_inf_left _ inf_le_left)), mul_rel, Indep.sup_inf]
    · congr 1 <;> ac_rfl
    all_goals sites [o.rel, o.space, o'.rel, o'.space]
  · rw [← univ_disjSum_univ, sup_disjSum]; congr 1 <;> refine sup_congr rfl fun i _ => ?_ <;> simp <;> ac_rfl

theorem number_mul {M : Tuple Ω G P κ} {M' : Tuple Ω G P κ'} (m : M.sites ⊆ U) (m' : M'.sites ⊆ Uᶜ) (o : Y.LiesOn M.sitesᶜ) (o' : Y'.LiesOn M'.sitesᶜ)
    (π π' g g') : (Y.mul Y' h h').number (M.sum M' (disjoint_compl_right.mono m m')) (Sum.map π π') (Sum.elim g g') =
      Y.number M π g * Y'.number M' π' g' := by
  rw [number, null_mul h h' m m' o o', mul_toTuple, Tuple.sum_space, Tuple.sum_space, inf_inf_inf_comm, excess_prod₂ (U := U) (by sites [h.space, M.on_space])
    (by sites [h.null M π g]) (by sites [h'.space, M'.on_space]) (by sites [h'.null M' π' g']) (null_le ..) (null_le ..)]
  simp only [number, Tuple.sum_unit]; ring

namespace Splitting
variable (s : Y.Splitting F v ε cells)

structure LiesOn (U : Set Site) : Prop where
  M : s.M.sites ⊆ U
  M' : s.M'.sites ⊆ U
  C : On U s.C
  C' : On U s.C'
  φ : On U s.φ.graph
  p : On U s.p.graph

theorem LiesOn.mono {s : Y.Splitting F v ε cells} (a : s.LiesOn U) (l : U ⊆ V) : s.LiesOn V :=
  ⟨a.M.trans l, a.M'.trans l, On.mono a.C l, On.mono a.C' l, On.mono a.φ l, On.mono a.p l⟩

include s h in
theorem exists_off (u : U.Countable) (c : V.Countable) (d : Disjoint V U) :
    ∃ (t : Y.Splitting F v ε cells) (R : Set Site), R.Countable ∧ U ⊆ R ∧ Disjoint V R ∧ t.LiesOn R := by
  obtain ⟨A, a, o⟩ := exists_on ((s.C.prod s.C').prod (s.φ.graph.prod s.p.graph))
  have n := a.union (s.M.countable.union s.M'.countable)
  obtain ⟨g, f, e⟩ := exists_perm_disjoint u n c d
  rw [← h.move_eq f]
  refine ⟨s.move g, U ∪ _, u.union (n.image g), Set.subset_union_left, d.union_right e, .mono ?_ Set.subset_union_right⟩
  have o₁ : On A (s.C.prod s.C') := by simpa using Class.map _ (f := .fst) o
  have o₂ : On A (s.φ.graph.prod s.p.graph) := by simpa using Class.map _ (f := .snd) o
  refine ⟨?_, ?_, On.image (On.inl ?_) g, On.image (On.inl ?_) g, ?_, ?_⟩
  iterate 2 simp only [move_M, move_M', Tuple.move_sites]; exact Set.image_mono (by sites)
  · simpa using Class.map _ (f := .fst) o₁
  · simpa using Class.map _ (f := .snd) o₁
  all_goals simp only [move_φ, move_p, ← Hom.map_graph]; refine On.image (On.inl ?_) g
  · simpa using Class.map _ (f := .fst) o₂
  · simpa using Class.map _ (f := .snd) o₂

theorem image_φ : s.φ.image (s.C ⊓ s.M.space ⊓ Y.space) = s.C' ⊓ s.M'.space ⊓ Y.space := by
  obtain ⟨_, _, -, _⟩ := s.lies
  rw [image_inf (by sites [s.apart.space]) (by sites [s.apart.space, s.M.on_space]), s.onto]

theorem image_p : s.p.image (s.C ⊓ s.M.space ⊓ Y.space) ≤ s.C' ⊓ s.M'.space ⊓ Y.space :=
  s.into.trans (by rw [inf_assoc, inf_comm _ Y.space]; exact inf_le_inf_left _ (null_le ..))

theorem image_q (X) : (s.φ - s.p).image X ≤ s.φ.image X ⊔ s.p.image X := Lin.Map.image_le_iff.2 fun y m => Lin.Map.mem_preimage.2 <|
  sub_mem (le_sup_left (a := s.φ.image X) (Lin.Map.mem_image.2 ⟨y, m, rfl⟩)) (le_sup_right (a := s.φ.image X) (Lin.Map.mem_image.2 ⟨y, m, rfl⟩))

theorem rk_target : rk (s.C' ⊓ s.M'.space) ≤ G.vol (fun _ => v) ^ Fintype.card ι * (rk s.C' * s.M'.unit) := by
  rw [Indep.rk_inf (by sites [s.lies.2.2.1, s.M'.on_space]), mul_left_comm]; exact mul_le_mul_of_nonneg_left s.within.2.rk_le (rk_nonneg _)

theorem rk_target' (w : Y.Within F v) {B} (l : G.vol (fun _ => v) ^ Fintype.card ι ≤ B) :
    rk (s.C' ⊓ s.M'.space ⊓ Y.space) ≤ B * (rk s.C' * s.M'.unit) * (B * Y.unit) := by
  have h := s.rk_target.trans (mul_le_mul_of_nonneg_right l (mul_pos s.pos s.M'.unit_pos).le)
  rw [Indep.rk_inf (by sites [s.lies.1, s.lies.2.2.1, s.M'.on_space, s.apart.space])]
  exact mul_le_mul h (w.rk_le.trans (mul_le_mul_of_nonneg_right l Y.unit_pos.le)) (rk_nonneg _) ((rk_nonneg _).trans h)

end Splitting
end Sheaf
end SteinbergForms
