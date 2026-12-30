import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.NarrowLeaf
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.SplittingOperator

noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι κ : Type} [MulAction G P] [Fintype ι] [Fintype κ] {S : Variety Ω G P}
  (π : Bool × κ ≃ ι) (g : κ → G) {T Z M : Tuple Ω G P ι} {U V : Tuple Ω G P κ} {ψ : ι → Cell G} {A N : Ω.Sub Unit} {R : Set Site} {Y : Sheaf Ω G P ι}

set_option linter.unusedSectionVars false

abbrev turn (p : Bool × κ) : G := cond p.1 (g p.2) 1

def joint (V : Tuple Ω G P κ) (Z : Tuple Ω G P ι) (ψ : ι → Cell G) (A N : Ω.Sub Unit) : ℝ :=
  exc (A ⊓ V.space) (N ⊔ univ.sup fun p => (V.frame p.2).D (Z.frame (π p)) ((ψ (π p)).about (turn g p))) / V.unit

@[simps] def half (T : Tuple Ω G P ι) (e : Bool) : Tuple Ω G P κ :=
  ⟨fun k => (T.frame (π (e, k))).translate (turn g (e, k)), fun _ _ n => T.disjoint (by simpa)⟩

theorem half_sites (T : Tuple Ω G P ι) (e) : (half π g T e).sites ⊆ T.sites := Set.iUnion_subset fun _ => T.subset_sites _

theorem half_disjoint (T : Tuple Ω G P ι) : Pairwise fun a b => Disjoint (half π g T a).sites (half π g T b).sites := fun _ _ n =>
  Set.disjoint_iUnion_left.2 fun _ => Set.disjoint_iUnion_right.2 fun _ => T.disjoint (by simp [n])

theorem half_space (T : Tuple Ω G P ι) : (half π g T false).space ⊓ (half π g T true).space = T.space :=
  eq_of_forall_le_iff fun _ => by simp [Tuple.le_space, π.surjective.forall]

theorem half_unit (T : Tuple Ω G P ι) : (half π g T true).unit * (half π g T false).unit = T.unit := by
  simp [Tuple.unit, ← π.prod_comp, Fintype.prod_prod_type]

def halves (f : ∀ i, S.Fits (Z.frame i) (ψ i)) (s : Z.sites ⊆ R) : Probe κ Bool R S :=
  ⟨fun e => ⟨(Z.frame <| π ⟨e, ·⟩), fun _ _ n => Z.disjoint (by simpa)⟩, fun e k => (ψ (π (e, k))).about (turn g (e, k)),
    fun e k => ⟨(turn g (e, k))⁻¹, by simpa [Cell.about_about] using f _⟩, fun _ => Set.iUnion_subset fun _ => (Z.subset_sites _).trans s⟩

theorem rel_halves (f : ∀ i, S.Fits (Z.frame i) (ψ i)) (s : Z.sites ⊆ R) (N T) : (halves π g f s).rel N (half π g T) = N ⊔ hang T Z ψ :=
  eq_of_forall_ge_iff fun _ => by simp [Probe.rel_eq, halves, hang, Frame.D_translate_left, Cell.about_about, π.surjective.forall, -Bool.forall_bool]

theorem exc_sup_eq_of_cuts {I J : Type} [Fintype I] [Fintype J] {F : Factors Ω I} (c : Cuts F A) (n : Plain F N) {D : J → Ω.Sub Unit} (d : ∀ j, Plain F (D j)) :
    exc A (N ⊔ univ.sup D) = exc A (A ⊓ N ⊔ univ.sup (A ⊓ D ·)) := by
  have (s : Finset J) : A ⊓ s.sup D = s.sup (A ⊓ D ·) := by
    induction s using cons_induction with
    | empty => simp
    | cons i s n e => rw [sup_cons, sup_cons, (c (d i)).2 (.finsetSup fun i _ => d i), e]
  rw [← this, ← (c n).2 (.finsetSup fun i _ => d i), excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_left_idem]

theorem joint_eq (y : Y.LiesOn V.sitesᶜ) :
    joint π g V Y.toTuple Y.cell Y.space (Y.space ⊓ Y.rel) = Y.unit * Y.number V (π.symm · |>.2) (turn g <| π.symm ·) := by
  let F := Y.sum V (Set.subset_compl_iff_disjoint_right.1 y.sites)
  have c : Cuts (factors F) (Y.space ⊓ V.space) := .inf (.finsetInf fun i _ => .frame (factors F) (.inl i)) (.finsetInf fun i _ => .frame (factors F) (.inr i))
  have null : Y.null V (π.symm · |>.2) (turn g <| π.symm ·) = Y.space ⊓ V.space ⊓ Y.rel ⊔
      univ.sup fun p => Y.space ⊓ V.space ⊓ (V.frame p.2).D (Y.frame (π p)) ((Y.cell (π p)).about (turn g p)) :=
    by rw [Sheaf.null, ← map_univ_equiv π, sup_map]; simp only [Function.comp_def, Equiv.coe_toEmbedding, π.symm_apply_apply, Frame.D_translate_left, inv_inv]
  rw [Sheaf.number, ← mul_div_assoc, mul_div_mul_left _ _ Y.unit_pos.ne', joint, null]
  have p (p : Bool × κ) : Plain (factors F) ((V.frame p.2).D (Y.frame (π p)) ((Y.cell (π p)).about (turn g p))) :=
    .D (A := F.frame (.inr p.2)) (B := F.frame (.inl (π p))) (.inl ⟨_, rfl⟩) (.inl ⟨_, rfl⟩) _
  rw [exc_sup_eq_of_cuts c (.of <| Sum.rec (fun i => .inl (inf_le_of_left_le (Y.space_le i))) fun i =>
    .inr (On.mono (Class.inf _ y.space y.rel) (Set.compl_subset_compl.2 (V.subset_sites i)))) p, ← inf_inf_distrib_left, inf_assoc]

variable [IsRich Ω] [S.Smooth] [Tight S] {w v : Width}

theorem tendsto_pairs (c : R.Countable) (t : Fresh S R T fun _ => w) (u : Fresh S R V fun _ => w + w) (f : ∀ i, S.Fits (Z.frame i) (ψ i)) (s : Z.sites ⊆ R)
    (wide : ∀ i, S.bound • (ψ i).peak ≤ w) (a : On R A) (n : On R N) :
    Tendsto (fun α : κ → Cell G => exc (A ⊓ T.space) (N ⊔ hang T Z ψ ⊔ univ.sup fun k => (T.frame (π (false, k))).D (T.frame (π (true, k))) (g k • α k)) /
      (T.unit * ∏ k, (α k).area)) (Filter.pi fun _ => G.thin) (𝓝 (joint π g V Z ψ A N)) := by
  have m (e k) : (half π g T e).frame k ∈ S.frames := S.translate_mem (t.mem _) _
  let B : StarFamily κ Unit S := ⟨(half π g T ·.isSome), fun _ => m _, (half_disjoint π g T).comp_of_injective (by decide)⟩
  have e : (fun e => B.T (cond e (some ()) none)) = half π g T := by ext (_ | _) : 1 <;> rfl
  have := B.tendsto_excess₂ (U := V) {()} (α := fun α _ => α) (fun _ => tendsto_eval_pi fun _ => G.thin) c (fun _ => t.off.mono_right (half_sites ..))
    { u with width k := by simp [StarFamily.width_eq, B, u.width, t.width] } (v := (cond · (some ()) none)) (p := halves π g f s)
    (fun _ => by simp [halves, B, t.width, wide]) a n
  rw [e, rel_halves, Probe.rel_eq] at this
  refine this.congr fun α => congrArg₂ (· / ·) ?_ ?_
  · simp [StarFamily.top, StarFamily.starDiagonals, B, half_space, hang, Frame.D_translate_right]
  rw [StarFamily.unit_eq, ← half_unit π g T]; simp [B]; ring

theorem tendsto_joint {w : ι → Width} (c : R.Countable) (m : Fresh S R M w) (u : Fresh S (R ∪ M.sites) U fun _ => v)
    (h : Fresh S R V fun k => v + (w (π (true, k)) + w (π (false, k)))) (y : Y.LiesOn R) (f : ∀ i, S.Fits (Y.frame i) (Y.cell i)) (wide : ∀ i, (Y.frame i).width ≤ w i) :
    Tendsto (fun β => joint π g U M (fun _ => β) (Y.space ⊓ M.space) (rels Y M) / (M.unit * β.area ^ (2 * Fintype.card κ))) G.thin
      (𝓝 (Y.unit * Y.number V (π.symm · |>.2) (turn g <| π.symm ·))) := by
  obtain ⟨a, b⟩ := Set.disjoint_union_left.1 u.off
  let B := StarFamily.of U (half π g M) u.mem (fun _ _ => S.translate_mem (m.mem _) _) (fun _ => b.symm.mono_right (half_sites ..)) (half_disjoint π g M)
  have := B.tendsto_excess₂ (U := V) univ (fun e k => tendsto_conj (turn g (e, k))) c (Option.rec a fun _ => m.off.mono_right (half_sites ..))
    { h with width k := by simp [StarFamily.width_eq, B, StarFamily.of, u.width, m.width, h.width] } (v := some) (p := halves π g f y.sites)
    (fun _ => by simpa [halves, B, StarFamily.of, m.width] using fun _ => (f _).wide.trans (wide _)) y.space (Class.inf _ y.space y.rel)
  rw [show (B.T <| some ·) = half π g M from rfl, rel_halves, Probe.rel_eq] at this
  rw [← joint_eq π g (y.mono h.off.subset_compl_right)]
  refine this.congr fun α => ?_
  rw [joint, div_div]
  congr 2
  · rw [← half_space π g M]; simp [StarFamily.top, B, StarFamily.of]; ac_rfl
  · exact eq_of_forall_ge_iff fun _ => by simp [rels, StarFamily.starDiagonals, hang, B, StarFamily.of, Frame.D_translate_right, Cell.translate_about, -Fintype.univ_bool]
  rw [StarFamily.unit_eq, ← half_unit π g M]; simp [B, StarFamily.of, -mul_eq_mul_left_iff]; ring

end SteinbergForms.Minors.Modules
