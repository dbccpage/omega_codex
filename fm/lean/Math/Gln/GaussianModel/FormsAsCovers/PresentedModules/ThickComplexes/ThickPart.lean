import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.Length
import Gln.GaussianModel.Ramanujan.LengthCategory.CompleteLattice

noncomputable section
namespace FormsAsCovers.Language.Thick
open CategoryTheory Limits RamanujanBound Filter Topology
open FormsAsCovers.Shear.Good (Short)
set_option linter.unusedSectionVars false

section
variable {C : Type*} [Category C] [Abelian C] [SemiLength C] {W X Y Z : C}

def gap (u : X ⟶ Y) (v : X ⟶ Z) : ℝ := rank (kernel.ι u ≫ v)

theorem rank_le_gap (f : W ⟶ X) (u : X ⟶ Y) (v : X ⟶ Z) : rank (f ≫ v) ≤ rank (f ≫ u) + gap u v := by
  have k := rank_sylvester (kernel.ι (f ≫ u)) (f ≫ v)
  have l := rank_comp_le_right (kernel.lift u (kernel.ι (f ≫ u) ≫ f) (by simp)) (kernel.ι u ≫ v)
  rw [kernel.lift_ι_assoc, Category.assoc] at l
  rw [rank_of_mono, len_kernel] at k
  unfold gap; linarith

theorem gap_le {u : X ⟶ Y} {v : X ⟶ Z} {p : Y ⟶ W} {q} (e : u ≫ p = v ≫ q) : gap u v + rank (v ≫ q) ≤ rank v := by
  simpa [← e, gap] using rank_frobenius (kernel.ι u) v q

variable {C : Type*} [Category C] [Abelian C] [Length C] {X Y Z : C}
open GaussianFoundations

theorem gap_eq (u : X ⟶ Y) (v : X ⟶ Z) : gap u v = rk (kernelSubobject u) - rk (kernelSubobject u ⊓ kernelSubobject v) := by
  set A := kernelSubobject u
  have e : gap u v = rank (A.arrow ≫ v) := by rw [← kernelSubobject_arrow_assoc, rank_epi_comp, gap]
  have k := rank_frobenius (Subobject.ofLE (A ⊓ kernelSubobject v) A inf_le_left) A.arrow v
  have l := len_subobject_mono (le_inf (Subobject.mk_le_of_comm (f := kernel.ι (A.arrow ≫ v) ≫ A.arrow) _ rfl)
    (Subobject.mk_le_of_comm (factorThruKernelSubobject v (kernel.ι (A.arrow ≫ v) ≫ A.arrow) (by simp)) (factorThruKernelSubobject_comp_arrow ..)))
  rw [Subobject.ofLE_arrow_assoc, ← Subobject.ofLE_arrow_assoc inf_le_right v, kernelSubobject_arrow_comp, comp_zero, rank_zero, rank_of_mono,
    rank_of_mono A.arrow] at k
  rw [len_mk, len_kernel] at l
  rw [rk_subobject, rk_subobject]; linarith

theorem gap_symm (u : X ⟶ Y) (v : X ⟶ Z) : gap u v + rank u = gap v u + rank v := by
  rw [gap_eq, gap_eq, inf_comm, rk_subobject (kernelSubobject u), rk_subobject (kernelSubobject v), len_kernelSubobject, len_kernelSubobject]; ring

theorem dist_kernel (u : X ⟶ Y) (v : X ⟶ Z) : dist (kernelSubobject u) (kernelSubobject v) = gap u v + gap v u := by
  rw [gap_eq, gap_eq, inf_comm (kernelSubobject v), show ∀ A B : Subobject X, dist A B = GaussianFoundations.exc A B + GaussianFoundations.exc B A from fun _ _ => rfl, GaussianFoundations.exc, GaussianFoundations.exc, sup_comm (kernelSubobject v)]
  linarith [rk_sup_add_inf (kernelSubobject u) (kernelSubobject v)]

theorem exists_limit [CauchyComplete C] {Y : ℕ → C} (u : ∀ n, X ⟶ Y n) (h : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, gap (u m) (u n) ≤ ε) :
    ∃ (F : C) (π : X ⟶ F), Epi π ∧ ∀ ε > 0, ∀ᶠ n in atTop, gap (u n) π + gap π (u n) < ε := by
  obtain ⟨K, t⟩ := cauchySeq_tendsto_of_complete (u := fun n => kernelSubobject (u n)) <| Metric.cauchySeq_iff.2 fun ε p =>
    (h (ε / 3) (by positivity)).imp fun k h m a n b => by linarith [dist_kernel (u m) (u n), h m a n b, h n b m a]
  have e : K = kernelSubobject (cokernel.π K.arrow) := (le_kernelSubobject _ _ (cokernel.condition _)).eq_of_not_lt fun l =>
    (RankLattice.rk_strictMono l).ne (by rw [rk_subobject, rk_subobject, len_kernelSubobject, rank_of_epi, len_cokernel, rank_of_mono]; ring)
  exact ⟨_, cokernel.π K.arrow, inferInstance, by simpa only [← dist_kernel, ← e] using Metric.tendsto_nhds.1 t⟩
end

variable {G B S : Type} [AddCommGroup G] [Module ℝ G] [Ring B] [SetLike S B] {𝒜 : G → S} {h : G} [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜]
  {C : Type*} [Category C] [Abelian C] {δ ε : ℝ} {s : B} {X Y Z : GrMod 𝒜 C}

theorem act_comm (M : GrMod 𝒜 C) {a b c : G} {x y : B} (k : Commute x y) (m : x ∈ 𝒜 (b - a)) (n : y ∈ 𝒜 (c - a)) (d) :
    M.act a b x ≫ M.act b d y = M.act a c y ≫ M.act c d x := by rw [M.act_comp m, M.act_comp n, k.eq]

namespace Narrow
variable [Length C] (N : Narrow 𝒜 h) (M : GrMod 𝒜 C) (a : G)

theorem exists_gap_le (pos : 0 < ε) : ∃ η > 0, ∀ δ ≤ η, ∀ δ' ≤ η, ∀ s ∈ N.sec δ, ∀ t ∈ N.sec δ', rank (M.act a (a + δ' • h) t) ≤ N.thickLength M a + ε →
    gap (M.act a (a + δ • h) s) (M.act a (a + δ' • h) t) ≤ 4 * ε := by
  obtain ⟨η, p, k⟩ := N.le_rank M a pos
  refine ⟨_, half_pos p, fun δ l δ' l' s m t n w => ?_⟩
  classical
  obtain ⟨u, i, c, v⟩ := N.exists_worst M a pos (half_pos p) {s, t}
  have x := gap_le (act_comm M (a := a) (b := a + δ • h) (c := a + (η / 2) • h) (c s (by simp)).symm (mem_sub m) (mem_sub i) (a + (η / 2 + δ) • h))
  have y := gap_le (act_comm M (a := a) (c := a + δ' • h) (b := a + (η / 2) • h) (c t (by simp)) (mem_sub i) (mem_sub n) (a + (δ' + η / 2) • h))
  rw [M.act_comp (mem_sub i)] at x
  rw [M.act_comp (mem_sub n)] at y
  refine (rank_le_gap _ (M.act a (a + (η / 2) • h) u) _).trans ?_
  rw [← gap]
  linarith [k _ (by linarith) _ (N.mul i m) _ (add_sub_cancel_left ..), k _ (by linarith) _ (N.mul n i) _ (add_sub_cancel_left ..)]

variable [CauchyComplete C] (N : Narrow 𝒜 h) (M : GrMod 𝒜 C) (a : G)

theorem exists_row : ∃ (F : C) (π : M.obj a ⟶ F), Epi π ∧ len F = N.thickLength M a ∧
    ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ s ∈ N.sec δ, gap (M.act a (a + δ • h) s) π ≤ ε := by
  choose u m _ w using fun n : ℕ => N.exists_worst M a (Nat.one_div_pos_of_nat (n := n)) (Nat.one_div_pos_of_nat (n := n)) ∅
  have small {ε : ℝ} (p : 0 < ε) : ∀ᶠ n : ℕ in atTop, 1 / (n + 1 : ℝ) ≤ ε := tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p
  obtain ⟨F, π, e, t⟩ := exists_limit (fun n : ℕ => M.act a (a + (1 / (n + 1 : ℝ)) • h) (u n)) fun ε p => by
    replace p : 0 < ε / 4 := by positivity
    obtain ⟨η, q, k⟩ := N.exists_gap_le M a p
    exact (eventually_atTop.1 ((small q).and (small p))).imp fun _ l i x j y =>
      (k _ (l i x).1 _ (l j y).1 _ (m i) _ (m j) (by linarith [w j, (l j y).2])).trans (by linarith)
  refine ⟨F, π, e, eq_of_forall_dist_le fun ε p => ?_, fun ε p => ?_⟩
  · obtain ⟨η, q, k⟩ := N.le_rank M a (half_pos p)
    obtain ⟨n, t, l, l'⟩ := ((t _ (half_pos p)).and ((small q).and (small (half_pos p)))).exists
    set f := M.act a (a + (1 / (n + 1 : ℝ)) • h) (u n)
    have : 0 ≤ gap f π := rank_nonneg _
    have : 0 ≤ gap π f := rank_nonneg _
    refine abs_sub_le_iff.2 ⟨?_, ?_⟩ <;> linarith [gap_symm f π, rank_of_epi π, w n, k _ l _ (m n) _ (add_sub_cancel_left ..)]
  replace p : 0 < ε / 5 := by positivity
  obtain ⟨η, q, k⟩ := N.exists_gap_le M a p
  obtain ⟨n, t, l, l'⟩ := ((t _ p).and ((small q).and (small p))).exists
  filter_upwards [Ioc_mem_nhdsGT q] with δ d s i
  set f := M.act a (a + (1 / (n + 1 : ℝ)) • h) (u n)
  refine (rank_le_gap _ f _).trans ?_
  rw [← gap]
  linarith [k _ d.2 _ l s i _ (m n) (by linarith [w n]), show 0 ≤ gap π f from rank_nonneg _]

def row : C := (N.exists_row M a).choose

def toRow : M.obj a ⟶ N.row M a := (N.exists_row M a).choose_spec.choose

instance : Epi (N.toRow M a) := (N.exists_row M a).choose_spec.choose_spec.1

theorem len_row : len (N.row M a) = N.thickLength M a := (N.exists_row M a).choose_spec.choose_spec.2.1

theorem gap_toRow (p : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ s ∈ N.sec δ, gap (M.act a (a + δ • h) s) (N.toRow M a) ≤ ε :=
  (N.exists_row M a).choose_spec.choose_spec.2.2 ε p

theorem toRow_gap (p : 0 < ε) (T : Finset B) : ∀ᶠ δ in 𝓝[>] 0, ∃ s ∈ N.sec δ, (∀ x ∈ T, Commute s x) ∧ gap (N.toRow M a) (M.act a (a + δ • h) s) ≤ ε := by
  filter_upwards [N.gap_toRow M a (half_pos p), self_mem_nhdsWithin] with δ k q
  obtain ⟨s, m, c, l⟩ := N.exists_worst M a (half_pos p) q T
  exact ⟨s, m, c, by linarith [k s m, gap_symm (N.toRow M a) (M.act a (a + δ • h) s), rank_of_epi (N.toRow M a), N.len_row M a]⟩

theorem exists_desc {a b} (φ : X.obj a ⟶ Y.obj b) (x : B)
    (c : ∀ δ, ∀ s ∈ N.sec δ, Commute s x → ∃ p, X.act a (a + δ • h) s ≫ p = φ ≫ Y.act b (b + δ • h) s) : ∃ ψ, N.toRow X a ≫ ψ = φ ≫ N.toRow Y b := by
  refine ⟨_, Abelian.comp_epiDesc _ _ (rank_eq_zero_iff.1 ((rank_nonneg _).antisymm' (le_of_forall_pos_le_add fun ε p => ?_)))⟩
  obtain ⟨δ, k, s, m, i, l⟩ := ((N.gap_toRow Y b (half_pos p)).and (N.toRow_gap X a (half_pos p) {x})).exists
  obtain ⟨q, e⟩ := c δ s m (by simpa using i)
  have := rank_le_gap (kernel.ι (N.toRow X a) ≫ φ) (Y.act b (b + δ • h) s) (N.toRow Y b)
  rw [Category.assoc, Category.assoc, ← e, ← Category.assoc _ _ q] at this
  linarith [k s m, (rank_comp_le_left _ q).trans l]

theorem exists_act (b x) : ∃ ψ, N.toRow M a ≫ ψ = M.act a b x ≫ N.toRow M b :=
  M.act_decompose a b x ▸ N.exists_desc _ _ fun _ _ m c => ⟨_, act_comm M c (mem_sub m) (SetLike.coe_mem _) _⟩

def rowAct (b x) := (N.exists_act M a b x).choose

@[reassoc (attr := simp)] theorem toRow_act (b x) : N.toRow M a ≫ N.rowAct M a b x = M.act a b x ≫ N.toRow M b := (N.exists_act M a b x).choose_spec

def rowMap (f : X ⟶ Y) (a) := (N.exists_desc (f.app a) 1 fun _ _ _ _ => ⟨_, f.comm ..⟩).choose

@[reassoc (attr := simp)] theorem toRow_map (f : X ⟶ Y) (a) : N.toRow X a ≫ N.rowMap f a = f.app a ≫ N.toRow Y a :=
  (N.exists_desc (f.app a) 1 fun _ _ _ _ => ⟨_, f.comm ..⟩).choose_spec

variable (C) in
@[reducible] def part : GrMod 𝒜 C ⥤ GrMod 𝒜 C where
  obj M :=
    { obj a := N.row M a
      act a b := .mk' (N.rowAct M a b) fun _ _ => (cancel_epi (N.toRow M a)).1 <| by
        simp only [Preadditive.comp_add, toRow_act, AddMonoidHom.map_add, Preadditive.add_comp]
      act_of_ne {_ a _ _} m n := zero_of_epi_comp (N.toRow M a) ((N.toRow_act ..).trans (by rw [M.act_of_ne m n, zero_comp]))
      act_one a := (cancel_epi_id (N.toRow M a)).1 ((N.toRow_act ..).trans (by rw [M.act_one, Category.id_comp]))
      act_mul {_ a _ _} c y m e := (cancel_epi (N.toRow M a)).1 <| by
        simp only [AddMonoidHom.mk'_apply, toRow_act, toRow_act_assoc, M.act_mul c y m e, Category.assoc] }
  map {X _} f := ⟨N.rowMap f, fun a _ _ => (cancel_epi (N.toRow X a)).1 <| by
    simp only [AddMonoidHom.mk'_apply, toRow_act, toRow_act_assoc, toRow_map, toRow_map_assoc, f.comm_assoc]⟩
  map_id M := GrMod.hom_ext fun a => (cancel_epi_id (N.toRow M a)).1 ((N.toRow_map ..).trans (Category.id_comp _))
  map_comp {X _ _} _ _ := GrMod.hom_ext fun a => (cancel_epi (N.toRow X a)).1 <| by simp only [GrMod.comp_app, toRow_map, toRow_map_assoc, Category.assoc]

instance : (N.part C).Additive := ⟨fun {X _ _ _} => GrMod.hom_ext fun a => (cancel_epi (N.toRow X a)).1 <| by
  simp only [GrMod.add_app, Preadditive.comp_add, toRow_map, Preadditive.add_comp]⟩

abbrev toPart : M ⟶ (N.part C).obj M := ⟨N.toRow M, fun _ _ _ => (N.toRow_act ..).symm⟩

instance : Epi (N.toPart M) := (GrMod.epi_iff _).2 fun a => inferInstanceAs (Epi (N.toRow M a))

@[reassoc] theorem toPart_map (f : X ⟶ Y) : N.toPart X ≫ (N.part C).map f = f ≫ N.toPart Y := GrMod.hom_ext (N.toRow_map f)

instance : (N.part C).PreservesEpimorphisms := ⟨fun f _ => epi_of_epi_fac (N.toPart_map f)⟩

instance : (N.part C).PreservesMonomorphisms := ⟨fun {X Y} f _ => (GrMod.mono_iff _).2 fun a => (mono_iff_rank (N.rowMap f a)).2 <|
  (rank_le_src _).antisymm <| le_of_forall_pos_le_add fun ε p => by
    obtain ⟨δ, k, s, m, -, l⟩ := ((N.eventually_le X a (half_pos p)).and (N.toRow_gap Y a (half_pos p) ∅)).exists
    have := rank_le_gap (f.app a) (N.toRow Y a) (Y.act a (a + δ • h) s)
    rw [← f.comm, rank_comp_mono, ← toRow_map, rank_epi_comp] at this
    linarith [k s m, N.len_row X a]⟩

theorem isThick_part : N.IsThick ((N.part C).obj M) := .of_injective fun a ε p => by
  obtain ⟨η, q, k⟩ := N.le_rank M a (half_pos p)
  filter_upwards [Ioo_mem_nhdsGT q] with δ d s m
  obtain ⟨u, ⟨t, n, -, l⟩, i⟩ := ((N.toRow_gap M (a + δ • h) (half_pos p) ∅).and (Ioo_mem_nhdsGT (sub_pos.2 d.2))).exists
  have := rank_le_gap (M.act a _ s) (N.toRow M (a + δ • h)) (M.act _ (a + δ • h + u • h) t)
  rw [← toRow_act, rank_epi_comp (N.toRow M a), M.act_comp (mem_sub m)] at this
  change len (N.row M a) ≤ rank (N.rowAct M a _ s) + ε
  linarith [N.len_row M a, k _ (by linarith [i.2]) _ (N.mul m n) (a + δ • h + u • h) (by module)]

variable (C) in
@[reducible] def thin : GrMod 𝒜 C ⥤ GrMod 𝒜 C where
  obj M := kernel (N.toPart M)
  map f := kernel.map _ _ f _ (N.toPart_map f)
  map_id _ := equalizer.hom_ext (by simp)
  map_comp _ _ := equalizer.hom_ext (by simp)

instance : (N.thin C).Additive := ⟨by intros; apply equalizer.hom_ext; simp⟩

theorem len_thin : len (((N.thin C).obj M).obj a) = len (M.obj a) - N.thickLength M a :=
  N.len_row M a ▸ eq_sub_of_add_eq ((isAdditive_len.comp (GrMod.eval 𝒜 C a)).of_epi (N.toPart M)).symm

end Narrow
end FormsAsCovers.Language.Thick
