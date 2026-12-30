import Gln.GaussianModel.MaassForms.Curve.Values
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.RichFields.Complement
import Gln.GaussianModel.MaassForms.RichFields.PointCalculus

noncomputable section
namespace Maass.Factor
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

section Lattice
variable {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {a b c : α}

theorem excess_sup_left₃ (a b c : α) : exc (a ⊔ b) c = exc a (b ⊔ c) + exc b c := by simp [exc, sup_assoc]

theorem excess_le_excess_sup_add (a b c : α) : exc a c ≤ exc a (b ⊔ c) + exc b c := excess_sup_left₃ a b c ▸ excess_mono₃ le_sup_left le_rfl

theorem excess_eq_add_of_le (a : α) (l : c ≤ b) : exc a c = exc a b + exc (a ⊓ b) c := by simp [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_of_le_right l]

theorem excess_inf_right_of_le (b : α) (l : a ≤ c) : exc a (b ⊓ c) = exc a b := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm b, ← inf_assoc, inf_of_le_left l]

theorem excess_graded₂ [IsModularLattice α] {s : α} (h : s ≤ a) (l : c ≤ b) : exc a (s ⊔ c) = exc a (s ⊔ b) + exc (a ⊓ b) (s ⊔ c) := by
  rw [excess_eq_add_of_le a (sup_le_sup_left l s), inf_comm, sup_inf_assoc_of_le _ h, sup_comm s (b ⊓ a), excess_sup_left₃, inf_comm]; simp

theorem excess_finset_inf_le [OrderTop α] {I : Type*} (a : α) (s : Finset I) (b : I → α) : exc a (s.inf b) ≤ ∑ i ∈ s, exc a (b i) := by
  induction s using Finset.cons_induction with
  | empty => simp [exc]
  | cons i s _ ih => rw [Finset.inf_cons, Finset.sum_cons]; exact (excess_inf_le₂ ..).trans (by gcongr)

end Lattice

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] {N M A B : Ω.Sub Unit}

theorem exists_separate (i : Indep N M ∧ Indep N B ∧ Indep A M ∧ Indep A B) : ∃ R, On R N ∧ On R A ∧ On Rᶜ M ∧ On Rᶜ B := by
  simpa [and_assoc] using Indep.exists_common (ι := fun _ => Unit) (κ := fun _ => Unit) (X := ![N, A]) (Y := ![M, B]) (by simpa [and_assoc])

theorem excess_inf_sup_eq_mul₃ (i : Indep N M ∧ Indep N B ∧ Indep A M ∧ Indep A B) : exc (N ⊓ M) (A ⊔ B) = exc N A * exc M B := by
  obtain ⟨_, _, _, _⟩ := i
  have h := exc_pow_sup_inf_pow (X := N) (X' := A) (Q := M ⊔ B) (Q' := B) (by sites) (by sites) (by sites) (by sites) le_sup_right
  simp only [pow_unit] at h
  rw [← excess_inf_right_of_le (c := M ⊔ B) _ (inf_le_right.trans le_sup_left), sup_comm A, sup_inf_assoc_of_le _ le_sup_right]
  rw [Indep.inf_sup (R := N) ‹_› ‹_›, sup_comm (N ⊓ M), ← sup_assoc, sup_of_le_left (inf_le_right : N ⊓ B ≤ B), sup_comm B (N ⊓ M), excess_sup_left₃] at h
  simpa [exc] using h

theorem ker_times (i : Indep N M ∧ Indep N B ∧ Indep A M ∧ Indep A B) : (A ⊔ B) ⊓ (N ⊓ M) = A ⊓ N ⊓ M ⊔ N ⊓ (B ⊓ M) := by
  have e := excess_inf_sup_eq_mul₃ i
  obtain ⟨i, _, _, _⟩ := i
  refine (eq_of_le_of_rk_le (sup_le (by rw [inf_assoc]; gcongr; simp) (by rw [inf_left_comm]; gcongr; simp)) ?_).symm
  have r := isProduct_inf.rk_sup (a := A ⊓ N) (c := N) (b := M) (b' := B ⊓ M) (by sites) (by sites) (by sites) inf_le_right inf_le_right
  rw [sup_comm] at r
  simp only [excess_eq_rank_sub_rank_inf₂, i.rk_inf] at e
  rw [r, inf_comm, inf_comm A, inf_comm B]; linarith

theorem le_of_cells [LocallyFree G P] {E : Divisor G P} (Φ : Divisor G P → ℝ)
    (h : ∀ᶠ β in thin G, ∀ A y, 0 < E y → A + β.about y ≤ E → Φ A ≤ Φ (A + β.about y)) : Φ 0 ≤ Φ E := by
  obtain ⟨n, β, y, k, e⟩ := E.exists_cells h
  suffices ∀ s : Finset (Fin n), Φ 0 ≤ Φ (∑ i ∈ s, (β i).about (y i)) from e ▸ this _
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s m ih =>
    have l := (Finset.sum_le_sum_of_subset (f := fun i => (β i).about (y i)) (s.cons i m).subset_univ).trans e.le
    rw [Finset.sum_cons, add_comm] at l ⊢
    exact ih.trans ((k i).1 _ _ (k i).2 l)

theorem le_of_small {a b : ℝ} (f : ℝ → ℝ) (h : ∀ η > 0, a ≤ f η) (c : ContinuousAt f 0 := by fun_prop) (e : f 0 = b := by simp) : a ≤ b :=
  e ▸ ge_of_tendsto (c.tendsto.mono_left (nhdsWithin_le_nhds (s := .Ioi 0))) (eventually_nhdsWithin_of_forall h)

variable [Points G P] {C : Curve Ω G P} {T T' : Frame Ω G P} {u : Ultrafilter Site}

open Sites in
theorem avoids_K (E) (h : ¬Hits u T.sites) : Avoids u (T.K E) := ⟨_, h, T.on_K E⟩
grind_pattern avoids_K => Sites.Avoids u (T.K E)

open Sites in
theorem avoids_D [Complete Ω] (ψ) (h : ¬Hits u T.sites) (h' : ¬Hits u T'.sites) : Avoids u (T.D T' ψ) :=
  ⟨_, fun m => (hits_union.1 m).elim h h', T.on_D T' ψ⟩
grind_pattern avoids_D => Sites.Avoids u (T.D T' ψ)

open Sites in
theorem avoids_Γ [Complete Ω] (v : C.Var) (h : ¬Hits u T.sites) : Avoids u A → Avoids u (v.Γ T A) :=
  fun ⟨_, h', o⟩ => ⟨_, fun m => (hits_union.1 m).elim h h', v.on_Γ T o⟩
grind_pattern avoids_Γ => Sites.Avoids u (v.Γ T A)

scoped macro "apart" : tactic =>
  `(tactic| (repeat' with_reducible apply And.intro) <;> sites using [usr avoids_K, usr avoids_D, usr avoids_Γ, = Frame.sub_sites])

def late (F : C.Ground) : Filter (Frame Ω G P) := comap Frame.width atTop ⊓ comap Frame.sites cocountable.smallSets ⊓ 𝓟 F.frames

variable {F F' : C.Ground}

theorem eventually_wideFrames_iff {p : Frame Ω G P → Prop} :
    (∀ᶠ T in late F, p T) ↔ ∃ (w : ℝ) (R : Set Site), R.Countable ∧ ∀ T ∈ F.frames, w ≤ T.width → Disjoint T.sites R → p T := by
  rw [late, (((atTop_basis.comap _).inf (cocountable.basis_sets.smallSets.comap _)).inf_principal _).eventually_iff]
  refine ⟨fun ⟨⟨w, R⟩, c, h⟩ => ⟨w, Rᶜ, mem_cocountable.1 c.2, fun T m l d => h ⟨⟨l, Set.disjoint_compl_right_iff_subset.1 d⟩, m⟩⟩,
    fun ⟨w, R, c, h⟩ => ⟨⟨w, Rᶜ⟩, by simpa [mem_cocountable], fun T m => h T m.2 m.1.1 (Set.subset_compl_iff_disjoint_right.1 m.1.2)⟩⟩

instance : (late F).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ h =>
  let ⟨w, _, c, h⟩ := eventually_wideFrames_iff.1 h
  let ⟨T, m, e, d⟩ := F.exists_frame w c
  ⟨T, h T m e.ge d⟩

theorem wideFrames_mono (l : F.frames ⊆ F'.frames) : late F ≤ late F' := inf_le_inf_left _ (principal_mono.2 l)

theorem eventually_mem_frames : ∀ᶠ T in late F, T ∈ F.frames := eventually_wideFrames_iff.2 ⟨0, ∅, by simp, fun _ m _ _ => m⟩

theorem tendsto_frameWidth_atTop : Tendsto Frame.width (late F) atTop := tendsto_atTop.2 fun w => eventually_wideFrames_iff.2 ⟨w, ∅, by simp, fun _ _ l _ => l⟩

theorem eventually_disjoint_sites {R : Set Site} (c : R.Countable) : ∀ᶠ T in late F, Disjoint T.sites R := eventually_wideFrames_iff.2 ⟨0, R, c, fun _ _ _ d => d⟩

theorem eventually_on_sites_compl (A : Ω.Sub Unit) : ∀ᶠ T in late F, On T.sitesᶜ A :=
  let ⟨_, c, o⟩ := exists_on A
  (eventually_disjoint_sites c).mono fun _ => On.compl o

theorem tendsto_frame_sub {E} (d : F.Div E) : Tendsto (Frame.sub · E) (late F) (late F) := fun _ h =>
  let ⟨w, R, c, h⟩ := eventually_wideFrames_iff.1 h
  eventually_wideFrames_iff.2 ⟨w + E.mass, R, c, fun _ m l s => h _ (F.sub_mem m d) (le_sub_iff_add_le.2 l) s⟩

end Maass.Factor
