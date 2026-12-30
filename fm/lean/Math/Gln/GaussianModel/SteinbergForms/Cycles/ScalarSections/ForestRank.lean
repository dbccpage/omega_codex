import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.MinimalCohomology
import Gln.GaussianModel.SteinbergForms.Variety.Stars.SubspaceJetBound
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.DiagonalSums

noncomputable section

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Function SteinbergForms.Frame

theorem Scalar.prod_sub_prod_le {ι : Type*} {s : Finset ι} {a b A B : ι → ℝ} (h : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ A i ∧ a i ≤ b i ∧ b i - a i ≤ B i - A i) :
    ∏ i ∈ s, b i - ∏ i ∈ s, a i ≤ ∏ i ∈ s, B i - ∏ i ∈ s, A i := by
  suffices 0 ≤ ∏ i ∈ s, a i ∧ ∏ i ∈ s, a i ≤ ∏ i ∈ s, A i ∧ ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i ∧ _ from this.2.2.2
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n ih =>
    obtain ⟨⟨p, q, r, t⟩, h⟩ := (forall_mem_cons ..).1 h
    obtain ⟨x, y, z, w⟩ := ih h
    simp only [prod_cons]
    exact ⟨by positivity, mul_le_mul q y x (p.trans q), mul_le_mul r z x (p.trans r), by
      linarith [mul_le_mul t y x (by linarith), mul_le_mul (by linarith : b i ≤ B i) w (sub_nonneg.2 z) (by linarith)]⟩

theorem DimGroup.vol_sub_le (G : DimGroup) {a b t : Width} {c θ : ℝ} (p : 0 ≤ a) (l : a ≤ b) (hi : a ≤ c • t) (near : b - a ≤ θ • t) :
    G.vol b - G.vol a ≤ ((c + θ) ^ (2 * G.m) - c ^ (2 * G.m)) * G.vol t := by
  have e (w : Width) : G.vol w = ∏ i : Fin 2 × Fin G.m, w i.1 := by simp [vol, Fintype.prod_prod_type, mul_pow]
  rw [sub_mul, ← G.vol_smul, ← G.vol_smul]; simp only [e]
  exact Scalar.prod_sub_prod_le fun i _ => ⟨p _, hi _, l _, by simpa [add_mul] using near i.1⟩

namespace Forest

variable {Ω : Lin} [Tensor Ω] {G : DimGroup} {P V E : Type} [MulAction G P] (F : Forest G V E) {T : V → Frame Ω G P} {a : Finset E}

theorem edge_source_ne_target (e) : F.src e ≠ F.tip e := let ⟨d, h⟩ := F.depth; ne_of_apply_ne d (h e).ne

abbrev sub (p : E → Prop) : Forest G V {e // p e} :=
  ⟨(F.src ·), (F.tip ·), (F.cell ·), F.injective.comp Subtype.val_injective, F.depth.imp fun _ h _ => h _⟩

abbrev put [DecidableEq E] (e : E) (ψ : Cell G) : Forest G V E := { F with cell := update F.cell e ψ }

theorem cell_update_le [DecidableEq E] {e ψ} (l : ψ ≤ F.cell e) : (F.put e ψ).cell ≤ F.cell := update_le_self_iff.2 l

theorem _root_.SteinbergForms.Frames.Small.mono {S : Frames Ω G P} {ψ φ} (h : S.Small ψ) (l : φ ≤ ψ) : S.Small φ :=
  h.imp fun _ => .imp fun _ => .imp (fun h u m => h u (Cell.supp_subset l m)) fun h u m => h u (Cell.supp_subset l m)

variable [Fintype E]

theorem vertexWeight_update_le [DecidableEq E] {e ψ} (l : ψ ≤ F.cell e) (v) : (F.put e ψ).load v ≤ F.load v := sum_le_sum fun f _ => Cell.peak_mono (F.cell_update_le l f)

theorem load_nonneg (v) : 0 ≤ F.load v := sum_nonneg fun _ _ => Cell.peak_nonneg _

theorem le_load {v} (h : ∀ e ∈ a, F.src e = v ∨ F.tip e = v) : ∑ e ∈ a, (F.cell e).peak ≤ F.load v :=
  sum_le_sum_of_subset_of_nonneg (fun e m => by simpa using h e m) fun _ _ _ => Cell.peak_nonneg _

theorem load_sub (p) [DecidablePred p] (v) : (F.sub p).load v ≤ F.load v :=
  (sum_map _ (.subtype p) fun e => (F.cell e).peak).ge.trans (F.le_load (by simp +contextual))

theorem load_eq [DecidableEq V] : F.load = ∑ e, (Pi.single (F.src e) (F.cell e).peak + Pi.single (F.tip e) (F.cell e).peak) := funext fun v => by
  rw [load, sum_filter, Finset.sum_apply]
  exact sum_congr rfl fun e _ => by have := F.edge_source_ne_target e; by_cases a : F.src e = v <;> by_cases b : F.tip e = v <;> simp_all [Ne.symm]

variable [Complete Ω] {S : Variety Ω G P}

def forestDiagonalSum (T : V → Frame Ω G P) (a : Finset E) : Ω.Sub Unit := a.sup fun e => F.diag T e (F.cell e)

omit [Fintype E] in
theorem tendsto_excess_diagonalSum [DecidableEq E] (T : V → Frame Ω G P) (e X a) :
    Tendsto (fun δ => exc X ((F.put e ((F.cell e).lower δ)).forestDiagonalSum T a)) (𝓝 0) (𝓝 (exc X (F.forestDiagonalSum T a))) :=
  ((continuous_excess₃ continuous_const continuous_id).tendsto _).comp <| .finset_sup_nhds_apply fun f _ => by
    obtain rfl | n := eq_or_ne f e
    · simp only [update_self]; exact (T (F.src f)).tendsto_D_lower (T (F.tip f)) (F.cell f)
    · simp only [update_of_ne n]; exact tendsto_const_nhds (x := F.diag T f (F.cell f))

variable {F} (h : F.Wide S.toFrames T)
include h

theorem Wide.sum_le {v} (k : ∀ e ∈ a, F.src e = v ∨ F.tip e = v) : S.bound • ∑ e ∈ a, (F.cell e).peak ≤ (T v).width :=
  (smul_le_smul_of_nonneg_left (F.le_load k) S.bound_pos.le).trans (h.wide v)

theorem Wide.peak_le (e) : S.bound • (F.cell e).peak ≤ (T (F.src e)).width ∧ S.bound • (F.cell e).peak ≤ (T (F.tip e)).width := by
  constructor <;> simpa using h.sum_le (a := {e}) (by simp)

theorem Wide.sub (p) [DecidablePred p] : (F.sub p).Wide S.toFrames T :=
  ⟨h.1, fun _ => h.small _, fun v => (smul_le_smul_of_nonneg_left (F.load_sub p v) S.bound_pos.le).trans (h.wide v)⟩

variable [Fintype V] [DecidableEq V]

omit h in
variable (F) in
def total (w : V → Width) (a : Finset E) (c : ℝ) (v : V) : Width := w v + ∑ e ∈ a with F.src e = v, (w (F.tip e) + c • (F.cell e).peak)

theorem Wide.excess_forestDiagonalSum (k : ∀ e ∈ a, (F.cell e).supp ⊆ S.nhd ∧ F.src e ∉ a.image F.tip) :
    letI r c := (∏ v, (T v).unit) * (∏ e ∈ a, (F.cell e).area) * ∏ v ∈ (a.image F.tip)ᶜ, G.vol (F.total (T · |>.width) a c v)
    exc (joint T) (F.forestDiagonalSum T a) ∈ Set.Icc (r (-S.bound)) (r S.bound) := by
  let A (v) := {e ∈ a | F.src e = v}
  let N (v) := (T v).space ⊓ (A v).inf fun e => (T (F.tip e)).space
  have mA {e v} : e ∈ A v ↔ e ∈ a ∧ F.src e = v := mem_filter
  have star (v) : S.IsStar (T v) (fun e : A v => T (F.tip e)) (F.cell ·) := ⟨h.mem v,
    by rw [sum_coe_sort (A v) fun e => (F.cell e).peak]; exact h.sum_le fun e m => .inl (mA.1 m).2, fun e => ⟨h.mem _, (k e (mA.1 e.2).1).1, (h.peak_le e).2⟩,
    fun e => h.sites ((mA.1 e.2).2.symm.trans_ne (F.edge_source_ne_target e)), h.sites.comp_of_injective (F.injective.comp Subtype.val_injective)⟩
  have eN (v) : N v = (T v).space ⊓ Stars.spaces fun e : A v => T (F.tip e) := congrArg (_ ⊓ ·) (inf_attach (A v) fun e => (T (F.tip e)).space).symm
  have eT (v) : F.forestDiagonalSum T (A v) = Stars.starRelations (T v) (fun e : A v => T (F.tip e)) (F.cell ·) :=
    (sup_attach ..).symm.trans (sup_congr rfl fun e _ => by rw [diag, (mA.1 e.2).2])
  have eW (c v) : F.total (T · |>.width) a c v = (T v).width + ∑ e : A v, ((T (F.tip e)).width + c • (F.cell e).peak) := congrArg _ (sum_attach ..).symm
  have mul (s) (l : s ⊆ (a.image F.tip)ᶜ) : exc (s.inf N) (s.sup fun v => F.forestDiagonalSum T (A v)) = ∏ v ∈ s, exc (N v) (F.forestDiagonalSum T (A v)) := by
    induction s using Finset.induction with
    | empty => simp
    | insert v s n ih =>
      have mem {U v} (p : (T v).sites ⊆ U) (q : ∀ e ∈ A v, (T (F.tip e)).sites ⊆ U) : On U (N v) ∧ On U (F.forestDiagonalSum T (A v)) :=
        ⟨Class.inf _ (On.mono (on_space _) p) (Class.finsetInf _ fun e m => On.mono (on_space _) (q e m)),
          Class.finsetSup _ fun e m => On.mono (on_D ..) (Set.union_subset (by rwa [(mA.1 m).2]) (q e m))⟩
      let U := (T v).sites ∪ ⋃ e ∈ A v, (T (F.tip e)).sites
      have x := @mem U v Set.subset_union_left fun e m _ p => .inr (Set.mem_biUnion m p)
      have out {u} (p : u ≠ v) (q : ∀ e ∈ A v, u ≠ F.tip e) : (T u).sites ⊆ Uᶜ :=
        ((h.sites p).union_right (Set.disjoint_iUnion₂_right.2 fun e m => h.sites (q e m))).subset_compl_right
      have no {u} (m : u ∈ insert v s) : ∀ e ∈ a, F.tip e ≠ u := by simpa using l m
      have y (u) (m : u ∈ s) := mem (out (ne_of_mem_of_not_mem m n) fun e p => (no (by simp [m]) e (mA.1 p).1).symm) fun e p =>
        out (no (by simp) e (mA.1 p).1) fun f q => F.injective.ne fun r => n ((mA.1 q).2 ▸ r ▸ (mA.1 p).2.symm ▸ m)
      have y₁ := Class.finsetInf _ fun u m => (y u m).1; have y₂ := Class.finsetSup _ fun u m => (y u m).2
      rw [inf_insert, sup_insert, prod_insert n, ← ih (by grind)]
      exact Minors.Modules.excess_inf_sup_eq_mul₆ x.1 x.2 y₁ y₂ disjoint_compl_right
  have e₁ : (a.image F.tip)ᶜ.inf N = joint T := le_antisymm (Finset.le_inf fun v _ => (em (v ∈ a.image F.tip)).elim (fun n => by
    obtain ⟨e, m, rfl⟩ := mem_image.1 n
    exact inf_le_of_le (mem_compl.2 (k e m).2) (inf_le_of_right_le (inf_le (mA.2 ⟨m, rfl⟩)))) fun m => inf_le_of_le (mem_compl.2 m) inf_le_left)
    (Finset.le_inf fun v _ => le_inf (inf_le (mem_univ v)) (Finset.le_inf fun _ _ => inf_le (mem_univ _)))
  have e₂ : (a.image F.tip)ᶜ.sup (fun v => F.forestDiagonalSum T (A v)) = F.forestDiagonalSum T a := le_antisymm (Finset.sup_le fun _ _ => sup_mono (filter_subset ..))
    (Finset.sup_le fun e m => le_sup_of_le (mem_compl.2 (k e m).2) (le_sup_of_le (mA.2 ⟨m, rfl⟩) le_rfl))
  have e₃ : (∏ v, (T v).unit) * ∏ e ∈ a, (F.cell e).area = ∏ v ∈ (a.image F.tip)ᶜ, (T v).unit * ∏ e : A v, (T (F.tip e)).unit * (F.cell e).area := by
    simp only [prod_coe_sort _ fun e => (T (F.tip e)).unit * (F.cell e).area]
    rw [prod_mul_distrib, prod_fiberwise_of_maps_to fun e m => mem_compl.2 (k e m).2, prod_mul_distrib, ← prod_compl_mul_prod (a.image F.tip),
      prod_image F.injective.injOn, mul_assoc]
  rw [← e₁, ← e₂, mul _ le_rfl]; simp only [e₃]; simp only [← prod_mul_distrib, eN, eT, eW, mul_right_comm _ _ (G.vol _), neg_smul, ← sub_eq_add_neg]
  refine ⟨prod_le_prod₀ (fun v _ => mul_nonneg (mul_nonneg (unit_pos _).le (G.vol_nonneg (add_nonneg (width_pos _).le (sum_nonneg fun e _ =>
    sub_nonneg.2 (h.peak_le _).2)))) (Stars.jets_nonneg ..)) fun v _ => le_of_forall_sub_le fun ε p => ?_,
    prod_le_prod₀ (fun _ _ => exc_nonneg ..) fun v _ => S.star_le (star v)⟩
  exact (sub_le_self _ p.le).trans (Stars.le_of_forall_near (f := fun ε => exc _ _ + (T v).unit * ε * ∏ e : A v, (T (F.tip e)).unit * (F.cell e).area)
    (fun ε p => by
      obtain ⟨n, x, β, -, -, l⟩ := S.exists_list (star v) p
      have := l.trans (excess_mono₃ le_rfl (Finset.le_inf fun _ _ => le_sup_left))
      rw [← sub_le_iff_le_add]; exact le_trans (by linarith) this) (by fun_prop) |>.trans (by simp; rfl))

end Forest

end SteinbergForms
