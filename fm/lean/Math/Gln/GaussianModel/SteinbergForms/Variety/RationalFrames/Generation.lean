import Gln.GaussianModel.SteinbergForms.Variety.RationalFrames.Defs
import Gln.GaussianModel.SteinbergForms.Variety.Extension.Basic
import Gln.GaussianModel.SteinbergForms.Variety.Jets.GenericCells
import Gln.GaussianModel.MaassForms.RichFields.SupermodularMaximisers
noncomputable section
namespace SteinbergForms.Variety
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Jets

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {ι : Type} [Finite ι]
  {A E N X Z : Ω.Sub ι} {Y : P → Ω.Sub ι} {T : Frame Ω G P} {α : Cell G} {ε η : ℝ}

theorem exists_shadow_step (k : SubField Ω) (n : k N) (l : Z ≤ N) (p : 0 < η) :
    ∃ E, k E ∧ E ≤ N ∧ rk Z - η * rk N ≤ rk E ∧ ∀ C, k C → η * exc E C ≤ exc Z C := by
  obtain ⟨E, e, max⟩ := Supermodular.exists_isMaximiser (P := (k ·)) (f := fun X => rk (Z ⊓ X) - η * rk X)
    { nonempty := ⟨N, n⟩, sup := k.toClass.sup, inf := k.inf
      add_le {X Y} _ _ := by
        rw [inf_inf_distrib_left]
        nlinarith [rk_sup_add_inf X Y, rk_sup_add_inf (Z ⊓ X) (Z ⊓ Y), rk_mono (le_inf_sup (a := Z) (b := X) (c := Y))]
      closed _ := (k.closed _).inter (isClosed_le (g := fun X => rk (Z ⊓ X) - η * rk X) continuous_const (by fun_prop))
      bounded := ⟨rk Z, fun X _ => by linarith [rk_mono (inf_le_left (a := Z) (b := X)), mul_nonneg p.le (rk_nonneg X)]⟩ }
  have h (C) (c : k C) : η * exc E C ≤ exc Z C := by
    refine le_trans ?_ (excess_mono₃ (inf_le_left (b := E)) le_rfl)
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_assoc]; linarith [max (k.inf e c)]
  refine ⟨E, e, excess_eq_zero₂.1 (le_antisymm ?_ (exc_nonneg ..)), ?_, h⟩
  · nlinarith [h N n, excess_eq_zero₂.2 l]
  have := max n
  rw [inf_eq_left.2 l] at this
  linarith [rk_mono (inf_le_right (a := Z) (b := E)), mul_nonneg p.le (rk_nonneg E)]

namespace Var
variable (v : S.Var)

theorem exists_near_of_mark (m : T ∈ v.frames) (o : On T.sitesᶜ A) (z : α ≠ 0) (f : S.Fits T α) (x : v.field X)
    (h : dist X (T.mark v.pt α A) ≤ ε * (T.unit * α.area)) : ∃ B, v.field B ∧ dist A B ≤ ε := by
  have p := mul_pos T.unit_pos (Cell.area_pos.2 z)
  obtain ⟨R, r, oa, ox⟩ := Site.exists_large ((eventually_on A).and (eventually_on X))
  have e := S.rk_sub_rk_K f v.pt
  obtain ⟨c, i, d⟩ := v.rich.exists_cancel (v.field_le_overfield_const (v.field_K m α)) (v.const_space m)
    ((T.K_le ..).lt_of_ne fun n => by rw [n] at e; linarith) T.countable (T.on_K ..) T.on_space r
  refine ⟨c.down X, (i.mono v.const_le).down (v.field_K m α) x, ?_⟩
  have n : On c.newᶜ A := On.compl oa d
  have s : c.down (T.mark v.pt α A) = A := by
    rw [Frame.mark_eq, c.down_inf_source, c.down_sup_kernel, c.down_off (Set.compl_union .. ▸ On.inter o n)]
  rw [dist_comm, ← s]
  refine (c.dist_down_le (On.compl ox d)
    (Class.sup _ (Class.pow _ (c.off_new (T.on_K ..))) (Class.inf _ n (Class.pow _ (c.off_new T.on_space))))).trans ?_
  rwa [e, div_le_iff₀ p]

theorem values_pow {Q : Ω.Sub Unit} {Y} (h : v.Values Q Y) : v.Values (Q.pow ι) fun x => (Y x).pow ι := Tracks.finsetInf (fun _ => h.comap _) _

variable [IsRich Ω]

theorem frequently_le_excess (m : T ∈ v.frames) (e : v.const E) (l : E ≤ T.space.pow ι) {c : ℝ} (h : c * rk T.space < rk E) :
    ∃ᶠ α in G.thin, c * (T.unit * α.area) ≤ exc E ((T.K v.pt α).pow ι) := by
  have := T.unit_pos
  obtain n | n := le_total c 0
  · exact .of_forall fun α => (mul_nonpos_of_nonpos_of_nonneg n (mul_nonneg this.le α.area_nonneg)).trans (exc_nonneg ..)
  contrapose! h
  rw [T.rk_space]
  refine le_of_small (f := fun _ => rk E) (g := fun ε => Nat.card ι * ε + (G.vol T.width + ε) * (T.unit * c)) fun ε p => ?_
  obtain ⟨n, x, α, k, s, r⟩ := S.exists_generic_list (v.subset m) univ_mem (h.and (S.thin_fits (v.subset m))) p
  grw [rk_le_rk_add_excess E ((T.space ⊓ Finset.univ.inf fun j => T.K (x j) (α j)).pow ι), rk_pow, r, ← s, Finset.sum_mul, inf_comm,
    Lin.Sub.pow_inf, excess_inf_of_le₅ l, pow_finsetInf, excess_finsetInf_le_sum₈]
  gcongr with j
  linarith [v.excess_kernel_pow_le m (k j).2.2 e (x j), (k j).2.1]

theorem exists_near_sections (a : v.Values A Y) {R : Set Site} (r : R.Countable) (o : ∀ x, On R (Y x)) (p : 0 < ε) (F : S.full.Ground) :
    ∃ T ∈ F.frames, Disjoint T.sites R ∧ ∃ Z ≤ T.space.pow ι, (rk A - 2 * ε) * rk T.space ≤ rk Z ∧
      ∀ᶠ α in G.thin, ∀ᶠ x in S.generic, exc Z (T.mark x α (Y x)) ≤ T.unit * α.area * (2 * ε) := by
  obtain ⟨n, L, ψ, Θ, f, c, near, ev⟩ := v.exists_expr_values a p
  obtain ⟨C, h⟩ := S.full.abs_relImage (T := L) (ψ := ψ) fun i => ⟨S.subset_full (f i).2.mem, (f i).2.wide⟩
  obtain ⟨R', -, r', o'⟩ := On.exists_countable (on_univ Θ)
  obtain ⟨T, m, w, d⟩ := F.exists_frame_off (r.union (r'.union (Set.countable_iUnion fun i => (L i).countable)))
    (w := fun _ => max (C / ε) 1) fun _ => lt_max_of_lt_right one_pos
  simp only [Set.disjoint_union_right, Set.disjoint_iUnion_right] at d
  have off : On T.sitesᶜ Θ := On.compl o' d.2.1
  refine ⟨T, m, d.1, Θ.relImage (T.diagonals L ψ) ⊓ T.space.pow ι, inf_le_right, ?_, ?_⟩
  · have t := v.tendsto_rk (v.values_relImage c (v.values_block (fun i => (f i).1) ψ))
    rw [← (Ext.ofFull S).comap_generic] at t
    replace h := (abs_le.1 <| h T (F.subset m) d.2.2 Θ ⊥ _ off (Class.bot _) (by simpa using t.mono_left comap_id.ge)).1
    have : C / T.width.least ≤ ε := (div_le_comm₀ T.width_pos.least p).2 (by simp [w])
    rw [← le_div_iff₀ T.rk_pos]
    rw [excess_bot₂] at h
    linarith [rk_le_rk_add_excess A (Θ.relImage (Frame.block L ψ v.pt)), excess_le_dist₂ A (Θ.relImage (Frame.block L ψ v.pt))]
  obtain ⟨δ, q, low⟩ := (Frame.eventually_dist_block_lower L ψ p).exists_gt
  filter_upwards [S.full.thin_fits (F.subset m), eventually_all.2 fun i => Cell.thin_inGraphs (ψ i) q] with α e i
  filter_upwards [ev] with x near
  grw [inf_le_inf_right _ (T.relImage_diagonals_le d.2.2 i off x), ← Frame.mark_eq,
    S.full.excess_mark_eq_mul e x (Class.relImage _ off (Frame.on_compl_block d.2.2 _ x)) (On.compl (o x) d.1)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg T.unit_pos.le α.area_nonneg)
  grw [excess_le_dist₂, dist_triangle_right _ _ (Θ.relImage (Frame.block L ψ x)), near, dist_relImage, low x]
  simp [two_mul]

variable {v} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {R : v.RationalField Φ}

theorem RationalField.Regular.mul_excess_le_of_values (r : R.Regular) (e : R.const E) (p : 0 ≤ η) (h : ∀ C, R.const C → η * exc E C ≤ exc Z C) (a : R.field A)
    (y : v.Values A Y) (z : ∀ᶠ x in S.generic, exc Z (Y x) ≤ ε) : η * exc E A ≤ ε := by
  obtain ⟨l, le, _, near⟩ := r.points
  refine le_of_small (f := fun _ => η * exc E A) (g := fun δ => ε + δ + η * δ) fun δ q =>
    le_of_tendsto (((v.tendsto_excess₂ (v.values_const (R.const_le e)) y).const_mul η).mono_left le) ?_
  filter_upwards [near a y δ q, le z] with x ⟨C, c, d⟩ (z : _ ≤ _)
  grw [excess_triangle₄ E C, mul_add, h C c, excess_triangle₄ Z (Y x), z, excess_le_dist₂, excess_le_dist₂, dist_comm C, d]

theorem RationalField.IsGround.adjoin_eq {F} (h : R.IsGround F) (r : R.Regular) : F.adjoin v.pt = R.field := by
  let u : S.full.Var := ⟨F, v.pt, h.generic⟩
  have k := h.const_eq.le
  refine le_antisymm (F.adjoin_le.2 ⟨k.trans R.le, fun _ => h.field_K⟩) fun ι _ A a => u.field.closed.of_dist fun ε p => ?_
  obtain ⟨η, p, small⟩ := ((Continuous.tendsto' (f := fun η : ℝ => 5 * η + 2 * η ^ 2 + η * Nat.card ι) (by fun_prop) 0 0 (by simp)).eventually
    (gt_mem_nhds p)).exists_gt
  obtain ⟨U, -, c, o⟩ := On.exists_countable (on_univ A)
  obtain ⟨Y, y, on⟩ := v.exists_values (R.field_le a) o
  obtain ⟨T, m, d, Z, l, large, near⟩ := v.exists_near_sections y c (fun x => (on x).2) (pow_pos p 2) F
  replace o : On T.sitesᶜ A := On.compl o d
  have n : R.const (T.space.pow ι) := Class.pow _ (k (F.const_space m))
  obtain ⟨E, e, l, big, shadow⟩ := exists_shadow_step R.const n l p
  have e' : u.const E := h.const_eq.ge e
  obtain ⟨α, full, near, f, z⟩ := ((u.frequently_le_excess m e' l (c := rk A - 2 * η ^ 2 - η * Nat.card ι - η)
    (by rw [rk_pow] at big; linarith [mul_pos p T.rk_pos])).and_eventually (near.and ((S.full.thin_fits (F.subset m)).and Cell.thin_ne_zero))).exists
  have inside : exc E (T.mark v.pt α A) ≤ 2 * η * (T.unit * α.area) := le_of_mul_le_mul_left ((r.mul_excess_le_of_values e p.le shadow
    (Class.sup _ (Class.pow _ (h.field_K m α)) (R.field.inf a (R.le n)))
    ((v.values_pow (h.values m α)).sup (y.inf (v.values_const (R.const_le n)))) near).trans_eq (by ring)) p
  refine (u.exists_near_of_mark m o z f (X := E ⊔ (T.K v.pt α).pow ι) (Class.sup _ (u.const_le e') (Class.pow _ (u.field_K m α))) ?_).imp
    fun B b => ⟨b.1, b.2.trans_lt small⟩
  dsimp only [u] at full ⊢
  have a : exc (E ⊔ (T.K v.pt α).pow ι) (T.mark v.pt α A) = exc E (T.mark v.pt α A) := by
    rw [← excess_sup_self₈, sup_assoc, sup_eq_right.2 (T.K_le_mark (A := A) v.pt α), excess_sup_self₈]
  have b := excess_swap₂ (E ⊔ (T.K v.pt α).pow ι) (T.mark v.pt α A)
  rw [← excess_sup_self₈, excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 le_sup_right] at full
  rw [dist_eq_excess_add_excess]
  linarith [S.full.rk_mark f v.pt o]

end Var
end SteinbergForms.Variety
