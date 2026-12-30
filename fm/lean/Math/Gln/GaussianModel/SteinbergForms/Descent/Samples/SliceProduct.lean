import Gln.GaussianModel.SteinbergForms.Descent.Samples.FactorInequality
import Gln.GaussianModel.SteinbergForms.Descent.Samples.Kunneth
import Gln.GaussianModel.SteinbergForms.Descent.Samples.Slices

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Maass SteinbergRankThree.Picard.Slices Angles Angle Angle.Form Filter Topology Finset
open GaussianFoundations.Laurent (Op)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {q h n s d : ℕ} {γ μ : ℝ}

theorem CubeSample.isQuasi {C : CoinSiteAssignment Ω (Coin h n s)} {η Z B} {ω : Oper Ω B _ _} (H : CubeSample γ η Z C ω) {A E : Cx Ω _} {f : A.Hom E} (i : f.IsQuasi)
    (a : A.In (C.within (On Zᶜ))) (e : E.In (C.within (On Zᶜ))) : (ω.actHom f).IsQuasi := Cx.Hom.isQuasi_iff.2 fun m v => by
  have z : C.size f.cone = 0 := sum_eq_zero fun S _ => by rw [size_eq_zero.2 fun _ => Cx.Hom.isQuasi_iff.1 i .., zero_div]
  refine le_antisymm ?_ (Cx.h_nonneg ..)
  grw [← (ω.coneIso f).isQuasi.h_eq, H.h_le (a.cone e f), h_le_mass, Conditions.at,
    mass_le_size (in_cls (a.cone e f)) (stable_on (isHeavy_vertex_of_pos _ _ _ H.pos).stable _), z]; simp

variable {C : CoinSiteAssignment Ω (Fin q × Coin h n s)} {R : Fin q → Set Site} {P : Fin q → Class Ω}

variable (C R) in
structure Places : Prop where
  countable (i) : (R i).Countable
  spare (i k) : C.spare (i, k) ⊆ R i
  pairwise : Pairwise fun i j => Disjoint (R i ∪ ⋃ k, C.sites (i, k)) (R j ∪ ⋃ k, C.sites (j, k))

theorem sitesOf_subset {C : CoinSiteAssignment Ω (Coin h n s)} (R v) : sitesOf R C v ⊆ R ∪ ⋃ k, C.sites k := Set.union_subset_union_right _ (Set.iUnion₂_subset_iUnion ..)

namespace Places
variable (H : Places C R)
include H

theorem all_subset (i) : (C.comap (sect i)).all ⊆ R i ∪ ⋃ k, C.sites (i, k) :=
  Set.iUnion_subset fun k => Set.union_subset (Set.subset_union_of_subset_right (Set.subset_iUnion (C.sites ⟨i, ·⟩) k) _) ((H.spare i k).trans le_sup_left)

theorem cls {ι : Type} [Finite ι] {X : Ω.Sub ι} {i S} (x : (C.comap (sect i)).cls (row i S) X) (o : ∀ j ≠ i, On (R j ∪ ⋃ k, C.sites (j, k))ᶜ X) : C.cls S X :=
  (CoinSiteAssignment.cls_iff _).2 fun ⟨j, k⟩ => by
    obtain rfl | e := eq_or_ne j i
    · exact ((CoinSiteAssignment.cls_iff _).1 x k).imp_right (by simpa using! id)
    exact ((CoinSiteAssignment.cls_iff _).1 ((C.comap (sect j)).cls_of_off (S := ∅) (On.mono (o j e) (Set.compl_subset_compl.2 (H.all_subset j)))) k).imp_right fun a _ => a (by simp)

theorem rank_le {m η Z B} {ω : Fin q → Oper Ω B _ _} {ρ : Fin q → _} (S : Samplers γ C η Z ω) (σ : ∀ i, Slice m γ (Z i) (R i) (C.comap (sect i)) (P i) (ω i) (ρ i))
    (p : ∀ i, P i ≤ On (Z i)ᶜ) (z : ∀ i, Z i ⊆ R i) {U : _ →o Set Site} (u : ∀ w, U w = ⋃ i, sitesOf (R i) (C.comap (sect i)) (w i)) {A} (a : A ∈ adm U)
    (o : ((every (.finRange q) ω).act (times (σ · |>.G) (.finRange q) (.one Ω _))).In fun w => On (U w)) :
    letI D := ((every (.finRange q) ω).act (times (σ · |>.G) (.finRange q) (.one Ω _))).dg
    D.rank A ≤ (∏ i, ((ω i).act (σ i).G).dg.total) * ‖value (arrows fun i => (ρ i).f) A‖ + (D.total - ∏ i, ((ω i).act (σ i).G).dg.total) := by
  have key (i) : ∃ τ : Rep Ω _, τ.LiesOn (sitesOf (R i) (C.comap (sect i))) ∧ τ.total = ((ω i).act (σ i).G).dg.total ∧
      (∀ A ∈ adm (sitesOf (R i) (C.comap (sect i))), ‖value τ.f A‖ = ((ω i).act (σ i).G).dg.total * ‖value (ρ i).f A‖) ∧
        Nonempty (Embeds τ.f (sitesOf (R i) (C.comap (sect i))) ((ω i).act (graded (σ · |>.G) i))) := by
    let Q (T) := (C.comap (sect i)).within (On (Z i)ᶜ) (row i T) ⊓ On (R i \ (σ i).unused ∪ ⋃ k, C.sites (i, k))
    have g : ((σ i).G.comap (row i) (row i).mono).In Q := fun m T => ⟨⟨((σ i).isIn m _).1, p i ((σ i).isIn m _).2⟩, (σ i).lies m _⟩
    have i₁ {X : Cx Ω _} (x : X.In Q) : (single i X).In ((C.comap (sect i)).within (On (Z i)ᶜ)) := fun m T => by simpa only [row_sect] using (x m (T.map (sect i))).1
    have i₂ {X : Cx Ω _} (x : X.In Q) := (S.honest i).lies (in_cls (i₁ x)) (fun m T => (x m _).2) (Set.subset_sdiff.2 ⟨z i, (σ i).apart⟩)
    have i₃ {X : Cx Ω _} (x : X.In Q) : ((ω i).act (single i X)).In fun v => On (sitesOf (R i) (C.comap (sect i)) v) := fun m v =>
      On.mono (i₂ x m v) (Set.union_subset_union_left _ Set.sdiff_subset)
    have rank (A) (a : A ∈ adm (sitesOf (R i) (C.comap (sect i)))) : ((ω i).act (graded (σ · |>.G) i)).dg.rank A = ((ω i).act (σ i).G).dg.rank A := by
      have := congrArg (QuasiIsoClass.lift (fun X => ((ω i).act (single i X)).dg.rank A) fun _ _ _ x y k =>
        rank_eq_of_quasi ((S.honest i).isQuasi (k.comap ..) (i₁ x) (i₁ y)) (i₃ x) (i₃ y) a) (Cx.cl_one_mul g)
      rwa [QuasiIsoClass.lift_cl _ _ g, QuasiIsoClass.lift_cl _ _ (Cx.In.one.mul g), show single i ((σ i).G.comap _ _) = (σ i).G by simp only [single, Cx.comap, row_sect]] at this
    have total : ((ω i).act (graded (σ · |>.G) i)).dg.total = ((ω i).act (σ i).G).dg.total := sum_congr rfl fun v _ => by
      rw [← Dg.rank_single, ← Dg.rank_single, rank _ (single_mem le_rfl (by simp))]
    obtain ⟨τ, on, t, ⟨c⟩⟩ := Dg.exists_rep (U := sitesOf (R i) (C.comap (sect i))) (fun v => ((H.countable i).union (Set.countable_iUnion
      (C.comap (sect i)).countable_sites)).mono (sitesOf_subset ..)) (σ i).infinite (fun _ => (σ i).subset.trans le_sup_left) (liesOn_diagram fun m v =>
        On.mono (i₂ (Cx.In.one.mul g) m v) (Set.subset_sdiff.2 ⟨Set.union_subset_union_left _ Set.sdiff_subset,
          (Set.disjoint_sdiff_left.union_left (σ i).fresh).mono_left (sitesOf_subset ..)⟩)) (total.trans_le (σ i).total_le)
    refine ⟨τ, on, t.trans total, fun A a => ?_, ⟨@Embeds.mk _ _ _ _ _ _ _ (.ofFinite _) c.σ c.π on c.on_σ c.on_π c.σ_mem (fun w k => DFunLike.congr_fun (c.σ_mul w k))
      (fun w x => by simpa using DFunLike.congr_fun (c.π_σ w) x) c.π_bot c.natural⟩⟩
    have := c.bounds (liesOn_diagram (i₃ (Cx.In.one.mul g))) a
    rw [t, sub_self, add_zero, rank A a, (σ i).rank A a] at this; exact this.1.antisymm this.2
  choose τ on total norm emb using key
  have d : Pairwise fun i j => ∀ v w, Disjoint (sitesOf (R i) (C.comap (sect i)) v) (sitesOf (R j) (C.comap (sect j)) w) := fun _ _ n _ _ =>
    (H.pairwise n).mono (sitesOf_subset ..) (sitesOf_subset ..)
  obtain ⟨E⟩ := embeds_run (σ · |>.G) (emb · |>.some) (List.nodup_finRange q) (fun i v => ⟨On.mono ((S.honest i).on_sub v)
    (Set.union_subset_union (z i) (Set.biUnion_subset_biUnion_left subset_union_right)), fun m b => On.mono (on_corner ((σ i).isIn m _).1 ((σ i).lies m _))
      (Set.union_subset_union Set.sdiff_subset (Set.biUnion_subset_biUnion_left ((S.honest i).corner_subset b v)))⟩) d
  obtain ⟨r, f, t⟩ := exists_arrows τ on d
  rw [← norm_arrows (σ · |>.liesOn) on d norm fun w' w i => On.mono (a w' w).2 (Set.compl_subset_compl.2 (u w ▸ Set.subset_iUnion_of_subset i le_rfl)), ← f]
  simp only [← total, ← t]
  simp only [List.mem_finRange, Set.iUnion_true, ← u, ← List.ofFn_eq_map] at E
  exact (Embeds.contains (f ▸ E)).some.rank_le (liesOn_diagram o) a

variable {ν : Type 1} {l : Filter ν} {θ : Fin q → ℝ} {e : Fin q → Finset (Coin h n s) → ℝ}

theorem product {G : ν → Fin q → Cx Ω _} {b : ν → Fin q → ℝ} (p : 0 < γ) (g : ∀ x i, (G x i).In (C.comap (sect i)).cls) (o : ∀ x i, Lies (R i) (C.comap (sect i)) (G x i))
    (k : ∀ i, Pure (cond (C.comap (sect i))) (turned γ (θ i) (.refl _)) (e i) l (b · i) fun x => obj _ (G x i)) :
    Product γ 1 l (fun x => ∏ i, b x i) θ e C univ fun x => times (G x) (.finRange q) (.one Ω _) := by
  suffices ∀ {L : List _} {A V}, L.Nodup → (∀ i ∈ L, i ∉ A ∧ ∀ x, Cx.In (V x) fun _ => On (R i ∪ ⋃ k, C.sites (i, k))ᶜ) →
      Product γ 1 l (fun x => ∏ i ∈ A, b x i) θ e C A V → Product γ 1 l (fun x => ∏ i ∈ L.toFinset ∪ A, b x i) θ e C (L.toFinset ∪ A) fun x => times (G x) L (V x) by
    simpa only [List.toFinset_finRange, union_empty] using this (A := ∅) (List.nodup_finRange q) (fun _ _ => ⟨by simp, fun _ => .one⟩) product_one
  intro L; induction L with
  | nil => exact fun _ _ h => by simpa using! h
  | cons i L ih =>
    intro A V nd a P
    rw [List.nodup_cons] at nd; rw [List.forall_mem_cons] at a; rw [List.toFinset_cons, insert_union, ← union_insert]
    have := P.mul p a.1.1 (k i) (fun x m T => H.cls (g x i m _) fun j n => On.compl (o x i m _) (H.pairwise n)) fun x => ⟨_, o x i, a.1.2 x⟩
    refine ih nd.2 (V := fun x => (V x).mul ((G x i).comap (row i) (row i).mono)) (fun j m => ?_) (by simpa only [prod_insert a.1.1, mul_comm] using this)
    have ne := ne_of_mem_of_not_mem m nd.1
    exact ⟨by simp [ne, (a.2 j m).1], fun x => ((a.2 j m).2 x).mul fun m T => On.compl (o x i m _) (H.pairwise ne)⟩
end Places

omit [Tensor Ω] [Complete Ω] [IsRich Ω] in
theorem isIn_times {G : Fin q → Cx Ω (Finset (Coin h n s))} {P : Class Ω} (g : ∀ i, (G i).In fun _ => P) (L) : (times G L (.one Ω _)).In fun _ => P := by
  suffices ∀ {V : Cx Ω _}, (V.In fun _ => P) → (times G L V).In fun _ => P from this .one
  induction L with
  | nil => exact id
  | cons i L ih => exact fun v => ih (v.mul fun _ _ => g i ..)

end SteinbergForms.Descent.Sample
