import Gln.GaussianModel.SteinbergForms.Descent.DeFinetti.Realisation
import Gln.GaussianModel.SteinbergForms.Descent.Samples.KoszulOperations

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset
open GaussianFoundations.Laurent (Op)

variable {Ω Ω' : Lin} {J ι κ : Type} [Preorder J] [Fintype J] [DecidableEq J] [Finite ι] [Finite κ]

section
variable [Ranked Ω] {X Y : Ω.Sub ι} {X' Y' : Ω.Sub κ}

theorem excess_inf_self₄ (X Y : Ω.Sub ι) : exc X (X ⊓ Y) = exc X Y := by simp [excess_eq_rank_sub_rank_inf₂]
theorem excess_sup_self₇ (X Y : Ω.Sub ι) : exc (X ⊔ Y) Y = exc X Y := by simp [exc]

theorem quotRank_image_eq_preimage (g : Ω.Map ι κ) (X Y) : exc (g.image X) Y = exc X (g.preimage Y) := have := Fintype.ofFinite ι; excess_image₅ g X Y
theorem quotRank_map_eq_comap (m : Mat ι κ) (X : Ω.Sub ι) (Y) : exc (X.map m) Y = exc X (Y.comap m) := by simpa using quotRank_image_eq_preimage (.ofMat m) X Y

theorem excess_le_of_onto (g : Ω.Map ι κ) (a : ∀ y ∈ X', ∃ x ∈ X, y - g x ∈ Y') (b : ∀ x ∈ X, x ∈ Y → g x ∈ Y') : exc X' Y' ≤ exc X Y := by
  have : X' ≤ g.image X ⊔ Y' := fun y m => let ⟨x, p, q⟩ := a y m; mem_sup.2 ⟨_, Lin.Map.mem_image.2 ⟨x, p, rfl⟩, _, q, by abel⟩
  grw [this, excess_sup_self₇, quotRank_image_eq_preimage, ← excess_inf_self₄ X Y]; exact excess_mono₃ le_rfl fun x m => Lin.Map.mem_preimage.2 (b x m.1 m.2)

theorem quotRank_le_of_injective_map (g : Ω.Map ι κ) (a : ∀ x ∈ X, g x ∈ X') (b : ∀ x ∈ X, g x ∈ Y' → x ∈ Y) : exc X Y ≤ exc X' Y' := by
  have : g.image X ≤ X' := Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (a x m)
  grw [← this, quotRank_image_eq_preimage, ← excess_inf_self₄ X (g.preimage _)]; exact excess_mono₃ le_rfl fun x m => b x m.1 (Lin.Map.mem_preimage.1 m.2)

theorem excess_pi₂ {α : Type} [Fintype α] (X Y : α → Ω.Sub ι) : exc (Lin.Sub.pi X) (.pi Y) = ∑ a, exc (X a) (Y a) := by
  simp [excess_eq_rank_sub_rank_inf₂, show Lin.Sub.pi X ⊓ .pi Y = .pi fun a => X a ⊓ Y a by ext; simp [forall_and]]
end

variable [Tensor Ω] [Tensor Ω'] {D D' D'' : Dg Ω J} {U : J →o Set Site} {C : Matrix J J (Op Ω)} {t : J → Ω.Sub Unit}

variable (U C t) in
structure Within : Prop where
  adm : C ∈ adm U
  off (w) : On (U w)ᶜ (t w)
  range (w' w x) : (fun _ => C w' w x) ∈ t w'
  source (w) : ∃ P : Op Ω, On (U w)ᶜ P.graph ∧ ∀ x, (fun _ => P x) ∈ t w ∧ ∀ w', C w' w (P x) = C w' w x

theorem within_top (c : C ∈ adm U) : Within U C fun _ => ⊤ := ⟨c, by simp, by simp, fun _ => ⟨1, by simp⟩⟩

theorem Within.mem (c : Within U C t) (x w) : (fun i => D.hom C x (w, i)) ∈ (t w).pow _ := mem_pow.2 fun i => by
  simpa [sum_fn] using sum_mem (t := univ) fun v _ => c.range w v (x (v, i))

theorem Within.image_le (c : Within U C t) (o : D.LiesOn U) : (D.hom C).image (.pi D.top) ≤ (D.hom C).image (.pi fun w => D.top w ⊓ (t w).pow _) := by
  choose P p e using c.source
  refine Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨fun a => P a.1 (x a), ?_, by simp [e]⟩)
  exact Lin.Sub.mem_pi.2 fun w => ⟨Op.apply_mem ⟨_, (o w).1, p w⟩ (Lin.Sub.mem_pi.1 m w), mem_pow.2 fun _ => (e w _).1⟩

theorem rank_le_total (o : D.LiesOn U) (c : C ∈ adm U) : D.rank C ≤ D.total := by
  rw [Dg.rank, quotRank_image_eq_preimage, Dg.total, ← excess_pi₂]
  exact excess_mono₃ le_rfl fun x m => Lin.Map.mem_preimage.2 (Dg.hom_mem D.bot_mono (fun j => (o j).2) c x m)

variable (D D' U) in
structure Maps (m : Mat D.ι D'.ι) : Prop where
  left : D.LiesOn U
  right : D'.LiesOn U
  top {j x} : x ∈ D.top j → m.app x ∈ D'.top j
  bot {j x} : x ∈ D.bot j → m.app x ∈ D'.bot j

variable (D D' C) in
def through (m : Mat D.ι D'.ι) : ℝ := exc (((D.hom C).image (.pi D.top)).map (m.right J)) (.pi D'.bot)

theorem hom_right (m : Mat D.ι D'.ι) (x) : (m.right J).app (D.hom C x) = D'.hom C ((m.right J).app x) := by
  ext p; simp [Mat.app_eq_sum m, smul_sum]; exact sum_comm

namespace Maps
variable {m : Mat D.ι D'.ι} (f : Maps D D' U m)
include f

theorem map_le : ((D.hom C).image (.pi D.top)).map (m.right J) ≤ (D'.hom C).image (.pi D'.top) := map_le_iff.2 fun y k => by
  obtain ⟨x, p, rfl⟩ := Lin.Map.mem_image.1 k
  exact Lin.Map.mem_image.2 ⟨_, by simpa using fun w => f.top (Lin.Sub.mem_pi.1 p w), (hom_right m x).symm⟩

theorem through_le_right : through D D' C m ≤ D'.rank C := excess_mono₃ f.map_le le_rfl

theorem through_le_left : through D D' C m ≤ D.rank C := by
  rw [through, quotRank_map_eq_comap]; exact excess_mono₃ le_rfl fun x k => by simpa using fun w => f.bot (Lin.Sub.mem_pi.1 k w)

theorem left_le (c : Within U C t) : D.rank C ≤ through D D' C m + ∑ j, (exc (D.top j) (D.bot j) - exc ((D.top j).map m) (D'.bot j)) * rk (t j) := by
  have l : (D.hom C).image (.pi D.top) ⊓ (Lin.Sub.pi D'.bot).comap (m.right J) ≤ .pi fun j => D.top j ⊓ (D'.bot j).comap m ⊓ (t j).pow _ := fun y k => by
    rw [Lin.Sub.mem_inf] at k
    obtain ⟨x, p, rfl⟩ := Lin.Map.mem_image.1 k.1
    exact Lin.Sub.mem_pi.2 fun w => ⟨⟨Lin.Sub.mem_pi.1 (Dg.hom_mem D.top_mono (fun j => (f.left j).1) c.adm x p) w,
      by simpa using Lin.Sub.mem_pi.1 (Lin.Sub.mem_comap.1 k.2) w⟩, c.mem x w⟩
  grw [Dg.rank, excess_triangle₄ _ ((D.hom C).image (.pi D.top) ⊓ (Lin.Sub.pi D'.bot).comap (m.right J)), excess_inf_self₄, l, excess_pi₂, through, quotRank_map_eq_comap]
  gcongr with j
  have := f.left j; have := f.right j
  have b : D.bot j ≤ D.top j ⊓ (D'.bot j).comap m := le_inf (D.bot_le j) fun _ => f.bot
  rw [exc_inf_pow_eq_exc_mul_rk (Class.inf _ (f.left j).1 (Class.comap _ (f.right j).2)) (f.left j).2 (c.off j), quotRank_map_eq_comap, excess_of_ge₂ b, excess_of_ge₂ (D.bot_le j), excess_eq_rank_sub_rank_inf₂]
  exact le_of_eq (by ring)

theorem right_le (c : Within U C t) : D'.rank C ≤ through D D' C m + ∑ j, (exc (D'.top j) (D'.bot j) - exc ((D.top j).map m) (D'.bot j)) * rk (t j) := by
  have l : (D'.hom C).image (.pi fun j => (D.top j).map m ⊔ D'.bot j) ≤ ((D.hom C).image (.pi D.top)).map (m.right J) ⊔ .pi D'.bot := fun _ i => by
    obtain ⟨y, k, rfl⟩ := Lin.Map.mem_image.1 i
    simp only [Lin.Sub.mem_pi, Lin.Sub.mem_sup, Lin.Sub.mem_map, exists_exists_and_eq_and] at k
    choose a p b q e using k
    refine mem_sup.2 ⟨_, ⟨_, Lin.Map.mem_image.2 ⟨fun i => a i.1 i.2, Lin.Sub.mem_pi.2 p, rfl⟩, rfl⟩, _,
      Dg.hom_mem D'.bot_mono (fun j => (f.right j).2) c.adm (fun i => b i.1 i.2) (Lin.Sub.mem_pi.2 q), ?_⟩
    rw [hom_right, ← map_add]; congr 1; ext i; simpa using congrFun (e i.1) i.2
  grw [Dg.rank, c.image_le f.right, excess_triangle₄ _ ((D'.hom C).image (.pi fun j => (D.top j).map m ⊔ D'.bot j)), Lin.Map.excess_image_le₄, l, excess_sup_self₇, excess_pi₂,
    add_comm, through]
  gcongr with j
  rw [exc_inf_pow_eq_exc_mul_rk (f.right j).1 (Class.sup _ (Class.map _ (f.left j).1) (f.right j).2) (c.off j),
    excess_of_ge₂ (sup_le (map_le_iff.2 fun _ => f.top) (D'.bot_le j)), excess_of_ge₂ (D'.bot_le j), exc]; simp

theorem abs_le (c : Within U C t) : |D.rank C - D'.rank C| ≤
    ∑ j, (exc (D.top j) (D.bot j) + exc (D'.top j) (D'.bot j) - 2 * exc ((D.top j).map m) (D'.bot j)) * rk (t j) := by
  have a (j) : exc ((D.top j).map m) (D'.bot j) ≤ exc (D.top j) (D.bot j) := by rw [quotRank_map_eq_comap]; exact excess_mono₃ le_rfl fun _ => f.bot
  have b (j) : exc ((D.top j).map m) (D'.bot j) ≤ exc (D'.top j) (D'.bot j) := excess_mono₃ (map_le_iff.2 fun _ => f.top) le_rfl
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']; constructor
  · grw [f.left_le c, f.through_le_right]; gcongr _ + ∑ j, ?_ * _; simp; linarith [b j]
  · grw [f.right_le c, f.through_le_left]; gcongr _ + ∑ j, ?_ * _; simp; linarith [a j]

theorem through_add_le {m' : Mat D'.ι D''.ι} (g : Maps D' D'' U m') (z : ∀ {j x}, x ∈ D.top j → m'.app (m.app x) ∈ D''.bot j) (c : C ∈ adm U) :
    through D D' C m + through D' D'' C m' ≤ D'.rank C := by
  have l : ((D.hom C).image (.pi D.top)).map (m.right J) ⊔ .pi D'.bot ≤ (Lin.Sub.pi D''.bot).comap (m'.right J) := by
    refine sup_le (map_le_iff.2 fun _ k => ?_) fun x k => by simpa using fun w => g.bot (Lin.Sub.mem_pi.1 k w)
    obtain ⟨x, p, rfl⟩ := Lin.Map.mem_image.1 k
    simpa using fun w => z (Lin.Sub.mem_pi.1 (Dg.hom_mem D.top_mono (fun j => (f.left j).1) c x p) w)
  grw [through, through, quotRank_map_eq_comap (m'.right J), ← l]; simp only [Dg.rank, exc, ← sup_assoc, sup_eq_left.2 f.map_le]; simp
end Maps

variable {A E : Cx Ω J}

theorem liesOn_diagram {U : J → Set Site} (o : E.In fun j => On (U j)) : E.dg.LiesOn U := fun j => ⟨o.cycles 0 j, o.bounds 0 j⟩

theorem total_diagram : E.dg.total = ∑ j, E.h 0 j := rfl

theorem maps_hom (f : A.Hom E) (a : A.In fun j => On (U j)) (e : E.In fun j => On (U j)) : Maps A.dg E.dg U f.mat :=
  ⟨liesOn_diagram a, liesOn_diagram e, fun k => f.map_cycles 0 _ ⟨_, k, rfl⟩, fun k => f.map_bounds 0 _ ⟨_, k, rfl⟩⟩

theorem abs_rank_sub_le (f : A.Hom E) (a : A.In fun j => On (U j)) (e : E.In fun j => On (U j)) (c : Within U C t) :
    |A.dg.rank C - E.dg.rank C| ≤ ∑ j, (A.h 0 j + E.h 0 j - 2 * f.rank 0 j) * rk (t j) := (maps_hom f a e).abs_le c

theorem rank_eq_of_quasi {f : A.Hom E} (q : f.IsQuasi) (a : A.In fun j => On (U j)) (e : E.In fun j => On (U j)) (c : C ∈ adm U) :
    A.dg.rank C = E.dg.rank C := by
  simpa [(Cx.Hom.isQuasi_iff_rank.1 q 0 _).1, q.h_eq, two_mul, sub_eq_zero] using abs_rank_sub_le f a e (within_top c)

theorem rank_diagram_map (φ : Emb Ω Ω') : (E.map φ.toHom).dg.rank (C.map (·.map φ.toHom)) = E.dg.rank C := by
  rw [Dg.rank, Dg.rank, ← φ.excess_hom_eq, φ.toHom.map_image]
  have : φ.toHom.onMap (E.dg.hom C) = (E.map φ.toHom).dg.hom (C.map (·.map φ.toHom)) := by
    ext1 x; have := Fintype.ofFinite E.ι
    exact DFunLike.congr_fun ((GaussianFoundations.Hom.onMap_left ..).trans (congrArg (Lin.Map.left _) (Twigs.onMap_mat C φ.toHom))) x
  rw [this]; simp [Cx.cycles, Cx.bounds]; rfl

theorem rank_diagram_cut {p : Op Ω} {Z : Set Site} (i : p * p = p) (z : On Z p.graph) (o : E.In fun _ => On Zᶜ) (c : ∀ w' w, On Zᶜ (C w' w).graph) :
    (E.cut p.range).dg.rank C = E.dg.rank C * ‖p‖ := by
  let _ := Fintype.ofFinite E.ι
  have r := Twigs.range_mem z
  have e (X : J → Ω.Sub E.ι) : (Lin.Sub.pi fun j => X j ⊓ p.range.pow _) = .pi X ⊓ p.range.pow _ := by ext; simp [forall_and]
  have a : On Zᶜ (Lin.Sub.pi (E.cycles 0)) := Class.pi _ (o.cycles 0)
  have b : On Zᶜ (Lin.Sub.pi (E.bounds 0)) := Class.pi _ (o.bounds 0)
  have k : On Zᶜ ((E.dg.hom C).image (.pi (E.cycles 0))) := Class.relImage _ (Class.HasMap.left (Twigs.hasMap_mat c)) a
  have m : (E.dg.hom C).comp (diag _ p) = (diag _ p).comp (E.dg.hom C) := by
    ext x; simp [Dg.hom_apply E.dg]; exact sum_congr rfl fun w _ => DFunLike.congr_fun (Twigs.commute z (c _ w)).symm.eq _
  change exc ((E.dg.hom C).image (.pi fun j => (E.cut p.range).cycles 0 j)) (.pi fun j => (E.cut p.range).bounds 0 j) = _
  simp only [cycles_cut, bounds_cut fun n => (On.indep_compl r (o n _)).symm, e]
  rw [← image_idem i (On.indep_compl z a).symm, ← Lin.Map.image_comp, m, Lin.Map.image_comp, image_idem i (On.indep_compl z k).symm]
  exact excess_inf_pow₃ (On.indep_compl r k).symm (On.indep_compl r b).symm

theorem exists_proj [Complete Ω] [IsRich Ω] {Z : Set Site} {X : Ω.Sub Unit} (z : Z.Countable) (o : On Zᶜ X) :
    ∃ p : Op Ω, p * p = p ∧ On Zᶜ p.graph ∧ p.range = X := by
  obtain ⟨Y, -, y, i⟩ := (rich_top (Ω := Ω)).exists_isCompl_off auxiliaryOperator_top z o
  obtain ⟨f, e, k⟩ := Twigs.exists_mat (hasMap_projAlong i o y)
  refine ⟨f () (), ?_, k _ _, by rw [← Twigs.range_mat_unit, e, Lin.Map.range, image_projAlong]; simp⟩
  have : f * f = f := Twigs.mat_injective (by rw [Twigs.mat_mul, e]; ext1; simp)
  simpa [Matrix.mul_apply] using congrFun₂ this () ()

end SteinbergForms.Descent.Sample
