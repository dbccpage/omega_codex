import Gln.GaussianModel.SteinbergForms.Descent.DeFinetti.FormulasOnCopies
import Gln.GaussianModel.SteinbergForms.Descent.Samples.Defs

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Filter Finset Topology Twigs
open GaussianFoundations.Laurent (Op)

variable {K F : Lin} [Tensor K] [Tensor F] {e : SitedFieldEmbedding K F} {h n s d : ℕ} {α : Type} {δ B ε η : ℝ} {X : Input e ((Fin h × Fin s) × Fin n) α d δ} {Z : Set Site}

def term (T : Finset (Fin h)) : Finset (Fin h × Fin s) ↪o Finset (Fin h × Fin s ⊕ Fin h) := .ofMapLEIff (·.disjSum T) (by simp [disjSum_subset])

namespace Sampling

variable (P : Sampling X B ε η) (pick : Fin h → Fin n)

def sites (Z : Set Site) : Finset (Fin h × Fin s) →o Set Site :=
  ⟨fun S => Z ∪ P.L.U ⟨pick, S.disjSum ∅⟩, fun _ _ l => Set.union_subset_union_right _ (P.L.U.mono ((Vertex.of pick).monotone ((term ∅).monotone l)))⟩

theorem sites_toLeft (S) : Z ∪ P.L.U (Vertex.of pick S) = P.sites pick Z S.toLeft := by simp [sites, Vertex.of, P.U_eq]

theorem countable_sites (z : Z.Countable) (S) : (P.sites pick Z S).Countable := z.union (P.L.countable_all.mono (P.L.U_subset _))

theorem sites_subset {S k} (m : k ∈ S.map (picked pick) ∨ k ∉ Set.range (picked pick)) : X.sites k ⊆ P.sites pick Z S := fun x n =>
  .inr (P.U_eq _ ▸ .inr (Set.mem_iUnion₂.2 ⟨k, by simp only [toLeft_disjSum, Finset.mem_map, mem_compl] at m ⊢; grind, n⟩))

theorem on_Y {S R} (a) (r : ∀ k, picked pick k ∉ R) :
    On (P.sites pick Z S) ((X.Y a).top (S.map (picked pick) ∪ R)) ∧ On (P.sites pick Z S) ((X.Y a).bot (S.map (picked pick) ∪ R)) :=
  have l : X.rest ∪ ⋃ k ∈ S.map (picked pick) ∪ R, X.sites k ⊆ P.sites pick Z S := Set.union_subset (fun _ m => .inr (.inl (P.rest_subset m)))
    (Set.iUnion₂_subset fun _ m => P.sites_subset pick ((mem_union.1 m).imp_right fun m ⟨k, e⟩ => r k (e ▸ m)))
  (X.liesOn a _).imp (On.mono · l) (On.mono · l)

variable [Complete F] [IsRich F]

theorem bounds_lim (z : Z.Countable) (p : 0 ≤ ε) {a T} {D : Diagram (Star F) _}
    (is : D.IsArrowProduct (fun S' S => (Rep.lim (P.W a)).f ⟨pick, S'.disjSum T⟩ ⟨pick, S.disjSum T⟩) (P.sites pick Z) P.unit) (φ : Formula (Star F) _) (o : φ.Off (P.sites pick Z)) :
    ∑ R, P.p pick T R * φ.rank (.id _) ((((X.Y a).restrict (fun k => e (X.y k)) X.μ_pos R).comap (·.map (picked pick)) fun _ _ => map_subset_map.2).map (udiag _ F).toHom) ≤
      φ.rank (.id _) D + ε * Fintype.card (Finset (Fin h × Fin s)) * φ.size (X.μ ^ #·) ∧
    φ.rank (.id _) D ≤ B * ∑ R with ∀ k, picked pick k ∉ R, φ.rank (.id _)
      (((X.Y a).comap (·.map (picked pick) ∪ R) fun _ _ l => union_subset_union_left (map_subset_map.2 l)).map (udiag _ F).toHom) / X.μ ^ #R +
        ε * Fintype.card (Finset (Fin h × Fin s)) * φ.size (X.μ ^ #·) := by
  have c := P.countable_sites pick z
  obtain ⟨C, mem, m, m0, src, tgt, rank⟩ := φ.exists_matrix c o
  choose t ot rt le using tgt
  choose τ r idem off using fun S => exists_proj_off (c S) (ot S)
  have lift {S} {x : Op (Star F)} (o : On (P.sites pick Z S)ᶜ x.graph) : ∃ y, Twigs.limOp _ y = x ∧ ∀ i, On (P.L.U ⟨pick, S.disjSum T⟩)ᶜ (y i).graph :=
    (Twigs.exists_limOp (fun _ => rich_top) (by simp) (c S) o).imp fun _ h => ⟨h.1, fun i => On.mono (h.2 i).2 
      (Set.compl_subset_compl.2 (Set.subset_union_of_subset_right (by simp only [P.U_eq, toLeft_disjSum]; rfl) _))⟩
  choose τ' eτ oτ using fun S => lift (off S () ())
  choose C' eC oC using fun S' S => lift (mem S' S).2
  let M i : Matrix _ _ (Op F) := .of fun S' S : Finset _ => if S ⊆ S' then τ' S' i * C' S' S i else 0
  have lim : limMat _ M = C := Matrix.ext fun S' S => by
    by_cases l : S ⊆ S' <;> simp only [limMat, M, Matrix.of_apply, l, ↓reduceIte]; swap; exact (map_zero _).trans ((mem S' S).1 l).symm
    refine (map_mul _ (τ' S') (C' S' S)).trans ?_
    rw [eτ, eC]; ext x
    exact (Op.mem_range_idem (v := fun _ => C S' S x) (by simpa [Matrix.mul_apply] using congrFun₂ (idem S') () ())).1 (by simpa [← r] using range_le_iff.1 (le S' S) x)
  replace rank {D : Diagram _ _} (o : D.LiesOn (P.sites pick Z)) : D.dg.rank C / D.unit = m * φ.rank (.id _) D := by
    refine .trans ?_ (rank (.id _) o); congr 2; exact Matrix.ext fun _ _ => Op.graph_inj.1 (by simp)
  have ev := ((P.bounds pick a T).filter_mono Nat.hyperfilter_le_atTop).mono fun i h => h (M i) (fun S' S => by
    by_cases l : S ⊆ S' <;> simp [M, l]
    exact op_mul (On.mono (oτ S' i) (Set.compl_subset_compl.2 (P.L.U.mono ((Vertex.of pick).monotone ((term T).monotone l))))) (oC ..)) (fun S => (τ' S i).range)
      fun S' => ⟨range_mem (oτ ..), fun S => by simp only [M, Matrix.of_apply]; split; exacts [Op.range_mul_le, by simp]⟩
  have tr := (tendsto_value (fun i S' S => (P.W a i).f ⟨pick, S'.disjSum T⟩ ⟨pick, S.disjSum T⟩) M).div_const P.unit
  have val := (is.rank mem).symm.trans (rank is.liesOn)
  simp only [Rep.lim_f] at val; rw [lim, val] at tr
  have te := (tendsto_finsetSum univ fun S _ => ((tendsto_norm_limOp (𝒰 := hyperfilter ℕ) (τ' S)).add
    (tendsto_finsetSum univ fun S' _ => tendsto_norm_limOp (M · S' S))).const_mul (X.μ ^ #S)).const_mul ε
  have err : ε * ∑ S, X.μ ^ #S * (‖Twigs.limOp (hyperfilter ℕ) (τ' S)‖ + ∑ S', ‖limMat (hyperfilter ℕ) M S' S‖) ≤
      m * (ε * Fintype.card (Finset (Fin h × Fin s)) * φ.size (X.μ ^ #·)) := by
    simp only [lim, eτ, Formula.size, mul_sum]; refine sum_le_sum fun S _ => ?_
    have := X.μ_pos
    have k : (1 : ℝ) ≤ Fintype.card (Finset (Fin h × Fin s)) := Nat.one_le_cast.2 Fintype.card_pos
    grw [sum_le_sum fun S' _ => src S' S, ← Op.rk_range, ← range_mat_unit, r, rt, le_mul_of_one_le_left (mul_nonneg m0.le (rk_nonneg (φ.tgt S))) k, sum_const, card_univ,
      nsmul_eq_mul]; linarith
  have tD {D : Diagram F _} (o : D.LiesOn (P.sites pick Z)) :
      Tendsto (fun i => D.dg.rank (M i) / D.unit) (hyperfilter ℕ) (𝓝 (m * φ.rank (.id _) (D.map (udiag _ F).toHom))) := by
    rw [← rank fun S => by simpa using o S, ← lim]; exact (D.tendsto_rank M).div_const _
  constructor <;> refine le_of_mul_le_mul_left ?_ m0 <;> rw [mul_add] <;> grw [← err]
  · rw [mul_sum]; refine le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun R _ => ?_) (tr.add te) (ev.mono fun _ => And.left)
    by_cases z : P.p pick T R = 0; simp [z]
    have r := (P.p_support z).2
    rw [mul_left_comm]; refine .const_mul _ (tD fun S => ⟨(P.on_Y pick a r).1, Class.sup _ (P.on_Y pick a r).2 (Class.finsetSup _ fun k m => Class.inf _ ?_ ?_)⟩)
    exacts [e.on (On.mono (X.on_y k) (P.sites_subset pick (.inr fun ⟨l, e⟩ => r l (e ▸ m)))), (P.on_Y pick a fun l m => r l (mem_of_mem_erase m)).1]
  rw [mul_left_comm, mul_sum]; refine le_of_tendsto_of_tendsto tr (((tendsto_finsetSum _ fun R k => ?_).const_mul B).add te) (ev.mono fun _ => And.right)
  simp only [← div_div, ← mul_div_assoc]; exact (tD (D := (X.Y a).comap _ _) fun S => P.on_Y pick a (mem_filter.1 k).2).div_const _

variable [Complete K] [IsRich K]

include P in
theorem output [Fintype α] (p : 0 ≤ ε) : Nonempty (Output X B (ε * Fintype.card (Finset (Fin h × Fin s))) η) := by
  obtain ⟨Z, z, inf, far⟩ := exists_infinite_off P.L.countable_all
  obtain ⟨Y, y, apart⟩ := exists_infinite_family Bool inf
  have sh := far.mono_left Set.subset_union_right
  obtain ⟨N, _, _, _, j, f, flat, lies, good, eq, one, two⟩ := P.narrow.exists_special P.slices (z.mono (y false).2) (y _).1 (sh.mono_right (y _).2)
  let U : Vertex h n s →o Set Site := ⟨(Z ∪ P.L.U ·), fun _ _ l => Set.union_subset_union_right _ (P.L.U.mono l)⟩
  have sub v : Y false ∪ P.L.U v ⊆ U v := Set.union_subset_union_left _ (y _).2
  have on v : Y false ∪ P.L.U v ⊆ U v \ Y true := Set.subset_sdiff.2 ⟨sub v, (apart (by simp)).union_left (far.mono (P.L.U_subset v) (y _).2)⟩
  choose D is using fun a => (Rep.lim (P.W a)).exists_diagram (U := U) (y true).1 (fun _ => Set.subset_union_of_subset_left (y _).2 _)
    (Rep.lim_liesOn fun n _ _ => On.mono (On.inr ((P.slices a).liesOn n _ _)) (on _)) P.unit_pos
  choose E is' using fun a => (f a).exists_diagram (U := U) (y true).1 (fun _ => Set.subset_union_of_subset_left (y _).2 _)
    (fun _ _ => On.mono (lies a _ _) (on _)) (half_pos P.unit_pos)
  replace is a := (is a).some; replace is' a := (is' a).some
  have pos := P.unit_pos
  replace eq a v : (E a).rank v = (D a).rank v := by rw [(is a).rank_eq, (is' a).rank_eq, eq]; field_simp
  have le a v r (h : ∀ᶠ m in atTop, ‖(P.W a m).f v v‖ / P.unit ≤ r) : (D a).rank v ≤ r :=
    (is a).rank_eq v ▸ le_of_tendsto ((tendsto_norm_limOp _).div_const _) (h.filter_mono Nat.hyperfilter_le_atTop)
  have rest : Disjoint P.L.rest P.L.shared := P.L.disjoint.union_right (Set.disjoint_iUnion_right.2 fun k => (P.L.fresh k).mono_left Set.subset_union_left)
  obtain ⟨pick, defect⟩ := P.defect j E z sh.symm (fun a => (is' a).liesOn) (fun a => by
    have r t := (div_eq_iff (E a).unit_pos.ne').1 <| (is' a).rank (map_mem_adm j (C := P.L.C t) fun v' v => ⟨P.L.C_zero t, On.compl (P.L.on_C t v' v)
      ((sh.symm.mono_right (Set.union_subset_union_right _ (Set.iUnion₂_subset_iUnion ..))).union_left (P.L.disjoint_U v))⟩)
    simp only [r, ← mul_assoc, ← mul_div_assoc, ← sum_mul, ← sum_div]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (good a) (by positivity)) (E a).unit_pos.le) fun a v => eq a v ▸ le a v
  have big : ε ≤ ε * Fintype.card (Finset (Fin h × Fin s)) := le_mul_of_one_le_right p (Nat.one_le_cast.2 Fintype.card_pos)
  have μ := X.μ_pos
  have shared k : X.sites k ∪ P.spare k ⊆ P.L.shared := P.shared_eq ▸ Set.subset_iUnion_of_subset k le_rfl
  let i : _ ↪o Vertex h n s := Vertex.of pick
  have st S : P.sites pick Z S.toLeft = U (i S) := (P.sites_toLeft ..).symm
  have bounds a T := P.bounds_lim pick z p (a := a) (T := T) (D := ((D a).comap i i.monotone).comap (term T) (term T).monotone)
    (by simpa only [← st, term, OrderEmbedding.coe_ofMapLEIff, toLeft_disjSum] using! ((is a).comap i).comap (term T))
  refine ⟨{
    F' := Star F, N, up := udiag _ F, base := j, flatExt := flat, flatExt_up := flat_star, pick, defect
    wild a := (D a).comap i i.monotone, flat a := (E a).comap i i.monotone
    rest := Z ∪ P.L.rest ∪ ⋃ k ∉ Set.range (picked pick), X.sites k
    sites := P.sites pick Z, x k := P.x (picked pick k), spare k := P.spare (picked pick k), p := P.p pick
    countable_rest := (z.union (P.L.countable_all.mono Set.subset_union_left)).union (Set.countable_iUnion fun k => Set.countable_iUnion fun _ => X.countable k)
    rest_subset := Set.union_subset_union_left _ (Set.subset_union_of_subset_right P.rest_subset _)
    disjoint_rest k := ((sh.symm.union_left rest).mono_right (shared _)).union_left (Set.disjoint_iUnion₂_left.2 fun l n =>
      (X.disjoint fun e => n ⟨k, e.symm⟩).union_right (P.spare_fresh ..).symm)
    sites_eq S := ?_
    countable_spare k := P.L.countable_all.mono fun _ m => .inr (shared _ (.inr m))
    disjoint_spare _ _ n := P.disjoint_spare (by simpa), spare_fresh _ := P.spare_fresh _, on_x _ := P.on_x _, rk_x _ := P.rk_x _
    regular a := ?_
    wild_on a S := by simp only [st]; exact (is a).liesOn _
    flat_on a S := by simp only [st]; exact (is' a).liesOn _
    p_nonneg := P.p_nonneg _, p_support := P.p_support, sum_p_le := P.sum_p_le _, sum_p_empty := P.sum_p_empty _
    wild_le a S T := (le _ _ _ (P.wild_le pick a S T)).trans (by gcongr)
    le_wild a T φ o := (bounds a T φ o).1, wild_rank_le a T φ o := (bounds a T φ o).2, rank_eq _ _ := eq ..
    rank_le a φ o := ?_
    rank_mul_le a b g φ n d o := ?_ }⟩
  · have this (k : (Fin h × Fin s) × Fin n) : k ∉ Sᶜ.map (picked pick) ↔ k ∉ Set.range (picked pick) ∨ k ∈ S.map (picked pick) := by
      simp only [Finset.mem_map, mem_compl]; grind
    simp only [sites, OrderHom.coe_mk, P.U_eq, toLeft_disjSum, this, Set.iUnion_or, Set.iUnion_union_distrib, Set.union_assoc]
    rw [map_eq_image, set_biUnion_finset_image]
  · have r := P.regular pick a
    rw [show (fun k => e (if k.2 = pick k.1.1 then P.x k else X.y k)) = fun k => e (if k.2 = pick k.1.1 then P.x (picked pick k.1) else X.y k) by
      congr! 4; exact Prod.ext rfl ‹_›] at r
    exact ⟨fun d => (r.1 d).trans (by gcongr), fun d l => (r.2 d l).trans (by gcongr)⟩
  · simp only [st] at o
    obtain ⟨C, mem, m, m0, -, -, rank⟩ := φ.exists_matrix (U := U.comp i) (fun S => (st S).subst (P.countable_sites pick z _)) o
    refine le_of_mul_le_mul_left ?_ m0
    rw [← rank _ ((is a).comap i).liesOn, ← rank _ ((is' a).comap i).liesOn, ((is a).comap i).rank (map_mem_adm _ mem), ((is' a).comap i).rank (map_mem_adm _ mem)]
    grw [one a i C fun _ _ => On.mono (mem _ _).2 (Set.compl_subset_compl.2 (sub _))]; field_simp; rfl
  simp only [st] at o
  have c S := (st S).subst (P.countable_sites pick z _)
  have top v : U v ⊆ P.sites pick Z univ := by simp only [U, sites, OrderHom.coe_mk, P.U_eq]; gcongr _ ∪ (_ ∪ ?_); simp [-Set.iUnion_subset_iff, Set.iUnion₂_subset_iUnion]
  have mul {N : Lin} [Tensor N] {D D' : Diagram N _} {f f' u} (p : D.IsArrowProduct f U u) (q : D'.IsArrowProduct f' U u) :=
    (Diagram.IsArrowProduct.mul (fun _ _ => d.mono (top _) (Set.image_mono (top _))) (p.comap i) ((q.comap i).copy g)).some
  obtain ⟨C, mem, m, m0, -, -, rank⟩ := φ.exists_matrix (U := ⟨fun S => U (i S.1) ∪ g '' U (i S.2), fun _ _ l =>
    Set.union_subset_union (U.mono (i.monotone l.1)) (Set.image_mono (U.mono (i.monotone l.2)))⟩) (fun _ => (c _).union ((c _).image g)) o
  refine le_of_mul_le_mul_left ?_ m0
  rw [← rank _ (mul (is a) (is b)).liesOn, ← rank _ (mul (is' a) (is' b)).liesOn, (mul (is a) (is b)).rank (map_mem_adm _ mem), (mul (is' a) (is' b)).rank (map_mem_adm _ mem)]
  refine (div_le_div_of_nonneg_right (two (Prod.map i i) C n (fun v => (sub v).trans (top v)) (P.countable_sites pick z _) d fun _ _ =>
    On.mono (mem _ _).2 (Set.compl_subset_compl.2 (Set.union_subset_union (sub _) (Set.image_mono (sub _))))) (by positivity)).trans_eq ?_
  rw [div_div]; exact congrArg _ (by ring)

end Sampling

theorem Samples.langton [Complete K] [IsRich K] [Complete F] [IsRich F] (H : Samples e) : Langton e := fun d N =>
  (H d N).imp fun h => .imp_right fun H s α _ => (H s α).mono fun n => .imp fun B H ε p => by
    have c : (0 : ℝ) < Fintype.card (Finset (Fin h × Fin s)) := by positivity
    have := Fintype.ofFinite α
    exact (H _ (div_pos p c)).imp fun δ => .imp_right fun H X => div_mul_cancel₀ ε c.ne' ▸ (H X).some.output (div_pos p c).le

end SteinbergForms.Descent
