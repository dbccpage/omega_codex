import Gln.GaussianModel.SteinbergForms.Descent.Samples.FactorInequality
import Gln.GaussianModel.SteinbergForms.Descent.Transport.Main

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass SteinbergRankThree.Picard.Slices Angles Angle Angle.Form Filter Topology Finset
open GaussianFoundations.Laurent (Op)

variable {K F : Lin} [Tensor K] [Tensor F] {J : Type} [Preorder J] [Fintype J] [DecidableEq J] {U : J →o Set Site} {A : Matrix J J (Op K)}

abbrev columns (a : A ∈ adm U) : Formula K J where
  κ := Unit
  src j := (Twigs.mat (.of fun (p : J × Unit) (_ : Unit) => A p.1 j)).range
  tgt _ := ⊤
  src_le _ _ _ := by simp
  support p h n := by obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 h; simp [(a ..).1 n]

theorem columns_mem (a : A ∈ adm U) {P : Class K} {j} (p : ∀ w, P (A w j).graph) : P ((columns a).src j) :=
  P.relImage (Twigs.hasMap_mat fun _ _ => p _) P.top

theorem mem_range_tens {α ι : Type} [Fintype α] [Finite ι] {f : α → Op F} {X : F.Sub ι} {Z y} (a : ∀ p, On Zᶜ (f p).graph) (o : On Z X) :
    y ∈ (Twigs.mat (.of fun p (_ : Unit) => f p)).range.tens X ↔ ∃ x ∈ X, (fun p : α × ι => f p.1 (x p.2)) = y := by
  refine ⟨fun h => ?_, ?_⟩; swap
  · rintro ⟨x, h, rfl⟩; exact mem_tens.2 ⟨fun i => Lin.Map.mem_image.2 ⟨fun _ => x i, by simp⟩, fun p => Op.apply_mem ⟨_, o, a p⟩ h⟩
  rw [Lin.Map.range, Lin.Map.image, relImage_top, map_tens (On.indep_compl o (Twigs.hasMap_mat (f := .of fun p _ => f p) fun p _ => a p)).symm] at h
  obtain ⟨x, k, rfl⟩ := Lin.Sub.mem_map.1 h
  exact ⟨_, (mem_tens.1 k).2 (.inl ()), funext fun p => by simpa using congrFun (Lin.Map.mem_graph.1 ((mem_tens.1 k).1 p.2)) p.1⟩

theorem rankOn_columns (a : A ∈ adm U) (e : SitedFieldEmbedding K F) {E : Cx F J} (o : E.In fun j => On (U j)) : (columns a).rankOn e.toHom E = E.dg.rank (A.map (·.map e.toHom)) := by
  have op (w j) : On (U j)ᶜ ((A w j).map e.toHom).graph := by simpa using (a w j).2
  have k (j y) : y ∈ (e ((columns a).src j)).tens (E.cycles 0 j) ↔ ∃ x ∈ E.cycles 0 j, (fun p => (A p.1.1 j).map e.toHom (x p.2)) = y := by
    rw [show e ((columns a).src j) = (Twigs.mat (.of fun (p : J × Unit) (_ : Unit) => (A p.1 j).map e.toHom)).range from
      (e.toHom.map_image ..).trans (by rw [Twigs.onMap_mat, e.map_top]; rfl)]
    exact mem_range_tens (fun p : J × Unit => op p.1 j) (o.cycles 0 j)
  refine le_antisymm (quotRank_le_of_injective_map (.ofMat (.pull fun p => ((p.1, ()), p.2))) (fun y h => Lin.Map.mem_preimage.1 ?_) (by simp [Unique.forall_iff]))
    (quotRank_le_of_injective_map (.ofMat (.pull fun p => (p.1.1, p.2))) (fun y h => ?_) (by simp))
  · refine SetLike.le_def.1 (Finset.sup_le fun j _ y m => ?_) h
    obtain ⟨x, i, rfl⟩ := (k j y).1 m
    refine Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨fun p => if p.1 = j then x p.2 else 0, Lin.Sub.mem_pi.2 fun w => ?_, by simp [Dg.hom_apply E.dg, apply_ite]⟩)
    by_cases e : w = j <;> simp only [e, ↓reduceIte]; exacts [i, zero_mem (E.cycles 0 w)]
  obtain ⟨x, i, rfl⟩ := Lin.Map.mem_image.1 h
  simpa [Dg.hom_apply E.dg] using fun_sum_mem fun j (m : j ∈ univ) =>
    le_sup (f := fun j => (e ((columns a).src j)).tens (E.cycles 0 j)) m ((k j _).2 ⟨_, Lin.Sub.mem_pi.1 i j, rfl⟩)

variable [Complete K] [IsRich K] [Complete F] [IsRich F] {q h n s : ℕ} {γ r : ℝ} {ν : Type 1} {l : Filter ν} {c η : ν → ℝ} {θ : Fin q → ℝ}
  {e : Fin q → Finset (Coin h n s) → ℝ}

theorem Samplers.reads {C : CoinSiteAssignment K (Fin q × Coin h n s)} {η Z B} {ω : Fin q → Oper K B _ _} (H : Samplers γ C η Z ω) {R} (z : ∀ i, Z i ⊆ R) (w S) :
    On (R ∪ ⋃ k ∉ S, C.sites k) (((every (.finRange q) ω).sub w).map (keep ((every (.finRange q) ω).corner · w = S))) := by
  have a : On (R ∪ ⋃ k, C.sites k) ((every (.finRange q) ω).sub w) := whole_mem fun i _ =>
    On.mono ((H.honest i).on_sub _) (Set.union_subset_union (z i) (Set.iUnion₂_subset fun k _ => Set.subset_iUnion C.sites _))
  refine On.mono (On.inter (Class.map _ a) (On.iInter (S := fun k : S => (C.sites k)ᶜ) fun ⟨⟨i, k⟩, m⟩ => ?_)) fun _ => by simp [-Prod.forall, -Prod.exists]; grind
  have d (j) {T : Finset _} (t : ∀ a ∈ T, (i, k) ≠ (j, a)) : Disjoint (C.sites (i, k)) (Z j ∪ ⋃ a ∈ T, (C.comap (sect j)).sites a) :=
    ((H.disjoint j).mono_right (sites_subset _)).symm.union_right (Set.disjoint_iUnion₂_right.2 fun a m => (C.pairwise (t a m)).mono le_sup_left le_sup_left)
  have b : On (C.sites (i, k))ᶜ (slice (every (.finRange q) ω) w ((i, k) ∈ ·)) := whole_slice (p := (∅, w)) (List.nodup_finRange q) (List.mem_finRange i)
    (fun j n => On.compl ((H.honest j).on_sub _) (d j (by grind))) (by simpa using On.compl ((H.honest i).on_slice (w i) {k}) (d i (by grind)))
  rw [part_eq]; convert Class.inf _ b (Class.comap _ (f := keep ((every (.finRange q) ω).corner · w ≠ S)) (Class.bot _)) using 1
  generalize every _ ω = T; ext; simp [mem_slice, funext_iff]; grind

theorem Product.carry {C : CoinSiteAssignment F (Fin q × Coin h n s)} {C' : CoinSiteAssignment K _} {G} {V : ν → Cx K _} {k : ν → ℝ} (P : Product γ r l c θ e C univ G) (p : 0 < γ)
    (u : C'.unit = C.unit) (v : ∀ x, (V x).In C'.cls) (pk : ∀ x, 0 < k x) (t : Nil l c η) (a : ∀ x S, |(V x).euler S - k x * (G x).euler S| ≤ k x * η x)
    (b : ∀ x, C'.tails ((factors h n s γ θ univ).on ∅) 0 (V x) ≤ k x * (C.tails ((factors h n s γ θ univ).on ∅) 0 (G x) + η x)) :
    Product γ r l (fun x => c x * k x) θ e C' univ V := by
  have pos (x) := mul_pos (P.pure.pos x) (pk x)
  have st := stable_on (isHeavy_factors_of_pos (h := h) (n := n) (s := s) (θ := θ) (A := univ) p).stable ∅
  refine ⟨v, by simp, pos, fun S m => (tendsto_single v).2 <| tendsto_of_nil (g := fun x => k x * (G x).euler S / C.unit S) pos
    (((tendsto_single P.isIn).1 (P.pure.charge S m)).congr fun x => by have := pk x; field)
    (((t.prod .self fun x => (pk x).le).mul (inv_pos.2 (C.unit_pos S)).le).mono fun x => ?_), ((P.pure.narrow.add t).prod .self fun x => (pk x).le).mono fun x => ?_⟩
  · have := C.unit_pos S; grw [u, ← sub_div, abs_div, a, abs_of_pos this]; exact le_of_eq (by ring)
  · simp only [Conditions.at, dev_cond_eq_tails (v x) st, dev_cond_eq_tails (P.isIn x) st]; linarith [b x]

theorem Product.map {C : CoinSiteAssignment K (Fin q × Coin h n s)} {V} (P : Product γ r l c θ e C univ V) (p : 0 < γ) (j : SitedFieldEmbedding K F) :
    Product γ r l c θ e (C.map j) univ fun x => (V x).map j.toHom := by
  simpa only [mul_one] using P.carry (C' := C.map j) (V := fun x => (V x).map j.toHom) p rfl (fun x m S => CoinSiteAssignment.cls_map (P.isIn x m S) j) (fun _ => one_pos) .zero
    (by simp [Cx.euler]) fun x => by simp only [CoinSiteAssignment.tails, CoinSiteAssignment.rank_map (stable_on (isHeavy_factors_of_pos p).stable ∅) (P.isIn x), one_mul, add_zero, le_rfl]

theorem Product.transport {j : SitedFieldEmbedding K F} (T : Transports j) {C : CoinSiteAssignment T.k (Fin q × Coin h n s)} {G} (P : Product γ 1 l c θ e (C.map (j.comp T.const)) univ G) (p : 0 < γ)
    {Z : ν → _} {B : ν → _} {ω : ∀ x, Fin q → Oper T.k (B x) _ _} (S : ∀ x, Samplers γ C (η x) (Z x) (ω x)) (pη : ∀ x, 0 < η x) (t : Tendsto η l (𝓝 0)) {W R : Set Site}
    (cW : W.Countable) (cR : R.Countable) (dW : Disjoint W C.all) (dR : Disjoint R C.all) (d : Disjoint W R) (z : ∀ x i, Z x i ⊆ R)
    (g : ∀ x, (G x).In fun _ => C.tame (j.comp T.const) W ⊓ On Rᶜ) {U : _ →o Set Site} (u : ∀ x w i, Z x i ⊆ U w ∧ ∀ k ∈ used (w i), C.sites (i, k) ⊆ U w)
    {f : Finset (Matrix _ _ (Op K))} (a : ∀ A : f, A.1 ∈ adm U) (o : ∀ A ∈ f, ∀ w' w, On (R ∪ ⋃ k, C.sites k) (A w' w).graph) {ε} (pε : 0 < ε) :
    ∃ (D : ℝ) (V : _) (k : ν → ℝ), Product γ 1 l (fun x => c x * k x) θ e (C.map T.const) univ V ∧ ∀ x, 0 < k x ∧ ((V x).In fun _ => On Rᶜ) ∧
      ∀ A : f, T.Sees (G x) (V x) (k x) ε (η x * c x) D (every (.finRange q) (ω x)) (columns (a A)) := by
  obtain ⟨D, -, H⟩ := T.transport (fun A => columns (a A)) pε
  have hv := isHeavy_factors_of_pos (h := h) (n := n) (s := s) (θ := θ) (A := univ) p
  obtain ⟨M, -, size⟩ := exists_size_le (Ω := K) hv
  have reads (x) (A : f) : C.Reads R (every (.finRange q) (ω x)) (columns (a A)) := by
    refine ⟨(S x).reads (z x), fun w b => columns_mem _ fun v => On.mono (On.inter (o _ A.2 v w) (a A v w).2) ?_, fun w => ⟨_, columns_mem _ fun v => (a A v w).2, ?_⟩⟩
    · rintro y ⟨m | m, n⟩; exact .inl m
      obtain ⟨⟨i, k⟩, m⟩ := Set.mem_iUnion.1 m
      refine .inr (Set.mem_iUnion₂.2 ⟨_, fun e => ?_, m⟩)
      obtain ⟨b, e⟩ := (whole_corner (p := (∅, w)) e).resolve_left (by simp)
      exact n ((u x w i).2 k (((S x).honest i).corner_subset b _ e) m)
    rw [compl_compl]; exact whole_mem (p := (∅, w)) fun i _ => On.mono (((S x).honest i).on_sub _) (Set.union_subset (u x w i).1
      (Set.iUnion₂_subset fun k m => (u x w i).2 k (mem_union_right _ m)))
  have bound (E : Cx K _) (e : E.In (C.map T.const).cls) (S) : E.size S ≤ M * (C.map T.const).mass ((factors h n s γ θ univ).on ∅) E := by
    rw [← mass_cond e (stable_on hv.stable ∅)]; exact (le_div_self (E.size_nonneg S) (C.unit_pos S) unit_le_one).trans (size _ E e S (by simp))
  choose V k pk i euler tail sees using fun x => H C (G := G x) _ (stable_on hv.stable ∅) (fun _ _ K => hv.cuts K ∅) ⟨M, bound⟩ cW cR dW dR d
    (fun m S => ⟨P.isIn x m S, g x m S⟩) (reads x) _ (mul_pos (pη x) (P.pure.pos x))
  exact ⟨D, V, k, P.carry p rfl (fun x => in_cls (i x)) pk (Bdd.self.small (fun x => (P.pure.pos x).le) t) euler tail, fun x => ⟨pk x, fun m S => (i x m S).2, sees x⟩⟩

end SteinbergForms.Descent.Sample
