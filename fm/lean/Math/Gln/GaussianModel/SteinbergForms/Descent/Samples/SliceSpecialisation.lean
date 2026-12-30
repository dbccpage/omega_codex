import Gln.GaussianModel.SteinbergForms.Descent.Samples.NarrowProductTransport
import Gln.GaussianModel.SteinbergForms.Descent.Samples.SliceProduct

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Maass SteinbergRankThree.Picard.Slices Angles Angle Angle.Form Filter Topology Finset
open GaussianFoundations.Laurent (Op)

variable {K F : Lin} [Tensor K] [Tensor F] [Complete K] [IsRich K] [Complete F] [IsRich F] {q h n s d : ℕ} {γ μ : ℝ} {rest spare priv spect : Fin q → Set Site}

variable (rest spare priv spect) in
structure Frame (C : CoinSiteAssignment K (Fin q × Coin h n s)) : Prop where
  countable (i) : (rest i ∪ spare i).Countable
  swaps (i k) : C.spare (i, k) ⊆ rest i
  subset (i) : priv i ∪ spect i ⊆ rest i
  off (i) : Disjoint (priv i ∪ (spect i ∪ spare i)) (C.comap (sect i)).all
  apart (i) : Disjoint (priv i) (spect i ∪ spare i)
  pairwise : Pairwise fun i j => Disjoint (rest i ∪ (spare i ∪ ⋃ k, C.sites (i, k))) (rest j ∪ (spare j ∪ ⋃ k, C.sites (j, k)))

namespace Frame
variable {C : CoinSiteAssignment K (Fin q × Coin h n s)} (H : Frame rest spare priv spect C)
include H

theorem places (j : SitedFieldEmbedding K F) : Places (C.map j) rest := ⟨fun i => (H.countable i).mono le_sup_left, H.swaps, fun _ _ n =>
  (H.pairwise n).mono (sup_le_sup_left le_sup_right _) (sup_le_sup_left le_sup_right _)⟩

theorem off_all (i) : Disjoint (priv i ∪ (spect i ∪ spare i)) C.all := Set.disjoint_iUnion_right.2 fun ⟨j, k⟩ => by
  refine .mono_right ((C.comap (sect j)).subset_all k) ?_
  obtain rfl | n := eq_or_ne i j; exact H.off i
  have : (C.comap (sect j)).all ⊆ rest j ∪ ⋃ k, C.sites (j, k) := (H.places (.id K)).all_subset j
  sites [show Disjoint _ _ from H.pairwise n, H.subset i]

theorem tame {j : SitedFieldEmbedding K F} {ι : Type} [Finite ι] {X : F.Sub ι} {i} (x : (C.comap (sect i)).tame j (priv i) X) (o : On (rest i ∪ ⋃ k, C.sites (i, k)) X) :
    C.tame j (⋃ i, priv i) X := by
  have P : Places C rest := H.places (.id K)
  have d : Disjoint (⋃ j ≠ i, rest j ∪ ⋃ k, C.sites (j, k)) (rest i ∪ ⋃ k, C.sites (i, k)) := Set.disjoint_iUnion₂_left.2 fun _ n => P.pairwise n
  have sub (i) : priv i ⊆ rest i ∪ ⋃ k, C.sites (i, k) := by sites [H.subset i]
  refine plain_mono (fun _ _ Y y => ?_) (Set.subset_iUnion priv i) (CoinSiteAssignment.tame_off _ ((P.countable i).mono (le_sup_left.trans (H.subset i)))
    ((H.off i).mono_left le_sup_left) x (On.compl o d) (Set.countable_iUnion fun j => Set.countable_iUnion fun _ =>
    (P.countable j).union (Set.countable_iUnion fun _ => C.countable_sites _)) (d.mono_right (Set.union_subset (sub i) (P.all_subset i))))
  have k (j) (n : j ≠ i) : On (rest j ∪ ⋃ k, C.sites (j, k))ᶜ Y := On.mono y.2 (Set.compl_subset_compl.2 (Set.subset_iUnion₂_of_subset j n le_rfl))
  refine ⟨P.cls (CoinSiteAssignment.cls_mono _ (fun _ => by simp) y.1.1) k, ?_⟩
  change On (⋃ i, priv i)ᶜ Y; rw [Set.compl_iUnion]
  exact On.iInter fun j => if e : j = i then e ▸ y.1.2 else On.mono (k j e) (Set.compl_subset_compl.2 (sub j))
end Frame

section
variable {J : Type} [Preorder J] [Fintype J] [DecidableEq J] {U : J →o Set Site} {A : Matrix J J (Op K)}

theorem adm_map (a : A ∈ adm U) (e : SitedFieldEmbedding K F) : A.map (·.map e.toHom) ∈ adm U := fun w' w =>
  ⟨fun n => (congrArg _ ((a w' w).1 n)).trans (map_zero (Op.mapHom e.toHom)), by simpa using (a w' w).2⟩

theorem rankOn_id (a : A ∈ adm U) {E : Cx K J} (o : E.In fun j => On (U j)) : (columns a).rankOn (.id K) E = E.dg.rank A :=
  (rankOn_columns a (.id K) o).trans (congrArg _ (Matrix.ext fun _ _ => Op.graph_inj.1 (by simp)))
end

theorem eventually_ratio {ν : Type 1} {l : Filter ν} {c k η a b t : ν → ℝ} {τ ε : ℝ} (pc : ∀ x, 0 < c x) (pk : ∀ x, 0 < k x) (pτ : 0 < τ) (pε : 0 < ε) (D : ℝ)
    (e : Tendsto η l (𝓝 0)) (A : Tendsto (fun x => a x / (c x * k x)) l (𝓝 τ)) (B : Tendsto (fun x => b x / c x) l (𝓝 τ)) (T : Tendsto (fun x => t x / c x) l (𝓝 τ)) :
    ∀ᶠ x in l, τ / 2 * (c x * k x) < a x ∧ ∀ v ∈ Set.Icc 0 1, k x * (t x * v + (b x - t x) + η x * c x) + (D * a x - (D - ε / 2) * k x * b x) ≤ (v + ε) * a x := by
  have := ((((T.sub A).abs.add (B.sub T)).add e).add (A.const_mul (D - ε))).sub (B.const_mul (D - ε / 2))
  filter_upwards [A.eventually_const_lt (half_lt_self pτ), this.eventually_le_const (u := 0) (by simp; nlinarith)] with x u w
  have := pc x; have := pk x
  refine ⟨(lt_div_iff₀ (by positivity)).1 u, fun v m => ?_⟩
  linear_combination (norm := skip) c x * k x * (w + mul_le_mul (le_abs_self (t x / c x - a x / (c x * k x))) m.2 m.1 (abs_nonneg _))
  exact le_of_eq (by field)

variable {e : SitedFieldEmbedding K F} (T : Transports e) {L : Layout K (Vertex h n s)} {g : Fin q → Equiv.Perm Site} {R : Set Site}

local notation "up" => udiag (hyperfilter ℕ) K

set_option maxHeartbeats 800000 in
theorem Frame.eventually_power {C : CoinSiteAssignment T.k (Fin q × Coin h n s)} (H : Frame rest spare priv spect C) (S : Slow γ h s d) (hμ : C.μ = fun _ => μ) (pick : Fin h → Fin n)
    (hU : ∀ i v, g i '' L.U v = sitesOf (rest i) (C.comap (sect i)) v) (hS : ∀ i, g i '' L.shared = spare i ∪ ⋃ k, C.sites (i, k))
    {ν : Type 1} {l : Ultrafilter ν} {m : ν → ℕ} {η : ν → ℝ} (tm : Tendsto m l atTop) (t : Tendsto η l (𝓝 0)) (pη : ∀ x, 0 < η x) {Z : ν → Fin q → Set Site} {B : ν → _}
    {ω : ∀ x, Fin q → Oper T.k (B x) _ _} (o : ∀ x i, CubeSample γ (η x) (Z x i) (C.comap (sect i)) (ω x i)) (z : ∀ x i, Z x i ⊆ spect i)
    (key : ∀ i, ∃ U, (∀ t, ((L.C t).map fun c => (g i • c).map (up).toHom) ∈ adm U) ∧ ∃ M ≥ 0, ∀ x θ {G : Cx _ _},
      letI D := ((C.map T.const).map up).comap (sect i)
      letI E := (((ω x i).map T.const.toHom).map (up).toHom).act G
      |θ| ≤ 1 / 2 → G.In (D.within (On (spect i ∪ spare i)ᶜ)) → (E.In fun v => On (U v)) ∧
        ∑ t, L.c t * E.dg.rank ((L.C t).map fun c => (g i • c).map (up).toHom) ≤ M * (dev (base γ D) θ (obj D G) + η x * D.size G))
    {ρ : ν → Fin q → _} (σ : ∀ x i, Slice (m x) γ (Z x i) (rest i) ((C.map (e.comp T.const)).comap (sect i))
      ((C.comap (sect i)).tame (e.comp T.const) (priv i) ⊓ On (spect i ∪ spare i)ᶜ) ((ω x i).map (e.comp T.const).toHom) (ρ x i))
    (cR : R.Countable) (dR : ∀ i, Disjoint R (rest i)) {f : Finset (Matrix _ _ (Op K))} (hf : ∀ A ∈ f, A ∈ adm (L.piU g ∅) ∧ ∀ w' w, On R (A w' w).graph) (depth) {ε}
    (pε : 0 < ε) : ∀ᶠ x in l, ∃ P : L.Power g R depth ε, ∀ A ∈ f,
      P.V.rank (A.map (·.map (up).toHom)) / P.V.total ≤ ‖value (arrows fun i => (ρ x i).f) (A.map (·.map e.toHom))‖ + ε := by
  have zr (x i) : Z x i ⊆ rest i := by sites [z x i, H.subset i]
  have sam (x) : Samplers γ C (η x) (Z x) (ω x) := ⟨o x, fun i => by sites [z x i, H.off_all i], fun i j n => (H.pairwise n).mono ((zr x i).trans le_sup_left) ((zr x j).trans le_sup_left)⟩
  have offZ (x i) : (C.comap (sect i)).tame (e.comp T.const) (priv i) ⊓ On (spect i ∪ spare i)ᶜ ≤ On (Z x i)ᶜ := fun _ _ _ k =>
    On.mono k.2 (Set.compl_subset_compl.2 ((z x i).trans le_sup_left))
  choose θ E small im pure using fun i => exists_pure S.pos l (fun x => in_cls (σ x i).isIn) (σ · i |>.small) (σ · i |>.pos) <|
    (Bdd.self.small (σ · i |>.pos.le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp tm)).mono fun x => by
      rw [Function.comp, one_div, le_inv_mul_iff₀ (by positivity)]; exact (σ x i).narrow
  have lim : Limits γ θ E := fun i => ⟨small i, im i⟩
  choose rate pos using fun i => (pure i).rates (μ := μ) S (by simp [funext_iff, hμ]) (small i) (fun x => ((sam x).map _).honest i)
    (fun x k R => ⟨((σ x i).isIn k R).1, offZ x i ((σ x i).isIn k R).2⟩) t pick
  have P := (H.places (e.comp T.const)).product S.pos (fun x i => in_cls (σ x i).isIn) (fun x i k Y => On.mono ((σ x i).lies k Y) (Set.union_subset_union_left _ Set.sdiff_subset)) pure
  obtain ⟨R', hR⟩ : ∃ R', R' = R \ C.all ∪ ⋃ i, spect i ∪ spare i := ⟨_, rfl⟩
  have sub (i) : spect i ∪ spare i ⊆ R' := hR ▸ (Set.subset_iUnion (fun i => spect i ∪ spare i) i).trans le_sup_right
  have zR (x i) : Z x i ⊆ R' := by sites [z x i, sub i]
  have big : R ⊆ R' ∪ ⋃ k, C.sites k := fun y k => by
    by_cases a : y ∈ C.all; swap; exact .inl (hR ▸ .inl ⟨k, a⟩)
    obtain ⟨j, a | a⟩ := Set.mem_iUnion.1 a; exacts [.inr (Set.mem_iUnion_of_mem j a), (Set.disjoint_left.1 (dR j.1) k (H.swaps _ _ a)).elim]
  have apart (i) : Disjoint R' ((rest i ∪ ⋃ k, C.sites (i, k)) \ (spect i ∪ spare i)) := hR ▸ Disjoint.union_left
    (by sites [dR i, Set.iUnion_subset fun k => sites_subset (C := C) (i, k)]) (Set.disjoint_iUnion_left.2 fun j => by
      obtain rfl | n := eq_or_ne i j; exacts [Set.disjoint_sdiff_right, by sites [show Disjoint _ _ from H.pairwise n, H.subset j]])
  have wild (x) := isIn_times (G := (σ x · |>.G)) (P := C.tame (e.comp T.const) (⋃ i, priv i) ⊓ On R'ᶜ) (fun i k Y =>
    ⟨H.tame ((σ x i).isIn k Y).2.1 (On.mono ((σ x i).lies k Y) (Set.union_subset_union_left _ Set.sdiff_subset)), On.compl (On.inter
      (On.mono ((σ x i).lies k Y) (Set.union_subset_union_left _ Set.sdiff_subset)) ((σ x i).isIn k Y).2.2) (apart i)⟩) (.finRange q)
  have own (A w i) : sitesOf (rest i) (C.comap (sect i)) (w i) ⊆ L.piU g A w := Set.subset_union_of_subset_right (Set.subset_iUnion_of_subset i (hU ..).ge) _
  have use (A x w i) : Z x i ⊆ L.piU g A w ∧ ∀ k ∈ used (w i), C.sites (i, k) ⊆ L.piU g A w :=
    ⟨((zr x i).trans le_sup_left).trans (own A w i), fun k m => (Set.subset_union_of_subset_right (Set.subset_iUnion₂_of_subset k m le_rfl) _).trans (own A w i)⟩
  have onG (x) := ((sam x).map (e.comp T.const)).on_every (H := ⋃ i, rest i) (fun k Y => ⟨P.isIn x k Y, isIn_times (P := On _) (fun i k Y => On.mono ((σ x i).lies k Y)
    (Set.union_subset_union (Set.subset_iUnion_of_subset i Set.sdiff_subset) (Set.iUnion_subset fun _ => Set.subset_iUnion C.sites _))) _ k Y⟩)
      (fun w => Set.iUnion_subset fun i => le_sup_left.trans (own ∅ w i)) (use ∅ x)
  obtain ⟨D, V, k, Q, sees⟩ := P.transport T S.pos sam pη t (Set.countable_iUnion fun i => (H.countable i).mono (by sites [H.subset i]))
    (hR ▸ (cR.mono Set.sdiff_subset).union (Set.countable_iUnion fun i => (H.countable i).mono (by sites [H.subset i])))
    (Set.disjoint_iUnion_left.2 fun i => (H.off_all i).mono_left le_sup_left)
    (hR ▸ Set.disjoint_sdiff_left.union_left (Set.disjoint_iUnion_left.2 fun i => (H.off_all i).mono_left le_sup_right))
    (Set.disjoint_iUnion_left.2 fun i => by sites [apart i, H.subset i, H.apart i]) zR wild (use ∅) (fun A : f => (hf _ A.2).1)
    (fun A a _ _ => On.mono ((hf A a).2 ..) big) (half_pos pε)
  have offV (x) {A} (a : A ⊆ R') : ((V x).map (up).toHom).In fun _ => On Aᶜ := fun k Y => 
    (up).on (On.mono ((sees x).2.1 k Y) (Set.compl_subset_compl.2 a))
  have pτ := prod_pos (s := univ) fun i _ => pos i
  choose U hA M pM key using key
  filter_upwards [eventually_ratio P.pure.pos (sees · |>.1) pτ pε D t
    ((Q.map S.pos up).tendsto_total S lim t hμ (fun x => ((sam x).map _).map _) fun x i => offV x (zR x i))
    (P.tendsto_total S lim t hμ (fun x => (sam x).map _) fun x i k Y => On.mono (wild x k Y).2 (Set.compl_subset_compl.2 (zR x i)))
    (t := fun x => ∏ i, (((ω x i).map (e.comp T.const).toHom).act (σ x i).G).dg.total)
    ((tendsto_finsetProd _ fun i _ => tendsto_finsetSum _ fun v _ => rate i v).congr fun x => by simp only [← sum_div, prod_div_distrib, total_diagram]),
    eventually_all.2 fun i => (Q.map S.pos up).good S lim t hμ (fun x => ((sam x).map _).map _) (fun x i => offV x (zR x i)) (A := g i '' L.shared)
      ((H.countable i).mono (by sites [H.subset i])) (fun x => offV x (sub i)) (fun x j n => by sites [show Disjoint _ _ from H.pairwise n, zr x j, H.subset i])
      ((H.off_all i).mono_left le_sup_right) (fun x => (z x i).trans le_sup_left) ⟨pick, ∅⟩ L.c (hA i) (fun x _ k => (key i x _ (small i) k).1)
      ⟨M i, pM i, fun x _ k => (key i x _ (small i) k).2⟩ depth (mul_pos pε (half_pos pτ))] with x ⟨low, ratio⟩ good
  obtain ⟨A, a, cA, onA⟩ := On.exists_countable_family fun p : ℤ × _ => (sees x).2.1 p.1 p.2
  have iV : (V x).In ((C.map T.const).within (On ((A \ ⋃ k, C.sites k) ∪ ⋃ k, C.sites k))) := fun k Y => ⟨Q.isIn x k Y, On.mono (onA (k, Y)) (by simp)⟩
  have iW : ((V x).map (up).toHom).In (((C.map T.const).map up).within (On ((A \ ⋃ k, C.sites k) ∪ ⋃ k, C.sites k))) := fun k Y =>
    ⟨CoinSiteAssignment.cls_map (iV k Y).1 _, (up).on (iV k Y).2⟩
  have p := (mul_pos (half_pos pτ) (Q.pure.pos x)).trans low
  refine ⟨⟨_, A \ ⋃ k, C.sites k, cA.mono Set.sdiff_subset, Disjoint.union_right (by sites) (Set.disjoint_iUnion_right.2 fun i => by
      rw [hS]; sites [sub i, Set.iUnion_subset fun k => Set.subset_iUnion C.sites (i, k)]),
    liesOn_diagram ((((sam x).map _).map up).on_every iW (fun _ => le_sup_left) (use _ x)), p, fun i a α _ X Y _ _ u dX dY le => le_of_mul_le_mul_left
      ((good i _ p iW (fun _ => le_sup_left) (use _ x) (fun w => ?_) a u dX dY le).trans (by linear_combination ε * low.le)) p⟩, fun Φ c => ?_⟩
  · have a : (((C.map T.const).map up).comap (sect i)).all ⊆ rest i ∪ ⋃ k, C.sites (i, k) := (H.places (.id _)).all_subset i
    rw [hS]; sites [H.subset i, show rest i ⊆ _ from le_sup_left.trans (own (A \ ⋃ k, C.sites k) w i)]
  have le := ((sees x).2.2 ⟨Φ, c⟩).rank
  rw [every_map, every_map, rankOn_columns _ e (onG x), sum_sub_distrib, ← mul_sum, ← mul_sum] at le
  rw [div_le_iff₀ p]; refine le_trans ?_ (ratio _ ⟨op_nonneg _, op_le_one _⟩)
  have := (sees x).1
  grw [← (H.places _).rank_le ((sam x).map _) (σ x) (offZ x) (zr x) (fun w => (Set.empty_union _).trans (Set.iUnion_congr fun i => hU ..)) (adm_map (hf Φ c).1 e) (onG x)]
  dsimp only; rw [← every_map, act_map, rank_diagram_map (up).toEmb, total_diagram]; simp only [Cx.h_map (up).toEmb]
  refine le_of_eq_of_le (rankOn_id (U := L.piU g (A \ ⋃ k, C.sites k)) (fun w' w => ⟨((hf Φ c).1 w' w).1, ?_⟩)
    (((sam x).map _).on_every iV (fun _ => le_sup_left) (use _ x))).symm le
  change On (_ ∪ _)ᶜ _; sites [(hf Φ c).2 w' w, show On (_ ∪ _)ᶜ _ from ((hf Φ c).1 w' w).2]

end SteinbergForms.Descent.Sample
