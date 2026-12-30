import Gln.GaussianModel.SteinbergForms.Descent.Samples.FactorCopies
import Gln.GaussianModel.SteinbergForms.Descent.Samples.WildDiagrams

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Angle Filter Topology Finset Sample
open GaussianFoundations.Laurent (Op)

variable {K F : Lin} [Tensor K] [Tensor F] [Complete K] [IsRich K] [Complete F] [IsRich F] {e : SitedFieldEmbedding K F} {h n s d : ℕ} {γ μ ε : ℝ}

local notation "up" => udiag (hyperfilter ℕ) K

namespace Sample
variable {C : CoinSiteAssignment K (Coin h n s)} {x : Coin h n s → K.Sub Unit} {Q : Coin h n s → Set Site}

theorem General.map (H : General C x Q ε) (j : SitedFieldEmbedding K F) : General (C.map j) (fun k => j (x k)) Q ε := ⟨fun k => (H.out k).map j, H.pairwise⟩

theorem General.copy (H : General C x Q ε) (g : Equiv.Perm Site) : General (C.copy g) (fun k => perm g (x k)) (g '' Q ·) ε :=
  ⟨fun k => (H.out k).copy g, fun _ _ n => (Set.disjoint_image_iff g.injective).2 (H.pairwise n)⟩

theorem Computes.le {L V M q} (H : Computes L (fun v => V ∪ ⋃ k ∉ used v, C.sites k) x μ M q) (S : Slow γ h s d) (j : SitedFieldEmbedding K F) (g : Equiv.Perm Site)
    {η : ℕ → ℝ} {Z : ℕ → Set Site} {B : ℕ → _} {ω : ∀ m, Oper K (B m) _ _} (o : ∀ m, CubeSample γ (η m) (Z m) C (ω m)) (dV : Disjoint V C.all) (z : ∀ m, Disjoint (Z m) V)
    (sub : ∀ k, Q k ⊆ V) (le : ∃ N ≥ 0, ∀ t : Trial γ ((C.map j).copy g), Disjoint t.Z (⋃ k, g '' Q k) → t.G.In (((C.map j).copy g).within (On (⋃ k, g '' Q k)ᶜ)) →
      excess (fun k => perm g (j (x k))) μ M q (fun p => (t.ω.act t.G).comap (Vertex.of p) (Vertex.of p).monotone) ≤ N * t.err) :
    ∃ U, (∀ t : L.support, (t.1.map fun c => (g • c).map j.toHom) ∈ adm U) ∧ ∃ M ≥ 0, ∀ m θ {G : Cx _ _},
      letI D := (C.map j).copy g
      letI E := (((ω m).map j.toHom).map (perm g).toHom).act G
      |θ| ≤ 1 / 2 → G.In (D.within (On (g '' ((⋃ m, Z m) ∪ V))ᶜ)) → (E.In fun v => On (U v)) ∧
        ∑ t : L.support, L t * E.dg.rank (t.1.map fun c => (g • c).map j.toHom) ≤ M * (dev (base γ D) θ (obj D G) + η m * D.size G) := by
  obtain ⟨N, pN, le⟩ := le
  obtain ⟨A, pA, near⟩ := H.complex
  obtain ⟨D, pD, off⟩ := (Bdd.sum (s := univ) fun v _ => Trial.bdd_off (C := (C.map j).copy g) S v).mul pA
  refine ⟨⟨fun v => (g '' (V ∪ ⋃ k ∉ used v, C.sites k))ᶜ, fun _ _ l => Set.compl_subset_compl.2 (Set.image_mono (Set.union_subset_union_right _
    (Set.iUnion₂_mono' fun k n => ⟨k, notMem_mono (used.mono l) n, le_rfl⟩)))⟩, fun t w' w => (H.lying t.2 w' w).imp
      (fun z n => (congrArg (fun c => Op.mapHom j.toHom (g • c)) (z n)).trans (by rw [smul_zero, map_zero])) fun o => ?_, N + D, by positivity, fun m θ G small i => ?_⟩
  · change On _ᶜᶜ _; rw [compl_compl]; simpa using o
  have mono {A} (a : A ⊆ (⋃ m, Z m) ∪ V) : G.In (((C.map j).copy g).within (On (g '' A)ᶜ)) := fun k R => ⟨(i k R).1, On.mono (i k R).2 (by gcongr)⟩
  let t : Trial γ ((C.map j).copy g) := ⟨((o m).map j).copy g, mono ((Set.subset_iUnion Z m).trans le_sup_left), small⟩
  have lies := t.honest.liesOn (U := fun v => (g '' (V ∪ ⋃ k ∉ used v, C.sites k))ᶜ) (mono le_sup_right) fun v => by
    simp only [t, CoinSiteAssignment.copy_sites, CoinSiteAssignment.map_sites, ← Set.image_iUnion, ← Set.image_union, ← Set.image_sdiff g.injective, ← g.image_compl]; refine Set.image_mono ?_
    have : Disjoint (⋃ k ∈ used v, C.sites k) (⋃ k ∉ used v, C.sites k) :=
      Set.disjoint_iUnion₂_left.2 fun k a => Set.disjoint_iUnion₂_right.2 fun l b => (C.pairwise (ne_of_mem_of_not_mem a b)).mono le_sup_left le_sup_left
    have : ⋃ k ∈ used v, C.sites k ⊆ C.all := Set.iUnion₂_subset fun k _ => sites_subset k
    have : ⋃ k ∉ used v, C.sites k ⊆ C.all := Set.iUnion₂_subset fun k _ => sites_subset k
    sites [z m, (o m).disjoint]
  refine ⟨lies, le_of_eq_of_le ?_ ((near j g lies).trans ?_)⟩
  · rw [combine, Finsupp.linearCombination_apply, Finsupp.sum, ← sum_coe_sort L.support]
    have k (c : Op K) : (g • c).map j.toHom = c.map ((perm g).toHom.comp j.toHom) := Op.graph_inj.1 (by simp)
    simp only [k]; rfl
  rw [← Set.image_iUnion] at le; rw [add_mul]
  exact add_le_add (le t ((Set.disjoint_image_iff g.injective).2 ((z m).mono_right (Set.iUnion_subset sub))) (mono ((Set.iUnion_subset sub).trans le_sup_right)))
    ((eventually_top.1 off t).trans_eq (congrArg _ t.abs_err))

theorem regular_mono {I : Type} [DecidableEq I] {Y : Diagram F (Finset I)} {y} {p : 0 < μ} {δ} (H : Y.Regular y p d δ) (l : δ ≤ ε) : Y.Regular y p d ε :=
  ⟨fun d => by grw [← l]; exact H.rank_le d, fun d c => by grw [← l]; exact H.small d c⟩

theorem exists_small {k : Lin} [Tensor k] [Complete k] [IsRich k] (C : CoinSiteAssignment k (Coin h n s)) (j : SitedFieldEmbedding k F) {P A W : Set Site} (p : P.Countable) (a : A.Countable)
    {r : ℝ} (w : W.Countable) (l : 0 < r) (u : r ≤ 1) : ∃ X : F.Sub Unit, (C.tame j P ⊓ On Aᶜ) X ∧ On Wᶜ X ∧ rk X = r := by
  obtain ⟨X, -, o, e⟩ := Twigs.exists_rk_off (a := Unit) (rich_top (Ω := k)) ((p.union a).union (w.union C.countable_all)) l.le (by simpa)
  exact ⟨j X, ⟨plain_const ⟨C.cls_of_off (by sites), show On _ _ by sites⟩, j.on (by sites)⟩, j.on (by sites), by simpa⟩
end Sample

set_option maxHeartbeats 800000 in
theorem Transports.samples (T : Transports e) : Samples e := fun d N => by
  obtain ⟨h, eq⟩ : ∃ h, h = 4 * (d + N + 1) := ⟨_, rfl⟩
  refine ⟨h, by omega, fun s α _ => ?_⟩
  obtain ⟨γ, S⟩ := Sample.exists_slow h s d
  obtain ⟨M, pM, excess⟩ := S.exists_excess_le (FieldUltrapower (hyperfilter ℕ) K)
  filter_upwards [eventually_gt_atTop 0, S.eventually_chance, eventually_pick α s N eq pM ((1 + (h * s + d)) ^ d) (by positivity)] with n pn chances pick
  have q : Fin h → Fin n := fun _ => ⟨0, pn⟩
  obtain ⟨B, reps⟩ := S.exists_reps F n
  refine ⟨B, fun ε pε => ?_⟩
  obtain ⟨δ, reps, small, pδ⟩ := ((reps _ (lt_min pε one_pos)).and ((eventually_small (5 ^ Fintype.card (Coin h n s) + 2) pε).and eventually_mem_nhdsWithin)).exists
  refine ⟨δ, pδ, fun X => ?_⟩
  obtain ⟨μ, A, rest, priv, Y, y, pμ, cA, cr, dA, dr, sp, lies, tame, oy, ry, rank, regular⟩ := X
  obtain ⟨C, W, rfl, hμ, -, cW, dW, -, fit⟩ := T.exists_coins (μ := fun _ => μ) cA dA (fun k => ⟨pμ, ry k ▸ rk_le_one _⟩) (cr.mono sp) (fun k => (dr k).mono_left sp) cr
    ((Set.countable_range fun p : α × _ => (Y p.1).top p.2).union (Set.countable_range fun p : α × _ => (Y p.1).bot p.2))
    (by rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩); exacts [(tame ..).1, (tame ..).2])
  have all : ⋃ k, C.sites k ⊆ C.all := Set.iUnion_subset sites_subset
  have isIn (a) {A} (d : Disjoint A (rest ∪ C.all)) : (Y a).toTwoTermComplex.In ((C.map (e.comp T.const)).within (C.tame (e.comp T.const) W ⊓ On Aᶜ)) := isIn_toComplex fun R => by
    have k {X} (m) (o : On (rest ∪ ⋃ k ∈ R, C.sites k) X) := fit X m R fun j n =>
      On.compl o ((dr j).symm.union_right (Set.disjoint_iUnion₂_right.2 fun k m => dA (ne_of_mem_of_not_mem m n).symm))
    have d := d.mono_right (Set.union_subset_union_right rest ((Set.iUnion₂_subset_iUnion (· ∈ R) _).trans all))
    exact ⟨(k (.inl ⟨(a, R), rfl⟩) (lies a R).1).imp_right (⟨·, On.compl (lies a R).1 d⟩), (k (.inr ⟨(a, R), rfl⟩) (lies a R).2).imp_right (⟨·, On.compl (lies a R).2 d⟩)⟩
  have reg (a) : Reg d μ δ (C.map (e.comp T.const)) (Y a) fun k => e (y k) :=
    ⟨pμ, pδ, hμ, fun k => e.on (oy k), fun k => (e.rk_eq _).trans (ry k), in_cls (isIn a (Set.empty_disjoint _)), rank a, regular a⟩
  obtain ⟨ι, excess, mixed, pι⟩ := ((excess q pμ).and ((eventually_all.2 fun a => eventually_regular (regular a) pδ (reg a).μ_eq (reg a).on_y (reg a).rk_y).and
    eventually_mem_nhdsWithin)).exists
  obtain ⟨p, Q, V, gen, pw, v⟩ := exists_general (C.map T.const) (cr.union cW) pι
  choose sub cV dV idem onV using v
  have dU : Disjoint (⋃ k, V k) (rest ∪ W ∪ C.all) := Set.disjoint_iUnion_left.2 dV
  have cU := Set.countable_iUnion cV
  have fresh (k l) : Disjoint (V k) (C.sites l) := (dV k).mono_right ((sites_subset (C := C) l).trans le_sup_right)
  have := C.unit_pos univ
  choose A ω Z dZ o using fun m : ℕ => exists_disjoint_cubeSample C S.pos (div_pos (mul_pos pδ this) (by positivity : (0 : ℝ) < (m + 1) ^ 3)) ((cr.union cW).union cU)
  have cZ := Set.countable_iUnion (o · |>.countable)
  have dZ₁ := Set.disjoint_iUnion_left.2 dZ; have dZ₂ := Set.disjoint_iUnion_left.2 (o · |>.disjoint)
  obtain ⟨u, wild, pu⟩ := ((eventually_all.2 fun a => reps (P := C.tame (e.comp T.const) W ⊓ On ((⋃ m, Z m) ∪ ⋃ k, V k)ᶜ)
    (reg a) (fun m => ⟨(o m).map _, fun k => (C.movable_tame cW dW k).inf (.off (cZ.union cU)),
    fun _ _ _ x => On.mono x.2 (Set.compl_subset_compl.2 ((Set.subset_iUnion Z m).trans le_sup_left)), fun _ _ _ x => On.mono x.2 (Set.compl_subset_compl.2 le_sup_right),
    (dZ m).mono_right le_sup_right, Sample.exists_small C _ cW (cZ.union cU)⟩) cU (isIn a (by sites))).and eventually_mem_nhdsWithin).exists
  obtain ⟨R, -, ⟨⟨cR, dR⟩, big⟩, wild⟩ := Site.exists_large ((roomy_countable.and (roomy_subset ((cr.union cW).union (cZ.union C.countable_all)))).and (eventually_all.2 wild))
  dsimp only at cR dR big wild; generalize R \ _ = R at cR dR big wild; simp only [CoinSiteAssignment.map_sites] at dR big
  have rR : rest ⊆ R := by sites [Set.disjoint_iUnion_right.2 dr]
  have swaps (k) : C.spare k ⊆ R := by
    sites [C.subset_all k, Set.disjoint_iUnion_right.2 fun l => show Disjoint (C.spare k) (C.sites l) from
      if e : k = l then e ▸ (C.disjoint k).symm else (C.pairwise e).mono le_sup_right le_sup_left]
  choose ρ fits mix using fun a => wild a swaps fun S => have := Set.union_subset_union_left (⋃ k ∈ S, C.sites k) rR; (lies a S).imp (On.mono · this) (On.mono · this)
  obtain ⟨L, comp⟩ := exists_computes (V := fun k => C.sites k ∪ V k) (W := fun v => (⋃ k, V k) ∪ ⋃ k ∉ used v, C.sites k)
    (fun k l n => ((dA n).union_right (fresh l k).symm).union_left ((fresh k l).union_right (pw n))) (fun k => ⟨idem k, onV k⟩)
    (fun v k n => Set.union_comm .. ▸ Set.union_subset_union (Set.subset_iUnion V k) (Set.subset_iUnion₂_of_subset k n le_rfl)) pμ (M * (√n ^ h + 1)) q
  let Λ : Layout K (Vertex h n s) := ⟨_, L.support, C.sites, ⟨(used ·), fun _ _ l => coe_subset.2 (used.mono l)⟩, R, ⋃ k, V k, (L ·), Subtype.val,
    (cR.union cU).union (Set.countable_iUnion cA), dA, fun k => by sites [Set.subset_iUnion C.sites k], by sites, fun t _ _ => (comp.lying t.2 _ _).1,
    fun t _ _ => (comp.lying t.2 _ _).2⟩
  refine ⟨Λ, ρ, _, u, fun k => (p k).range, V, fun q T R => chance d γ (unselectedIndices q) R T / γ ^ h,
    narrow T (L := Λ) (W := W) S hμ q (fun _ => rfl) rfl ?_ o swaps (show _ ⊆ R by sites) (by dsimp only [Λ]; sites) (by dsimp only [Λ]; sites) fun g =>
      Computes.le (C := C.map T.const) comp S up g (fun m => (o m).map _) (dU.mono_right le_sup_right) (fun m => (dZ m).mono_right le_sup_right)
        (fun k => Set.subset_iUnion_of_subset k (sub k)) (excess ((gen.map up).copy g) hμ),
    fun a => ⟨(fits a · |>.1), fun ⟨σ⟩ => ⟨σ.liesOn, σ.total⟩, mix a⟩, pu, rR, (Set.union_comm ..).trans (Set.iUnion_union_distrib ..).symm,
    fun v => congrArg (R ∪ ·) (Set.iUnion_congr fun k => Set.iUnion_congr_Prop (mem_used.trans (by simp; tauto)) fun _ => rfl), pw, fresh, fun k => Twigs.range_mem (onV k),
    fun k => (gen.out k).rk_eq.trans (congrFun hμ k), fun q a => ?_, fun _ _ _ => div_nonneg S.chance_mem.1 (pow_pos S.pos _).le,
    fun z => have := chance_ne (left_ne_zero_of_mul z); ⟨this.2, fun k m => by simpa using this.1 m⟩, fun _ => chances _, fun _ => sum_chance_empty S.pos ⟨_, eq⟩ _,
    fun q a S T => .of_forall fun m => ((fits a m).2.norm_le q S T).trans (by gcongr; exact min_le_left ..),
    fun q a T => .of_forall fun m A x t y => (fits a m).2.bounds q T A x t y ε (min_le_left ..), fun {_} _ _ _ j D H _ dH on le rank => ?_⟩
  · simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.pow 3).const_mul (δ * C.unit univ)
  · simp only [apply_ite e.toFun]
    exact regular_mono (mixed a (gen.map e) (fun m R => (isIn a (A := ⋃ k, Q k) (by sites [Set.iUnion_mono sub]) m R).imp_right And.right) _) small
  refine (pick (x := fun k => j (p k).range) (q := q) (D := D) pμ (fun a => ?_) fun a R T => rank _ _ _ (.of_forall fun m => ?_)).imp fun _ k a i S n => k a ⟨(i, S), n⟩
  · have k (v) : Disjoint ((⋃ k, V k) ∪ ⋃ k ∉ used v, C.sites k) (H ∪ (R ∪ ⋃ k ∈ used v, C.sites k)) := by
      sites [show Disjoint H ((⋃ k, V k) ∪ ⋃ k, C.sites k) from dH, Set.iUnion₂_subset_iUnion (· ∈ used v) C.sites, Set.iUnion₂_subset_iUnion (· ∉ used v) C.sites,
        Set.disjoint_iUnion₂_left.2 fun k (a : k ∈ used v) => Set.disjoint_iUnion₂_right.2 fun l (b : l ∉ used v) => dA (ne_of_mem_of_not_mem a b)]
    rw [comp.diagram j fun v => (on a v).imp (On.compl · (k v)) (On.compl · (k v)), combine, Finsupp.linearCombination_apply, Finsupp.sum, ← sum_coe_sort L.support]
    exact le a
  have := (reg a).sum_le S q R T
  grw [chances] at this; grw [(fits a m).2.norm_le, this, min_le_right]; exact le_of_eq (by ring)

end SteinbergForms.Descent
