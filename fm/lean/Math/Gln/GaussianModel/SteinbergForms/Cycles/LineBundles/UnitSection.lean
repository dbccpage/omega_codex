import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.KernelSpanning

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open GaussianFoundations.Laurent (Op)

variable {G : DimGroup} {ι a b κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype a] [Fintype b] [Fintype κ] [Fintype μ] {U : Set Site}

section
variable {Ω : Lin} [Tensor Ω] {ξ : Matrix μ κ (Op Ω)} {η : Matrix μ Unit (Op Ω)} {N N' D : Ω.Sub Unit} {Z : Ω.Sub (b × κ ⊕ b)}

variable (b η) in
abbrev col : Ω.Map b (b × μ) := ((mat η).right b).comp (.ofMat (.pull Prod.fst))

variable (ξ η N N' D) in
def link : Ω.Sub (κ ⊕ Unit) := (N'.pow κ).prod N ⊓ ((mat ξ).copair (-mat η)).preimage (D.pow μ)

omit [Tensor Ω] in
theorem of_le_link (l : Z ≤ packAlong b (link ξ η N N' D)) : Z.map .fst ≤ N'.pow _ ∧ Z.map .snd ≤ N.pow _ ∧
    ((mat ξ).right b).image (Z.map .fst) ⊔ D.pow _ = (col b η).image (Z.map .snd) ⊔ D.pow _ := by
  have h {t s} (m : Z.Rel t s) : t ∈ N'.pow _ ∧ s ∈ N.pow _ ∧ (mat ξ).right b t - col b η s ∈ D.pow _ := by
    simpa [link, forall_and, and_assoc, sub_eq_add_neg] using mem_packAlong.1 (l m)
  refine ⟨fun _ m => (h (mem_map_fst.1 m).choose_spec).1, fun _ m => (h (mem_map_snd.1 m).choose_spec).2.1, le_antisymm ?_ ?_⟩ <;>
    refine sup_le (Lin.Map.image_le_iff.2 fun _ m => Lin.Map.mem_preimage.2 (Lin.Sub.mem_sup.2 ?_)) le_sup_right
  · obtain ⟨_, m⟩ := mem_map_fst.1 m
    exact ⟨_, Lin.Map.mem_image.2 ⟨_, mem_map_snd.2 ⟨_, m⟩, rfl⟩, _, (h m).2.2, add_sub_cancel ..⟩
  obtain ⟨_, m⟩ := mem_map_snd.1 m
  exact ⟨_, Lin.Map.mem_image.2 ⟨_, mem_map_fst.2 ⟨_, m⟩, rfl⟩, _, neg_mem (h m).2.2, by abel⟩

theorem quotRank_link_map_snd_le : exc N ((link ξ η N N' D).map .snd) ≤ exc ((mat η).image N) ((mat ξ).image (N'.pow κ) ⊔ D.pow μ) := by
  rw [← excess_preimage₃, ← excess_inf_eq_of_le₂ (A := (mat η).preimage _) le_rfl]
  refine excess_mono₃ le_rfl fun s ⟨h, m⟩ => ?_
  obtain ⟨_, y, z, d, e⟩ := Lin.Sub.mem_sup.1 (Lin.Map.mem_preimage.1 h)
  obtain ⟨t, n, rfl⟩ := Lin.Map.mem_image.1 y
  exact mem_map_snd.2 ⟨t, Lin.Sub.mem_inf.2 ⟨Lin.Sub.mem_prod.2 ⟨n, m⟩, by simpa [← e, -mat_apply, -Lin.Sub.mem_pow] using d⟩⟩

omit [Tensor Ω] in
theorem map_snd_packAlong (Θ : Ω.Sub (κ ⊕ Unit)) : (packAlong b Θ).map .snd = (Θ.map .snd).pow b := by
  ext; simp only [mem_map_snd, Lin.Sub.Rel, mem_packAlong, Lin.Sub.mem_pow, Classical.skolem]; exact (Equiv.curry ..).exists_congr_left

omit [Tensor Ω] in
theorem map_fst_packAlong (Θ : Ω.Sub (κ ⊕ Unit)) : (packAlong b Θ).map .fst = (Θ.map .fst).right b := by
  ext; simp only [mem_map_fst, Lin.Sub.Rel, mem_packAlong, mem_right, Laurent.exists_unit_fun, Classical.skolem]

theorem excess_inf_pow_left {A B : Ω.Sub b} (i : Indep A N) (j : Indep B N) : exc (A ⊓ N.pow b) B = exc A B * rk N := by
  rw [← excess_inf_pow₃ i j, excess_inf_eq_of_le₂ inf_le_right]

omit [Tensor Ω] in
theorem col_le_pow (l : (mat η).range ≤ N.pow μ) (Y) : (col b η).image Y ≤ N.pow _ :=
  Lin.Map.image_le_iff.2 fun _ _ => by simpa using fun _ r => range_le_pow.1 l r () (by simp)

omit [Tensor Ω] in
theorem left_sup_pow (A : Ω.Sub b) (N : Ω.Sub Unit) : (A ⊔ N.pow b).left μ = A.left μ ⊔ N.pow _ := by
  rw [left_sup]; congr 1; ext; simpa using forall_comm

theorem col_le_left {Y : Ω.Sub b} (o : ∀ p q, On Uᶜ (η p q).graph) (y : On U Y) : (col b η).image Y ≤ Y.left μ :=
  Lin.Map.image_le_iff.2 fun _ m => by simpa using fun r => Op.apply_mem (On.indep_compl y (o r ())) m

theorem quotRank_preimage_le_col_image {f : Matrix a b (Op Ω)} {Y} (o : ∀ p q, On Uᶜ (η p q).graph) (u : ∀ p q, On U (f p q).graph) (d : On U D) (n : On Uᶜ N)
    (z : (mat η).ker ⊓ N = ⊥) (l : Y ≤ N.pow b) : exc Y ((mat f).preimage (D.pow a)) ≤ exc ((col b η).image Y) (((mat f).preimage (D.pow a)).left μ) := by
  rw [← excess_preimage₃, ← excess_inf_eq_of_le₂ (A := (col b η).preimage _) l]
  refine excess_mono₃ le_rfl fun s ⟨h, m⟩ => Lin.Map.mem_preimage.2 (mem_pow.2 fun p => ?_)
  have e := sup_pow_inf_le (U := Uᶜ) (A := D) (by simpa) n ((hasMap_mat o).preimage (Class.bot _))
  rw [z, pow_unit, pow_unit, pow_unit, sup_bot_eq, sup_comm, ← pow_unit D, ← preimage_sup_pow (On.indep_compl d (hasMap_mat o)).symm .bot_left, pow_unit] at e
  have c (r p q t) := congr($((commute (u p q) (o r ())).eq) t)
  simp only [Op.mul_apply] at c
  exact e ⟨by simp_all, mem_pow.1 (image_pow_le (On.indep_compl (hasMap_mat u) n) (Lin.Map.mem_image.2 ⟨s, m, rfl⟩)) p⟩

end

namespace Stage
variable {X : Stage G ι} {M T : X.Root} {β : ℕ → ι → Cell G} {t : X.Star ι} {x : κ → Op X.Big} {f : ∀ i, Matrix a b (Op (X.E i))}

theorem Pad.Gives.ker_twist {P : X.Pad} {ξ} (h : P.Gives U ξ (row x)) (o : ∀ i p q, On P.sitesᶜ (f i p q).graph) :
    (mat (twist (limMat X.𝒰 f) x)).ker = ulim X.𝒰 fun i => ((mat (ξ i)).right b).preimage (((mat (f i)).ker ⊔ (P.ker i).pow b).left _) := by
  obtain rfl : _ = x := congrFun h.eq ()
  rw [show twist (limMat X.𝒰 f) (limMat X.𝒰 _ ()) = limMat X.𝒰 fun i => twist (f i) (P.read (ξ i) ()) from Matrix.ext fun _ _ =>
    ((limOp X.𝒰).map_mul ..).symm,
    mat_limMat, Lin.Map.ker, ← ultralimit_bot, ← ultralimit_preimage]
  congr! 2 with i
  ext v
  have := P.sum_mem_ker (o i) (z := fun q r => mat (ξ i) (fun k => v (q, k)) ((), r)) fun q r => mem_pow.1 (h.le i (Lin.Map.mem_image.2 ⟨_, trivial, rfl⟩)) _
  simpa [twist, Pad.read, Fintype.sum_prod_type, sum_comm (s := univ (α := κ)), Unique.forall_iff] using this

variable (M T β) in
def Slides (C : X.Seq Unit) (A : X.Seq b) : Prop := ∃ E, M.Γ' E (ulim X.𝒰 A) = M.Γ (ulim X.𝒰 A) ∧ ∀ᶠ i in X.𝒰, 0 < areas (E i) ∧ ∀ᶠ γ in thins G ι,
  Bounds (X.vars i).const ((M.tuple i).space ⊓ C i) (A i ⊔ ((X.vars i).K (M.tuple i) (β i) ⊔ (X.vars i).K (T.tuple i) γ).pow b)
    (A i ⊔ ((X.vars i).K (M.tuple i) (E i)).pow b) (2 ^ Fintype.card ι * areas (E i) / areas γ)
    (Fintype.card ι * (4 * (1 / (i + 1))) * ((M.tuple i).unit * areas (β i) * ((T.tuple i).unit * areas γ)))

variable (M T β t x U) in
structure Link (C : X.Seq Unit) (Θ : X.Seq (κ ⊕ Unit)) where
  ξ (i : ℕ) : Matrix (Unit × Fin (t.pad.n i)) κ (Op (X.E i))
  η (i : ℕ) : Matrix (Unit × Fin (t.pad.n i)) Unit (Op (X.E i))
  c : X.Seq Unit
  of : t.IsThinStemStar M β
  roots : Disjoint T.sites M.sites
  apart : Disjoint T.sites t.pad.sites ∧ Disjoint T.sites U ∧ Disjoint M.sites U ∧ Disjoint t.pad.sites U
  gives : t.pad.Gives T.sites ξ (row x)
  const (i p q) : (X.vars i).const (η i p q).graph
  off (i p q) : On (M.sites ∪ U)ᶜ (η i p q).graph
  range (i) : (mat (η i)).range ≤ (C i).pow _ ∧ C i ≤ (T.tuple i).space
  inj (i) : On (M.sites ∪ U)ᶜ (c i) ∧ (mat (η i)).ker ⊓ c i = ⊥
  mem (i) : (X.vars i).const (Θ i)
  le (i) : Θ i ≤ link (ξ i) (η i) ((M.tuple i).space ⊓ c i) (T.tuple i).space (t.starSequenceRelations T i ⊓ (T.tuple i).space)

namespace Link
variable {C : X.Seq Unit} {Θ : X.Seq (κ ⊕ Unit)} (L : Link U M T β t x C Θ) (o : ∀ i p q, On U (f i p q).graph)

theorem of_le {i} {Z : (X.E i).Sub (b × κ ⊕ b)} (l : Z ≤ packAlong b (Θ i)) : Z ≤ packAlong b
    (link (L.ξ i) (L.η i) ((M.tuple i).space ⊓ L.c i) (T.tuple i).space (t.starSequenceRelations T i ⊓ (T.tuple i).space)) :=
  l.trans (rel_le_iff.2 fun _ _ m => mem_packAlong.2 fun p => L.le i (mem_packAlong.1 m p))

include o

theorem off_ker (i) : On T.sitesᶜ (((mat (L.ξ i)).right b).preimage (((mat (f i)).ker ⊔ (t.pad.ker i).pow b).left _)) :=
  (hasMap_mat (L.gives.off i)).right.preimage (by obtain ⟨_, _, -⟩ := L.apart; sites [(hasMap_mat (o i)).preimage (Class.bot _), t.pad.on_ker i])

theorem thin_share : ∀ᶠ γ in X.thin, ∀ᶠ i in X.𝒰, ∀ Z ≤ packAlong b (Θ i),
    |(X.vars i).share (T.tuple i) (γ i) (Z.map .fst) (((mat (L.ξ i)).right b).preimage (((mat (f i)).ker ⊔ (t.pad.ker i).pow b).left _)) -
      (X.vars i).share (T.tuple i) (γ i) ((col b (L.η i)).image (Z.map .snd)) (((mat (f i)).ker ⊔ (t.pad.ker i).pow b).left _)| ≤ 1 / (i + 1) := by
  filter_upwards [X.eventually_thin.1 (.of_forall fun i => (t.sees L.apart.1).share_le (κ := b × Unit × Fin (t.pad.n i)) i (Nat.one_div_pos_of_nat (n := i)))] with γ h
  filter_upwards [h] with i h Z l
  rw [Vars.share_preimage _ _ (Root.off (hasMap_mat (L.gives.off i)).right)
    (Root.off (by obtain ⟨_, _, -⟩ := L.apart; sites [(hasMap_mat (o i)).preimage (Class.bot _), t.pad.on_ker i])), abs_sub_le_iff]
  have k {Y Y'} (e : Y ⊔ (t.starSequenceRelations T i ⊓ (T.tuple i).space).pow (b × Unit × Fin (t.pad.n i)) = Y' ⊔ (t.starSequenceRelations T i ⊓ (T.tuple i).space).pow _) :=
    sub_le_iff_le_add'.2 <| ((X.vars i).share_mono (T.tuple i) (γ i) (le_sup_left.trans e.le) (le_refl (((mat (f i)).ker ⊔ (t.pad.ker i).pow b).left _))).trans <|
      (Vars.share_sup_le ..).trans <| add_le_add le_rfl <| le_trans (Vars.share_mono _ _ _ le_rfl fun _ m => mem_left.2 fun _ =>
        le_sup_right (a := (mat (f i)).ker) (mem_pow.2 fun _ => mem_pow.1 m _)) (h _ (by grw [inf_le_right]) (by grw [inf_le_left]))
  exact ⟨k (of_le_link (L.of_le l)).2.2, k (of_le_link (L.of_le l)).2.2.symm⟩

include L

theorem forward (h : ∀ V : Set Site, V.Countable → Disjoint V (M.sites ∪ U) →
      ∃ B, M.Jets β B (fun i => (mat (f i)).ker) ∧ ulim X.𝒰 B = M.Γ (ulim X.𝒰 fun i => (mat (f i)).ker) ∧ ∀ i, On Vᶜ (B i)) :
    packAlong b (ulim X.𝒰 Θ) ⊓ (M.Γ (ulim X.𝒰 fun i => (mat (f i)).ker)).comap .snd ≤ (T.Γ (mat (twist (limMat X.𝒰 f) x)).ker).comap .fst := by
  choose V l v q using fun i p => On.exists_countable (L.off i p ())
  obtain ⟨B, j, e, ob⟩ := h (T.sites ∪ ⋃ (i) (p), V i p) (by simp [v, T.countable])
    ((L.roots.union_right L.apart.2.1).union_left (Set.subset_compl_iff_disjoint_right.1 (Set.iUnion₂_subset l)))
  rw [← map_le_iff, ← e, ← ultralimit_packAlong, ← ultralimit_comap, ← ultralimit_inf, ← ultralimit_map₂, L.gives.ker_twist fun i p q => On.compl (o i p q) L.apart.2.2.2,
    T.le_Γ (on_ultralimit (.of_forall (L.off_ker o)))]
  filter_upwards [L.thin_share o] with γ s
  refine Root.Jets.le_Γ' ⟨fun i => Class.map _ (Class.inf _ (Class.packAlong _ (L.mem i)) (Class.comap _ (j.const i))), fun i => (of_le_link (L.of_le inf_le_left)).1,
    squeeze_zero' (.of_forall fun _ => Vars.share_nonneg ..) ?_ (by simpa only [zero_mul, add_zero] using X.tendsto_inv.add ((L.of.tendsto_excess₂ j).mul T.tendsto_unit))⟩
    (L.off_ker o)
  filter_upwards [s] with i s
  grw [sub_le_iff_le_add.1 (abs_sub_le_iff.1 (s _ inf_le_left)).1, Vars.share_le_add _ _ (A := (B i).left _) (Root.off (by sites [ob i]))
    (Root.off (by obtain ⟨_, _, -⟩ := L.apart; sites [(hasMap_mat (o i)).preimage (Class.bot _), t.pad.on_ker i]))
    (col_le_pow ((L.range i).1.trans (by grw [(L.range i).2])) _), Vars.share_of_le _ _ _ (le_sup_of_le_left ?_), excess_left₃]
  · simp
  exact (Lin.Map.image_mono _ (map_le_iff.2 inf_le_right)).trans
    (col_le_left (fun p _ => On.mono (q i p) (by rw [compl_compl]; exact Set.subset_union_of_subset_right (Set.subset_iUnion₂ (s := V) i p) _)) (ob i))

theorem backward (h : Slides M T β C fun i => (mat (f i)).ker) :
    packAlong b (ulim X.𝒰 Θ) ⊓ (T.Γ (mat (twist (limMat X.𝒰 f) x)).ker).comap .fst ≤ (M.Γ (ulim X.𝒰 fun i => (mat (f i)).ker)).comap .snd := by
  obtain ⟨E, eq, h⟩ := h
  obtain ⟨z, _, c, e⟩ := SubField.uprod_apply.1 (T.const_Γ (on_ultralimit (.of_forall (L.off_ker o))))
  obtain ⟨γ, ⟨y, -, j, e'⟩, s, k⟩ := ((T.eventually_jets (L.off_ker o) c e.le).and ((L.thin_share o).and
    (X.eventually_thin.1 (h.mono fun _ h => h.2.and thins_pos)))).exists
  rw [← map_le_iff, ← eq, L.gives.ker_twist fun i p q => On.compl (o i p q) L.apart.2.2.2, ← e, ← e', ← ultralimit_packAlong, ← ultralimit_comap, ← ultralimit_inf, ← ultralimit_map₂]
  have cy (i) := (X.vars i).const.map (f := .snd) (Class.inf _ (Class.packAlong _ (L.mem i)) (Class.comap _ (f := .fst) (j.const i)))
  have le (i) := (of_le_link (L.of_le (inf_le_left (b := (y i).comap .fst)))).2.1
  refine Root.Jets.le_Γ' ⟨cy, fun i => by grw [le, inf_le_left], squeeze_zero' (.of_forall fun _ => Vars.share_nonneg ..) ?_ (by
    simpa only [zero_mul, mul_zero, add_zero] using ((X.tendsto_inv.add j.tendsto).add (((X.tendsto_inv.const_mul 4).const_mul (Fintype.card ι : ℝ)).mul
      T.tendsto_unit)).const_mul (2 ^ Fintype.card ι))⟩ fun i => On.compl ((hasMap_mat (o i)).preimage (Class.bot _)) L.apart.2.2.1
  filter_upwards [s, k, h] with i s ⟨k, p⟩ ⟨p', _⟩
  replace s := (sub_le_iff_le_add.1 (abs_sub_le_iff.1 (s _ (inf_le_left (b := (y i).comap .fst)))).2).trans
    (add_le_add le_rfl (Vars.share_mono _ _ _ (map_le_iff.2 inf_le_right) le_rfl))
  specialize cy i; specialize le i
  generalize (packAlong b (Θ i) ⊓ (y i).comap .fst).map .snd = Y at *
  have ok := On.mono ((X.vars i).on_K (M.tuple i) (E i)) (M.subset i)
  have inj := quotRank_preimage_le_col_image (L.off i) (fun p q => On.inr (o i p q)) (On.inl ok) (L.inj i).1 (L.inj i).2 (le.trans (by grw [inf_le_right]))
  rw [← bot_sup_eq (Lin.Sub.pow a _), preimage_sup_pow (On.indep ok (hasMap_mat (o i)) L.apart.2.2.1).symm .bot_left] at inj
  replace k := k.left (X.vars i).rich _ ((col b (L.η i)).image Y) (((hasMap_mat (L.const i)).right.comp (.ofMat _)).image cy) (by
    rw [ShareLe.pow_inf]
    refine le_inf ?_ (col_le_pow (L.range i).1 _)
    grw [le, inf_le_left, col_le_left (L.off i) (Class.pow _ (On.inl (On.mono (Tuple.on_space _) (M.subset i))))]
    intro; simp +contextual)
  rw [pow_sup, ← sup_assoc, left_sup_pow (_ ⊔ _), ← L.of.ker] at k
  have n := L.of.size i ▸ t.le_one univ i
  have := (T.tuple i).unit_pos
  grw [← s, Vars.share, inj, k, ← mul_le_of_le_one_right (a := Fintype.card ι * (4 * (1 / (i + 1))) * (T.tuple i).unit) (by positivity) n]
  exact le_of_eq (by simp only [Vars.share, Nat.card_prod, Nat.card_unique, Nat.card_fin, one_mul]; field_simp)

end Link
end Stage
end SteinbergForms.Twigs
