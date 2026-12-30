import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.FrameAbsorption
import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.PathEnds

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass Finset Filter Topology Filling Cover Lin.Sub
open RankTwoForms hiding window
open Function (curry)
open RankTwoForms.ValuedField hiding Lies Apart
open Filling.Divisor (deg hodge poles)
open Sections (Mapping Acting)
open Lifting (Nets)
open Lifting.Nets (window inc)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {n N : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {G : DimGroup} {α : Type} [Finite α] (μ : Mapping G Y) {U : Set Site}
  {H D D' : Filling.Divisor n} {M T T' : Frame K G μ.P} {ψ γ : Cell G} {C Γ : K.Sub Unit}
set_option linter.unusedSectionVars false

variable {μ} in
theorem bound_smul_peak_le_one_of_slim (h : Cyc.FitsUnitWidthFrames μ.V ψ) : μ.V.bound • ψ.peak ≤ 1 := fun k => by have := h.2 k; simp; linarith

theorem excess_inf_sup_le_of_indep {T M F N Δ E : K.Sub Unit} (le : N ≤ C ⊓ T) (a : Δ ≤ M) (b : Δ ≤ T) (e : E ≤ M) (i : Indep Δ C) (j : Indep E C) :
    exc (C ⊓ T ⊓ M ⊓ F) (M ⊓ N ⊔ C ⊓ Δ ⊔ E) ≤ exc (C ⊓ T ⊓ (F ⊓ M)) (N ⊔ Δ ⊔ E) := by
  rw [inf_right_comm _ M, inf_assoc _ F]
  refine (excess_mono₃ le_rfl ?_).trans (Twigs.excess_inf_eq_of_le₂ le_rfl).le
  have x : (N ⊔ Δ ⊔ E) ⊓ (C ⊓ T) ≤ N ⊔ (C ⊓ Δ ⊔ E) := by
    rw [sup_assoc, sup_inf_assoc_of_le _ le, ← inf_assoc, Indep.sup_inf i j]
    exact sup_le_sup_left (inf_le_of_left_le (sup_le_sup (inf_comm ..).le inf_le_left)) _
  grw [← inf_assoc, x, inf_le_right (a := F), sup_comm, sup_inf_assoc_of_le _ (sup_le (inf_le_right.trans a) e), sup_comm, sup_assoc, inf_comm N]

namespace End
variable (E : End Y H)

theorem on_end_relation (t : Algebraic Y μ.φ.pt T) (d : Disjoint E.sites T.sites) : On (E.sites ∪ T.sites) (E.packedFrameDiagonal μ.φ.pt D T ψ) := by
  have := On.image (Class.HasMap.image (On.inl (E.on_emb D)) (On.mono ((algebraic_move t _).on_mixed ((E.apart d).mono_left le_sup_left) D ψ)
    (Set.union_subset_union_left _ (le_sup_left (b := E.spare))))) E.π
  exact On.mono this (by rw [Set.image_union, Set.image_union, E.image_eq E.disjoint]; simp [Set.image_image])

theorem corank {F : Frame K G μ.P} (thick : deg D ≤ deg H) (f : μ.framed.Fits D ψ) (t : μ.V.Fits T ψ) (m : F ∈ μ.V.frames) (w : F.width = μ.framed.width (deg D)) (l : T.sites ⊆ U)
    (d : Disjoint E.sites U) (d' : Disjoint U F.sites) (c : On U C) (o : On U Γ) (le : Γ ≤ C) :
    exc (E.R D ⊓ C) (E.R D ⊓ Γ ⊔ E.packedFrameDiagonal μ.φ.pt D T ψ ⊓ C) = rk E.Q * μ.framed.degree * (exc (C ⊓ F.space) (Γ ⊔ F.D T ψ) / F.unit) := by
  have alg := μ.framed.algebraic t.mem
  have off : Disjoint (Y.sites ∪ E.spare) (⇑E.π⁻¹ '' U) := (Set.disjoint_image_iff E.π.injective).1 (by rw [Set.image_union, E.image_eq E.disjoint]; simpa [Set.image_image] using d)
  have far := (off.mono_left le_sup_left).union_left ((Set.disjoint_image_iff E.π⁻¹.injective).2 d'.symm)
  have k {Γ} (o : On U Γ) : rk (E.R D ⊓ Γ ⊔ E.packedFrameDiagonal μ.φ.pt D T ψ ⊓ C) = rk E.Q * μ.framed.degree * (rk (F.space ⊓ Γ ⊔ F.D T ψ ⊓ C) / F.unit) := by
    have := μ.rk_mix f (t.move E.π⁻¹) (μ.V.move_mem m E.π⁻¹) w (far.mono_right (Set.image_mono l)) (On.compl (On.image o _) far) (On.compl (On.image c _) far) 1
    rw [Cell.about_one, Frame.D_move, Frame.move_space, ← Hom.map_inf, ← Hom.map_inf, ← Hom.map_sup, show ∀ X : K.Sub Unit, rk (perm E.π⁻¹ X) = rk X by simp] at this
    have b {Γ : K.Sub Unit} (o : On U Γ) := On.compl (On.image o E.π⁻¹) off
    have s {Γ : K.Sub Unit} (o : On U Γ) := On.mono (b o) (Set.compl_subset_compl.2 le_sup_right)
    have j := On.mono (Y.gauss.on_jet D H) E.sites_subset_compl_spare
    have inf {X Γ} (x : On E.spareᶜ X) (l : X ≤ Y.frame D) (o : On U Γ) : E.push X ⊓ Γ = E.push (X ⊓ (perm E.π⁻¹ Γ).pow _) := by
      have i := On.indep_compl (On.inl (Y.gauss.on_jet D H)) (b o)
      have e : Y.frame D ⊓ (Y.gauss.jet D H).preimage ((perm E.π⁻¹ Γ).pow _) = Y.frame D ⊓ (perm E.π⁻¹ Γ).pow _ := le_antisymm (excess_eq_zero₂.1 (by
        rw [← Sections.excess_image_jet_eq thick inf_le_left inf_le_left, Lin.Map.image_inf_preimage, Twigs.image_inf_pow i (On.indep_compl (On.inl (Y.on_frame D)) (b o)), excess_self₃]))
          (inf_le_inf_left _ (Lin.Map.image_le_iff.1 (image_pow_le i)))
      conv_rhs => rw [← inf_eq_left.2 l, inf_assoc, ← e, ← inf_assoc, inf_eq_left.2 l]
      rw [push, push, Lin.Map.image_comp, Lin.Map.image_comp, Lin.Map.image_inf_preimage, ← E.pack_inf (Class.HasMap.image j x) (s o), Hom.map_inf]; simp
    have x := On.mono (Y.on_frame D) E.sites_subset_compl_spare
    have y := On.mono ((algebraic_move alg _).on_mixed ((E.apart (d.mono_right l)).mono_left le_sup_left) D ψ)
      (Set.union_subset E.sites_subset_compl_spare ((E.apart (d.mono_right l)).mono_left le_sup_right).subset_compl_left)
    rw [← E.push_frame, packedFrameDiagonal, inf x le_rfl o, inf y inf_le_left c, push, push, ← Hom.map_sup, ← Lin.Map.image_sup, show ∀ X : K.Sub Unit, rk (perm E.π X) = rk X by simp,
      Lin.Map.image_comp, (E.pack_lat (Class.HasMap.image j ((On _).sup ((On _).inf x ((On _).pow (s o))) ((On _).inf y ((On _).pow (s c)))))).2, 
      (show ∀ X ≤ Y.frame D, rk ((Y.gauss.jet D H).image X) = rk X from fun _ l => by simpa using Sections.excess_image_jet_eq thick l bot_le) _ (sup_le inf_le_left (inf_le_of_left_le (show mixed Y μ.φ.pt D (T.move E.π⁻¹) ψ ≤ _ from inf_le_left)))]
    erw [this]; simp; ring
  have a := k c; have tie := (E.packedFrameDiagonal_le (D := D) (ψ := ψ) alg (d.mono_right l)).trans inf_le_left
  rw [sup_eq_left.2 (inf_le_inf_right _ tie), sup_eq_left.2 (inf_le_inf_right _ (Frame.D_le_left ..))] at a
  have cut : C ⊓ F.space ⊓ (Γ ⊔ F.D T ψ) = F.space ⊓ Γ ⊔ F.D T ψ ⊓ C := by
    rw [inf_assoc, ← inf_sup_assoc_of_le _ (Frame.D_le_left ..), inf_comm, sup_inf_assoc_of_le _ (inf_le_right.trans le)]
  rw [excess_of_ge₂ (sup_le (by gcongr) (inf_le_inf_right _ tie)), a, k o, excess_eq_rank_sub_rank_inf₂, cut, inf_comm F.space]; ring

variable {E μ} in
theorem Absorbs.iso {Θ : K.Sub (α ⊕ Unit)} {ε δ φ z z'} (h : E.Absorbs μ U D D' M γ ε Θ) (d : Disjoint E.sites U) (d' : Disjoint U M.sites) (c : On U C) (o : On U Γ) (le : Γ ≤ C)
    (t : Algebraic Y μ.φ.pt T) (l : T.sites ⊆ U) (i : InGraphs ψ γ φ) (near : ∀ x, dist (T.K x φ) (T.K x ψ) < ε) (small : 3 * ε < δ) (below : z ≤ E.R D ⊓ M.space ⊓ C)
    (null : z ≤ E.R D ⊓ M.space ⊓ Γ ⊔ E.R D ⊓ M.D T ψ ⊔ E.packedFrameDiagonal μ.φ.pt D M γ) (below' : z' ≤ E.R D' ⊓ C) (null' : E.R D' ⊓ Γ ⊔ E.R D' ⊓ E.val μ.φ.pt T ψ ⊓ C ≤ z')
    (count : Nat.card α * exc (E.R D ⊓ M.space ⊓ C) z ≤ exc (E.R D' ⊓ C) z' + δ) :
    Iso δ ((E.R D ⊓ M.space ⊓ C).pow α) (z.pow α) (E.R D' ⊓ C) z' (Θ ⊓ C.pow _ ⊔ (z.pow α).prod z') := by
  have r (D) := On.compl (E.on_R D) d.symm
  have sup (X Z : K.Sub Unit) : (X ⊔ Z).pow α = X.pow α ⊔ Z.pow α := by simpa using inf_pow_sup (X := (⊤ : K.Sub α)) (Q := X) (Q' := Z) .top_left .top_left
  have pow {C : K.Sub Unit} {x y} : (C.pow (α ⊕ Unit)).Rel x y ↔ x ∈ C.pow α ∧ y ∈ C := by simp [Lin.Sub.Rel, Unique.forall_iff]
  have pos := (exc_nonneg ..).trans h.onto
  obtain ⟨N, n, tie, total, fn⟩ := h.rest
  refine ⟨le_sup_right, sup_le (rel_le_iff.2 fun x y m => ?_) (by gcongr), ?_, ?_, by rwa [Twigs.excess_pow₄]⟩
  · rw [Lengths.pow_inf]; exact rel_prod.2 ⟨⟨(rel_prod.1 (h.le m.1)).1, (pow.1 m.2).1⟩, (rel_prod.1 (h.le m.1)).2, (pow.1 m.2).2⟩
  · grw [← le_sup_left, map_inf_pow (On.indep_compl c h.on).symm, Twigs.pow_unit, excess_inf_right_le, h.onto]; linarith
  have val : exc (E.val μ.φ.pt T φ) (E.val μ.φ.pt T ψ) ≤ ε := by
    simpa [val] using ((E.reads t (d.mono_right l) φ).excess_eq_gauss_mean (E.reads t (d.mono_right l) ψ)).trans_le (Y.gauss.mean.le_const fun y => (excess_le_dist₂ ..).trans (by simpa using (near _).le))
  have x : exc (z.pow α) ((N ⊔ E.R D ⊓ M.D T ψ).pow α ⊔ (Θ ⊓ Γ.pow _).map .fst) ≤ ε := by
    refine le_trans ?_ ((excess_sup_right_le _ _ ((N ⊔ E.R D ⊓ M.D T ψ).pow α)).trans ((excess_inf_right_le _ _ (Γ.pow α)).trans total))
    rw [sup_inf_pow (On.indep_compl o ((On _).map h.on)).symm (On.indep_compl o ((On _).pow n)).symm, ← map_inf_pow (On.indep_compl o h.on).symm, ← Lengths.pow_inf, ← sup]
    exact excess_mono₃ (pow_mono (by grw [null, tie, sup_assoc, sup_comm N])) (sup_le (sup_le le_sup_right (le_sup_of_le_left (inf_le_of_left_le (pow_mono le_sup_left)))) le_sup_left)
  have y := (exc_relImage_le₂ Θ Θ ..).trans (add_le_add (excess_self₃ _).le x)
  grw [show Θ.relImage (_ ⊔ (Θ ⊓ Γ.pow _).map .fst) ≤ Θ.relImage ((N ⊔ E.R D ⊓ M.D T ψ).pow α) ⊔ E.R D' ⊓ Γ from fun y m => by
    obtain ⟨_, k, r⟩ := mem_relImage.1 m; obtain ⟨u, a, v, b, rfl⟩ := Lin.Sub.mem_sup.1 k; obtain ⟨w, s, e⟩ := mem_map_fst.1 b
    exact Lin.Sub.mem_sup.2 ⟨_, mem_relImage.2 ⟨_, by rwa [add_sub_cancel_right], r.sub s⟩, w, ⟨(rel_prod.1 (h.le s)).2, (pow.1 e).2⟩, by simp⟩] at y
  have k := (excess_inf_right_le _ _ (E.R D' ⊓ C)).trans ((excess_triangle₄ ..).trans (add_le_add y ((excess_sup_right_le ..).trans ((excess_triangle₄ ..).trans (add_le_add (fn t l i) val)))))
  refine le_trans (excess_mono₃ (fun y m => ?_) ?_) ((excess_sup_right_le _ _ z').trans (k.trans (by linarith)))
  · obtain ⟨_, e, r⟩ := mem_relImage.1 m; obtain ⟨u, a, v, b, f⟩ := Lin.Sub.mem_sup.1 r
    obtain rfl := eq_sub_of_add_eq f; obtain rfl := Lin.Sub.mem_bot.1 e
    rw [mem_iff_rel, rel_inf] at a; rw [Lin.Sub.mem_prod] at b
    exact Lin.Sub.mem_sup.2 ⟨_, ⟨mem_relImage.2 ⟨_, sub_mem (zero_mem _) b.1, a.1⟩, (rel_prod.1 (h.le a.1)).2, (pow.1 a.2).2⟩, _, b.2, by ext; simp⟩
  rw [sup_comm (E.val ..), sup_inf_assoc_of_le _ (inf_le_inf_left _ le), ← inf_assoc, inf_comm (E.val ..)]; exact sup_le null' le_rfl

end End

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {A : Nets κ n} {ρ : A.B → K.Map α α} {X Z : (κ → ℕ) → K.Sub α} (h : Kept ρ N (sub <| X ·)) (k : Kept ρ N (sub <| Z ·))
include h k

theorem Kept.both : Kept ρ N fun a => sub (X a ⊓ Z a) := by simpa using h.inf k

omit h k in
theorem Kept.pow {ρ : A.B →+* SideOperator K} {X : (κ → ℕ) → K.Sub Unit} (k : Kept ρ N (sub <| X ·)) (α : Type) [Finite α] : Kept ((each α).comp ρ) N fun a => sub ((X a).pow α) := fun d s m a w => by
  have := k d s m a w
  rw [act_sub, sub_le_sub_iff_le, Lin.Map.image_le_iff] at this ⊢
  exact (pow_mono this).trans (Sections.preimage_pow ..).ge

theorem Kept.either : Kept ρ N fun a => sub (X a ⊔ Z a) := by simpa using h.sup k

end

variable [HasRationals K] {S : Bool → Set Site} {q : Bool → ℕ} [∀ c, NeZero (q c)] {Z : Bool → Y.Pt → Bool}

namespace ScaledJetEmbedding
variable {A : ∀ c, Acting (S c) (q c) Y (Z c)} (B : ScaledJetEmbedding A) (c : Bool)

theorem countable : B.sites.Countable := Set.countable_iUnion fun c => (B.E c).countable.union (A c).countable

theorem subset : (B.E c).sites ∪ (S c)ᶜ ⊆ B.sites := Set.subset_iUnion_of_subset c (by unfold End.sites; grw [End.auxiliary_le])

theorem off (d : Disjoint B.sites U) : Disjoint (B.E c).sites U := d.mono_left (le_sup_left.trans (B.subset c))

theorem on_R (D) : On B.sites ((B.E c).R D) := On.mono (End.on_R ..) (le_sup_left.trans (B.subset c))

theorem le_div (D d) : D ≤ B.div c D d := le_add_of_nonneg_right (Divisor.std_nonneg fun _ => Nat.cast_nonneg _)

theorem div_mono (D) {d} (h : d ∈ window _ N) : B.div c D d ≤ B.div c D fun _ => N :=
  add_le_add le_rfl (sub_nonneg.1 (by rw [hodge, hodge, ← map_sub]; exact Divisor.std_nonneg fun _ => sub_nonneg.2 (Nat.cast_le.2 (Nat.mul_le_mul_left _ (Nets.mem_window.1 h _)))))

theorem ρ_pure (s) : B.ρ (Nets.pi.pure B.factor s) = B.action c (s c) * B.action (!c) (s !c) := by
  rw [← ρ_single, ← ρ_single, ← map_mul, Nets.pi.single_eq, Nets.pi.single_eq, ← map_mul]; congr 2; funext i; obtain rfl | rfl := Bool.eq_or_eq_not i c <;> simp

theorem on_ρ (s) : (On B.sites).HasMap (B.ρ s) := by
  induction s using PiTensorProduct.induction_on with
  | smul_tprod r s =>
    change (On _).HasMap (B.ρ (r • Nets.pi.pure B.factor s))
    rw [← smul_one_mul, ← map_one (Nets.pi.single B.factor true), ← map_smul, Nets.pi.single_eq, ← map_mul, B.ρ_pure true]
    exact .comp (On.mono (B.on_action ..) (B.subset _)) (On.mono (B.on_action ..) (B.subset _))
  | add _ _ a b => exact (map_add B.ρ ..).symm.subst (motive := (On _).HasMap) (a.add b)

theorem shrinks (α : Type) [Finite α] : Shrinks (Lifting.Scheme.parts B.cut) ((each α).comp B.ρ) := fun c => ⟨_, (A c).gauge.pos, fun M => by
  rw [RingHom.comp_apply, Nets.pi.parts_ϖ, ρ_single]; exact End.action_small ..⟩

theorem kept_two {X : Deg → Deg → K.Mod α} (own : ∀ d, ∀ s ∈ (B.factor c).sec d, ∀ a b, (each α (B.action c s)).act (X a b) ≤ X (a + d) b)
    (other : ∀ d, ∀ s ∈ (B.factor !c).sec d, ∀ a b, (each α (B.action (!c) s)).act (X a b) ≤ X a (b + d)) :
    Kept ((each α).comp B.ρ) N fun d => X (curry d c) (curry d !c) := fun d s m a _ => by
  rw [Nets.pi.sec_eq] at m
  induction m using Submodule.closure_induction with
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact (act_add_le ..).trans (sup_le a b)
  | smul_mem r _ m =>
    obtain ⟨s, m, rfl⟩ := m
    rw [← smul_one_mul, ← map_one (Nets.pi.single B.factor c), ← map_smul, Nets.pi.single_eq, ← map_mul, RingHom.comp_apply, B.ρ_pure c, map_mul, act_mul]
    have k (i) : (Pi.mulSingle c (r • 1) * s : ∀ i, (B.factor i).B) i ∈ (B.factor i).sec (curry d i) := (by
      by_cases h : i = c; subst h; simpa using! Submodule.smul_mem _ r (m i); simpa [h] using! m i)
    exact (act_mono _ (other _ _ (k _) _ _)).trans (own _ _ (k c) _ _)

theorem kept {X : Deg → K.Mod α} (own : ∀ d, ∀ s ∈ (A c).gauge.A.sec d, ∀ a, (each α (B.action c s)).act (X a) ≤ X (a + d))
    (other : ∀ d, ∀ s ∈ (A !c).gauge.A.sec d, ∀ a, (each α (B.action (!c) s)).act (X a) ≤ X a) : Kept ((each α).comp B.ρ) N (X <| B.k • curry · c) :=
  B.kept_two c (X := fun a _ => X (B.k • a)) (fun d s m a _ => smul_add B.k a d ▸ own _ s (((A c).scheme.sec_scale B.k _).le m) _)
    fun _ s m _ _ => other _ s (((A _).scheme.sec_scale B.k _).le m) _

theorem kept_sub {X : Deg → K.Sub α} (own : ∀ d, ∀ s ∈ (A c).gauge.A.sec d, ∀ a, (each α (B.action c s)).image (X a) ≤ X (a + d))
    (o : ∀ a, On ((B.E !c).sites ∪ (S !c)ᶜ)ᶜ (X a)) : Kept ((each α).comp B.ρ) N fun d => Data.sub (X (B.k • curry d c)) :=
  B.kept c (X := (Data.sub <| X ·)) (fun d s m a => (act_sub ..).trans_le (sub_le_sub_iff_le.2 (own d s m a)))
    fun _ s _ a => (act_sub ..).trans_le (sub_le_sub_iff_le.2 (each_le (o a) (by rw [compl_compl]; exact B.on_action _ s)))

theorem each_ρ : (each Unit).comp B.ρ = B.ρ := RingHom.ext fun _ => each_unit _

theorem kept_ball : Kept B.ρ N fun _ => ball 0 :=
  have k (c d s) (m : s ∈ (A c).gauge.A.sec d) (_ : Deg) : (each Unit (B.action c s)).act (ball 0) ≤ ball 0 := by
    obtain ⟨f, m, -, i, e⟩ := (B.E c).exists_form _ (B.sub c) m; rw [each_unit, action, e]; exact End.op_le m i (height_std _)
  B.each_ρ ▸ B.kept true (X := fun _ => ball 0) (k _) (k _)

theorem kept_const (o : On B.sitesᶜ C) : Kept B.ρ N fun _ => Data.sub C := fun _ s _ _ _ =>
  (act_sub ..).trans_le (sub_le_sub_iff_le.2 (by simpa using each_le o (by rw [compl_compl]; exact B.on_ρ s)))

theorem kept_R (D) : Kept B.ρ N fun d => Data.sub ((B.E c).R (B.div c D d)) := B.each_ρ ▸ B.kept_sub c (X := ((B.E c).R <| D + hodge n ·)) (fun d s m a => by
  obtain ⟨f, m, -, i, e⟩ := (B.E c).exists_form _ (B.sub c) m; rw [each_unit, action, e]; exact End.op_R m i.1 (by rw [Divisor.hodge_plus, add_assoc]))
    fun _ => On.compl (End.on_R ..) ((B.disjoint c).mono_left le_sup_left).symm

theorem kept_sub_twigRelation (t : Algebraic Y μ.φ.pt T) (d : Disjoint B.sites T.sites) : Kept B.ρ N fun d => Data.sub ((B.E c).packedFrameDiagonal μ.φ.pt (B.div c D d) T ψ) :=
  B.each_ρ ▸ B.kept_sub c (X := fun a => (B.E c).packedFrameDiagonal μ.φ.pt (D + hodge n a) T ψ) (fun _ s m a => by
    obtain ⟨f, m, o, i, e⟩ := (B.E c).exists_form _ (B.sub c) m; rw [each_unit, action, e]
    exact End.image_op_twigRelation_le _ t (B.off c d) m (o.mono (Set.disjoint_compl_left_iff_subset.1 (d.mono_left (le_sup_right.trans (B.subset c))))) (by simpa [Divisor.hodge_plus] using i.1))
    fun _ => On.compl (End.on_end_relation μ _ t (B.off c d)) (((B.disjoint c).mono_left le_sup_left).symm.union_right (d.mono_left (B.subset _)))

theorem kept_null (h : Kept B.ρ N fun _ => Data.sub C) (k : Kept B.ρ N fun _ => Data.sub Γ) (t : Algebraic Y μ.φ.pt T) (t' : Algebraic Y μ.φ.pt T') (d : Disjoint B.sites T.sites)
    (d' : Disjoint B.sites T'.sites) : Kept B.ρ N fun d => Data.sub (B.null μ c D D' C Γ T T' ψ γ d) :=
  have w := (B.kept_R c D).both (h.both (B.kept_R (!c) D'))
  (w.both (B.kept_sub_twigRelation μ c t d)).either ((w.both k).either (w.both (B.kept_sub_twigRelation μ _ t' d')))

end ScaledJetEmbedding

theorem eventually_absorb (A : ∀ c, Acting (S c) (q c) Y (Z c)) (μ : Mapping G Y) : ∀ᶠ V in atTop, ∃ b ≥ (1 : ℝ), ∀ (B : ScaledJetEmbedding A) (c) {D U x δ ψ} {M : Frame K G μ.P} {C Γ z' : _ → K.Sub Unit} {T : _ → Frame K G μ.P}
    {z : Cell G → _ → K.Sub Unit}, letI R d := (B.E c).R (B.div c D d); letI D' := B.div c (D + poles n (μ.Φ M.width)); letI R' d := (B.E c).R (D' d)
    (∀ k, n ≤ deg D k) → deg (D' fun _ => V + n) ≤ deg (B.H c) → M ∈ μ.var.frames → Set.Countable U → Disjoint B.sites M.sites → Disjoint U M.sites → Disjoint (B.E c).sites U →
    (B.E !c).sites ∪ (S !c)ᶜ ⊆ U → (∀ d ∈ window _ (V + n), On U (C d) ∧ On U (Γ d) ∧ Γ d ≤ C d ∧ Algebraic Y μ.φ.pt (T d) ∧ (T d).sites ⊆ U) →
    Kept B.ρ (V + n) (sub <| C ·) → (∀ γ, Kept B.ρ (V + n) (sub <| z γ ·)) → (∀ d ∈ window _ (V + n), R' d ⊓ Γ d ⊔ R' d ⊓ (B.E c).val μ.φ.pt (T d) ψ ⊓ C d ≤ z' d) →
    (∀ d ∈ window _ (V + n), ∀ᶠ γ : Cell G in G.thin, z γ d ≤ R d ⊓ M.space ⊓ C d ∧ z γ d ≤ R d ⊓ M.space ⊓ Γ d ⊔ R d ⊓ M.D (T d) ψ ⊔ (B.E c).packedFrameDiagonal μ.φ.pt (B.div c D d) M γ ∧
      exc (R d ⊓ M.space ⊓ C d) (z γ d) ≤ (exc (R' d ⊓ C d) (z' d) + δ) * (M.unit * γ.area)) → 0 < δ → B.Holds V (fun d => R' d ⊓ C d) z' x δ →
    ∀ᶠ γ : Cell G in G.thin, B.Holds V (fun d => R d ⊓ M.space ⊓ C d) (z γ) (M.unit * γ.area * x) (M.unit * γ.area * (b * δ)) := by
  filter_upwards [eventually_copies (K := K) n Bool (Bool × Fin 2) (Lifting.Scheme.bound n q)] with V ⟨b, one, copies⟩
  refine ⟨2 * b + 1, by linarith, fun B c D U x δ ψ M C Γ z' T z wide thick mem u off d' d other on kC kz null count pos h => ?_⟩
  obtain ⟨η, p, fine⟩ := Metric.eventually_nhds_iff.1 (((window _ (V + n)).eventually_all.2 fun d _ =>
    (Continuous.tendsto' (f := ((exc ((B.E c).R (B.div c (D + poles n (μ.Φ M.width)) d) ⊓ C d) (z' d) + δ) * ·)) (by fun_prop) 1 _ (mul_one _)).eventually_le_const (lt_add_of_pos_right _ pos)).and
    ((eventually_gt_nhds one_pos).and ((by fun_prop : ContinuousAt (fun t => b * (2 * δ) + |t * x - x|) 1).eventually_lt (g := (· * ((2 * b + 1) * δ))) (by fun_prop) (by simp; linarith))))
  obtain ⟨ε, e, lt, small⟩ := ((eventually_lt_nhds p).and (eventually_lt_nhds (half_pos pos))).exists_gt
  obtain ⟨t, q, near⟩ := ((window _ (V + n)).eventually_all.2 fun d _ => (T d).eventually_K_lower ψ e).exists_gt
  have inside {d} (h : d ∈ window (Bool × Fin 2) (V + n)) : B.k • curry d c ∈ window _ (B.k * (V + n)) := Nets.mem_window.2 fun _ => Nat.mul_le_mul_left _ (Nets.mem_window.1 h _)
  filter_upwards [(B.E c).thin_absorbs μ (A c).gauge (B.sub c) wide mem rfl (A c).countable u (fun s m => by
      have := Set.disjoint_right.1 (Set.disjoint_iUnion_left.1 off c) m; have := Set.disjoint_right.1 d' m; simp_all only [Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff]; tauto) d
    (W := B.k * (V + n)) (fun a m k => le_trans (by
      simpa [hodge, add_assoc] using le_add_of_nonneg_of_le (μ.nonneg (M.width_pos · |>.le) k) (Nat.cast_le.2 (Nets.mem_window.1 m k))) (thick k)) e,
    (window _ (V + n)).eventually_all.2 count, Cell.thin_inGraphs ψ q] with γ ⟨k, Θ, size, keeps, oΘ, absorbs⟩ count margin
  obtain ⟨ranks, ne, err⟩ := fine (size.trans_lt lt)
  have : NeZero k := ⟨by rintro rfl; simp at ne⟩
  have k₀ : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  obtain ⟨X, -, kX, -, eq, -⟩ := id h
  refine (copies (Θ := fun d => Θ (B.k • curry d c) ⊓ (C d).pow _ ⊔ ((z γ d).pow _).prod (z' d)) B.countable B.on_ρ (B.each_ρ ▸ B.shrinks Unit)
    (by simpa [Shrinks, each_sum] using B.shrinks (Unit ⊕ Unit)) ((((B.kept_R c D).both (B.kept_const (On.compl M.on_space off))).both kC).inf B.kept_ball) (kz γ)
    (((B.kept_sub c keeps fun a => On.mono (oΘ a) (Set.compl_subset_compl.2 other)).both (kC.pow _)).either fun e s m a w => ?_)
    (fun a w => have ⟨c, o, le, t, l⟩ := on a w; (absorbs _ (inside w)).iso d d' c o le t l margin (near a w) (by linarith) (count a w).1 (count a w).2.1
      ((eq a w).2.ge.trans ((core_le_span _).trans (eq a w).1.le)) (null a w) (by grw [Nat.card_fin, (count a w).2.2]; linarith [ranks a w]))
    (h.mono (y := x) (ε := 2 * δ) (by simp; linarith) fun _ _ => ⟨rfl, rfl⟩)).mono ?_ fun _ _ => ⟨rfl, rfl⟩
  · rw [RingHom.comp_apply, each_sum, each_unit]; simp only [sub.map_prod]; rw [act_prod]; gcongr; exact (kz γ).pow _ e s m a w
    rw [act_sub, ← (eq _ w).2, ← (eq _ (window_left w)).2, ← core_act]; exact sub_le_sub_iff_le.2 (kX e s m a w).within.core_le
  rw [sub_div' k₀.ne', abs_div, abs_of_pos k₀, ← mul_div_assoc, ← add_div, div_le_iff₀' k₀, mul_comm _ (k : ℝ)]; simpa only [mul_assoc] using err.le

end SteinbergForms.Crossing.Diagonal
