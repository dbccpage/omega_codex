import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.EndAbsorption
import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.PathPermutation
import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.ExternalProducts

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations Maass Filling Sections Finset Lifting Lifting.Nets Function
open RankTwoForms (ValuedField)
open RankTwoForms.ValuedField
open Lifting.Field (box mem_box boxMap boxMap_apply on_box)
open Filling.Divisor (hodge deg)

variable {K : Lin} [Tensor K] [ValuedField K] {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {U : Set Site}
set_option linter.unusedSectionVars false

theorem exists_reading_external_product (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (n W : ℕ) [NeZero n] : ∃ b > 0, ∀ᶠ V in .atTop,
    ∀ {A : Nets κ n} {S : ι → A.Parts} {ν} {F : Functional S ν W} (M : Piece K S) {Z} (s : M.R.Stable Z) {ρ : A.B →+* SideOperator K} {φ} {w z : _ → K.Sub Unit},
      F.IsLong → Z ≤ M.V → (∀ W, M.defect W = 0) → (∀ W, Piece.defect ⟨M.adic, s⟩ W = 0) → Shrinks S ρ → M.R.Commutes (plainRep ρ) φ M.V →
      (∀ a ∈ window κ (V + n), M.V a ⊓ (φ a).ker = ⊥ ∧ (φ a).image (M.V a) = w a ∧ (φ a).image (Z a) = z a) → letI x := M.number F - Piece.number ⟨M.adic, s⟩ F
      (∀ t δ, Holds F ρ V w z t δ → |x - t| ≤ b * δ) ∧ |x| ≤ W * ∑ a ∈ window κ (V + n), exc (w a) (z a) := by
  obtain ⟨U, c, pos, glue⟩ := exists_glue (K := K) ι κ n W
  refine ⟨c + 1, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop U, Filter.eventually_ge_atTop W] with V u big A S ν F M Z s ρ φ w z long le r r' small comm eq
  have count (a) (m : a ∈ window κ (V + n)) : z a ≤ w a ∧ exc (M.V a) (Z a) ≤ rk (w a) - rk (z a) := by
    obtain ⟨inj, e, f⟩ := eq a m
    rw [← e, ← f, excess_of_ge₂ (le a), Lin.Map.rk_image, excess_eq_rank_sub_rank_inf₂, inj]; exact ⟨Lin.Map.image_mono _ (le a), sub_le_sub (by simp) (Lin.Map.rk_image_le ..)⟩
  have sub {N} (l : N ≤ V) : window κ N ⊆ window κ (V + n) := fun _ m => mem_window.2 fun k => (mem_window.1 m k).trans (by omega)
  refine ⟨fun t δ ⟨X, θ, h, p, e, near, reg⟩ => le_of_mul_le_mul_left ?_ p, ?_⟩
  · have := glue M s h.stable p long le r r' small.small comm (fun a => by
        by_cases m : a ∈ window κ (V + n) <;> simp only [cap, m, ↓reduceIte]
        exacts [by simp only [e a m, (eq a m).2, le_rfl, and_self], by simp])
      fun a m => have m := sub u m; by simpa only [cap_eq m, freeRk, e a m, (eq a m).2, le_rfl, true_and] using (count a m).2
    grw [show A.defect U (plainCut h.stable p.le).mod ≤ _ from (A.defect_mono _ u).trans reg] at this
    nth_rw 1 [← abs_of_pos p]; grw [← abs_mul, mul_sub θ _ t, abs_sub_le _ (F (h.mod p).ranks), this, abs_sub_comm, near]; linarith
  obtain ⟨R, π, adic, c, -, k⟩ := Piece.exists_quot ⟨M.adic, s⟩
  let f : M.Hom ⟨adic, M.stable.image (c.mono le_top)⟩ := ⟨π, c.mono le_top, fun _ => le_rfl⟩
  have ker : f.kernel = ⟨M.adic, s⟩ := by simp only [Piece.Hom.kernel, f, (k _).1, inf_eq_right.2 (le _)]
  have reg {M : Piece K S} (h : ∀ W, M.defect W ≤ 0) : Piece.Regular (S := fun _ : Unit => S) ⊤ 1 fun _ => M := fun W => by
    simp only [(h W).antisymm (M.defect_nonneg W)]; exact Asymptotics.isLittleO_zero ..
  have zero {x : ℝ} (h : (fun _ : Unit => x) =o[⊤] (1 : Unit → ℝ)) : x = 0 := Asymptotics.isLittleO_const_const_iff.1 h
  have img (W) : f.image.defect W ≤ 0 := by simpa only [ker, r, r', add_zero] using (f.defect_le W).2.2
  have add := zero (Piece.number_add (fun _ => f) (fun _ => long) (reg fun W => by rw [ker, r']) (reg img))
  rw [← ker, show M.number F - f.kernel.number F = f.image.number F by linarith]
  grw [f.image.abs_number_le long, img, mul_zero, zero_add, ← sum_le_sum_of_subset_of_nonneg (sub big) fun _ _ _ => exc_nonneg .., Piece.size]
  gcongr with a m
  rw [excess_of_ge₂ (count a (sub big m)).1]
  exact ((Lin.Map.rk_image ..).trans (congrArg _ (k a).1)).trans_le (count a (sub big m)).2

theorem rk_inf_off {A B : K.Sub Unit} (a : On U A) (b : On Uᶜ B) : rk (A ⊓ B) = rk A * rk B := by
  simpa using Cycle.excess_prod₂ a (Class.bot _) b (Class.bot _) bot_le bot_le

def both (f : K.Map α Unit) (g : K.Map β Unit) : K.Map (α × β) Unit := (Lin.Map.ofMat (.pull fun _ => ((), ()))).comp (boxMap f g)

theorem both_apply (f : K.Map α Unit) (g : K.Map β Unit) (v) : both f g v = f fun p => g (fun q => v (p, q)) () := by ext; simp [both]

theorem image_both {f : K.Map α Unit} {g : K.Map β Unit} {X Y} (o : On U f.graph) (o' : On Uᶜ g.graph) (x : On U X) (y : On Uᶜ Y) (i : X ⊓ f.ker = ⊥) (j : Y ⊓ g.ker = ⊥) :
    box X Y ⊓ (both f g).ker = ⊥ ∧ (both f g).image (box X Y) = f.image X ⊓ g.image Y := by
  have mem {v} (m : v ∈ box X Y) := Field.apply_mem_off (v := curry v) x o' (mem_box.1 m).1 ()
  have inj : box X Y ⊓ (both f g).ker = ⊥ := bot_unique fun v ⟨m, z⟩ => by
    have a := Lin.Sub.mem_bot.1 (i.le ⟨mem m, by simpa [both_apply] using! z⟩)
    have b (p) := Lin.Sub.mem_bot.1 (j.le ⟨(mem_box.1 m).2 p, show _ ∈ g.ker by simpa using show g (fun q => v (p, q)) = 0 from funext fun _ => congrFun a p⟩)
    exact Lin.Sub.mem_bot.2 <| funext fun z => congrFun (b z.1) z.2
  have a := Class.HasMap.image o x; have b := Class.HasMap.image o' y
  refine ⟨inj, eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun v m => Lin.Map.mem_preimage.2 (both_apply f g v ▸ ⟨Lin.Map.mem_image.2 ⟨_, mem m, rfl⟩,
    Field.apply_mem_off (v := fun u p => g (fun q => v (p, q)) u) b (by rwa [compl_compl]) (fun p => Lin.Map.mem_image.2 ⟨_, (mem_box.1 m).2 p, rfl⟩) ()⟩)) ?_⟩
  rw [rk_inf_off a b]
  simp only [Lin.Map.rk_image, excess_eq_rank_sub_rank_inf₂, inj, i, j, rk_bot, sub_zero]
  rw [show box X Y = X.tens Y by ext; simp [mem_box], Tensor.rk_tens x y]

theorem image_inf_const {f : K.Map α Unit} {F X} {C : K.Sub Unit} (o : On U f.graph) (p : On U F) (inj : F ⊓ f.ker = ⊥) (le : X ≤ F) (c : On Uᶜ C) :
    f.image (X ⊓ C.pow _) = f.image X ⊓ C := by
  have e : f.image (F ⊓ C.pow _) = f.image F ⊓ C := (Cycle.image_inf_pow (On.indep_compl o c) (On.indep_compl p c)).trans (by ext; simp)
  refine le_antisymm (le_inf (f.image_mono inf_le_left) (by grw [le, e, inf_le_right])) fun _ ⟨a, b⟩ => ?_
  obtain ⟨y, m, eq⟩ := Lin.Map.mem_image.1 (e.ge ⟨f.image_mono le a, b⟩)
  obtain ⟨x, k, rfl⟩ := Lin.Map.mem_image.1 a
  obtain rfl := sub_eq_zero.1 (Lin.Sub.mem_bot.1 (inj.le (Lin.Sub.mem_inf.2 ⟨sub_mem (Lin.Sub.mem_inf.1 m).1 (le k), by simp [eq]⟩)))
  exact Lin.Map.mem_image.2 ⟨y, ⟨k, m.2⟩, rfl⟩

variable [SteinbergRankThree.Datum] [HasRationals K] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {G : DimGroup} {S : Bool → Set Site} {q : Bool → ℕ} [∀ c, NeZero (q c)] {Z : Bool → Y.Pt → Bool}
  {A : ∀ c, Acting (S c) (q c) Y (Z c)} {μ : Mapping G Y}

namespace ScaledJetEmbedding
variable (B : ScaledJetEmbedding A) (D : Bool → Filling.Divisor n)

theorem image_compl (c) : (B.E c).π '' (S c)ᶜ = (S c)ᶜ := (B.E c).image_eq (Set.disjoint_compl_right_iff_subset.2 (le_sup_left.trans (B.sub c)))

theorem image_sites_subset_compl_spare (c) : (B.E c).π '' (Y.sites ∪ (S c)ᶜ) ⊆ ((B.E true).spare ∪ (B.E false).spare)ᶜ := by
  rw [Set.image_union, B.image_compl]
  have a := ((B.E c).disjoint.mono_left (B.E c).auxiliary_le).union_left (Set.disjoint_compl_left_iff_subset.2 (le_sup_right.trans (B.sub c)))
  have b := (B.disjoint c).mono (Set.union_subset_union_left _ le_sup_left) (le_sup_of_le_left le_sup_right)
  cases c; exacts [(b.union_right a).subset_compl_right, (a.union_right b).subset_compl_right]

theorem on_emb (c D) : On (B.E c).sites ((perm (B.E c).π).onMap ((B.E c).emb D)).graph := by
  rw [← Hom.map_graph]; simpa only [Set.image_union, (B.E c).image_eq (B.E c).disjoint] using On.image ((B.E c).on_emb D) (B.E c).π

def emb := both ((perm (B.E true).π).onMap ((B.E true).emb (D true))) ((perm (B.E false).π).onMap ((B.E false).emb (D false)))

theorem image_emb (thick : ∀ c, deg (D c) ≤ deg (B.H c)) {X : ∀ c, K.Sub (Fin (Y.dim (D c)))} {T : Bool → Set Site} (le : ∀ c, X c ≤ Y.frame _) (lies : ∀ c, On (Y.sites ∪ T c) (X c))
    (off : ∀ c, Disjoint B.sites (T c)) (d : Disjoint (T true) (T false)) :
    letI V := box (perm (B.E true).π (X true)) (perm (B.E false).π (X false)) ⊓ ((B.E true).Q ⊓ (B.E false).Q).pow _
    V ⊓ (B.emb D).ker = ⊥ ∧ (B.emb D).image V = (B.E true).push (X true) ⊓ (B.E false).push (X false) := by
  have fix (c) : perm (B.E c).π (B.E c).Q = (B.E c).Q := On.fixed (B.E c).on_Q fun s m => (B.E c).fix s (Set.disjoint_right.1 (B.E c).disjoint m)
  have own (c) := Set.disjoint_union_left.1 (Set.disjoint_union_left.1 (Set.disjoint_iUnion_left.1 (off c) c)).1
  have o (c) : On ((B.E c).sites ∪ T c) (perm (B.E c).π (X c ⊓ (B.E c).Q.pow _)) := On.mono (On.image (Class.inf _ (On.inl (lies c)) (On.inr (Class.pow _ (B.E c).on_Q))) _) (by
    simp only [Set.image_union, (B.E c).image_eq (B.E c).disjoint, (B.E c).image_eq (own c).1]; exact (Set.union_right_comm ..).le)
  have inj (c) : perm (B.E c).π (X c ⊓ (B.E c).Q.pow _) ⊓ ((perm (B.E c).π).onMap ((B.E c).emb (D c))).ker = ⊥ := by
    simpa using congrArg (perm (B.E c).π ·) (bot_unique ((inf_le_inf_right _ (inf_le_inf_right _ (le c))).trans ((B.E c).emb_inj (thick c)).le))
  have far := ((B.apart.mono le_sup_left le_sup_left).union_right (B.off true (off false))).union_left ((B.off false (off true)).symm.union_right d)
  have := image_both (On.inl (B.on_emb true _)) (On.compl (On.inl (B.on_emb false _)) far) (o true) (On.compl (o false) far) (inj _) (inj _)
  simp only [← Hom.map_image, fun c => (B.E c).emb_inf (On.mono (lies c) (Set.union_subset (B.E c).sites_subset_compl_spare (own c).2.subset_compl_left))] at this
  have e : box (perm (B.E true).π (X true)) (perm (B.E false).π (X false)) ⊓ ((B.E true).Q ⊓ (B.E false).Q).pow _ =
      box (perm (B.E true).π (X true ⊓ (B.E true).Q.pow _)) (perm (B.E false).π (X false ⊓ (B.E false).Q.pow _)) := by
    simp only [Hom.map_inf, Lax.map_pow, fix]; ext v; simp only [Lin.Sub.mem_inf, mem_box, Lin.Sub.mem_pow, Prod.forall, forall_and]
    exact and_and_and_comm.trans (and_congr_left' (and_congr_right' forall_comm))
  exact e ▸ this

variable {D} {ample : ∀ c, (D c).Ample} (R : Field.Frames.Box fun c => ((A c).frames (ample c)).moved (B.E c).π)

theorem on_act {a b s} (m : s ∈ (Scheme.prod (A · |>.scheme)).hom a b) : On ((B.E true).spare ∪ (B.E false).spare)ᶜ (R.rep.act a b s).graph := by
  refine Field.induction_pure true m ?_ (fun s t h k x y => R.rep.act_add h k ▸ Class.HasMap.add x y) fun s h => ?_
  · rw [show R.rep.act a b 0 = 0 by simpa using R.rep.act_add (a := a) (b := b) (zero_mem _) (zero_mem _)]; exact Class.HasMap.zero
  have o (c) := On.mono ((((A c).frames (ample c)).moved (B.E c).π).lies (h c)) (B.image_sites_subset_compl_spare c)
  convert Field.on_boxMap (o true) (o false)
  exact Lin.Map.ext fun v => funext fun z => (R.act_pure h v z.1 z.2).trans (boxMap_apply ..).symm

theorem emb_act {a b s} (m : s ∈ (Nets.pi B.factor).hom a b) (v) : B.emb (fun c => B.div c (D c) b) (R.rep.act (B.k • a) (B.k • b) ((Scheme.prodHom B.k (A · |>.scheme)).φ s) v) =
    B.ρ s (B.emb (fun c => B.div c (D c) a) v) := by
  have add {s t} (h : s ∈ (Nets.pi B.factor).hom a b) (k : t ∈ (Nets.pi B.factor).hom a b) :=
    R.rep.act_add (a := B.k • a) (b := B.k • b) ((Scheme.prodHom B.k (A · |>.scheme)).mem_hom' h) ((Scheme.prodHom B.k (A · |>.scheme)).mem_hom' k)
  refine Field.induction_pure true m ?_ (fun s t h k x y => ?_) fun s h => ?_
  · have : R.rep.act (B.k • a) (B.k • b) 0 = 0 := by simpa using add (zero_mem _) (zero_mem _)
    rw [map_zero, this, map_zero]; exact map_zero (B.emb _)
  · rw [map_add, add h k, map_add]; exact (map_add (B.emb _) ..).trans (congrArg₂ (· + ·) x y)
  have mem (c) : (A c).scheme.scaleNetsHom B.k (s c) ∈ (A c).scheme.nets.hom (B.k • curry a c) (B.k • curry b c) := by
    obtain z | ⟨d, e, m⟩ := Forms.hom_cases (h c); rw [z, map_zero]; exact zero_mem _
    rw [← e, smul_add]; exact Forms.mem_hom ((Scheme.sec_scale B.k _ d).le m)
  have comm (c v) := congr($((Hom.onMap_comp ..).symm.trans ((B.E c).action_emb (A c).gauge (B.sub c) (mem c) (D c))) v)
  have own := On.mono ((((A true).frames (ample true)).moved (B.E true).π).lies (mem true)) (T := (B.E true).sites ∪ (S true)ᶜ) (by
    dsimp only; rw [Set.image_union, B.image_compl]; exact Set.union_subset_union_left _ le_sup_left)
  rw [Scheme.prodHom_pure, B.ρ_pure true]
  refine (both_apply ..).trans (.trans ?_ (congrArg (⇑(B.action true (s true) * B.action false (s false))) (both_apply ..).symm))
  refine .trans (congrArg _ (funext fun p => (congrArg (fun x => (perm _).onMap _ x ()) (funext (R.act_pure (a := B.k • a) (b := B.k • b) mem v p))).trans
    (Field.apply_comm own (On.compl (On.inl (B.on_emb false _)) B.apart) _ p ()).symm)) ((comm true _).trans (congrArg (B.action true (s true)) (funext fun u => ?_)))
  exact .trans (congrArg (fun x => (perm _).onMap _ x u) (funext fun p => congrFun (comm false _) ()))
    (Field.apply_comm (On.inl (B.on_emb true _)) (On.compl (B.on_action false (s false)) B.apart) _ u ())

abbrev ratio : ℝ := B.k ^ (2 * (n - 1)) * (rk (B.E true).Q * rk (B.E false).Q)

theorem ratio_pos : 0 < B.ratio := mul_pos (pow_pos (Nat.cast_pos.2 B.pos.pos) _) (mul_pos (End.rk_Q_pos _) (End.rk_Q_pos _))

theorem unpack (D : Bool → Filling.Divisor n) {T : Bool → Frame K G μ.P} (α : Bool → Cell G) {C Γ} (mem : ∀ c, T c ∈ μ.var.frames) (off : ∀ c, Disjoint B.sites (T c).sites)
    (oC : On B.sitesᶜ C) (oΓ : On B.sitesᶜ Γ) (le : Γ ≤ C) : letI F (c) := perm (B.E c).π (Y.frame (D c)); letI N (c) := perm (B.E c).π (Cover.mixed Y μ.φ.pt (D c) (T c) (α c))
    letI V := box (F true) (F false) ⊓ Lin.Sub.pow _ C; letI Z := box (F true) (F false) ⊓ Γ.pow _ ⊔ (box (N true) (F false) ⊓ C.pow _ ⊔ box (F true) (N false) ⊓ C.pow _)
    letI Q := ((B.E true).Q ⊓ (B.E false).Q).pow (Fin (Y.dim (D true)) × Fin (Y.dim (D false))); letI w := (B.E true).R (D true) ⊓ (C ⊓ (B.E false).R (D false))
    On ((B.E true).spare ∪ (B.E false).spare)ᶜ V ∧ On ((B.E true).spare ∪ (B.E false).spare)ᶜ Z ∧ Z ≤ V ∧ ((∀ c, deg (D c) ≤ deg (B.H c)) →
      V ⊓ Q ⊓ (B.emb D).ker = ⊥ ∧ (B.emb D).image (V ⊓ Q) = w ∧ (B.emb D).image (Z ⊓ Q) =
        w ⊓ (B.E true).packedFrameDiagonal μ.φ.pt (D true) (T true) (α true) ⊔ (w ⊓ Γ ⊔ w ⊓ (B.E false).packedFrameDiagonal μ.φ.pt (D false) (T false) (α false))) := by
  have sub : (B.E true).spare ∪ (B.E false).spare ⊆ B.sites := Set.union_subset (fun _ m => B.subset true (.inl (.inr m))) fun _ m => B.subset false (.inl (.inr m))
  have home (c) : (B.E c).home ⊆ B.sites := fun _ m => Set.mem_iUnion_of_mem c (.inl (.inl m))
  have oF (c) : On Y.sites (Y.frame (D c)) := Y.on_frame _
  have alg (c) := μ.framed.algebraic (μ.var.subset (mem c))
  have oN (c) := (alg c).on_mixed ((off c).mono_left ((B.E c).le.trans (home c))) (D c) (α c)
  have lN (c) := ((alg c).mixed_le ((off c).mono_left ((B.E c).le.trans (home c))) (D c) (α c)).trans inf_le_left
  have away (c) {X : K.Sub (Fin (Y.dim (D c)))} (o : On (Y.sites ∪ (T c).sites) X) : On ((B.E true).spare ∪ (B.E false).spare)ᶜ (perm (B.E c).π X) := On.mono (On.image o _) (by
    rw [Set.image_union, (B.E c).image_eq ((off c).mono_left (home c))]
    exact Set.union_subset ((Set.image_mono le_sup_left).trans (B.image_sites_subset_compl_spare c)) ((off c).mono_left sub).subset_compl_left)
  have lies {X X'} {C : K.Sub Unit} (x : On _ X) (y : On _ X') (c : On B.sitesᶜ C) :=
    Class.inf _ (on_box (away true x) (away false y)) (Class.pow _ (On.mono c (Set.compl_subset_compl.2 sub)))
  have o₁ := lies (On.inl (oF _)) (On.inl (oF _)) oΓ; have o₂ := lies (oN _) (On.inl (oF _)) oC; have o₃ := lies (On.inl (oF _)) (oN _) oC
  have mono {i j} {X Z : K.Sub (Fin i)} {X' Z' : K.Sub (Fin j)} (a : X ≤ Z) (b : X' ≤ Z') (π π') : box (perm π X) (perm π' X') ≤ box (perm π Z) (perm π' Z') :=
    fun _ m => mem_box.2 ((mem_box.1 m).imp ((perm π).mono a <| · ·) ((perm π').mono b <| · ·))
  refine ⟨lies (On.inl (oF _)) (On.inl (oF _)) oC, Class.sup _ o₁ (Class.sup _ o₂ o₃),
    sup_le (by grw [le]) (sup_le (inf_le_inf_right _ (mono (lN _) le_rfl ..)) (inf_le_inf_right _ (mono le_rfl (lN _) ..))), fun fat => ?_⟩
  have oQ : On ((B.E true).spare ∪ (B.E false).spare) (((B.E true).Q ⊓ (B.E false).Q).pow (Fin (Y.dim (D true)) × Fin (Y.dim (D false)))) :=
    Class.pow _ (Class.inf _ (On.inl (End.on_Q _)) (On.inr (End.on_Q _)))
  obtain ⟨inj, top⟩ := B.image_emb D fat (T := fun _ => ∅) (fun _ => le_rfl) (fun _ => On.inl (oF _)) (by simp) (by simp)
  have left := (B.image_emb D fat (X := Bool.rec (Y.frame _) (Cover.mixed Y μ.φ.pt _ (T true) (α true))) (T := (cond · (T true).sites ∅)) (Bool.rec le_rfl (lN true))
    (Bool.rec (On.inl (oF _)) (oN _)) (Bool.rec (Set.disjoint_empty _) (off _)) (Set.disjoint_empty _)).2
  have right := (B.image_emb D fat (X := Bool.rec (Cover.mixed Y μ.φ.pt _ (T false) (α false)) (Y.frame _)) (T := (cond · ∅ (T false).sites)) (Bool.rec (lN false) le_rfl)
    (Bool.rec (oN _) (On.inl (oF _))) (Bool.rec (off _) (Set.disjoint_empty _)) (Set.empty_disjoint _)).2
  have own (c) : On B.sites (perm (B.E c).π (Y.frame (D c))) := On.mono (On.image (oF c) _) ((B.E c).auxiliary_le.trans (home c))
  have key {X C} := image_inf_const (f := B.emb D) (X := X) (C := C) (Class.HasMap.comp (.ofMat _) (Field.on_boxMap (On.mono (B.on_emb true _) (le_sup_left.trans (B.subset _)))
    (On.mono (B.on_emb false _) (le_sup_left.trans (B.subset _))))) (Class.inf _ (on_box (own _) (own _)) (On.mono oQ sub)) inj
  have spread {X X' : K.Sub (Fin (Y.dim (D true)) × Fin (Y.dim (D false)))} (x : On ((B.E true).spare ∪ (B.E false).spare)ᶜ X) (y : On ((B.E true).spare ∪ (B.E false).spare)ᶜ X') :
      letI Q := ((B.E true).Q ⊓ (B.E false).Q).pow (Fin (Y.dim (D true)) × Fin (Y.dim (D false))); (X ⊔ X') ⊓ Q = X ⊓ Q ⊔ X' ⊓ Q :=
    have o := (On _).inf (On.inl (B.E true).on_Q) (On.inr (B.E false).on_Q)
    GaussianFoundations.sup_inf_pow (On.indep_compl o x).symm (On.indep_compl o y).symm
  have tie (c) := inf_eq_right.2 (((B.E c).packedFrameDiagonal_le (D := D c) (ψ := α c) (alg c) (B.off c (off c))).trans inf_le_left)
  have fix (c) : (T c).move (B.E c).π⁻¹ = T c := Frame.move_eq_self _ fun s m =>
    Equiv.Perm.inv_eq_iff_eq.2 ((B.E c).fix s fun k => Set.disjoint_left.1 (off c) (home c k) m).symm
  dsimp only at left right
  rw [spread o₁ (Class.sup _ o₂ o₃), spread o₂ o₃, Lin.Map.image_sup, Lin.Map.image_sup]
  simp only [inf_right_comm _ (Lin.Sub.pow _ C) (Lin.Sub.pow _ (_ ⊓ _)), inf_right_comm _ (Lin.Sub.pow _ Γ) (Lin.Sub.pow _ (_ ⊓ _))]
  rw [key le_rfl oC, key le_rfl oΓ, key (inf_le_inf_right _ (mono (lN _) le_rfl ..)) oC, key (inf_le_inf_right _ (mono le_rfl (lN _) ..)) oC, top, left, right]
  refine ⟨bot_unique ((inf_le_inf_right _ inf_le_left).trans inj.le), ?_⟩
  simp only [End.push_frame, End.packedFrameDiagonal, fix] at tie ⊢
  refine ⟨by ac_rfl, ?_⟩
  conv_lhs => rw [← tie true, ← tie false, ← inf_eq_right.2 le]
  ac_rfl

theorem exists_piece {V} (s : R.rep.Stable V) (o : ∀ d, On ((B.E true).spare ∪ (B.E false).spare)ᶜ (V d)) (r : ∀ W, Piece.defect ⟨R.adic, s⟩ W = 0) :
    letI M := Piece.scale B.k ⟨R.adic, s⟩; ∃ t : M.R.Stable fun d => M.V d ⊓ ((B.E true).Q ⊓ (B.E false).Q).pow _,
      (∀ W, Piece.defect ⟨M.adic, t⟩ W = 0) ∧ Piece.number ⟨M.adic, t⟩ (Scheme.number B.cut) = B.ratio * Piece.number ⟨R.adic, s⟩ (Scheme.number _) := by
  obtain ⟨a, b⟩ := times_spec (m := (B.E true).Q ⊓ (B.E false).Q) (Piece.scale B.k ⟨R.adic, s⟩)
    ((compl_compl ((B.E true).spare ∪ (B.E false).spare)).symm ▸ Class.inf _ (On.inl (End.on_Q _)) (On.inr (End.on_Q _)))
      (fun m => B.on_act R ((Scheme.prodHom B.k _).mem_hom' m)) (fun _ => o _) (Piece.defect_res _ _ _ r)
        (W := (fun {ν W} (_ : Functional (Scheme.parts B.cut) ν W) => W) (Scheme.number _))
  refine ⟨_, a, (b (Scheme.isLong_number B.cut)).trans ?_⟩
  rw [Piece.number_scale _ _ r, rk_inf_off (B.E true).on_Q (On.compl (B.E false).on_Q (B.apart.mono (le_sup_of_le_left le_sup_right) (le_sup_of_le_left le_sup_right)))]
  ring

end ScaledJetEmbedding

set_option maxHeartbeats 400000 in
variable (A μ) in
theorem exists_unpacks : ∃ b > 0, ∃ W : ℕ, ∀ᶠ V in .atTop, ∀ (B : ScaledJetEmbedding A) {π : Bool → _} {D : Bool → Filling.Divisor n} {ample : ∀ c, (D c).Ample}
    (R : Field.Frames.Box fun c => ((A c).frames (ample c)).moved (π c)) {T : Bool → Frame K G μ.P} {α : Bool → Cell G} {C Γ x y} {𝒰 : Ultrafilter ℕ},
    letI F (c d) := perm (π c) (Y.frame (D c + hodge n (curry d c))); letI N (c d) := perm (π c) (Cover.mixed Y μ.φ.pt (D c + hodge n (curry d c)) (T c) (α c))
    letI w := B.whole true (D true) (D false) C; letI z := B.null μ true (D true) (D false) C Γ (T true) (T false) (α true) (α false)
    (∀ c, (B.E c).π = π c ∧ deg (B.div c (D c) fun _ => V + n) ≤ deg (B.H c) ∧ T c ∈ μ.var.frames ∧ Disjoint B.sites (T c).sites) → On B.sitesᶜ C → On B.sitesᶜ Γ → Γ ≤ C →
    R.Tends (𝒰 : Filter ℕ) (fun d => box (F true d) (F false d) ⊓ C.pow _) x →
    R.Tends (𝒰 : Filter ℕ) (fun d => box (F true d) (F false d) ⊓ Γ.pow _ ⊔ (box (N true d) (F false d) ⊓ C.pow _ ⊔ box (F true d) (N false d) ⊓ C.pow _)) y →
      (∀ t δ, B.Holds V w z t δ → |B.ratio * (x - y) - t| ≤ b * δ) ∧ |B.ratio * (x - y)| ≤ W * ∑ d ∈ window _ (V + n), exc (w d) (z d) := by
  obtain ⟨b, pos, h⟩ := (fun {ν W} (_ : Functional (Scheme.parts (A · |>.cut)) ν W) => exists_reading_external_product (K := K) Bool (Bool × Fin 2) n W) (Scheme.number _)
  refine ⟨b, pos, (fun {ν W} (_ : Functional (Scheme.parts (A · |>.cut)) ν W) => W) (Scheme.number _), h.mono ?_⟩
  rintro V h B π D ample R T α C Γ x y 𝒰 k oC oΓ le ⟨s, r, a⟩ ⟨t, r', a'⟩
  choose eq thick mem off using k
  obtain rfl := funext eq
  choose o o' le spec using fun d : Bool × Fin 2 → ℕ => B.unpack (fun c => D c + hodge n (curry d c)) α mem off oC oΓ le
  obtain ⟨s', reg, num⟩ := B.exists_piece R s o (tendsto_const_nhds_iff.1 <| r ·)
  obtain ⟨t', reg', num'⟩ := B.exists_piece R t o' (tendsto_const_nhds_iff.1 <| r' ·)
  rw [← tendsto_const_nhds_iff.1 a, ← tendsto_const_nhds_iff.1 a', mul_sub, ← num, ← num']
  exact h (φ := fun d => B.emb fun c => B.div c (D c) d) (ρ := B.ρ) ⟨_, s'⟩ t' (Scheme.isLong_number B.cut) (fun d => inf_le_inf_right _ (le _)) reg reg'
    (B.each_ρ ▸ B.shrinks Unit) (fun _ _ _ _ m _ => B.emb_act R m _) fun d m => spec (B.k • d) fun c => (Divisor.deg_le (B.div_mono c (D c) m)).trans (thick c)

end SteinbergForms.Crossing.Diagonal
