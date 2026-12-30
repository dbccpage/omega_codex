import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.RegularFrames

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Finset Filter Topology Filling Cover Lin.Sub
open RankTwoForms.ValuedField hiding Lies Apart
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg hodge poles)
open Sections (Mapping Merging)
open Lengths (value Reads)
open Lifting (Nets)
open Lifting.Nets (window Functional)
open Lin.Map (image_le_iff)
open Reduction.ValuationRanks.Valuations (diag_apply apply_diag)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} {U S : Set Site} {α β ι κ : Type} [Finite α] [Finite β] {ε : ℝ}
set_option linter.unusedSectionVars false

abbrev each (α : Type) [Finite α] : SideOperator K →+* K.Map α α := Reduction.ValuationRanks.Valuations.diag α

@[simp] theorem each_unit (u : SideOperator K) : each Unit u = u := by ext; simp [diag_apply]

theorem each_sum (u : SideOperator K) : each (α ⊕ β) u = (each α u).prod (each β u) := by ext _ (_ | _) <;> simp [diag_apply]

theorem each_le {u : SideOperator K} {X : K.Sub α} (o : On U X) (h : (On Uᶜ).HasMap u) : (each α u).image X ≤ X := by
  simpa using (Sections.image_diag (X := ⊤) o h (Class.top _)).trans_le inf_le_left

theorem rel_image {γ δ : Type} [Finite γ] [Finite δ] {f : K.Map α γ} {g : K.Map β δ} {Θ x y} : ((f.prod g).image Θ).Rel x y ↔ ∃ u v, Θ.Rel u v ∧ f u = x ∧ g v = y := by
  rw [Lin.Sub.Rel, Lin.Map.mem_image, (Equiv.sumArrowEquivProdArrow ..).symm.surjective.exists]; simp [Equiv.sumArrowEquivProdArrow, Lin.Sub.Rel, Sum.elim_eq_iff]

theorem map_image {γ δ : Type} [Finite γ] [Finite δ] (f : K.Map α γ) (g : K.Map β δ) (Θ) :
    ((f.prod g).image Θ).map .fst = f.image (Θ.map .fst) ∧ ((f.prod g).image Θ).map .snd = g.image (Θ.map .snd) := by
  constructor <;> ext <;> simp only [mem_map_fst, mem_map_snd, rel_image, Lin.Map.mem_image] <;> grind

set_option maxHeartbeats 400000 in
variable (ι κ n) in
theorem eventually_copies [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [NeZero n] (W : ℕ) : ∀ᶠ V in atTop, ∃ c ≥ 1, ∀ {A : Nets κ n} {S : ι → A.Parts} {ν}
    {F : Functional S ν W} {ρ : A.B →+* SideOperator K} {w z w' z' : _ → K.Sub Unit} {k : ℕ} [NeZero k] {Θ : _ → K.Sub (Fin k ⊕ Unit)} {x δ} {U : Set Site}, U.Countable → (∀ s, (On U).HasMap (ρ s)) →
    Shrinks S ρ → Shrinks S (twice.comp ρ) → Kept ρ (V + n) (lat <| w ·) → Kept ρ (V + n) (sub <| z ·) → Kept ((each _).comp ρ) (V + n) (sub <| Θ ·) →
    (∀ a ∈ window κ (V + n), Iso δ ((w a).pow _) ((z a).pow _) (w' a) (z' a) (Θ a)) → Holds F ρ V w' z' x δ → Holds F ρ V w z (x / k) (c * (δ / k)) := by
  filter_upwards [eventually_holds (K := K) ι κ n W] with V ⟨c, one, step⟩
  refine ⟨c, one, fun {A S ν F ρ w z w' z' k _ Θ x δ U} u on s s' kw kz kΘ iso h => ?_⟩
  obtain ⟨U', u', times⟩ := h.times u on
  obtain ⟨T₁, t₁, o₁⟩ := exists_on_family Θ
  obtain ⟨T₂, t₂, o₂⟩ := exists_on_family fun p : Fin 4 × _ => ![w, z, w', z'] p.1 p.2
  obtain ⟨T, t, on, le, o₁, o₂⟩ : ∃ T : Set Site, T.Countable ∧ (∀ s, (On T).HasMap (ρ s)) ∧ Tᶜ ⊆ U'ᶜ ∧ (∀ a, On T (Θ a)) ∧ ∀ i a, On T (![w, z, w', z'] i a) :=
    ⟨_, (u.union u').union (t₁.union t₂), fun _ => On.inl (On.inl (on _)), by grind, fun _ => On.inr (On.inl (o₁ _)), fun i a => On.inr (On.inr (o₂ (i, a)))⟩
  obtain ⟨P⟩ := FilledFibreForms.nonempty_packing (K := K) (ι := Fin k) t
  obtain ⟨f, e₁, e₂, -⟩ := exists_unpack P
  have r (x : ℝ) : rk (Bop.val P.q).range * x = x / k := by rw [div_eq_inv_mul]; congr 1; exact eq_inv_of_mul_eq_one_right (by simpa using! P.rank_q)
  have q {X} (o : On T X) : (Bop.val P.q).image X = X ⊓ (Bop.val P.q).range := by simpa using Sections.image_diag (X := ⊤) o P.on_q (Class.top _)
  have p {X} (o : On T X) : (packMap P).image (X.pow _) = X := by
    have t : (packMap P).image ⊤ = ⊤ := top_unique (by grw [← le_top (a := f.image ⊤), ← Lin.Map.image_comp, e₁]; simp)
    simpa [t] using Twigs.image_inf_pow (B := ⊤) (On.indep_compl o (on_packMap P)).symm .top_left
  refine step (Θ := (((packMap P).prod (Bop.val P.q)).image <| Θ ·)) s s' kw kz (fun d s m a l => ?_) (fun a m => ?_) (r x ▸ r δ ▸ times _ (On.mono (on_range P.on_q) le))
  · have e : (twice (ρ s)).comp ((packMap P).prod (Bop.val P.q)) = ((packMap P).prod (Bop.val P.q)).comp (each _ (ρ s)) := Lin.Map.ext fun x => by
      rw [Lin.Map.comp_apply, Lin.Map.comp_apply, apply_diag (On.indep_compl (on s) ((on_packMap P).prod P.on_q)).symm, ← each, each_sum, each_unit]; rfl
    beta_reduce; rw [← act_sub, ← act_sub, ← act_comp]; erw [e]; rw [act_comp]; exact act_mono _ (kΘ d s m a l)
  have i := iso a m
  have a₀ : _ = w a := p (o₂ 0 a); have a₁ : _ = z a := p (o₂ 1 a)
  beta_reduce; rw [← q (X := w' a) (o₂ 2 a), ← q (X := z' a) (o₂ 3 a)]
  have scale {X Z} (x : On T X) (z : On T Z) : exc ((Bop.val P.q).image X) ((Bop.val P.q).image Z) = exc X Z / k := by
    rw [q x, q z, ← r, mul_comm]; simpa using excess_inf_pow₃ (On.indep_compl x (on_range P.on_q)) (On.indep_compl z (on_range P.on_q))
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  refine ⟨by grw [← i.ge, Lin.Map.image_prod]; erw [a₁], by grw [i.le, Lin.Map.image_prod]; erw [a₀], ?_, ?_, ?_⟩
  · rw [(map_image ..).2, scale (X := w' a) (o₂ 2 a) ((On T).map (o₁ a))]; exact div_lt_div_of_pos_right i.onto pos
  · grw [← i.fn, ← scale (Z := z' a) ((On T).relImage (o₁ a) (Class.bot _)) (o₂ 3 a)]
    refine excess_mono₃ (fun y h => ?_) le_rfl
    obtain ⟨_, e, h⟩ := mem_relImage.1 h; obtain ⟨x, y, r, rfl, rfl⟩ := rel_image.1 h; rw [Lin.Sub.mem_bot] at e
    have := each_le (o₁ a) P.on_q (Lin.Map.mem_image.2 ⟨_, r, rfl⟩)
    rw [each_sum, each_unit, each, ← e₂] at this
    exact Lin.Map.mem_image.2 ⟨Bop.val P.q y, by simpa [e, Lin.Sub.Rel] using this, by simpa using congr(Bop.val $P.q_q y)⟩
  rw [scale (X := w' a) (Z := z' a) (o₂ 2 a) (o₂ 3 a), ← add_div, le_div_iff₀' pos]
  simpa [Twigs.excess_pow₄] using i.count

variable [n.AtLeastTwo] {Y : Fibre n K} {H D D' : Filling.Divisor n} {G : DimGroup} (μ : Mapping G Y) {Z : Y.Pt → Bool} (A : Gauge Y Z S) {M T : Frame K G μ.P}

theorem exists_generation (wide : ∀ k, n ≤ deg D k) (a) :
    ∃ c : ℕ, ∀ V, (A.rep D).Stable V → exc (Y.frame (D + hodge n a)) (V a) ≤ c * exc (Y.frame (D + hodge n 0)) (V 0) := by
  induction a using WellFoundedLT.induction with | _ a ih
  obtain rfl | h := eq_or_ne a 0; · exact ⟨1, by simp⟩
  obtain ⟨k, h⟩ := Function.ne_iff.1 h
  obtain ⟨b, e⟩ := le_iff_exists_add'.1 (show Pi.single k 1 ≤ a from fun j => by by_cases j = k <;> simp_all [Nat.one_le_iff_ne_zero])
  obtain ⟨c, h⟩ := ih b (by simp [e])
  refine ⟨n * c, fun V s => ?_⟩
  grw [Sections.frame_le A wide e, Twigs.excess_finsetSup_le₂, sum_le_card_nsmul _ _ _ fun i _ => le_trans ?_ (h V s)]; · simp [mul_assoc]
  grw [← s.image_le (a := b) (b := a) (s := A.A.x k i) (e ▸ A.A.grid.x_mem b k i), Lin.Map.excess_image_le₄]

theorem thin_merging (ample : D.Ample) (mem : M ∈ μ.var.frames) (eq : D' = D + poles n (μ.Φ M.width)) (u : U.Countable) (d : Disjoint M.sites (Y.sites ∪ U)) (d' : Disjoint Y.sites U)
    {s W} (all : ∀ a ∈ window (Fin 2) W, D' + hodge n a ∈ s) (p : 0 < ε) :
    ∀ᶠ γ : Cell G in G.thin, ∃ m : Merging U Y D D' s M.space (value Y fun y => M.K (μ.φ.pt y) γ) W ε, dist (m.k * (M.unit * γ.area)) 1 ≤ ε := by
  have amp (a) : (D + hodge n a).Ample := fun k => (ample k).trans_le (by simp [hodge])
  have off := (d.mono_right le_sup_left).symm
  have alg := μ.framed.algebraic (μ.var.subset mem)
  obtain ⟨δ, z, le, fine⟩ := ((eventually_le_nhds p).and ((window (Fin 2) W).eventually_all.2 fun a _ =>
    (Continuous.tendsto' (f := fun δ => (rk (Y.frame (D' + hodge n a)) + δ) * (1 + δ)) (by fun_prop) 0 _ (by simp)).eventually_le_const
      (lt_add_of_pos_right (rk (Y.frame (D' + hodge n a))) p))).exists_gt
  have small (a) : ∀ᶠ γ : Cell G in G.thin, exc (Sections.top Y D M.space a) (mixed Y μ.φ.pt _ M γ) ≤ (rk (Y.frame (D' + hodge n a)) + δ) * (M.unit * γ.area) := by
    have t := (Continuous.tendsto (f := fun w => μ.framed.degree * G.vol (μ.framed.width (deg (D + hodge n a)) + M.width + μ.V.bound • w)) (by fun_prop) 0).comp (Cell.tendsto_peak_thin (G := G))
    rw [smul_zero, add_zero, ← μ.width_add, ← eq, ← μ.framed.rk_frame (D := D' + hodge n a) fun k =>
      (amp a k).trans_le (by simpa [eq] using μ.nonneg (M.width_pos · |>.le) k)] at t
    filter_upwards [t.eventually_le_const (lt_add_of_pos_right _ z), μ.framed.thin_fits (amp a), μ.V.full.thin_fits (μ.V.subset_full (μ.var.subset mem))] with γ h x y
    rw [show μ.framed.width (deg (D' + hodge n a)) = _ from eq ▸ μ.width_add _ a] at h
    exact (μ.framed.excess_mixed_mem_volume_interval alg off x y).2.trans (mul_le_mul_of_nonneg_right h (mul_nonneg M.unit_pos.le γ.area_nonneg))
  obtain ⟨𝒜, h⟩ := μ.var.exists_isForms Nat.hyperfilter_le_atTop
  obtain ⟨_, η, merges⟩ := (μ.pulls h).eventually_merges s (amp 0) mem u d d' z
  filter_upwards [merges, (window (Fin 2) W).eventually_all.2 fun a _ => small a] with γ ⟨k, Δ, size, m, onto⟩ small
  rw [← (μ.φ.reads_K mem off γ).value_eq] at m
  refine ⟨⟨k, Δ, { m with rk_le l := by grw [m.rk_le l, le], exc_le a b := (m.exc_le a b).trans le, le_exc a b _ l := by grw [m.le_exc a b l, le] },
    ⟨On.mono M.on_space (by grind), On.mono ((alg.reads off γ).on M.countable fun _ => M.on_K ..) (by grind)⟩, ?_, fun {a} i => ?_⟩, size.le.trans le⟩
  · have o := On.compl M.on_space off
    rw [Twigs.image_inf_pow (On.indep_compl (Lengths.on_sites_testObject ..) o) (On.indep_compl (Y.on_frame _) o), Sections.image_probe_frame_eq_range, eq, add_right_comm]
    exact (onto _ (Lengths.on_probed ..) ((excess_self₃ _).trans_le η.le)).trans le
  have size := sub_le_iff_le_add'.1 ((le_abs_self _).trans size.le)
  have := rk_nonneg (Y.frame (D' + hodge n a))
  grw [excess_mono₃ le_rfl (image_le_iff.1 ((alg.reads off γ).image_sections s)), small a i, mul_left_comm, size, fine a i, Lengths.rk_probed (all a i)]

namespace End
variable (E : End Y H) (sub : E.home ∪ E.spare ⊆ S)

structure Absorbs (E : End Y H) (U : Set Site) (D D' : Filling.Divisor n) (M : Frame K G μ.P) (γ : Cell G) (ε : ℝ) (Θ : K.Sub (α ⊕ Unit)) : Prop where
  on : On Uᶜ Θ
  le : Θ ≤ ((E.R D ⊓ M.space).pow α).prod (E.R D')
  onto : exc (E.R D') (Θ.map .snd) ≤ ε
  rest : ∃ N, On Uᶜ N ∧ E.packedFrameDiagonal μ.φ.pt D M γ ≤ N ∧ exc ((E.R D ⊓ M.space).pow α) (Θ.map .fst ⊔ N.pow α) ≤ ε ∧
    ∀ {T ψ φ}, Algebraic Y μ.φ.pt T → T.sites ⊆ U → InGraphs ψ γ φ → exc (Θ.relImage ((N ⊔ E.R D ⊓ M.D T ψ).pow α)) (E.val μ.φ.pt T φ) ≤ ε

theorem emb_each (x) : E.emb D (each _ (Bop.val E.P.q) x) = E.emb D x := by
  obtain ⟨f, a, b, -⟩ := E.exists_unpack
  rw [Lin.Map.comp_apply, apply_diag (On.indep_compl E.on_q (On.mono (Y.gauss.on_jet D H) E.sites_subset_compl_spare)).symm, ← b, ← Lin.Map.comp_apply, ← Lin.Map.comp_assoc, a]; simp

theorem relImage_emb {Θ : K.Sub (α × Fin (Y.dim D) ⊕ Fin (Y.dim D'))} {X} {f : K.Map _ α} (thick : deg D ≤ deg H) (o : On E.spareᶜ Θ) (on : On E.spareᶜ X) (l : X ≤ Y.frame D)
    (app : ∀ x i, (fun _ => f x i) = E.emb D (x ⟨i, ·⟩)) (le : ∀ x y, Θ.Rel x y → ∀ i, (x ⟨i, ·⟩) ∈ Y.frame D) :
    ((f.prod (E.emb D')).image Θ).relImage (((E.emb D).image X).pow α) ≤ ((E.emb D').comp (.ofMat .snd)).image (Θ ⊓ (X.right α).comap .fst) := fun y h => by
  obtain ⟨_, b, k⟩ := mem_relImage.1 h; obtain ⟨x, y, r, rfl, rfl⟩ := rel_image.1 k
  have q {α : Type} [Finite α] {X : K.Sub α} {x} (o : On E.spareᶜ X) (h : x ∈ X) : each α (Bop.val E.P.q) x ∈ X :=
    each_le o (by rw [compl_compl]; exact E.on_q) (Lin.Map.mem_image.2 ⟨x, h, rfl⟩)
  refine Lin.Map.mem_image.2 ⟨_, Lin.Sub.mem_inf.2 ⟨q o r, Lin.Sub.mem_comap.2 (mem_right.2 fun i => ?_)⟩, by simpa [each_sum] using E.emb_each y⟩
  obtain ⟨u, m, e⟩ := Lin.Map.mem_image.1 (app x i ▸ mem_pow.1 b i)
  have := (E.emb_inj thick).le (Lin.Sub.mem_inf.2 ⟨Lin.Sub.mem_inf.2 ⟨q (On.mono (Y.on_frame D) E.sites_subset_compl_spare) (sub_mem (l m) (le x y r i)),
    mem_pow.2 fun j => Lin.Map.mem_image.2 ⟨fun _ => (u - (x ⟨i, ·⟩)) j, by simp, by simp only [diag_apply]⟩⟩, by rw [Lin.Map.mem_preimage, emb_each, map_sub, e]; simp⟩)
  rw [Lin.Sub.mem_bot, map_sub, sub_eq_zero] at this
  convert this ▸ q on m; simp [diag_apply]

theorem on_push {X : K.Sub α} (o : On (E.π ⁻¹' U)ᶜ X) : On Uᶜ (perm E.π X) := by simpa only [E.π.image_compl, E.π.image_preimage] using On.image o E.π

set_option maxHeartbeats 600000 in
theorem thin_absorbs (wide : ∀ k, n ≤ deg D k) (mem : M ∈ μ.var.frames) (eq : D' = D + poles n (μ.Φ M.width)) (count : Sᶜ.Countable) (u : U.Countable)
    (inside : M.sites ⊆ S \ (E.home ∪ E.spare ∪ U)) (d : Disjoint E.sites U) {W} (thick : ∀ a ∈ window _ W, deg (D + hodge n a) ≤ deg H) (p : 0 < ε) :
    ∀ᶠ γ : Cell G in G.thin, ∃ (k : ℕ) (Θ : Deg → K.Sub (Fin k ⊕ Unit)), dist (k * (M.unit * γ.area)) 1 ≤ ε ∧
      (∀ d, ∀ s ∈ A.A.sec d, ∀ a, (each _ (E.action A sub s)).image (Θ a) ≤ Θ (a + d)) ∧ (∀ a, On Uᶜ (Θ a)) ∧ ∀ a ∈ window _ W, E.Absorbs μ U (D + hodge n a) (D' + hodge n a) M γ ε (Θ a) := by
  classical
  choose c gen using exists_generation A (D := D') fun k => (wide k).trans (by simpa [eq] using μ.nonneg (M.width_pos · |>.le) k)
  obtain ⟨δ, z, le, fine⟩ := ((eventually_le_nhds p).and ((window (Fin 2) W).eventually_all.2 fun a _ =>
    (Continuous.tendsto' (f := fun δ : ℝ => c a * δ + 2 * δ) (by fun_prop) 0 _ (by simp)).eventually_le_const p)).exists_gt
  have fix : ∀ s ∈ M.sites, E.π s = s := fun s m => E.fix s ((inside m).2 <| .inl <| .inl ·)
  have same : M.move E.π⁻¹ = M := M.move_eq_self fun s m => Equiv.Perm.inv_eq_iff_eq.2 (fix s m).symm
  have off : Disjoint (Y.sites ∪ E.spare) M.sites := Set.disjoint_right.2 fun s m h => (inside m).2 (.inl (h.imp (E.le ·) id))
  have d' : Disjoint Y.sites (Sᶜ ∪ E.spare ∪ E.π ⁻¹' U) := Set.disjoint_left.2 fun s m h =>
    h.elim (·.elim (· (A.le m)) (E.sites_subset_compl_spare m)) (Set.disjoint_left.1 d (.inl ⟨s, m, rfl⟩))
  filter_upwards [thin_merging μ (s := insert H ((window (Fin 2) W).image (D' + hodge n ·))) (W := W) (fun k => (Nat.cast_pos.2 (NeZero.pos n)).trans_le (wide k)) mem eq
    ((count.union (E.countable.mono le_sup_right)).union (u.preimage E.π.injective))
    (Set.disjoint_left.2 fun s m => by have := inside m; have := fix s m; have := @E.le s; grind) d' (by grind) z] with γ ⟨m, size⟩
  have has := mem_insert_self H ((window (Fin 2) W).image (D' + hodge n ·))
  generalize insert H ((window (Fin 2) W).image (D' + hodge n ·)) = s at m size has
  have o : On (S \ Y.sites) M.space := On.mono M.on_space (inside.trans (Set.sdiff_subset_sdiff_right fun _ h => .inl (.inl (E.le h))))
  have st := m.stable A (Sections.liesOn A (by grind)) o (Class.top _)
  simp only [pow_top, inf_top_eq] at st
  let f (a) : K.Map _ (Fin m.k) := (Lin.Map.ofMat (.pull (·, ()))).comp ((E.emb (D + hodge n a)).right (Fin m.k))
  have app (a x i) : (fun _ => f a x i) = E.emb _ (x ⟨i, ·⟩) := by ext; simp [f]
  have img (a X) : (f a).image (.right _ X) = ((E.emb _).image X).pow _ := by
    rw [Lin.Map.image_comp, Lin.Map.image_right]; generalize (E.emb _).image X = X; ext x
    exact ⟨fun h => by obtain ⟨y, k, rfl⟩ := Lin.Map.mem_image.1 h; simpa using k, fun h => Lin.Map.mem_image.2 ⟨(x ·.1), by simpa using h, by ext; simp⟩⟩
  have free : Y.sites ∪ E.spare ⊆ (E.π ⁻¹' U)ᶜ := fun s h => Set.disjoint_left.1 d (h.imp (⟨s, ·, rfl⟩) fun h => (E.image_eq E.disjoint).le ⟨s, h, rfl⟩)
  have emb (D) : (On (E.π ⁻¹' U)ᶜ).HasMap (E.emb D) := On.mono (E.on_emb D) free
  have lies (a) : On Uᶜ (perm E.π (((f a).prod (E.emb _)).image (m.rel a))) :=
    E.on_push (((Class.HasMap.comp (.ofMat _) (emb _).right).prod (emb _)).image (On.mono (m.on_rel d' a) (Set.compl_subset_compl.2 le_sup_right)))
  refine ⟨m.k, fun a => perm E.π (((f a).prod (E.emb _)).image (m.rel a)), size.trans le, fun d t h a => ?_, lies, fun a w => ?_⟩
  · obtain ⟨u, e, o, k⟩ := A.exists_form (Lifting.Forms.mem_hom (a := a) h)
    have r : u ∈ E.ring := ⟨⟨_, (k D).1.1⟩, o.mono sub⟩
    beta_reduce
    grw [← st.image_le (Lifting.Forms.mem_hom (a := a) h)]
    rw [E.action_eq A sub r e, op, show each _ ((perm E.π).onMap _) = (perm E.π).onMap (each (Fin m.k ⊕ Unit) (Bop.val (Y.gauss.value u))) by simp [each, Reduction.ValuationRanks.Valuations.diag],
      ← Hom.map_image, ← Lin.Map.image_comp, ← Lin.Map.image_comp]
    refine le_of_eq (congrArg (perm E.π <| Lin.Map.image · _) (Lin.Map.ext fun x => funext ?_))
    have c (D x) := congr($(E.emb_act r (k D).2.1) x ())
    simp only [← (k _).2.2] at c
    rintro (i | i); simpa [f, diag_apply] using (c D _).symm; simpa [diag_apply] using (c D' _).symm
  have onto := (gen a _ (st.image (R' := A.rep D') (φ := fun _ => .ofMat .snd) fun _ _ _ _ _ _ => by simp)).trans (by rw [Lin.Map.image_ofMat]; grw [m.excess_frame_map_snd_rel_le] : _ ≤ c a * δ)
  rw [Lin.Map.image_ofMat] at onto
  have push {α β : Type} [Finite α] [Finite β] (f : K.Map α β) (X Z) : exc (perm E.π (f.image X)) (perm E.π (f.image Z)) ≤ exc X Z := by
    simpa [-Hom.map_image] using f.excess_image_le₄ X Z
  have inf {C} (o : On (Y.sites ∪ E.spare)ᶜ C) : E.push (Y.frame (D + hodge n a) ⊓ C.pow _) = E.R (D + hodge n a) ⊓ perm E.π C := by
    rw [End.push, Twigs.image_inf_pow (On.indep_compl (E.on_emb _) o) (On.indep_compl (On.inl (Y.on_frame _)) o), Hom.map_inf, ← End.push, push_frame, Twigs.pow_unit]
  have pow (X) : (E.push X).pow _ = perm E.π ((f a).image (.right _ X)) := by rw [img, (perm _).map_pow]; rfl
  have top := (inf (On.compl M.on_space off)).trans (congrArg _ (On.fixed M.on_space fix))
  have rel := m.on_rel d' a
  let N := Sections.top Y D M.space a ⊓ Sections.within Y D s (value Y fun y => M.K (μ.φ.pt y) γ) a
  have on : On _ N := (On _).inf (Merging.on_top d' m.off.1 a) (Class.HasMap.preimage (On.compl (Lengths.on_sites_testObject ..) d'.symm) ((On _).pow m.off.2))
  have r := (μ.framed.algebraic (μ.var.subset mem)).reads (off.mono_left le_sup_left) γ
  refine ⟨lies a, ?_, ?_, E.push N,
    E.on_push ((emb _).image (On.mono on (by grind))), E.push_mono ?_, ?_, fun {T ψ φ} t l i => ?_⟩
  · rw [← top, pow, ← E.push_frame, End.push, ← (perm _).map_prod, ← Lin.Map.image_prod]; exact (perm _).mono (Lin.Map.image_mono _ inf_le_left)
  · grw [← Hom.map_map, (map_image ..).2, ← E.push_frame, End.push, push, onto]; linarith [fine a w]
  · rw [same]; exact le_inf ((μ.framed.algebraic (μ.var.subset mem)).mixed_le (off.mono_left le_sup_left) ..) (image_le_iff.1 (r.image_sections s))
  · grw [← Hom.map_map, (map_image ..).1, ← top, pow, pow, ← Hom.map_sup, ← Lin.Map.image_sup, push, m.excess_right_map_fst_rel_le_add w, onto, fine a w]
  have k := E.reads t (d.mono_right l) φ
  have const : On (Y.sites ∪ E.spare)ᶜ (M.D (T.move E.π⁻¹) ψ) := On.compl (Frame.on_D ..) (off.union_right (E.apart (d.mono_right l)))
  have box := (Reads.const (On.mono const (by grind))).mono (r.sup k) fun y => (Frame.D_le_box _ _ _ i).trans (sup_le_sup inf_le_left inf_le_right)
  rw [show M.D T ψ = perm E.π (M.D (T.move E.π⁻¹) ψ) by simp [← Frame.D_move, M.move_eq_self fix], ← inf const, End.push, End.push, ← Hom.map_sup, ← Lin.Map.image_sup,
    ← (perm _).map_pow, ← Hom.map_relImage]
  have forth := m.forth k (fun y => On.mono (Frame.on_K ..) fun _ ⟨s, h, e⟩ => .inr (by simpa [← e] using l h)) a
  have frame := On.mono (Y.on_frame (D + hodge n a)) E.sites_subset_compl_spare
  have spare : (Sᶜ ∪ E.spare ∪ E.π ⁻¹' U)ᶜ ⊆ E.spareᶜ := fun _ h k => h (.inl (.inr k))
  refine le_trans (excess_mono₃ ((perm _).mono ?_) ((perm _).mono ?_)) (((push ((E.emb (D' + hodge n a)).comp (.ofMat .snd)) _ _).trans forth).trans le)
  · refine (E.relImage_emb (thick a w) (On.mono rel spare) ((On _).sup (On.mono on spare) ((On _).inf frame ((On _).pow (On.mono const fun _ h k => h (.inr k)))))
      (sup_le (inf_le_of_left_le inf_le_left) inf_le_left) (app a) fun x y h i => by simpa using (mem_right.1 (m.mem_rel.1 h).1.1 i).1).trans ?_
    gcongr
    exact sup_le (inf_le_of_right_le (Lin.Map.preimage_mono _ (pow_mono le_sup_left)))
      (inf_le_of_right_le (image_le_iff.1 ((image_pow_le (On.indep_compl (On.inl (Lengths.on_sites_testObject ..)) const)).trans (pow_mono box))))
  grw [Lin.Map.image_comp, Lin.Map.image_ofMat, map_le_iff.2 le_rfl, Sections.within, Lengths.preimage_probe_eq_inf_preimage_jet, Finset.inf_le has, Lin.Map.image_comp, image_le_iff.2 le_rfl,
    image_pow_le (On.indep_compl E.on_pack (E.off_value t (d.mono_right l) φ)), Twigs.pow_unit]

end End
end SteinbergForms.Crossing.Diagonal
