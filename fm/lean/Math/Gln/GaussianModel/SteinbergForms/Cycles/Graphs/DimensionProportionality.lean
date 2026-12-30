import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.IdentityTheorem
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.FrameInclusion.LocalOperators

namespace SteinbergForms.Lam.Graphs
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal Pointwise
open Finset

noncomputable section

variable {V E : Type}

theorem exists_disjoint [Fintype V] {X : V → Type*} (S : ∀ a, X a → Set Site) (c : ∀ a x, (S a x).Countable) {B : V → Set Site} (b : ∀ a, (B a).Countable)
    (d : Pairwise fun a b => Disjoint (B a) (B b)) (h : ∀ a (U : Set Site), U.Countable → ∃ x, S a x ∩ U ⊆ B a) :
    ∃ f : ∀ a, X a, Pairwise fun a b => Disjoint (S a (f a)) (S b (f b)) := by
  classical
  suffices ∀ A : Finset V, ∃ f : ∀ a, X a, (∀ a, S a (f a) ∩ ⋃ b, B b ⊆ B a) ∧ ∀ a ∈ A, ∀ b ≠ a, Disjoint (S a (f a)) (S b (f b)) from
    (this univ).imp fun f h a b n => h.2 a (mem_univ a) b n.symm
  intro A
  induction A using Finset.induction with
  | empty => choose f k using (h · _ (Set.countable_iUnion b)); exact ⟨f, k, by simp⟩
  | insert a A _ ih =>
    obtain ⟨f, sub, k⟩ := ih
    obtain ⟨x, l⟩ := h a _ ((Set.countable_iUnion b).union (Set.countable_iUnion fun b => c b (f b)))
    have new (b) (n : b ≠ a) : Disjoint (S a x) (S b (f b)) := Set.disjoint_left.2 fun y p q =>
      have m := l ⟨p, .inr (Set.mem_iUnion_of_mem b q)⟩; Set.disjoint_left.1 (d n) (sub b ⟨q, Set.mem_iUnion_of_mem a m⟩) m
    refine ⟨update f a x, ?_⟩
    simp only [apply_update S]
    refine ⟨fun b => ?_, by grind⟩
    obtain rfl | n := eq_or_ne b a
    · rw [update_self]; exact fun _ m => l ⟨m.1, .inl m.2⟩
    · rw [update_of_ne n]; exact sub b

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

section

variable {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] (L : Label K P Γ H) (j : Cocycle σ P Γ)
  (N : ∀ L : Cuts K P H, L.Sub)

def Natural : Prop := ∀ (L L' : Cuts K P H) (Φ : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] L'.Fun), (∀ A, IsOper A → ∀ s, L'.app A (Φ s) = Φ (L.app A s)) →
  (∀ {Z}, MeasurableSet Z → ∀ s, L'.only Z (Φ s) = Φ (L.only Z s)) → ∀ s ∈ N L, Φ s ∈ N L'

def those : L.Sub := L.sections j ⊓ N L.toCuts

variable {L j N} {L' : Label K P Γ H} {x y : Bop K}

theorem off_of_on (o : x.On L.allSitesᶜ) : L.Off x := .of_on o (disjoint_compl_left.mono_right Set.subset_union_right)

variable [IsLamination P Γ H]

variable (L j) in
theorem exists_small_source {U : Set Site} (c : U.Countable) :
    ∃ x : Σ x : {x : L.Part × ℕ // x.2 * x.1.op.rank = 1}, (L.shrink x.1.1).Source j, x.2.sites ∩ U ⊆ L.allSites := by
  obtain ⟨C, p, h⟩ := L.exists_dim_shrink_le j
  obtain ⟨n, l, o⟩ := (exists_nat_ge (C ⊔ 1)).imp fun _ => sup_le_iff.1
  obtain ⟨e, r, d⟩ := L.exists_part (c := (n : ℝ)⁻¹) (by positivity) (inv_le_one_of_one_le₀ o) c
  have one : n * e.op.rank = 1 := by rw [r]; field_simp
  obtain ⟨T, l⟩ := (L.shrink e).exists_source _ ((h e).trans (ENNReal.ofReal_le_one.2 ((mul_le_mul_of_nonneg_right l e.rank_pos.le).trans one.le))) c
  exact ⟨⟨⟨(e, n), one⟩, T⟩, fun x m => (l m).imp_left (·.resolve_right (Set.disjoint_left.1 d m.2))⟩

variable (h : Natural N)
include h

variable (j) in
theorem exists_map (eq : L.toJets = L'.toJets) (win : L.window = L'.window) (off : L.Off x) (cut : ∀ Z, MeasurableSet Z → L'.cut Z * x = x * L.cut Z)
    (move : ∀ γ z, L'.move γ z * x = x * L.move γ z) :
    ∃ Φ : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] L'.Fun, (∀ s z, Φ s z = x * s z) ∧ ∀ s ∈ those L j N, Φ s ∈ those L' j N := by
  obtain ⟨Φ, val, app⟩ : ∃ Φ : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] L'.Fun, (∀ s z, Φ s z = x * s z) ∧ ∀ A, IsOper A → ∀ s, L'.app A (Φ s) = Φ (L.app A s) := by
    rw [← eq]; exact ⟨L.left x, off.left_apply, fun _ o => LinearMap.congr_fun (off.commute_app o).symm⟩
  have only {Z} (z : MeasurableSet Z) (s) : L'.only Z (Φ s) = Φ (L.only Z s) := DFunLike.ext _ _ fun _ => by simp only [only_apply, val, ← mul_assoc, cut Z z]
  have push (γ s) : L'.push γ (Φ s) = Φ (L.push γ s) := DFunLike.ext _ _ fun _ => by simp only [Label.push_apply, val, ← mul_assoc, move]
  refine ⟨Φ, val, fun s m => ⟨?_, h _ _ Φ app only s m.2⟩⟩
  have ⟨a, b⟩ := Label.mem_sections.1 m.1
  exact Label.mem_sections.2 ⟨by rw [only .univ, a], fun γ => by
    rw [← win, only (L.measurable_smul_window γ), ← b, Label.act_eq, push]; exact app _ (j.isMult γ).isOper _⟩

theorem map_left_le (o : x.On L.allSitesᶜ) : (those L j N).map (L.left x) ≤ those L j N := by
  obtain ⟨Φ, a, b⟩ := exists_map j h (L' := L) rfl rfl (off_of_on o) (fun Z _ => (L.cut_on_allSites Z).commute o disjoint_compl_right)
    fun γ z => (L.on_move γ z).commute o disjoint_compl_right
  rw [show L.left x = Φ from LinearMap.ext fun s => DFunLike.ext _ _ fun z => by rw [a, (off_of_on o).left_apply]]
  exact Submodule.map_le_iff_le_comap.2 b

theorem rdim_eq_mul_rdim_map_left {n : ℕ} (o : x.On L.allSitesᶜ) (i : x * x = x) (l : ‖x‖ ≤ 1) (r : n * x.rank = 1) :
    realModuleDim₂ (those L j N) = n * realModuleDim₂ ((those L j N).map (L.left x)) := by
  have stable {x} := map_left_le (L := L) (j := j) (x := x) h
  have fin : dim (those L j N) ≠ ⊤ := dim_ne_top_of_le (L.dim_sections_ne_top j) inf_le_left
  generalize those L j N = X at *
  let Q (x : Bop K) := x.On L.allSitesᶜ ∧ x * x = x ∧ ‖x‖ ≤ 1
  have le {x y} (a : Q x) (b : Q y) (r : x.rank = y.rank) : realModuleDim₂ (X.map (L.left y)) ≤ realModuleDim₂ (X.map (L.left x)) := by
    obtain ⟨u, v, c, d, -, -, rfl⟩ := SteinbergRankThree.Bop.exists_mul_mul_eq L.countable_allSites a.1 b.1 a.2.1 a.2.2 b.2.2 r
    simp only [((off_of_on c).mul (off_of_on a.1)).left_mul (off_of_on d), (off_of_on c).left_mul (off_of_on a.1), Module.End.mul_eq_comp, Submodule.map_comp]
    exact ENNReal.toReal_mono (dim_map_ne_top fin _) ((dim_map_le ..).trans (dim_mono (Submodule.map_mono (stable d))))
  suffices ∀ (k : ℕ) y, Q y → y.rank = k * x.rank → realModuleDim₂ (X.map (L.left y)) = k * realModuleDim₂ (X.map (L.left x)) by
    simpa [Module.End.one_eq_id] using this n 1 ⟨.one, one_mul 1, by simp⟩ (by simp [r])
  intro k
  induction k with
  | zero => simp +contextual
  | succ k ih =>
    intro y q r
    obtain ⟨T, -, c, t⟩ := q.1.exists_countable
    obtain ⟨f, rank, d⟩ := L.exists_part (c := (k + 1 : ℝ)⁻¹) (by positivity) (inv_le_one_of_one_le₀ (by simp)) c
    have comm := t.commute f.on_op d
    have a : Q (y * f.op) := ⟨q.1.mul (f.on_op.mono f.disjoint.subset_compl_left), by rw [comm.symm.mul_mul_mul_comm, q.2.1, f.idem],
      (norm_mul_le_of_le q.2.2 f.norm_le).trans_eq (one_mul 1)⟩
    have one : y * (y * f.op) = y * f.op := by rw [← mul_assoc, q.2.1]
    have two : y * f.op * y = y * f.op := by rw [mul_assoc, ← comm, one]
    have b : Q (y - y * f.op) := ⟨q.1.sub a.1, by simp [mul_sub, sub_mul, one, two, q.2.1, a.2.1],
      sub_eq_add_neg y _ ▸ (IsUltrametricDist.norm_add_le_max ..).trans (max_le q.2.2 (by simpa using a.2.2))⟩
    have eq : (y * f.op).rank = x.rank := by rw [t.rank_mul f.on_op d, r, rank]; push_cast; field_simp
    rw [Nat.cast_succ, add_one_mul, ← ih _ b (by rw [Bop.rank_sub_mul q.2.1 f.idem comm, eq, r]; push_cast; ring), (le a ⟨o, i, l⟩ eq).antisymm (le ⟨o, i, l⟩ a eq.symm),
      ← realModuleDim_map_add_ker (dim_map_ne_top fin (L.left y)) (L.left (y * f.op)), add_comm, ← Submodule.map_comp, ← Module.End.mul_eq_comp,
      ← (off_of_on a.1).left_mul (off_of_on q.1), two]
    have mul {x y} (a : Q x) (b : Q y) (s) : L.left x (L.left y s) = L.left (x * y) s := by rw [(off_of_on a.1).left_mul (off_of_on b.1)]; rfl
    refine congrArg (realModuleDim₂ · + _) (le_antisymm ?_ ?_)
    · rintro _ ⟨⟨s, m, rfl⟩, z⟩
      replace z : L.left (y * f.op) s = 0 := by rw [← two, ← mul a q]; exact z
      exact ⟨s, m, by simpa [z] using (LinearMap.congr_fun ((off_of_on b.1).left_add (off_of_on a.1)) s).symm⟩
    · rintro _ ⟨s, m, rfl⟩
      exact ⟨⟨_, stable b.1 ⟨s, m, rfl⟩, by rw [mul q b, mul_sub, one, q.2.1]⟩, by simp [mul a b, mul_sub, two, a.2.1]⟩

theorem rdim_eq_mul_rdim_of_cut_move {n : ℕ} (o : x.On L.allSitesᶜ) (i : x * x = x) (l : ‖x‖ ≤ 1) (r : n * x.rank = 1) (eq : L.toJets = L'.toJets) (win : L.window = L'.window)
    (cut : ∀ Z, MeasurableSet Z → L'.cut Z = L.cut Z * x) (move : ∀ γ z, L'.move γ z = L.move γ z * x) : realModuleDim₂ (those L j N) = n * realModuleDim₂ (those L' j N) := by
  have c {y : Bop K} (k : y.On L.allSites) : x * y = y * x := o.commute k disjoint_compl_left
  have a {y : Bop K} (k : y.On L.allSites) : y * x * x = x * y := by rw [mul_assoc, i, c k]
  have b {y : Bop K} (k : y.On L.allSites) : y * x = x * (y * x) := by rw [← mul_assoc, c k, mul_assoc, i]
  obtain ⟨Φ, u, down⟩ := exists_map j h eq win (off_of_on o) (fun Z z => cut Z z ▸ a (L.cut_on_allSites Z)) fun γ z => move γ z ▸ a (L.on_move γ z)
  obtain ⟨Ψ, v, up⟩ := exists_map j h eq.symm win.symm (eq ▸ off_of_on o) (fun Z z => cut Z z ▸ b (L.cut_on_allSites Z)) fun γ z => move γ z ▸ b (L.on_move γ z)
  have fix {s} (m : s ∈ those L' j N) (z) : x * s z = s z := by
    rw [← (Label.mem_sections.1 m.1).1, only_apply, cut _ .univ, ← mul_assoc, ← b (L.cut_on_allSites _)]
  rw [rdim_eq_mul_rdim_map_left h o i l r, realModuleDim₂, realModuleDim₂, ← dim_map_eq (f := Ψ) fun s m z => DFunLike.ext _ _ fun y => by rw [← fix m, ← v, z]; rfl]
  congr 3; refine le_antisymm ?_ ?_ <;> rintro _ ⟨s, m, rfl⟩ <;> [refine ⟨_, down s m, ?_⟩; refine ⟨_, up s m, ?_⟩] <;>
    exact DFunLike.ext _ _ fun z => by simp only [u, v, (off_of_on o).left_apply, ← mul_assoc, i]

end

theorem dimension_sections_eq (L : Label K Hs₂ Γ LeafGroup) {w : Width} (p : w.Pos) : realModuleDim₂ (L.sections (canonical w)) = cellUnit L.toCuts * 𝔾.vol (rate • w) := by
  obtain ⟨⟨⟨⟨x, n⟩, one⟩, S⟩, -⟩ := exists_small_source L (canonical w) Set.countable_empty
  have := rdim_eq_mul_rdim_of_cut_move (L := L) (L' := L.shrink x) (j := canonical w) (N := fun _ => ⊤) (fun _ _ _ _ _ _ _ => trivial) (x.on_op.mono x.disjoint.subset_compl_left)
    x.idem x.norm_le one rfl rfl (fun _ _ => rfl) fun _ _ => rfl
  simp only [those, inf_top_eq] at this
  rw [this, ← S.rk_space, Framing.rk_space ⟨_, w, p, S⟩]; simp only [cellUnit]
  linear_combination L.unit * haarRatio / m.factorial ^ 2 * 𝔾.vol (rate • w) * one

theorem exists_narrow (T : Framing K) {w : Width} (p : w.Pos) (l : w ≤ T.w) {Z : Set Site} (c : Z.Countable) :
    ∃ A : T.label.Source (canonical w), A.sites ∩ Z ⊆ T.source.sites := by
  refine (T.label.exists_source _ ?_ c).imp fun _ h => h.trans (Set.union_subset T.source.label_subset T.source.chart_subset)
  rw [← ofReal_realModuleDim (Label.dim_sections_ne_top _ _), dimension_sections_eq _ p, ENNReal.ofReal_le_one]
  exact (mul_le_mul_of_nonneg_left (𝔾.vol_mono (p.smul rate_pos).le (smul_le_smul_of_nonneg_left l rate_pos.le)) (cellUnit_pos _).le).trans (T.rk_space.ge.trans (rk_le_one _))

variable [Fintype V] [DecidableEq V]

theorem natural_jointKer {e : E → Edge V} (h : IsForest e) (ψ) : Natural (jointKer (K := K) · e ψ) := fun L L' Φ app only s m => mem_jointKer.2 fun δ t Z z mem => by
  rw [only z, ← Submodule.mem_comap]
  refine (iSup_le fun k => iSup_le fun j s l => ?_ : _ ≤ Submodule.comap _ _) (mem_jointKer.1 m δ t Z z mem)
  have ax := (e k).isAxis (h.ne k) (δ k) j
  exact Submodule.mem_iSup_of_mem k (vanishTo_le_boxIdeal _ _ j ((ax.mem_iff (by rw [only .univ, only_univ_of_vanish l])).2
    ((app _ (ax.isOper _) s).trans ((congrArg Φ (ax.along_eq_zero l le_rfl)).trans Φ.map_zero))))

theorem exists_framings (L : V → Label K Hs₂ Γ LeafGroup) (d : Apart L) {w : V → Width} (pos : ∀ a, (w a).Pos) : ∃ T : DisjointFramings K V, (∀ a, (T a).w = w a) ∧
    ∀ {E : Type} (e : E → Edge V) ψ, IsForest e → dim (((Label.pi L d).sections (.pi fun a => canonical (w a))).map (jointKer (Label.pi L d).toCuts e ψ).mkQ) =
      .ofReal ((∏ a, cellUnit (L a).toCuts / cellUnit (T a).label.toCuts) * exc T.source.space (T.source.sub (jointKer T.label.toCuts e ψ))) := by
  obtain ⟨f, disj⟩ := exists_disjoint (X := fun a => Σ x : {x : (L a).Part × ℕ // x.2 * x.1.op.rank = 1}, ((L a).shrink x.1.1).Source (canonical (w a)))
    (fun _ x => x.2.sites) (fun _ x => x.2.countable) (L · |>.countable_allSites) d fun a _ => exists_small_source (L a) _
  obtain ⟨x, n, one, S, disj⟩ : ∃ (x : ∀ a, (L a).Part) (n : V → ℕ), (∀ a, n a * (x a).op.rank = 1) ∧ ∃ S : ∀ a, ((L a).shrink (x a)).Source (canonical (w a)),
    Pairwise fun a b => Disjoint (S a).sites (S b).sites := ⟨_, _, (f · |>.1.2), (f · |>.2), disj⟩
  let T : DisjointFramings K V := ⟨fun a => ⟨_, _, pos a, S a⟩, disj⟩
  have d' : Apart fun a => (L a).shrink (x a) := T.apart
  have old (a) : (L a).allSites ⊆ ((L a).shrink (x a)).allSites := Set.union_subset_union_left _ Set.subset_union_left
  have new (a) : (x a).sites ⊆ ((L a).shrink (x a)).allSites := fun _ m => .inl (.inr m)
  have o (a) := (x a).on_op.mono (new a)
  have mul {y : V → Bop K} (k : ∀ a, (y a).On (L a).allSites) := Bop.prod_mul (F := univ) d' (fun a => (k a).mono (old a)) o
  have this {N} (h : Natural N) := rdim_eq_mul_rdim_of_cut_move (L := .pi L d) (L' := T.label) (j := T.cocycle) (x := .prod univ (x · |>.op)) (n := ∏ a, n a) h
    ((Bop.on_prod_iUnion (x · |>.on_op)).mono (Disjoint.subset_compl_left (by
      rw [d.allSites_pi]; refine Set.disjoint_iUnion_left.2 fun a => Set.disjoint_iUnion_right.2 fun b => ?_
      obtain rfl | n := eq_or_ne a b; exacts [(x a).disjoint, (d' n).mono (old a) (new b)])))
    ((Bop.prod_mul d' o o).trans (Bop.prod_congr fun a _ => (x a).idem)) (Bop.norm_prod_le_one (x · |>.norm_le))
    (by simp [Bop.rank_prod d' o, ← prod_mul_distrib, one]) rfl rfl (fun Y y => sub_eq_zero.1 <| by
      refine eq_zero_of_generators (f := fun Y => d'.cut Y - d.cut Y * .prod univ (x · |>.op)) (μ := Apart.law (fun a => (L a).shrink (x a)) + Apart.law L)
        generateFrom_pi.symm isPiSystem_pi ⟨fun _ => .univ, by simp⟩ ?_ (fun Z Z' a b e => ?_) (fun Z m => ?_) Y y
      · rintro _ ⟨Z, m, rfl⟩
        rw [d'.cut_box (m · trivial), d.cut_box (m · trivial), mul fun a => (L a).cut_on_allSites _]; exact sub_self _
      · rw [d'.isCutting.union a b e, d.isCutting.union a b e]; noncomm_ring
      · rw [measureReal_add_apply, ← d.isCutting.rank_eq m, ← d'.isCutting.rank_eq m]
        exact (Bop.rank_sub_le ..).trans (add_le_add le_rfl (Bop.rank_mul_le_left ..))) fun γ z => (mul fun a => (L a).on_move (γ a) (z a)).symm
  refine ⟨T, fun _ => rfl, fun e ψ h => (ofReal_realModuleDim (dim_map_ne_top (Label.dim_sections_ne_top _ _) _)).symm.trans (congrArg _ ?_)⟩
  have a := this (natural_jointKer h ψ); have b := this (N := fun _ => ⊤) fun _ _ _ _ _ _ _ => trivial
  simp only [those, inf_top_eq] at a b
  rw [← T.source.sub_top, T.source.excess_sub_eq_realModuleDim, inf_top_eq, eq_sub_of_add_eq (rdim_map_mkQ_add_rdim_inf (Label.dim_sections_ne_top _ _) _),
    eq_sub_of_add_eq (rdim_map_mkQ_add_rdim_inf (T.label.dim_sections_ne_top _) _)]
  refine (congrArg₂ _ b a).trans ((mul_sub ..).symm.trans (congrArg (· * _) ((Nat.cast_prod ..).trans (prod_congr rfl fun a _ => ?_))))
  rw [eq_div_iff (cellUnit_pos _).ne']
  change _ * ((L a).unit * (x a).op.rank * _ / _) = _
  rw [cellUnit]; linear_combination (L a).unit * haarRatio / m.factorial ^ 2 * one a

end

end SteinbergForms.Lam.Graphs
