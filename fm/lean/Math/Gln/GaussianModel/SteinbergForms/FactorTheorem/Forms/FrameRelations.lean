import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.SurjectivePower
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Defs

namespace SteinbergForms.Factor.Forms

open SteinbergRankThree.Half hiding slash canon gap spread decayingWeightFunction
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms SteinbergRankThree.Lam SteinbergForms.Lam MulOpposite Finset
open SteinbergRankThree (AdicField Bop)

noncomputable section

section
variable {K : Lin} {U : Type} [Fintype U] {f : U → K.Map Unit Unit} {X Z : K.Sub Unit}

def rel (f : U → K.Map Unit Unit) (X : K.Sub Unit) : K.Sub (U × Unit ⊕ Unit) := (Lin.Map.cotuple f).graph ⊓ (X.pow _).comap .fst

theorem rel_iff {x y} : (rel f X).Rel x y ↔ (∑ u, f u fun i => x (u, i)) = y ∧ ∀ u, (fun i => x (u, i)) ∈ X :=
  and_congr (Lin.Map.rel_graph.trans (by simp [funext_iff])) (by simp [Unique.forall_iff])

theorem rel_fst : (rel f X).map .fst = X.pow _ := by ext; rw [Lin.Sub.mem_map_fst]; simp [rel_iff, Unique.forall_iff]

theorem rel_le {Y : U → K.Sub Unit} (h : ∀ u, (f u).image (X ⊓ Y u) ≤ Z) : (rel f X).relImage (.pi Y) ≤ Z := fun y m => by
  obtain ⟨x, a, b⟩ := Lin.Sub.mem_relImage.1 m
  obtain ⟨rfl, c⟩ := rel_iff.1 b
  exact sum_mem fun u _ => h u (Lin.Map.mem_image.2 ⟨_, ⟨c u, Lin.Sub.mem_pi.1 a u⟩, rfl⟩)

theorem rel_snd (h : ∀ u, (f u).image X ≤ Z) : (rel f X).map .snd ≤ Z := fun y m => by
  obtain ⟨x, b⟩ := Lin.Sub.mem_map_snd.1 m
  obtain ⟨rfl, c⟩ := rel_iff.1 b
  exact sum_mem fun u _ => h u (Lin.Map.mem_image.2 ⟨_, c u, rfl⟩)

theorem le_rel (l : Z ≤ X) : (∑ u, f u).image Z ≤ (rel f X).relImage (Z.map (.pull Prod.snd)) := fun y m => by
  obtain ⟨x, a, rfl⟩ := Lin.Map.mem_image.1 m
  exact Lin.Sub.mem_relImage.2 ⟨_, ⟨x, a, rfl⟩, rel_iff.2 ⟨by simp, fun _ => by simpa using l a⟩⟩

theorem inf_sup_le_of_on [Tensor K] [Complete K] {S T : Set Site} (d : Disjoint S T) {A B Y : K.Sub Unit} (x : On S X) (a : On S A) (y : On T Y) (b : On T B) :
    X ⊓ Y ⊓ (A ⊔ B) ≤ X ⊓ A ⊔ Y ⊓ B := by
  have := Diag.iInf_biSup_of_on (S := (cond · S T)) (X := fun i k => cond i (cond k X A) (cond k Y B)) (by simp [Pairwise, d, d.symm]) (by simp [*]) univ
  simp only [mem_univ, iSup_pos, iSup_bool_eq, iInf_bool_eq, Bool.cond_true, Bool.cond_false] at this
  refine this ▸ le_iInf fun c => ?_
  cases c true <;> cases c false
  exacts [inf_le_right, le_sup_of_le_right (inf_le_left.trans inf_le_right), le_sup_of_le_left (inf_le_left.trans inf_le_left),
    le_sup_of_le_left (inf_le_left.trans inf_le_left)]
end

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {L : Label K SquareLeaf (Fin 2 → Γ) (Fin 2 → LeafGroup)} {w : Width} {α β : Cell 𝔾} {U : Finset Gd}

section
variable {j : Cocycle σ SquareLeaf (Fin 2 → Γ)} (T : L.Source j) {a : Bop K}

theorem left_sec (o : a.On T.sitesᶜ) : L.left a T.sec = op a • T.sec := Jets.Fun.ext fun z =>
  ((Jets.Off.of_on o (disjoint_compl_left.mono_right T.chart_subset)).left_apply ..).trans (o.commute (T.on_sec z) disjoint_compl_left)

theorem code_left (o : a.On T.sitesᶜ) (s) : T.code (L.left a s) = a * T.code s := by
  simp only [T.code_apply, (Jets.Off.of_on o (disjoint_compl_left.mono_right T.chart_subset)).left_apply, mul_sum, (o.commute (T.on_inv _) disjoint_compl_left).left_comm]

theorem sub_fixed {ι : Type} [Fintype ι] {a : ι → Bop K} (o : ∀ i, (a i).On T.sitesᶜ) (e : ∀ i, a i * a i = a i) :
    T.sub (⨅ i, LinearMap.eqLocus (L.left (a i)) 1) = T.space ⊓ ⨅ i, (Bop.val (a i)).range := by
  simp only [LinearMap.eqLocus_eq_ker_sub]
  have k (i) : (L.left (a i) - 1) T.sec = op (a i - 1) • T.sec := by simp [left_sec T (o i), sub_smul]
  have this (i) := T.sub_comap T (Φ := L.left (a i) - 1) (k i ▸ Submodule.smul_mem _ _ T.sec_mem) ⊥
  simp only [Submodule.comap_bot, LinearMap.sub_apply, map_sub, code_left T (o _), Module.End.one_apply] at this
  rw [T.sub_iInf fun _ => .ker _]
  ext x
  simp only [this, Lin.Sub.mem_inf, ← inf_univ_eq_iInf, Lin.Sub.mem_finsetInf, Lin.Map.mem_preimage]
  refine and_congr_right fun m => forall₂_congr fun i _ => (and_iff_right m).trans ?_
  have fix {e : Bop K} (h : e * e = e) : x ∈ (Bop.val e).range ↔ Bop.val e x = x :=
    Lin.Map.mem_image.trans ⟨fun ⟨y, _, k⟩ => k ▸ congr(Bop.val $h y), fun h => ⟨x, trivial, h⟩⟩
  have : Bop.val (T.code T.sec) x = x := (fix T.proj_mul_proj).1 m
  rw [fix (e i)]; simp [this, sub_eq_zero]
end

omit [Datum] in
theorem on_range {S} {a : Bop K} (h : a.On S) : On S (Bop.val a).range := (On S).relImage h (On S).top

theorem Pair.rk_space {v F} {T : L.Source (canonical₂ v)} (h : Pair T F) (d : Pairwise fun k k' => Disjoint (F k).sites (F k').sites) :
    rk T.space = (∏ k, (F k).unit) * ∏ k, 𝔾.vol (F k).width := by
  rw [h.space, ← inf_univ_eq_iInf, rk_finsetInf_indep fun k _ k' _ n => GaussianFoundations.On.indep (F k).on_space (F k').on_space (d n)]
  simp only [Frame.rk_space, prod_mul_distrib]

variable (L w α β U) in
structure Chain (c n : ℕ) where
  X : Fin c → Copy L w α β U
  apart : Pairwise fun a b => Disjoint (X a).sites (X b).sites
  W : Fin (n + 1) → Fin 2 → Width
  nonneg : 0 ≤ w ∧ 0 ≤ W
  step : ∀ i : Fin n, W i.succ = W i.castSucc + fun _ => wide w
  T : ∀ i, L.Source (canonical₂ (W i))
  F : Fin (n + 1) → Fin 2 → Frame K 𝔾 Point
  pair : ∀ i, Pair (T i) (F i)
  unit : ∀ i i' k, (F i k).unit = (F i' k).unit
  sites : ∀ i i' k k', k ≠ k' → Disjoint (F i k).sites (F i' k').sites
  far : ∀ a i, Disjoint (X a).sites (T i).sites

namespace Chain

variable {c n : ℕ} (C : Chain L w α β U c n)

def cut (a : Fin c) (i : Fin (n + 1)) : Bop K := if i = .last n then (C.X a).e else 1

theorem on_cut (a i) : (C.cut a i).On (C.X a).sites := by unfold cut; split; exacts [(C.X a).ons.1, .one]
theorem commute_cut (a i) : Commute (C.cut a i) (C.X a).p := by unfold cut; split; exacts [(C.X a).commute, .one_left _]

def stage (a : Fin c) (i : Fin n) (u : U) : L.End := L.left (C.cut a i.succ) * (C.X a).Φ u

def matrix (a : Fin c) (i : Fin n) (u : U) : K.Map Unit Unit := Bop.val ((C.T i.succ).code (C.stage a i u (C.T i.castSucc).sec))

def frameRelationSubspace : K.Sub Unit := ⨅ a, (Bop.val (C.X a).p).range

def fixed : L.Sub := ⨅ a, LinearMap.eqLocus (L.left (C.X a).p) 1

def image (a : Fin c) (i : Fin (n + 1)) : L.Sub :=
  (L.sections (canonical₂ (C.W 0)) ⊓ ⨅ (b) (_ : b ≠ a), LinearMap.eqLocus (L.left ((C.X b).e * (C.X b).p)) 1).map ((C.X a).power (C.cut a i) i)

def form : Twin.Form (G := 𝔾) K Point U c n where
  T j i := j.1.elim (C.F i j.2) fun a => (C.X a).F j.2
  R a i := rel (C.matrix a i) ((C.T i.castSucc).sub C.fixed)
  image a i := (C.T i).sub (C.image a i)
  B := univ.inf fun a => (Bop.val (C.X a).e).range

theorem sub_fixed (i) : (C.T i).sub C.fixed = (C.T i).space ⊓ C.frameRelationSubspace :=
  Forms.sub_fixed _ (fun a => (C.X a).on_p.mono (C.far a i).subset_compl_right) (C.X · |>.p_mul_p)

theorem space_eq (i) : C.form.space i = (C.T i).sub C.fixed := by
  simp only [sub_fixed, Twin.Form.space, inf_univ_eq_iInf, iInf_prod, iInf_option, frameRelationSubspace, Copy.range, (C.pair i).space, (C.X _).pair.space]; rfl

theorem rk_inf_eq_mul_of_disjoint_sites {j} (T : L.Source j) (d : ∀ a, Disjoint (C.X a).sites T.sites) : rk (T.space ⊓ C.frameRelationSubspace) = rk T.space * rk C.frameRelationSubspace := by
  have : On T.sitesᶜ C.frameRelationSubspace := by
    rw [frameRelationSubspace, ← inf_univ_eq_iInf]
    exact (On _).finsetInf fun a _ => (C.X a).range ▸ GaussianFoundations.On.mono (C.X a).T.on_space ((C.X a).subset.trans (d a).subset_compl_right)
  exact (GaussianFoundations.On.indep_compl T.on_space this).rk_inf

theorem unit_eq : C.form.unit = (∏ k, (C.F (.last n) k).unit) * rk C.frameRelationSubspace := by
  rw [Twin.Form.unit, space_eq, sub_fixed, C.rk_inf_eq_mul_of_disjoint_sites _ (C.far · _), (C.pair _).rk_space (C.sites _ _), mul_right_comm]
  exact mul_div_cancel_right₀ _ (prod_pos fun k _ => 𝔾.vol_pos (C.F _ k).width_pos).ne'

theorem le_rk : (1 / 2) ^ c ≤ rk C.form.B := by
  refine le_trans ?_ (rk_finsetInf_indep (s := univ) fun a _ b _ ne => GaussianFoundations.On.indep (on_range (C.X a).ons.1) (on_range (C.X b).ons.1) (C.apart ne)).ge
  exact le_of_eq_of_le (by simp) (prod_le_prod₀ (fun _ _ => by norm_num) fun a _ => (C.X a).half)

variable [Lower L.toJets]

theorem piece (a i u) : Piece L (C.X a).sites (op (C.X a).p • (C.X a).T.sec) (wide w) (α.about u.1) β (C.stage a i u) :=
  ((C.X a).piece u).left le_rfl (C.X a).far (C.on_cut ..)

theorem stage_mem (a i u) {s} (m : s ∈ L.sections (canonical₂ (C.W i.castSucc))) : C.stage a i u s ∈ L.sections (canonical₂ (C.W i.succ)) :=
  C.step i ▸ Homog.mem_sections ⟨(C.X a).far, (C.piece a i u).1, (C.piece a i u).2, (C.piece a i u).3⟩ (wide_nonneg C.nonneg.1) (C.nonneg.2 _) m

theorem image_le {a i u} {A B : L.Sub} (h : ∀ s ∈ A, C.stage a i u s ∈ B) : (C.matrix a i u).image ((C.T i.castSucc).sub A) ≤ (C.T i.succ).sub B := by
  rw [← (C.T _).sub_sections_inf, matrix, ← Label.Source.sub_map _ _ (C.stage_mem a i u (C.T _).sec_mem) inf_le_left]
  exact (C.T _).sub_mono (Submodule.map_le_iff_le_comap.2 fun s m => h s m.2)

theorem fixes {a b Φ e s} (ne : b ≠ a) (h : Word L.toCuts (C.X a).sites Φ) (o : Bop.On (C.X b).sites e) (m : L.left e s = s) : L.left e (Φ s) = Φ s :=
  congr($((Word.left o).commute h (C.apart ne) (C.X b).far (C.X a).far) s).trans (congrArg Φ m)

theorem image_succ (a) (i : Fin n) : C.image a i.succ = (C.image a i.castSucc).map (∑ u, C.stage a i u) := by
  rw [image, image, ← Submodule.map_comp, ← Module.End.mul_eq_comp]
  simp only [stage, ← mul_sum, Copy.power, show C.cut a i.castSucc = 1 by simp [cut], Jets.left_one, one_mul, Fin.val_succ, Fin.val_castSucc, pow_succ', mul_assoc]

theorem image_le_sections (a i) : C.image a i ≤ L.sections (canonical₂ (C.W i)) := by
  induction i using Fin.induction with
  | zero => exact Submodule.map_le_iff_le_comap.2 fun s m => left_mem_sections (C.on_cut ..) (C.X a).far (left_mem_sections (C.X a).on_p (C.X a).far m.1)
  | succ i h =>
    rw [image_succ]; rintro _ ⟨s, m, rfl⟩
    rw [LinearMap.sum_apply]; exact sum_mem fun u _ => C.stage_mem a i u (h m)

theorem image_le_fixed (a i) : C.image a i ≤ C.fixed := Submodule.map_le_iff_le_comap.2 fun s m => (Submodule.mem_iInf _).2 fun b => by
  obtain rfl | ne := eq_or_ne b a
  · exact congr($((C.X b).p_mul (C.on_cut b i) (C.commute_cut b i) i) s)
  refine C.fixes ne (((Word.left (C.on_cut ..)).mul (((C.X a).homog _).word.pow _)).mul (.left (C.X a).on_p)) (C.X b).on_p ?_
  have e : L.left ((C.X b).e * (C.X b).p) s = s := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 m.2 b) ne
  rw [← e, ← Module.End.mul_apply, (C.X b).left_mul (C.X b).on_p (C.X b).ons.2, ← (C.X b).commute.left_comm, Copy.p_mul_p]

theorem valid : C.form.Valid := by
  have own (a k) := ((C.X a).pair.sites k).trans (C.X a).subset
  refine ⟨?_, fun ⟨a, k⟩ i i' => ?_, fun _ _ _ _ => rfl, fun ⟨b, k⟩ i => (On _).finsetInf (s := univ) fun a _ => GaussianFoundations.On.mono (on_range (C.X a).on_e) (Disjoint.subset_compl_right ?_),
    fun a i => C.space_eq _ ▸ rel_fst, fun a i => C.space_eq _ ▸ rel_snd fun u => C.image_le fun s m => (Submodule.mem_iInf _).2 fun b => ?_,
    fun a i => C.space_eq _ ▸ (C.T i).sub_mono (C.image_le_fixed a i), fun a i => le_of_eq_of_le ?_ (le_rel ((C.T _).sub_mono (C.image_le_fixed a _)))⟩
  · rintro ⟨_ | a, k⟩ ⟨_ | b, k'⟩ ne i i'
    · exact C.sites _ _ _ _ (by simpa using ne)
    · exact (C.far b i).symm.mono ((C.pair i).sites k) (own b k')
    · exact (C.far a i').mono (own a k) ((C.pair i').sites k')
    obtain rfl | d := eq_or_ne a b
    exacts [(C.X a).apart (by simpa using ne), (C.apart d).mono (own a k) (own b k')]
  · cases a; exacts [C.unit i i' k, rfl]
  · rcases b with _ | b
    · exact (C.far a i).mono Set.sdiff_subset ((C.pair i).sites k)
    obtain rfl | d := eq_or_ne a b
    exacts [Set.disjoint_sdiff_left.mono_right ((C.X a).pair.sites k), (C.apart d).mono Set.sdiff_subset (own b k)]
  · obtain rfl | ne := eq_or_ne b a
    swap; exact C.fixes ne (C.piece a i u).1 (C.X b).on_p ((Submodule.mem_iInf _).1 m b)
    refine LinearMap.congr_fun (f := L.left _ * C.stage b i u) (g := C.stage b i u) ?_ s
    rw [stage, ← mul_assoc, (C.X b).left_mul (C.X b).on_p (C.on_cut ..), ← C.commute_cut, ← (C.X b).left_mul (C.on_cut ..) (C.X b).on_p, mul_assoc, Copy.into]
  refine (congrArg (C.T i.succ).sub (C.image_succ a i)).trans ?_
  rw [Label.Source.sub_map (C.T i.castSucc) _ (by rw [LinearMap.sum_apply]; exact sum_mem fun u _ => C.stage_mem a i u (C.T _).sec_mem) (C.image_le_sections a _),
    LinearMap.sum_apply, map_sum, map_sum]; rfl

theorem leak_point_eq_zero (a i k z) : C.form.jetActionDefectLeak α β a i k (point z) = 0 := by
  refine excess_eq_zero₂.2 (rel_le fun u => le_trans ?_ (((C.pair i.succ).ker k z β).trans_le inf_le_right))
  have d := ((C.far a i.castSucc).mono_left (C.X a).subset).symm
  have onK := GaussianFoundations.On.mono (((C.X a).F k).on_K (point z) (α.about u.1)) ((C.X a).pair.sites k)
  refine (Lin.Map.image_mono _ (le_trans (inf_le_inf_right _ ((C.sub_fixed _).trans_le (inf_le_inf_left _ ((iInf_le _ a).trans (C.X a).range.le))))
    (inf_sup_le_of_on d (C.T _).on_space (GaussianFoundations.On.mono ((C.F _ k).on_K (point z) β) ((C.pair _).sites k)) (C.X a).T.on_space onK))).trans ?_
  have h := C.piece a i u
  rw [Lin.Map.image_sup, ← (C.pair _).ker]
  refine sup_le (C.image_le fun s m => Edge.mem_ker.2 fun δ t Z mZ cell => ?_) ?_
  · obtain ⟨c, b⟩ := h.bnd
    rw [show L.only Z _ = C.stage a i u (L.only Z s) from congr($((h.word.isLocal (C.X a).far b).commute_only mZ) s)]
    suffices L.boxIdeal _ t ≤ (L.boxIdeal _ t).comap (C.stage a i u) from this (Edge.mem_ker.1 m δ t Z mZ cell)
    refine iSup_le fun j s ⟨τ, w', l⟩ => Cuts.vanishTo_le_boxIdeal _ t j ?_
    exact ⟨_, ((IsMetric.size c).1.mul (isWeight_weight _)).mul w',
      (b (w'.mul (isWeight_of_le_one fun _ _ => pow_le_one' (Lam.gap_le_one ..) _)) l).trans fun _ _ _ => (mul_assoc ..).ge⟩
  obtain ⟨e, off, -, -, range⟩ := Bop.exists_proj_off (C.T i.castSucc).countable (GaussianFoundations.On.mono ((On _).inf (C.X a).T.on_space onK) d.subset_compl_left)
  have le := range.trans_le inf_le_left
  have := h.kills (k := k) (z := z) (off.mono (compl_le_compl (Set.union_subset (C.T _).label_subset (C.T _).chart_subset))) (by
    rw [smul_smul, ← op_mul, mul_eq_of_range (C.X a).p_mul_p (le.trans (C.X a).range.ge),
      (C.X a).T.mem_iff (A := fibreKer _ k z _) (Edge.full_ker (by simp) ..) (Submodule.smul_mem _ _ (C.X a).T.sec_mem), map_smul]
    exact (congrArg (fun e => (Bop.val e).range) (mul_eq_of_range (C.X a).T.proj_mul_proj le)).trans_le (range.trans ((C.X a).pair.ker ..).symm).le)
    _ (L.mem_sections.1 (C.T i.castSucc).sec_mem).1
  rw [left_sec _ off, (C.T i.succ).mem_iff (A := fibreKer _ k z _) (Edge.full_ker (by simp) ..) (C.stage_mem a i u (Submodule.smul_mem _ _ (C.T _).sec_mem)), map_smul, map_smul] at this
  rw [← range, ← Lin.Map.image_comp]; exact this

abbrev row (p : 0 < n) := Forms.row C.X C.apart C.nonneg.1 p

theorem sub_target (p : 0 < n) {j} (T : L.Source j) (d : ∀ a, Disjoint (C.X a).sites T.sites) : T.sub (C.row p).target = T.space ⊓ C.frameRelationSubspace ⊓ C.form.B := by
  refine (Forms.sub_fixed T (fun a => (C.X a).ons.2.mono (d a).subset_compl_right) (C.X · |>.idem)).trans ?_
  simp only [inf_assoc, frameRelationSubspace, form, inf_univ_eq_iInf, ← iInf_inf_eq]
  have le (a b : Bop K) : (Bop.val (a * b)).range ≤ (Bop.val a).range := (Lin.Map.image_comp ..).trans_le (Lin.Map.image_mono _ le_top)
  refine congrArg _ (iInf_congr fun a => le_antisymm (le_inf ((C.X a).commute ▸ le ..) (le ..)) fun x ⟨u, v⟩ => Lin.Map.mem_image.2 ⟨x, trivial, ?_⟩)
  have fix {e : Bop K} (h : e * e = e) (m : x ∈ (Bop.val e).range) : Bop.val e x = x := let ⟨y, _, k⟩ := Lin.Map.mem_image.1 m; k ▸ congr(Bop.val $h y)
  exact (congrArg (Bop.val _) (fix (C.X a).p_mul_p u)).trans (fix (C.X a).e_mul_e v)

theorem spill_le (p : 0 < n) (ψ z) : C.form.spill β ψ (point z) ≤ realModuleDim₂ ((L.sections (canonical₂ (C.W (.last n))) ⊓ (C.row p).target ⊓ fibreKer L.toCuts 1 z ψ).map
    ((C.row p).image (canonical₂ (C.W 0)) ⊔ fibreKer L.toCuts 0 z β).mkQ) := by
  have e : (C.row p).image (canonical₂ (C.W 0)) = ⨆ a, C.image a (.last n) := by simp only [image, cut, ↓reduceIte]; rfl
  rw [inf_assoc, ← (C.T _).excess_sub_eq_realModuleDim, (C.T _).sub_inf, C.sub_target p _ (C.far · _), e, (C.T _).sub_sup (iSup_le (C.image_le_sections · _)),
    (C.T _).sub_iSup (C.image_le_sections · _), (C.pair _).ker, (C.pair _).ker, Twin.Form.spill, space_eq, sub_fixed, sup_univ_eq_iSup]
  exact excess_mono₃ (le_inf inf_le_right (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_left)) inf_le_left)) (sup_le_sup_left inf_le_right _)

theorem rdim_sections_inf_target_le_prod (p : 0 < n) {v F} {T : L.Source (canonical₂ v)} (h : Pair T F) (d : Pairwise fun k k' => Disjoint (F k).sites (F k').sites)
    (far : ∀ a, Disjoint (C.X a).sites T.sites) (e : ∀ k, (F k).unit = (C.F (.last n) k).unit) :
    realModuleDim₂ (L.sections (canonical₂ v) ⊓ (C.row p).target) ≤ C.form.unit * ∏ k, 𝔾.vol (Lam.rate • v k) := by
  rw [← T.rk_sub, C.sub_target p T far, unit_eq]
  refine (rk_mono inf_le_left).trans_eq ?_
  rw [C.rk_inf_eq_mul_of_disjoint_sites T far, h.rk_space d, mul_right_comm]; simp only [e, h.width]

end Chain

end

end SteinbergForms.Factor.Forms
