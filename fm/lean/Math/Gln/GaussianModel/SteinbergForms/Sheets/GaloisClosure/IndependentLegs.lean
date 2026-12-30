import Gln.GaussianModel.SteinbergForms.Sheets.GaloisClosure.FibreCopies

noncomputable section

namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree Lin.Sub Closure
open SteinbergRankThree.Constants (Enlargement)

variable {L Ω k E : Lin} [World L] [GaussianFoundations.Integers.Large L] [Tensor Ω] [Tensor k] [Complete k] [IsRich k] [Tensor E] [Complete E] {Θ : GaussianFoundations.Integers.Theta L}
  {Z Z' : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} {M : GaussianFoundations.Integers.Cover Θ Z'} {ι : Type} [Finite ι]

def IsGeneric (ξ x : PartialFieldEmb M.field Ω) (l : SubField Ω) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ ⦃Y⦄, M.field X → l Y →
  Tendsto (fun z => rk (ξ (M.act z X) ⊓ Y)) (remote Z') (𝓝 (rk (x X ⊓ Y)))

section
variable {ξ x : PartialFieldEmb M.field Ω} {l l' : SubField Ω}

theorem Closure.tendsto_rk (𝓕 : Enlargement M k E) {j : SitedFieldEmbedding k Ω} (base : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Neutral X → ξ X = j (𝓕.base X)) {X : L.Sub ι}
    (m : M.field X) (Y) : Tendsto (fun z => rk (ξ (M.act z X) ⊓ j Y)) (remote Z') (𝓝 (rk (𝓕.old X ⊓ 𝓕.const Y))) :=
  (tendsto_far 𝓕 (ξ := ξ.toPPoint) (fun T m => have m := field_of_mem_farTests M T m; ((ξ.rk_eq (M.field.map m)).symm.trans (congrArg rk (ξ.map_map _ m))).le) base m Y).mono_left
    ((Filter.comap_mono atTop_le_cocompact).trans (comap_cocompact_le (by fun_prop)))

theorem IsGeneric.twist (h : IsGeneric ξ x l) (g) : IsGeneric ξ (x.comp (M.act g) fun _ _ _ => M.act.mem g) l := fun _ _ _ _ m y =>
  ((h (M.act.mem g m) y).comp (tendsto_mul_remote g⁻¹ 1)).congr fun _ => by simp [m]

variable [Complete Ω]

theorem IsGeneric.exists_emb (h : IsGeneric ξ x l) (𝓕 : Enlargement M k E) {j : SitedFieldEmbedding k Ω} (le : j.range ≤ l)
    (base : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Neutral X → ξ X = j (𝓕.base X)) :
    ∃ i : SitedFieldEmbedding E Ω, i.comp 𝓕.const = j ∧ ∀ (ι : Type) [Finite ι] (X : L.Sub ι), M.field X → i (𝓕.old X) = x X :=
  exists_emb_of_theta 𝓕 x.toPPoint j (fun _ _ _ _ a b => ((x.rk_eq (M.le (Θ.field.sup a b))).symm.trans (congrArg rk (x.map_sup (M.le a) (M.le b)))).le)
    fun _ _ _ m Y => tendsto_nhds_unique (h (M.le m) (le (j.range_self Y))) (tendsto_rk 𝓕 base (M.le m) Y)

theorem isGeneric_of_stable [IsRich Ω] (rich : l.Rich) (first : ξ.range ≤ l) (gal : IsGaloisExt l l') {z : Z'} (pos : 0 < Z'.pos z)
    (same : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Neutral X → x X = ξ X)
    (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ ⦃Y⦄, Θ.field X → l Y → rk (x (M.act z X) ⊓ Y) = rk (x X ⊓ Y)) : IsGeneric ξ x l' := by
  have := rich.isRich_lin
  obtain ⟨E, _, _, 𝓔, e⟩ := Constants.exists_enlargement M (l.toLin.comp (ξ.restrict M.act.constants_le) fun _ _ X n => first ⟨X, M.act.constants_le n, rfl⟩)
  obtain ⟨E', _, _, 𝓕, e'⟩ := Constants.exists_enlargement M (ξ.restrict M.act.constants_le)
  have small {ι : Type} [Finite ι] {X : L.Sub ι} := tendsto_rk 𝓔 (ξ := x) (j := l.incl) (X := X) fun _ _ X n =>
    (same n).trans (e ▸ (l.incl_toLin (first ⟨X, M.act.constants_le n, rfl⟩)).symm)
  have big {ι : Type} [Finite ι] {X : L.Sub ι} := tendsto_rk 𝓕 (ξ := ξ) (j := .id Ω) (X := X) fun _ _ _ _ => e' ▸ rfl
  have gen : IsGeneric (𝓕.const.compPartialFieldEmb ξ) 𝓕.old 𝓕.const.range := by
    rintro _ _ X _ m ⟨Y, -, rfl⟩; exact (big m Y).congr fun _ => by rw [← 𝓕.const.rk_eq, Hom.map_inf]; rfl
  obtain ⟨v, c', o'⟩ := gen.exists_emb 𝓔 (j := 𝓕.const.comp l.incl) ((SitedFieldEmbedding.range_le _).2 fun _ _ _ => 𝓕.const.range_self _)
    fun _ _ X n => e ▸ congrArg (𝓕.const ·) (l.incl_toLin (first ⟨X, M.act.constants_le n, rfl⟩)).symm
  obtain ⟨u, c, o⟩ := exists_emb_of_theta 𝓔 x.toPPoint l.incl
    (fun _ _ _ _ a b => ((x.rk_eq (M.le (Θ.field.sup a b))).symm.trans (congrArg rk (x.map_sup (M.le a) (M.le b)))).le) fun _ _ X m Y => by
      obtain ⟨𝒥, i⟩ := Closure.exists_idempotent
      refine tendsto_const_nhds_iff.1 (((small (M.le m) Y).comp (i.remote pos)).congr fun n => ?_)
      induction n with
      | zero => simp [M.le m]
      | succ n ih => rw [← ih, Function.comp, pow_succ, M.act.mul_apply _ _ (M.le m)]; exact h (M.apply_mem _ m) (l.incl_mem Y)
  obtain ⟨Ω', _, _, j, τ, eq⟩ := ((gal.image 𝓕.const).enlarge (rich.image _) (F := v.range) (by
    rintro _ _ _ ⟨Y, y, rfl⟩; obtain ⟨Y, rfl⟩ := l.exists_incl y; exact v.range_apply.2 ⟨_, congr($c' Y)⟩)).extend
    ((𝓔.const.rich_range.hasPackingsAndSwaps_of_le_of_le le_top (Sheet.Below.top_le_from_base_const_range 𝓔)).image v) (v.transfer u)
  replace eq {ι : Type} [Finite ι] (X : E.Sub ι) : τ (v X) = j (u X) := by rw [eq (v.range_self X), SitedFieldEmbedding.transfer_apply]
  have mem ⦃ι : Type⦄ [Finite ι] ⦃Y : Ω.Sub ι⦄ (y : l' Y) : (v.range ⊔ l'.image 𝓕.const) (𝓕.const Y) := SubField.sup_right ⟨Y, y, rfl⟩
  obtain ⟨G, _, _, _, _, _, ⟨G⟩⟩ := gal
  obtain ⟨g, conj⟩ := ((Theory.out Ω).facts G rich).conjugate (j.toPartialFieldEmb _) (τ.comp (𝓕.const.toPartialFieldEmb _) mem) (SitedFieldEmbedding.id _).toPoint (SitedFieldEmbedding.id _).toPoint fun _ _ Y y => by
    obtain ⟨Y, rfl⟩ := l.exists_incl y
    exact (congr(τ ($c' Y))).symm.trans ((eq _).trans congr(j ($c Y)))
  intro ι _ X Y m y'
  obtain ⟨Y, y, rfl⟩ : ∃ A, l' A ∧ G g A = Y := ⟨_, G.mem g⁻¹ y', by rw [← G.mul_apply _ _ y', inv_mul_cancel, G.one_apply y']⟩
  have a : (v.range ⊔ l'.image 𝓕.const) (v (𝓔.old X)) := SubField.sup_left (v.range_self _)
  rw [← j.rk_eq, Hom.map_inf, ← show τ (𝓕.const Y) = j (G g Y) from conj y, ← show _ = x X from o _ _ m, ← eq, ← τ.map_inf a (mem y),
    τ.rk_eq (Class.inf _ a (mem y)), o' _ _ m]
  refine (big m Y).congr fun z => ?_
  have b := first ⟨_, M.act.mem z m, rfl⟩
  exact ((G g).rk_eq (l'.inf (G.le b) y)).symm.trans (by rw [(G g).map_inf (G.le b) y, G.fixes g b])

end

theorem Closure.Row.map {K B Ω' : Lin} [Tensor K] [ValuedField K] [Tensor B] [ValuedField B] [ValuedField Ω] [Tensor Ω'] [ValuedField Ω'] {c : SitedFieldEmbedding K B} {n} {j : ℕ → SitedFieldEmbedding B Ω} {u : SitedFieldEmbedding Ω Ω'}
    (h : Row c n j) (s : IsScalingEmbedding u 1) : Row c n fun r => u.comp (j r) := by
  have sc {A : Lin} [Tensor A] [ValuedField A] {i : SitedFieldEmbedding A Ω} (t : IsScalingEmbedding i 1) : IsScalingEmbedding (u.comp i) 1 :=
    ⟨one_pos, fun f X p => by rw [SitedFieldEmbedding.comp_apply, s.test_eq _ _ p, mul_one, t.test_eq _ _ p, mul_one]⟩
  refine ⟨fun r => sc (h.scales r), fun r _ _ Y => congrArg (u ·) (h.const r Y), fun r => ?_⟩
  obtain ⟨_, ⟨A, _, _, i, t, rfl, near⟩, base, old⟩ := h.seen r
  have le {C : Lin} [Tensor C] [Complete C] {v : SitedFieldEmbedding C Ω} (l : v.range ≤ i.range) : (u.comp v).range ≤ (u.comp i).range :=
    (SitedFieldEmbedding.range_le _).2 fun _ _ X => (SitedFieldEmbedding.range_apply _).2 ((i.range_apply.1 (l (v.range_self X))).imp fun _ => congrArg (u ·))
  exact ⟨_, ⟨A, _, _, _, sc t, rfl, fun _ _ Y => by simpa only [SitedFieldEmbedding.comp_apply, s.excMod_eq _ _ (Nat.cast_add_one_pos _), mul_one] using near _ Y⟩,
    le base, fun a q b => le (old a q b)⟩

theorem Closure.exists_closure (Ω : Lin) [Tensor Ω] [ValuedField Ω] (le : N.field ≤ M.field) : ∃ V : ValuedExt Ω, ∀ x : PartialFieldEmb N.field Ω, ∃ y : PartialFieldEmb M.field V.Ω,
    ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N.field X → y X = V.emb (x X) := by
  obtain ⟨Ω', _, _, j, C, gal, max⟩ := (Theory.out Ω).exists_closure rich_top
  obtain ⟨V, τ, eq⟩ := Eigen.exists_valued_galois (j := j) gal
  refine ⟨V, fun x => ?_⟩
  have G := M.galExt.isGaloisExt.of_le (GaussianFoundations.Integers.rich Θ.constants_le) N.le le
  have rich := GaussianFoundations.Integers.rich N.act.constants_le
  obtain ⟨Ω'', _, _, i, y, h⟩ := G.extend rich (j.compPartialFieldEmb x)
  have mem ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ (m : M.field X) : C.image i (y X) := max _ i _ ((G.map y).enlarge (rich.range _)
    ((PartialFieldEmb.range_le _).2 fun _ _ X m => ⟨_, j.range_self _, (h m).symm⟩)) (SubField.sup_right ⟨X, m, rfl⟩)
  have range ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ (m : M.field X) : i.range (y X) := (mem m).imp fun _ h => ⟨trivial, h.2⟩
  refine ⟨τ.comp (i.invOn.comp y range) fun _ _ X m => ?_, fun m => ?_⟩
  · obtain ⟨A, a, (e : i A = _)⟩ := mem m
    rwa [PartialFieldEmb.comp_apply, ← e, SitedFieldEmbedding.invOn_apply]
  · simp only [PartialFieldEmb.comp_apply, h m, SitedFieldEmbedding.invOn_apply, SitedFieldEmbedding.compPartialFieldEmb_apply, eq]

namespace Sheet.Below
variable [SteinbergRankThree.Datum] {K : Lin} {σ : Scale} [Tensor K] [ValuedField K] [AdicField σ K] {𝒦 : Ultrafilter ℕ} {P : Power K 𝒦} {e : Maass.PPoint N.field K} {φ : Z}
  {s : Sheet N e φ 𝒦} {𝓔 : Enlargement M k E} {B : s.Below 𝓔} {F : Fibre P}

structure Branch.Grid (b : B.Branch F) where
  fibre : ℕ → SitedFieldEmbedding P.V.K b.V.Ω
  emb : ℕ → SitedFieldEmbedding E b.V.Ω
  fibre_zero : fibre 0 = b.V.emb
  emb_zero : emb 0 = b.emb
  ground (r) {ι : Type} [Finite ι] (Y : K.Sub ι) : fibre r (P.diag Y) = b.V.emb (P.diag Y)
  const (r) {ι : Type} [Finite ι] (Y : k.Sub ι) : emb r (𝓔.const Y) = b.V.emb (P.diag (B.j Y))
  old (r) {ι : Type} [Finite ι] {X : L.Sub ι} : N.field X → emb r (𝓔.old X) = fibre r (s.leg F X)
  scales (r) : IsScalingEmbedding (fibre r) 1
  test_eq (r) {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] (f : GaussianFoundations.Mat (ι ⊕ κ) μ) (Y X) {θ} : 0 < θ →
    test θ f ((fibre r Y).prod (emb r X)) = test θ f ((b.V.emb Y).prod (b.emb X))
  generic (r) : IsGeneric ((b.V.emb.comp (P.diag.comp B.j)).compPartialFieldEmb B.ξ) ((emb r).compPartialFieldEmb 𝓔.old)
    ((b.V.emb.comp P.diag).range ⊔ ⨆ q < r, (fibre q).range ⊔ (emb q).range)

def Branch.Grid.twist {b : B.Branch F} (G : b.Grid) {g} (one : B.f g = 1) : (b.twist one).Grid where
  fibre := G.fibre
  emb r := (G.emb r).comp (𝓔.act g)
  fibre_zero := G.fibre_zero
  emb_zero := congrArg (SitedFieldEmbedding.comp · _) G.emb_zero
  ground := G.ground
  const r _ _ Y := (congrArg (G.emb r ·) (𝓔.act_const g Y)).trans (G.const r Y)
  old r _ _ _ m := (congrArg (G.emb r ·) (by rw [𝓔.act_original _ (B.restricts.le m), ← B.restricts.act_eq _ m, one, N.act.one_apply m])).trans (G.old r m)
  scales := G.scales
  test_eq r _ _ _ _ _ _ f Y _ := G.test_eq r f Y _
  generic r _ _ X Y m y := by
    have := (G.generic r).twist g m (sup_le_sup_left (iSup₂_mono fun q _ => sup_le_sup_left
      (((G.emb q).comp (𝓔.act g)).range_le.2 fun _ _ _ => (G.emb q).range_self _) _) _ y)
    rwa [PartialFieldEmb.comp_apply, SitedFieldEmbedding.compPartialFieldEmb_apply, ← 𝓔.act_original _ m] at this

omit [SteinbergRankThree.Datum] in
theorem exists_fin_test {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] (f : GaussianFoundations.Mat (ι ⊕ κ) μ) : ∃ (a b c : ℕ) (u : ι ≃ Fin a) (v : κ ≃ Fin b) (g : GaussianFoundations.Mat _ (Fin c)),
    ∀ {Ω : Lin} [Tensor Ω] [ValuedField Ω] (Y : Ω.Sub ι) (X) {θ}, 0 < θ → test θ g ((Y.reindex u).prod (reindex v X)) = test θ f (Y.prod X) := by
  have u := Finite.equivFin ι; have v := Finite.equivFin κ; have w := Finite.equivFin μ
  refine ⟨_, _, _, u, v, (Mat.pull w.symm).comp (f.comp ((Mat.pull u).prod (.pull v))), fun Y X θ p => ?_⟩
  have k {Ω : Lin} {ι κ : Type} [Finite ι] [Finite κ] (e : ι ≃ κ) (X : Ω.Sub κ) : X.map (.pull e) = X.reindex e.symm := by simp [reindex_eq_map]
  simp only [test_eq_rk _ _ p, Lax.map_prod, Lax.map_reindex, ← Lin.Sub.map_map, Eigen.ofMat_prod, k]; simp

omit [SteinbergRankThree.Datum] in
theorem exists_subsequences {T : Type} (a : ℕ → T → ℝ) (h : ∀ t, ∃ C, ∀ r, a r t ∈ Set.Icc 0 C) : ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I))
    (f : I → ℕ → ℕ), (∀ i, StrictMono (f i)) ∧ ∀ t r, Tendsto (fun i => dist (a (f i r) t) (a (f i 0) t)) 𝒰 (𝓝 0) := by
  choose C h using h
  have (i : Finset T × ℕ) : ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ t ∈ i.1, ∀ r, dist (a (f r) t) (a (f 0) t) ≤ 1 / (i.2 + 1) := by
    obtain ⟨_, -, f, m, l⟩ := (isCompact_univ_pi fun t : i.1 => isCompact_Icc).tendsto_subseq (x := fun r (t : i.1) => a r t) fun r t _ => h t r
    obtain ⟨n, l⟩ := Metric.cauchySeq_iff'.1 l.cauchySeq _ i.2.one_div_pos_of_nat
    exact ⟨(f <| n + ·), m.comp (strictMono_id.const_add n), fun t m r => 
      (dist_le_pi_dist (fun t : i.1 => a (f (n + r)) t) (fun t : i.1 => a (f n) t) ⟨t, m⟩).trans (l (n + r) (by simp)).le⟩
  choose f mono near using this
  have one := (tendsto_fst (f := (atTop : Filter (Finset T))) (g := (atTop : Filter ℕ))).mono_left (Ultrafilter.of_le _)
  have two := (tendsto_snd (f := (atTop : Filter (Finset T))) (g := (atTop : Filter ℕ))).mono_left (Ultrafilter.of_le _)
  exact ⟨_, _, ⟨_, two⟩, f, mono, fun t r => squeeze_zero' (.of_forall fun _ => dist_nonneg)
    ((one.eventually_ge_atTop {t}).mono fun i m => near i t (by simpa using m) r) (tendsto_one_div_add_atTop_nhds_zero_nat.comp two)⟩

variable (B F) in
theorem exists_emb_of_point [Complete Ω] {τ : SitedFieldEmbedding P.V.K Ω} {y : Galois.Point E Ω} (c : ∀ {ι : Type} [Finite ι] (Y : k.Sub ι), y (𝓔.const Y) = τ (P.diag (B.j Y)))
    (o : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N.field X → y (𝓔.old X) = τ (s.leg F X)) : ∃ z : SitedFieldEmbedding E Ω, (∀ {ι : Type} [Finite ι] (X : E.Sub ι), z X = y X) ∧
      (∀ {ι : Type} [Finite ι] (Y : k.Sub ι), z (𝓔.const Y) = τ (P.diag (B.j Y))) ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N.field X → z (𝓔.old X) = τ (s.leg F X) := by
  obtain ⟨b⟩ := B.nonempty_branch F
  refine (Sheets.exists_emb_of_point 𝓔 y (fun _ _ _ _ f Y => by simp only [c, ← Hom.map_map, Emb.rk_eq, le_rfl]) fun _ _ X Y m => ?_).imp
    fun z e => ⟨e, fun Y => (e _).trans (c Y), fun m => (e _).trans (o m)⟩
  rw [c, o (N.le m), τ.excess_hom_eq, ← b.emb.excess_hom_eq, b.const, b.old (N.le m), Emb.excess_hom_eq]

variable (B F) in
theorem isGeneric [ValuedField Ω] {d : ℕ → SitedFieldEmbedding P.V.K Ω} {z : ℕ → SitedFieldEmbedding E Ω} (row : Row P.diag ⊤ d)
    (const : ∀ (r) {ι : Type} [Finite ι] (Y : k.Sub ι), z r (𝓔.const Y) = d r (P.diag (B.j Y)))
    (old : ∀ (r) {ι : Type} [Finite ι] {X : L.Sub ι}, N.field X → z r (𝓔.old X) = d r (s.leg F X)) (r) :
    IsGeneric (((d 0).comp (P.diag.comp B.j)).compPartialFieldEmb B.ξ) ((z r).compPartialFieldEmb 𝓔.old) (((d 0).comp P.diag).range ⊔ ⨆ q < r, (d q).range ⊔ (z q).range) := by
  obtain ⟨l, seen, base, low⟩ := row.seen r
  replace low := low (by simp)
  have rich : l.Rich := let ⟨_, _, _, i, _, e, _⟩ := seen; e ▸ i.rich_range
  have gal := isGaloisExt_iSup rich.1 fun q : Set.Iio r => (M.galExt.isGaloisExt.map ((z q).compPartialFieldEmb 𝓔.old)).hasRoots_self
    ((GaussianFoundations.Integers.rich Θ.constants_le).range _) ((PartialFieldEmb.range_le _).2 fun _ _ X m => low q q.2 ((d q).range_apply.2 ⟨_, (old q (N.le m)).symm⟩))
  refine fun _ _ X Y m y => isGeneric_of_stable rich ((PartialFieldEmb.range_le _).2 fun _ _ X _ => base (SitedFieldEmbedding.range_self _ (B.j (B.ξ X)))) gal (z := Z'.real (Z.pos φ))
    (by simpa [B.pos] using Real.log_pos Bop.one_lt)
    (fun _ _ X n => by simp only [SitedFieldEmbedding.compPartialFieldEmb_apply, SitedFieldEmbedding.comp_apply, 𝓔.eq_const_base n, const, B.point n, row.const r]) (fun _ _ X Y m y => ?_) m
    (sup_le (le_sup_of_le_left base) (iSup₂_le fun q lt => sup_le (le_sup_of_le_left (low q lt)) ((z q).range_le.2 fun _ _ X => ?_)) y)
  · have := seen.excess_leg_act s F (N.le m) y
    simp only [excess_eq_rank_sub_rank_inf₂, Emb.rk_eq, (s.leg F).rk_eq (N.act.mem _ (N.le m)), (s.leg F).rk_eq (N.le m), (N.act φ).rk_eq (N.le m), sub_right_inj] at this
    rwa [SitedFieldEmbedding.compPartialFieldEmb_apply, SitedFieldEmbedding.compPartialFieldEmb_apply, M.apply_eq N.toAbove (Z'.pos_real _) m, old r (N.le m), old r (N.act.mem _ (N.le m))]
  exact (𝓔.generate ▸ sup_le (𝓔.const.range_le.2 fun _ _ Y => SubField.sup_left (low q lt ((d q).range_apply.2 ⟨_, (const q Y).symm⟩)))
    ((PartialFieldEmb.range_le _).2 fun _ _ X m => SubField.sup_right (SubField.mem_iSup (⟨q, lt⟩ : Set.Iio r) ⟨X, m, rfl⟩)) :
    ⊤ ≤ (l ⊔ ⨆ q : Set.Iio r, ((z q).compPartialFieldEmb 𝓔.old).range).preimage (z q)) trivial

variable (B F) in
theorem exists_grid : ∃ b : B.Branch F, Nonempty b.Grid := by
  have : Unbounded (uiter 𝒦 P.inner : Filter (ℕ × P.J)) := ⟨_, tendsto_fst_uiter.mono_right P.free⟩
  have pos : 0 < Z.pos φ := B.pos ▸ Real.log_pos Bop.one_lt
  obtain ⟨Ω, _, _, j, row⟩ := exists_row P.V
  obtain ⟨V, ext⟩ := exists_closure Ω B.restricts.le
  choose y h using fun r => ext ((j r).compPartialFieldEmb (s.leg F))
  replace row := row.map (u := V.emb) (Closure.isScalingEmbedding₂ ⟨V.Ω, V.emb, V.test_eq⟩)
  choose x c o using fun r => s.exists_emb_larger pos B.restricts B.point B.first F (τ := V.emb.comp (j r)) (y := y r) fun _ _ _ => h r
  let T := Σ a b c, GaussianFoundations.Mat (Fin a ⊕ Fin b) (Fin c) × P.V.K.Sub (Fin a) × E.Sub (Fin b) × Set.Ioi (0 : ℝ)
  let val (r : ℕ) (t : T) := test t.2.2.2.2.2.2 t.2.2.2.1 ((V.emb (j r t.2.2.2.2.1)).prod (x r t.2.2.2.2.2.1))
  obtain ⟨I, 𝒰, _, f, mono, near⟩ := exists_subsequences val fun t => ⟨_, fun r => ⟨test_nonneg _ _ (le_of_lt t.2.2.2.2.2.2.2),
    (test_le_rk _ _ t.2.2.2.2.2.2.2).trans (rk_le_card _)⟩⟩
  obtain ⟨W, -⟩ := exists_valuedProd 𝒰 (fun _ => V.Ω) (.of_forall fun _ => one_pos)
  obtain ⟨d, row, eq⟩ := Row.limit W (fun i => row.comp (mono i)) (by simp)
  have (r : ℕ) := B.exists_emb_of_point F (τ := d r) (y := W.point.comp (SitedFieldEmbedding.ulim 𝒰 fun i => x (f i r)).toPoint)
    (fun Y => (congrArg (fun X => W.point (ulim 𝒰 X)) (funext fun i => congr($(c _) Y))).trans (eq ..).symm)
    fun m => (congrArg (fun X => W.point (ulim 𝒰 X)) (funext fun i => (o _ _ _ (B.restricts.le m)).trans (h _ m))).trans (eq ..).symm
  choose z lim const old using this
  refine ⟨⟨{ Ω := W.K, emb := d 0, test_eq f X p := by rw [(row.scales 0).test_eq f X p, mul_one] }, z 0, const 0, old 0⟩, d, z, rfl, rfl, row.const,
    fun r _ _ Y => (const r Y).trans (row.const ..), old, row.scales, fun r ι κ μ _ _ _ m Y X θ p => ?_, fun r => B.isGeneric F row const old r⟩
  obtain ⟨a, b, c, u, v, g, e⟩ := exists_fin_test m
  have k (r) : Tendsto (fun i => val (f i r) ⟨a, b, c, g, Y.reindex u, X.reindex v, θ, p⟩) 𝒰 (𝓝 (test θ m ((d r Y).prod (z r X)))) := by
    have := W.tendsto_test m (fun i => (V.emb.comp (j (f i r)) Y).prod (x (f i r) X)) p
    rw [ultralimit_prod₂, Lax.map_prod] at this
    rw [eq, lim]
    exact this.congr fun i => by simp only [val, Lax.map_reindex, e _ _ p, mul_one, SitedFieldEmbedding.comp_apply]
  exact dist_eq_zero.1 (tendsto_nhds_unique ((k r).dist (k 0)) (near _ r))

end Sheet.Below
end SteinbergForms.Sheets
