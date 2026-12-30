import Gln.GaussianModel.SteinbergForms.Theta.OrdinaryConfigurations.AdicEmbedding

noncomputable section
namespace SteinbergForms.Theta
open Filter Topology GaussianFoundations Maass Module SteinbergRankThree Matrix
open GaussianFoundations.Motives (Qbar)
open Fintype (card)
open scoped Kronecker

variable {τ : Scale} {ι κ μ μ' : τ → Type} {J α : Type} {L : Lin} [World L] {W : AllFields τ L} {γ : Qbar →+* Qbar} {R : Chart ι} {R' : Chart κ}
  {F : Type} [Field F] [NumberField F] {p e : ℝ}

theorem mulVec_map_eq_zero {k k' l m n : Type} [Field k] [Field k'] [Fintype m] [Fintype n] {a : Matrix m n k} {b : Matrix l n k}
    (h : LinearMap.ker a.mulVecLin ≤ LinearMap.ker b.mulVecLin) (j : k →+* k') (x) (z : a.map j *ᵥ x = 0) : b.map j *ᵥ x = 0 := by
  classical
  choose c e using fun r : l => (Submodule.mem_span_range_iff_exists_fun k).1 (mem_span_of_iInf_ker_le_ker (L := fun u : m => LinearMap.proj u ∘ₗ a.mulVecLin)
    (K := LinearMap.proj r ∘ₗ b.mulVecLin) fun x m => by exact congrFun (@h x (funext ((Submodule.mem_iInf _).1 m))) r)
  have : b = Matrix.of c * a := Matrix.ext fun r u => by simpa [mul_apply] using congr($(e r) (Pi.single u 1)).symm
  rw [this, Matrix.map_mul, ← mulVec_mulVec, z, mulVec_zero]

variable [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] {U U' : ∀ i, Submodule Qbar (ι i → Qbar)}

theorem Adm.low {a : ∀ i, Matrix (μ i) (ι i) Qbar} (h : Adm a) : Low fun i => LinearMap.ker (a i).mulVecLin := by
  choose v m s _ using fun i => Submodule.exists_fun_fin_finrank_span_eq Qbar (Set.range (a i))
  choose r e using m
  have g (i : τ) : Fin (finrank Qbar (Submodule.span Qbar (Set.range (a i)))) ↪ ι i :=
    (Function.Embedding.nonempty_of_card_le (by simpa using (Submodule.span Qbar (Set.range (a i))).finrank_le)).some
  refine ⟨_, h.of_entries fun i u w => (Function.extend (g i) (fun k => some (r i k)) (fun _ => none) u).map (·, w), .of_forall fun i =>
    le_antisymm (fun x z => funext fun u => ?_) fun x z => funext fun u => ?_⟩
  · simp only [mulVecLin_apply, mulVec, of_apply]
    cases Function.extend (g i) (fun k => some (r i k)) (fun _ => none) u; exacts [by simp, congr($z _)]
  refine ((s i).ge.trans (Submodule.span_le (p := LinearMap.ker ((dotProductBilin Qbar Qbar).flip x)) |>.2 (Set.range_subset_iff.2 fun k => ?_))) (Submodule.subset_span ⟨u, rfl⟩)
  simpa [mulVec, (g i).injective.extend_apply, e] using congr($z (g i k))

theorem Low.inf (h : Low U) (h' : Low U') : Low fun i => U i ⊓ U' i :=
  let ⟨_, a, e⟩ := h; let ⟨_, b, f⟩ := h'
  (Adm.low (a.fromRows b)).imp fun _ => .imp_right fun k => by filter_upwards [e, f, k] with i e f k; rw [← k, e, f]; ext; simp [funext_iff]

theorem Low.comap (h : Low U) {T : ∀ i, Matrix (ι i) (κ i) Qbar} (t : Adm T) (p : τ.Poly fun i => card (ι i)) : Low fun i => (U i).comap (T i).mulVecLin :=
  let ⟨_, a, e⟩ := h
  (Adm.low (a.mul t p)).imp fun _ => .imp_right fun k => by filter_upwards [e, k] with i e k; rw [← k, e]; ext; simp

theorem admissibleCommonKer_mono (l : ∀ᶠ i in τ.𝒰, U i ≤ U' i) : admissibleCommonKer W γ R U ≤ admissibleCommonKer W γ R U' := by
  rw [admissibleCommonKer, admissibleCommonKer]; iterate 4 refine iInf_mono fun _ => ?_
  exact biInf_mono fun _ => .imp_right fun h => (l.and h).mono fun _ h => h.1.trans h.2

variable [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (κ i)]

theorem IsFull.poly (f : IsFull W R) : τ.Poly fun i => card (ι i) := R.poly (by_contra fun h => by
  simpa [rk_bot] using congr(rk $((W.rat.act_of_isEmpty R h _).symm.trans f).range))

namespace AdicEmb
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [AdicAction τ K] (E : AdicEmb W K)
include E

omit [∀ i, Fintype (ι i)] in
theorem isFull_iff : IsFull W R ↔ ordMap K R (fun _ => 1) = 1 := by
  have := E.map_act (Rat.castHom _) R .one
  simp only [Matrix.map_one _ (map_zero _) (map_one (E.num.comp (Rat.castHom _)))] at this
  rw [IsFull, ← Lin.Map.graph_injective.eq_iff, ← Lin.Map.graph_injective.eq_iff, ← E.eq_iff, this, ← E.onMap_one]; simp [-Hom.onMap_one]

theorem full (f : IsFull W R) : Full K R := ⟨IsFull.poly f, (isFull_iff E).1 f⟩

variable [Complete K] (f : IsFull W R) [∀ i, Fintype (μ i)] {a : ∀ i, Matrix (μ i) (ι i) Qbar}

omit E [∀ i, DecidableEq (ι i)] in
theorem _root_.SteinbergForms.Theta.Adm.isRows (h : Adm a) (num : Qbar →+* Half.Cl) : IsRows fun i => (a i).map num := isRows_of_finite (h.ordinary num) fun _ => Set.finite_range _

omit E in
theorem _root_.SteinbergForms.Theta.Adm.rowKer_le (h : Adm a) (f : Full K R) (num : Qbar →+* Half.Cl) {b : ∀ i, Matrix (μ' i) (ι i) Qbar} (k : IsRows fun i => (b i).map num)
    (l : ∀ᶠ i in τ.𝒰, LinearMap.ker (a i).mulVecLin ≤ LinearMap.ker (b i).mulVecLin) : rowKer (fun i => (a i).map num) K R ≤ rowKer (fun i => (b i).map num) K R :=
  f.rowKer_le_of_true (h.isRows num) k (by simpa only [rank_map_field] using h.tendsto_ordRank num f.poly f.nonempty) (l.mono fun _ l => mulVec_map_eq_zero l num)

omit E in
theorem _root_.SteinbergForms.Theta.Adm.tendsto_rk (h : Adm a) (f : Full K R) (num : Qbar →+* Half.Cl) (e : ∀ᶠ i in τ.𝒰, U i = LinearMap.ker (a i).mulVecLin) :
    Tendsto (fun i => (finrank Qbar (U i) / card (ι i) : ℝ)) τ.𝒰 (𝓝 (rk (rowKer (fun i => (a i).map num) K R))) := by
  rw [f.rk_rowKer (h.isRows _)]
  refine ((h.tendsto_ordRank _ f.poly f.nonempty).const_sub 1).congr' ?_
  filter_upwards [e, f.nonempty] with i e _
  have : ((a i).rank + finrank Qbar (U i) : ℝ) = card (ι i) := by rw [e]; exact mod_cast (a i).mulVecLin.finrank_range_add_finrank_ker.trans (by simp)
  rw [sub_eq_iff_eq_add', ← add_div, this, div_self (by positivity)]

include f

theorem map_ker (j : F →+* Qbar) {a : ∀ i, Matrix (ι i) (ι i) F} (h : Adic.Admissible a) :
    E.toSitedFieldEmbedding ((W.wide (γ.comp j)).act (R.kernel a)).ker = rowKer (fun i => ((a i).map j).map (E.num.comp γ)) K R := by
  rw [(full E f).rowKer_square ((adm_map j h).ordinary _), Hom.map_preimage, Lax.map_bot]
  exact congrArg Lin.Map.ker (Lin.Map.graph_injective (.trans (by simp) (E.map_act (γ.comp j) R h)))

theorem map_admissibleCommonKer (h : Adm a) (e : ∀ᶠ i in τ.𝒰, U i = LinearMap.ker (a i).mulVecLin) :
    E.toSitedFieldEmbedding (admissibleCommonKer W γ R U) = rowKer (fun i => (a i).map (E.num.comp γ)) K R := by
  simp only [admissibleCommonKer, Emb.map_iInf]
  refine le_antisymm ?_ (le_iInf₂ fun F _ => le_iInf₂ fun _ j => le_iInf₂ fun b k => ?_)
  · obtain ⟨_, ⟨F, x, y, j, b, k, u⟩, v⟩ := Adm.low h
    refine iInf₂_le_of_le F x (iInf₂_le_of_le y j (iInf₂_le_of_le b ⟨k, by filter_upwards [e, u, v] with i e u v; rw [e, v, u]⟩ ?_))
    rw [map_ker E f j k]; exact (adm_map j k).rowKer_le (full E f) _ (h.isRows _) (by filter_upwards [u, v] with i u v; rw [v, u])
  rw [map_ker E f j k.1]; exact h.rowKer_le (full E f) _ ((adm_map j k.1).isRows _) ((e.and k.2).mono fun _ h => h.1 ▸ h.2)

end AdicEmb

variable [HasAdic W]

variable (W) in
theorem exists_isFull (h : τ.Poly fun i => card (ι i)) (n : ∀ᶠ i in τ.𝒰, Nonempty (ι i)) {S : Set Site} (c : S.Countable) :
    ∃ R : Chart ι, Disjoint S R.sites ∧ IsFull W R :=
  let ⟨_, K, _, _, _, _, ⟨E⟩⟩ := HasAdic.out (W := W); (exists_chart_one K h n c).imp fun _ => .imp_right (AdicEmb.isFull_iff E).2

namespace IsFull
variable (f : IsFull W R)
include f

theorem nonempty : ∀ᶠ i in τ.𝒰, Nonempty (ι i) := let ⟨_, _, _, _, _, _, ⟨E⟩⟩ := HasAdic.out (W := W); (AdicEmb.full E f).nonempty

theorem admissibleCommonKer_eq (j : F →+* Qbar) {a : ∀ i, Matrix (ι i) (ι i) F} (h : Adic.Admissible a) (e : ∀ᶠ i in τ.𝒰, U i = LinearMap.ker ((a i).map j).mulVecLin) :
    admissibleCommonKer W γ R U = ((W.wide (γ.comp j)).act (R.kernel a)).ker :=
  let ⟨_, _, _, _, _, _, ⟨E⟩⟩ := HasAdic.out (W := W); E.eq_iff.1 ((AdicEmb.map_admissibleCommonKer E f (adm_map j h) e).trans (AdicEmb.map_ker E f j h).symm)

theorem admissibleCommonKer_property_of_low (h : Low U) : Bdl (admissibleCommonKer W γ R U) := by
  obtain ⟨_, ⟨F, _, _, j, b, k, u⟩, v⟩ := h
  rw [admissibleCommonKer_eq f j k ((u.and v).mono fun _ h => h.1 ▸ h.2)]; exact Class.HasMap.preimage (Wide.bdl_graph _ R k) Bdl.bot

theorem tendsto_rk (h : Low U) : Tendsto (fun i => (finrank Qbar (U i) / card (ι i) : ℝ)) τ.𝒰 (𝓝 (rk (admissibleCommonKer W γ R U))) := by
  obtain ⟨_, K, _, _, _, _, ⟨E⟩⟩ := HasAdic.out (W := W)
  obtain ⟨a, h, e⟩ := h
  rw [← E.rk_eq, AdicEmb.map_admissibleCommonKer E f h e]; exact h.tendsto_rk (AdicEmb.full E f) _ e

theorem admissibleCommonKer_inf (h : Low U) (h' : Low U') : admissibleCommonKer W γ R (fun i => U i ⊓ U' i) = admissibleCommonKer W γ R U ⊓ admissibleCommonKer W γ R U' := by
  obtain ⟨_, K, _, _, _, _, ⟨E⟩⟩ := HasAdic.out (W := W)
  obtain ⟨⟨a, h, e⟩, b, k, e'⟩ := And.intro h h'
  refine le_antisymm (le_inf (admissibleCommonKer_mono (by simp)) (admissibleCommonKer_mono (by simp))) (E.le_iff.1 ?_)
  rw [Hom.map_inf, AdicEmb.map_admissibleCommonKer E f h e, AdicEmb.map_admissibleCommonKer E f k e', AdicEmb.map_admissibleCommonKer E f (h.fromRows k)]
  · have := (h.fromRows k).isRows (E.num.comp γ)
    simp only [fromRows_map] at this ⊢; exact (AdicEmb.full E f).inf_le_rowKer (h.isRows _) (k.isRows _) this
  filter_upwards [e, e'] with i e e'; rw [e, e']; ext; simp [funext_iff]

theorem exists_level (h : Low U) : ∃ s : Finset Qbar, ∀ γ γ' : Qbar →+* Qbar, Set.EqOn γ γ' s → admissibleCommonKer W γ R U = admissibleCommonKer W γ' R U := by
  classical
  obtain ⟨_, ⟨F, _, _, j, b, k, u⟩, v⟩ := h
  refine ⟨Finset.univ.image fun u => j (finBasis ℚ F u), fun γ γ' e => ?_⟩
  have : (γ.comp j).toAddMonoidHom.toRatLinearMap = (γ'.comp j).toAddMonoidHom.toRatLinearMap := (finBasis ℚ F).ext fun u => e (by simp)
  simp only [admissibleCommonKer_eq f j k ((u.and v).mono fun _ h => h.1 ▸ h.2), show γ.comp j = γ'.comp j from RingHom.ext fun x => congr($this x)]

variable {V : J → ∀ i, Submodule Qbar (ι i → Qbar)} {V' : J → ∀ i, Submodule Qbar (κ i → Qbar)}

omit f [HasAdic W] [∀ i, DecidableEq (ι i)] in
theorem _root_.SteinbergForms.Theta.Config.count_ofSubspaces_mono [Finite J] {V' : J → ∀ i, Submodule Qbar (ι i → Qbar)} (l : ∀ a, ∀ᶠ i in τ.𝒰, V a i ≤ V' a i) (Y) :
    (Config.ofSubspaces W γ R V).count Y ≤ (Config.ofSubspaces W γ R V').count Y :=
  (Config.ofSubspaces W γ R id).count_comap_le (p := V) (q := V') fun a => .inr (.inr ⟨a, admissibleCommonKer_mono (l a), le_rfl⟩)

section
variable [Finite J] (f' : IsFull W R') (l : ∀ a, Low (V a)) (l' : ∀ a, Low (V' a)) {T : ∀ i, Matrix (κ i) (ι i) Qbar} (t : Adm T)
  (size : Tendsto (fun i => (card (ι i) / card (κ i) : ℝ)) τ.𝒰 (𝓝 p))
include f' l' t size

private theorem count_comap (Y) : let c := (Config.ofSubspaces W γ R fun a i => (V' a i).comap (T i).mulVecLin).count Y
    ∃ r, Tendsto (fun i => ((T i).rank / card (ι i) : ℝ)) τ.𝒰 (𝓝 r) ∧
      p * c ≤ (Config.ofSubspaces W γ R' V').count Y + p * (1 - r) ∧ (Config.ofSubspaces W γ R' V').count Y ≤ p * c + (1 - p) := by
  obtain ⟨_, K, _, _, _, _, ⟨E⟩⟩ := HasAdic.out (W := W)
  choose a h e using l'
  let num := E.num.comp γ
  have r (j : J) : IsRows fun i => (a j i).map num * (T i).map num := by simpa only [Matrix.map_mul] using ((h j).mul t (poly f')).isRows num
  have u : (Config.ofSubspaces W γ R' V').map E.toSitedFieldEmbedding = .ofRows K R' fun j i => (a j i).map num := Config.ext rfl (funext fun j => AdicEmb.map_admissibleCommonKer E f' (h j) (e j))
  have v : (Config.ofSubspaces W γ R fun a i => (V' a i).comap (T i).mulVecLin).map E.toSitedFieldEmbedding = .ofRows K R fun j i => (a j i).map num * (T i).map num :=
    Config.ext rfl (funext fun j => (AdicEmb.map_admissibleCommonKer E f ((h j).mul t (poly f')) ((e j).mono fun i e => by ext; simp [e])).trans (by simp only [Matrix.map_mul]; rfl))
  simp only [← Config.count_map _ E.toSitedFieldEmbedding, u, v]
  exact ⟨_, t.tendsto_ordRank num (poly f) (nonempty f), (AdicEmb.full E f).count_le (AdicEmb.full E f') (t.ordinary num) size r (fun j => (h j).isRows _) (fun _ => .refl _) _,
    (AdicEmb.full E f).le_count (AdicEmb.full E f') (t.ordinary num) size r (fun j => (h j).isRows _) (fun _ => .refl _) _⟩

include l
set_option linter.unusedSectionVars false

theorem count_le (k : ∀ᶠ i in τ.𝒰, card (ι i) ≤ (T i).rank + e * card (κ i)) (h : ∀ a, ∀ᶠ i in τ.𝒰, V a i ≤ (V' a i).comap (T i).mulVecLin) (Y) :
    p * (Config.ofSubspaces W γ R V).count Y ≤ (Config.ofSubspaces W γ R' V').count Y + e := by
  obtain ⟨r, s, a, -⟩ := count_comap (γ := γ) f f' l' t size Y
  have : 0 ≤ p := ge_of_tendsto' size fun _ => by positivity
  grw [Config.count_ofSubspaces_mono h, a]; gcongr
  refine le_of_tendsto (size.mul (s.const_sub 1)) ?_
  filter_upwards [k, nonempty f, nonempty f'] with i k _ _
  have : (0 : ℝ) < card (ι i) ∧ (0 : ℝ) < card (κ i) := ⟨by positivity, by positivity⟩
  field_simp; linarith

theorem le_count (h : ∀ a, ∀ᶠ i in τ.𝒰, (V' a i).comap (T i).mulVecLin ≤ V a i) (Y) :
    (Config.ofSubspaces W γ R' V').count Y ≤ p * (Config.ofSubspaces W γ R V).count Y + (1 - p) := by
  obtain ⟨-, -, -, a⟩ := count_comap (γ := γ) f f' l' t size Y
  have : 0 ≤ p := ge_of_tendsto' size fun _ => by positivity
  grw [a, Config.count_ofSubspaces_mono h]
end

theorem equiv_chart {R' : Chart ι} (f' : IsFull W R') (l : ∀ a, Low (V a)) : (Config.ofSubspaces W γ R V).Equiv (.ofSubspaces W γ R' V) := fun α _ p Y => by
  have key {R R' : Chart ι} (f : IsFull W R) (f' : IsFull W R') : ((Config.ofSubspaces W γ R' V).comap p).count Y ≤ ((Config.ofSubspaces W γ R V).comap p).count Y :=
    (le_count (p := 1) f f' (fun a => l (p a)) (fun a => l (p a)) (adm_map (Rat.castHom _) .one) (tendsto_const_nhds.congr' ((nonempty f).mono fun _ _ => by simp))
      (by simp [-Rat.coe_castHom]) Y).trans_eq (by rw [one_mul, sub_self, add_zero]; rfl)
  exact (key f' f).antisymm (key f f')

theorem equiv_copies {R' : Chart fun i => ι i × κ i} (f' : IsFull W R') (l : ∀ a, Low (V a)) :
    (Config.ofSubspaces W γ R' fun a i => ⨅ c : κ i, (V a i).comap (LinearMap.funLeft Qbar Qbar (·, c))).Equiv (.ofSubspaces W γ R V) := by
  obtain ⟨Q, d, q⟩ := exists_isFull W (ι := κ) ((poly f').mono ((nonempty f).mono fun _ _ => by simpa using Nat.le_mul_of_pos_left _ Fintype.card_pos))
    ((nonempty f').mono fun _ => .map Prod.snd) R.sites.countable_toSet
  replace d := Finset.disjoint_coe.1 d
  have tens {F : Type} [Field F] [NumberField F] (j : F →+* Qbar) {a} (h : Adic.Admissible a) :
      (W.wide j).act ((R.tens Q d).kernel fun i => a i ⊗ₖ 1) = (W.wide j).act (R.kernel a) := by
    have := W.extends_rat j (Rat.castHom _) Q .one
    simp only [Matrix.map_one _ (map_zero _) (map_one (Rat.castHom F))] at this
    rw [Matrices.act_tens _ _ _ _ h .one, this, q, mul_one]
  have key (a : J) : Low (fun i => ⨅ c : κ i, (V a i).comap (LinearMap.funLeft Qbar Qbar (·, c))) ∧
      admissibleCommonKer W γ (R.tens Q d) (fun i => ⨅ c : κ i, (V a i).comap (LinearMap.funLeft Qbar Qbar (·, c))) = admissibleCommonKer W γ R (V a) := by
    obtain ⟨_, ⟨F, _, _, j, b, k, u⟩, v⟩ := l a
    have e : ∀ᶠ i in τ.𝒰, ⨅ c : κ i, (V a i).comap (LinearMap.funLeft Qbar Qbar (·, c)) = LinearMap.ker ((b i ⊗ₖ (1 : Matrix (κ i) _ F)).map j).mulVecLin := by
      filter_upwards [u, v] with i u v; ext x
      simpa [u, v, funext_iff, mulVec, dotProduct, Fintype.sum_prod_type, one_apply, apply_ite j] using forall_comm
    refine ⟨⟨_, adm_map j (k.kronecker .one), e⟩, ?_⟩
    rw [admissibleCommonKer_eq (by simpa [IsFull] using (tens _ .one).trans f) j (k.kronecker .one) e, tens _ k, admissibleCommonKer_eq f j k ((u.and v).mono fun _ h => h.1 ▸ h.2)]
  exact (equiv_chart f' (R' := R.tens Q d) (by simpa [IsFull] using (tens _ .one).trans f) fun a => (key a).1).trans (Config.equiv_of_ker (funext fun a => (key a).2))

end SteinbergForms.Theta.IsFull
